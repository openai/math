module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpDecay
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs

/-!
# Comparing determinants

For a finite Banach object and an automorphism G, apply Fubini to
Y = closure of the image of G-1 and the identity on the quotient.
The log determinant on Y can be bounded above in terms of cost
controlling G (with logarithmic radius loss t) plus t dim Y.
This leads to a perturbation lemma.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Arch
open _root_.CategoryTheory CategoryTheory Filter Topology Vol Vol.Ban

variable {P : Probe} [P.Saturated] {X : Ban ℂ P}

attribute [-simp] End.one_def End.mul_def

def dval (f : End X) : ℝ := logDet f.coeHom.hom
def rval (f : End X) : ℝ := (rk f.coeHom).toReal
def fee (f : End X) (t : ℝ) : ℝ := (ocost f.coeHom t).toReal

@[simp] theorem rval_zero : rval (0 : End X) = 0 := by simp [rval]

theorem rval_sub_rev (f g : End X) : rval (f - g) = rval (g - f) := by
  rw [← neg_sub]
  simp only [rval, End.coeHom_neg, rk_neg]

variable (hx : X.Finite)
include hx

theorem rval_add (f g : End X) : rval (f+g) ≤ rval f + rval g := by
  unfold rval
  rw [End.coeHom_add, ← ENNReal.toReal_add (rk_ne_top hx _) (rk_ne_top hx _)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨rk_ne_top hx _, rk_ne_top hx _⟩)
    (rk_add_le ..)

theorem rval_mul_left (f g : End X) : rval (f*g) ≤ rval g :=
  ENNReal.toReal_mono (rk_ne_top hx _) (rk_comp_le_left g.coeHom f.coeHom)

theorem rval_mul_right (f g : End X) : rval (f*g) ≤ rval f :=
  ENNReal.toReal_mono (rk_ne_top hx _) (rk_comp_le_right g.coeHom f.coeHom)

theorem dval_one : dval (1 : End X) = 0 := hx.lc.logDet_id

theorem dval_mul {f g : End X} (hf : IsUnit f) (hg : IsUnit g) :
    dval (f*g) = dval f + dval g := by
  rw [End.isUnit_iff] at hf hg
  exact (hx.lc.logDet_comp g.coeHom.hom f.coeHom.hom).trans (add_comm ..)

theorem dval_scalar {z : ℂ} (hz : z ≠ 0) :
    dval (z • (1 : End X)) = X.dim * Real.log ‖z‖ :=
  hx.logDet_scalar hz

private theorem withdraw (S : X.Space) {g : End X} (ug : IsUnit g)
    (q : g.coeHom ≫ S.π = S.π) :
    ∃ t : End S.obj, t.coeHom ≫ S.ι = S.ι ≫ g.coeHom ∧ IsUnit t ∧ dval t = dval g := by
  have lift (u : X ⟶ X) (hu : u ≫ S.π = S.π) :
      ∃ l : S.obj ⟶ S.obj, l ≫ S.ι = S.ι ≫ u := by
    have he : range (S.ι ≫ u) ≤ S := by
      rw [← S.comp_π_eq_zero_iff, Category.assoc, hu, S.ι_π]
    exact ⟨S.lift _ he, S.lift_ι _ he⟩
  rw [End.isUnit_iff] at ug
  obtain ⟨t, ht⟩ := lift _ q
  obtain ⟨w, hw⟩ := lift (inv g.coeHom) (by rw [IsIso.inv_comp_eq]; exact q.symm)
  have ut : IsIso t := by
    refine ⟨w, ?_, ?_⟩
    · rw [← cancel_mono S.ι, Category.assoc, hw, ← Category.assoc, ht]
      simp
    · rw [← cancel_mono S.ι, Category.assoc, ht, ← Category.assoc, hw]
      simp
  refine ⟨End.coeEnd t, ht, (End.isUnit_iff _).mpr ut, ?_⟩
  have hquot := (finite_of_range_eq_top hx S.π (range_eq_top_of_epi _)).lc
  have ses : LC.SES S.ι.hom S.π.hom := hx.lc.ses hquot S.sub.subSC_shortExact.ses
  have h := ses.defect_naturality ses t.hom g.coeHom.hom (𝟙 _)
    (congrArg Ban.Hom.hom ht) (by rw [Category.comp_id]; exact congrArg Ban.Hom.hom q)
  rw [sub_self, hquot.logDet_id, sub_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem minor {e : End X} (he : e * e = e) {z : ℂ} (hz : z ≠ 0)
    (u : IsUnit (1 + (z-1) • e)) :
    dval (1 + (z-1) • e) = rval e * Real.log ‖z‖ := by
  let S := range e.coeHom
  have pi : e.coeHom ≫ S.π = 0 := range_comp_π _
  obtain ⟨t, ht, _, eq⟩ := withdraw hx S u (by simp [pi])
  have proj : S.ι ≫ e.coeHom = S.ι := by
    let f : X ⟶ S.obj := factorRange e.coeHom
    have : Epi f := range_eq_top_iff.mp (range_factorRange _)
    have fι : f ≫ S.ι = e.coeHom := factorRange_ι _
    rw [← cancel_epi f, ← Category.assoc, fι]
    exact congrArg End.coeHom he
  have scale : t = z • 1 := by
    apply End.coeHom_injective
    rw [← cancel_mono S.ι, ht]
    simp [proj, sub_smul]
  rw [← eq, scale, dval_scalar (S.finite hx) hz, rval, toReal_rk]

theorem dval_le {g : End X} (ug : IsUnit g) (r : ℝ) :
    dval g ≤ fee g r + X.dim * r := by
  rw [End.isUnit_iff] at ug
  have h := volAt_le (A := (X.ball 1).image g.coeHom.hom) X.ballOrigin
    (.inl (hx.finiteVol (Real.exp_pos r)).ne_bot)
  rw [hx.lc.volAt_image _ X.ballOrigin, hx.ball_norm, zero_add, add_sub_cancel_right,
    hx.volAt_ball (Real.exp_pos r), Real.log_exp, ← ocost_eq,
    ← EReal.coe_ennreal_toReal (ocost_ne_top hx _ _),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  exact h

theorem dval_dampen {g : End X} (ug : IsUnit g) (r : ℝ) :
    dval g ≤ fee g r + rval (g-1) * r := by
  let S := range (g-1).coeHom
  have q : (g-1).coeHom ≫ S.π = 0 := range_comp_π _
  rw [End.coeHom_sub, Preadditive.sub_comp, End.coeHom_one, Category.id_comp,
    sub_eq_zero] at q
  obtain ⟨t, ht, ut, eq⟩ := withdraw hx S ug q
  rw [← eq, rval, toReal_rk]
  refine (dval_le (S.finite hx) ut r).trans (add_le_add_left ?_ _)
  refine ENNReal.toReal_mono (ocost_ne_top hx _ _) ?_
  rw [← S.ocost_comp_ι, ht]
  exact S.ocost_ι_comp _ _

theorem fee_mul (f g : End X) (r s : ℝ) :
    fee (g*f) (r+s) ≤ fee f r + fee g s := by
  unfold fee
  rw [End.coeHom_mul, ← ENNReal.toReal_add (ocost_ne_top hx _ _) (ocost_ne_top hx _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ocost_ne_top hx _ _, ocost_ne_top hx _ _⟩) (ocost_comp ..)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

abbrev StageWeight (f : ℕ → End X) :=
  Weight (fun j : ℕ => (j : ℝ)) (fun _ => 0) (fun j => (f j).coeHom)

private def Soft (f : ℕ → End X) : Prop :=
  ∃ r : ℕ → ℝ, Poly (fun j : ℕ => (j : ℝ)) r ∧ (∀ j, 0 ≤ r j) ∧
    Tendsto (fun j => fee (f j) (r j)) atTop (𝓝 0)

omit hx in
private theorem soft_fixed (f : End X) : Soft (fun _ => f) := by
  refine ⟨_, Poly.refl _, fun j => Nat.cast_nonneg _, ?_⟩
  have h := (ocost_tendsto f.coeHom).comp tendsto_natCast_atTop_atTop
  rw [← ENNReal.toReal_zero]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

omit hx in
private theorem soft_weight {f : ℕ → End X} (h : StageWeight f) : Soft f := by
  obtain ⟨p, hp⟩ := weight_iff.mp h
  refine ⟨fun j => p (j + j), ((Poly.refl _).add (Poly.refl _)).growth _,
    fun _ => p.nonneg _, ?_⟩
  have lim : Tendsto (fun j : ℕ => Real.exp (-(j:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ lim
  filter_upwards [eventually_ge_atTop 1] with j hj
  have b := hp j j (by exact_mod_cast hj)
  rw [zero_add, abs_of_nonneg (Nat.cast_nonneg _)] at b
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

private theorem upper {f g : ℕ → (End X)ˣ} (hf : Soft (fun j => (f j).val))
    (hg : Soft (fun j => ((g j)⁻¹).val))
    (C : ℝ) (hc : ∀ j, rval ((f j).val - (g j).val) ≤ C / 2^j)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, dval (f j).val - dval (g j).val < ε := by
  obtain ⟨r, pr, nr, lr⟩ := hf
  obtain ⟨s, ps, ns, ls⟩ := hg
  have l : Tendsto (fun j => C / 2^j * (r j + s j)) atTop (𝓝 0) := by
    have t := ((pr.add ps).tendsto_mul_exp tendsto_natCast_atTop_atTop
      (Real.log_pos (by norm_num : (1:ℝ) < 2))).const_mul C
    rw [mul_zero] at t
    refine t.congr fun j => ?_
    rw [neg_mul, mul_comm (Real.log 2), Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
    ring
  have t := (lr.add ls).add l
  rw [add_zero, add_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds hε)] with j hj
  refine lt_of_le_of_lt ?_ hj
  let G := (g j)⁻¹ * f j
  have eq : dval (f j).val - dval (g j).val = dval G.val := by
    rw [sub_eq_iff_eq_add', ← dval_mul hx (g j).isUnit G.isUnit, ← Units.val_mul]
    simp [G]
  rw [eq]
  refine (dval_dampen hx G.isUnit (r j + s j)).trans
    (add_le_add (fee_mul hx ..)
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg (nr _) (ns _))))
  rw [show G.val - 1 = ((g j)⁻¹).val * ((f j).val - (g j).val) by
    rw [mul_sub, Units.inv_mul]; rfl]
  exact (rval_mul_left hx ..).trans (hc j)

/-- Convergence of log determinants under exponentially small rank
perturbations with polynomial-log-radius control (via weights). -/
theorem perturb (g : (End X)ˣ) (f : ℕ → (End X)ˣ)
    (hf : StageWeight (fun j => (f j).val))
    (hf' : StageWeight (fun j => ((f j)⁻¹).val))
    (C : ℝ) (hc : ∀ j, rval ((f j).val - g.val) ≤ C / 2^j) :
    Tendsto (fun j => dval (f j).val) atTop (𝓝 (dval g.val)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hi := upper hx (f := f) (g := fun _ => g)
    (soft_weight hf) (soft_fixed _) C hc ε hε
  have lo := upper hx (f := fun _ => g) (g := f)
    (soft_fixed _) (soft_weight hf') C (fun j => (rval_sub_rev ..).trans_le (hc j)) ε hε
  filter_upwards [lo, hi] with j hj hj'
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨hj', hj⟩

end Arch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible
