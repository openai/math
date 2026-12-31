module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRRaw

/-!
# Elementary lemmas about the compact response bounds
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Ax Cal
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

variable {α C C' h : ℝ}
variable {E : Type} [NormedAddCommGroup E]
variable {f g : V 4 → E}

lemma belt_nonempty_aux : belt.Nonempty := by
  let p : V 4 := vec4 0 0 0 3
  refine ⟨p, ?_⟩
  have he : srad p = 3 := by
    rw [← sq_eq_sq₀ (srad_nonneg _) (by norm_num), srad_sq]
    norm_num [p]
  change _ ≤ srad p ∧ _
  rw [he]
  norm_num

private lemma belt_closure_aux {p : V 4} (hp : p ∈ belt) : p ∈ closure (interior belt) := by
  have hp' : srad p ∈ closure (Set.Ioo 2.35 5.05) := by
    rw [closure_Ioo (by norm_num)]
    exact hp
  have hpos : 0 < srad p := lt_of_lt_of_le (by norm_num) hp.1
  let f : ℝ → V 4 := fun r => (r / srad p) • p
  have hf : Continuous f := (continuous_id.div_const _).smul continuous_const
  have hm : Set.MapsTo f (Set.Ioo 2.35 5.05) (interior belt) := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt ((show (0:ℝ) < 2.35 by norm_num).trans hr.1)
    have he : srad (f r) = r := by
      rw [← sq_eq_sq₀ (srad_nonneg _) hr0, srad_sq]
      simp only [f, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add, ← srad_sq]
      field_simp
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [continuous_srad.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (he.symm ▸ hr))] with x hx using ⟨hx.1.le, hx.2.le⟩
  simpa only [f, div_self hpos.ne', one_smul] using hm.closure hf hp'

namespace Y

lemma nonneg (hf : Y α h C f) : 0 ≤ C :=
  let ⟨x, hx⟩ := belt_nonempty_aux
  le_trans (by positivity) (hf.bound x hx)

lemma zero : Y α h 0 (0 : V 4 → E) := by
  constructor <;> simp

lemma mono (hf : Y α h C f) (hle : C ≤ C') : Y α h C' f :=
  ⟨fun x hx => (hf.bound x hx).trans hle,
   fun x hx y hy => (hf.holder x hx y hy).trans (by gcongr)⟩

lemma congr (hf : Y α h C f) (e : Set.EqOn f g belt) : Y α h C g where
  bound x hx := by
    rw [← e hx]
    exact hf.bound x hx
  holder x hx y hy := by
    rw [← e hx, ← e hy]
    exact hf.holder x hx y hy

lemma neg (hf : Y α h C f) : Y α h C (-f) where
  bound x hx := by simpa only [Pi.neg_apply, norm_neg] using hf.bound x hx
  holder x hx y hy := by
    rw [Pi.neg_apply, Pi.neg_apply, ← neg_sub', norm_neg]
    exact hf.holder x hx y hy

lemma add (hf : Y α h C f) (hg : Y α h C' g) : Y α h (C + C') (f + g) where
  bound x hx := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add (hf.bound x hx) (hg.bound x hx)
  holder x hx y hy := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    rcases le_total (min (radius h x) (radius h y) ^ (0.5 + α)) 0 with ho | ho
    · exact (mul_nonpos_of_nonpos_of_nonneg ho (norm_nonneg _)).trans
        (mul_nonneg (add_nonneg hf.nonneg hg.nonneg) (by positivity))
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) ho).trans ?_
    rw [mul_add, add_mul]
    exact add_le_add (hf.holder x hx y hy) (hg.holder x hx y hy)

lemma sub (hf : Y α h C f) (hg : Y α h C' g) : Y α h (C + C') (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smul [NormedSpace ℝ E] (hf : Y α h C f) (t : ℝ) : Y α h (|t| * C) (t • f) where
  bound x hx := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf.bound x hx) (abs_nonneg _)
  holder x hx y hy := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
      mul_left_comm, mul_assoc |t|]
    exact mul_le_mul_of_nonneg_left (hf.holder x hx y hy) (abs_nonneg _)

lemma of_bound_holder_small {M : ℝ} (hα : 0 ≤ α) (hh : 0 < h) (hM : 1 ≤ M)
    (hb : ∀ x ∈ belt, √(radius h x) * ‖f x‖ ≤ C)
    (hs : ∀ x ∈ belt, ∀ y ∈ belt, radius h x ≤ radius h y →
      M * dist x y ≤ radius h x →
      radius h x ^ (0.5 + α) * ‖f x - f y‖ ≤ C * dist x y ^ α) :
    Y α h (M ^ α * (C+C)) f := by
  have hc : 0 ≤ C :=
    let ⟨x, hx⟩ := belt_nonempty_aux
    le_trans (by positivity) (hb x hx)
  have hK : C ≤ M ^ α * (C+C) :=
    (le_add_of_nonneg_right hc).trans (le_mul_of_one_le_left (add_nonneg hc hc)
      (Real.one_le_rpow hM hα))
  refine ⟨fun x hx => (hb x hx).trans hK, ?_⟩
  intro x hx y hy
  wlog he : radius h x ≤ radius h y generalizing x y
  · rw [min_comm, dist_comm, norm_sub_rev]
    exact this y hy x hx (le_of_not_ge he)
  rw [min_eq_left he]
  rcases le_total (M * dist x y) (radius h x) with hd | hd
  · exact (hs x hx y hy he hd).trans (by gcongr)
  have hr : 0 < radius h x := by unfold radius; positivity
  have hl : √(radius h x) * ‖f x - f y‖ ≤ C+C := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add (hb _ hx)
      ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) (norm_nonneg _)).trans (hb _ hy))
  rw [add_comm 0.5, Real.rpow_add hr, show (0.5:ℝ) = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow, mul_assoc, mul_right_comm (M ^ α),
    ← Real.mul_rpow (zero_le_one.trans hM) dist_nonneg]
  exact mul_le_mul (Real.rpow_le_rpow hr.le hd hα) hl (by positivity)
    (Real.rpow_nonneg (hr.le.trans hd) _)

end Y

variable [NormedSpace ℝ E]

def BeltNice (f : V 4 → E) : Prop := ∀ x ∈ belt, SmoothNear f x

lemma BeltNice.D (hf : BeltNice f) (i) : BeltNice (Cal.D i f) :=
  fun x hx => (hf x hx).fderiv_right.mono fun _ h => h.clm_apply contDiffAt_const

lemma BeltNice.add (hf : BeltNice f) (hg : BeltNice g) : BeltNice (f + g) :=
  fun x hx => ((hf x hx).and (hg x hx)).mono fun _ h => h.1.add h.2

lemma BeltNice.neg (hf : BeltNice f) : BeltNice (-f) :=
  fun x hx => (hf x hx).mono fun _ h => h.neg

lemma BeltNice.sub (hf : BeltNice f) (hg : BeltNice g) : BeltNice (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma BeltNice.of_cd (hf : ContDiff ℝ ∞ f) : BeltNice f :=
  fun _ _ => SmoothNear.of_contDiff hf

lemma D_congr_belt (e : Set.EqOn f g belt) (hf : BeltNice f) (hg : BeltNice g) (i) :
    Set.EqOn (D i f) (D i g) belt := by
  intro x hx
  refine tendsto_nhds_unique_of_frequently_eq (hf.D i x hx).continuousAt
    (hg.D i x hx).continuousAt ?_
  refine (mem_closure_iff_frequently.mp (belt_closure_aux hx)).mono ?_
  intro y hy
  have he : f =ᶠ[𝓝 y] g := Eventually.mono (mem_interior_iff_mem_nhds.mp hy) fun _ hz => e hz
  rw [D_real, D_real, he.fderiv_eq]

private lemma D_add_belt (hf : BeltNice f) (hg : BeltNice g) (i) :
    Set.EqOn (D i f + D i g) (D i (f + g)) belt := by
  intro x hx
  rw [D_real, fderiv_add (hf x hx).differentiableAt (hg x hx).differentiableAt]
  rfl

private lemma d_smul_belt (t : ℝ) (i) : D i (t • f) = t • D i f := by
  ext x
  rw [D_real, fderiv_const_smul_field]
  rfl

private lemma d_zero_belt (i) : D i (0 : V 4 → E) = 0 := by
  simpa only [zero_smul] using d_smul_belt (f := (0 : V 4 → E)) 0 i

namespace Y1

lemma nonneg (hf : Y1 α h C f) : 0 ≤ C := (hf.der 0).nonneg

lemma zero : Y1 α h 0 (0 : V 4 → E) :=
  ⟨by simp, fun i => by rw [d_zero_belt]; exact Y.zero⟩

lemma mono (hf : Y1 α h C f) (hle : C ≤ C') : Y1 α h C' f :=
  ⟨fun x hx => (hf.bound x hx).trans hle, fun i => (hf.der i).mono hle⟩

lemma congr (hf : Y1 α h C f) (e : Set.EqOn f g belt) (nf : BeltNice f) (ng : BeltNice g) :
    Y1 α h C g where
  bound x hx := by
    rw [← e hx]
    exact hf.bound x hx
  der i := (hf.der i).congr (D_congr_belt e nf ng i)

lemma smul (hf : Y1 α h C f) (t : ℝ) : Y1 α h (|t| * C) (t • f) where
  bound x hx := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf.bound x hx) (abs_nonneg _)
  der i := by
    rw [d_smul_belt]
    exact (hf.der i).smul t

lemma neg (hf : Y1 α h C f) : Y1 α h C (-f) := by
  simpa only [abs_neg, abs_one, one_mul, neg_smul, one_smul] using hf.smul (-1)

lemma add (hf : Y1 α h C f) (hg : Y1 α h C' g) (nf : BeltNice f) (ng : BeltNice g) :
    Y1 α h (C+C') (f + g) where
  bound x hx := (norm_add_le ..).trans (add_le_add (hf.bound x hx) (hg.bound x hx))
  der i := ((hf.der i).add (hg.der i)).congr (D_add_belt nf ng i)

lemma sub (hf : Y1 α h C f) (hg : Y1 α h C' g) (nf : BeltNice f) (ng : BeltNice g) :
    Y1 α h (C+C') (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg nf ng.neg

end Y1

namespace X

lemma nonneg (hf : X α h C f) : 0 ≤ C := (hf.der 0).nonneg

lemma zero : X α h 0 (0 : V 4 → E) :=
  ⟨by simp, fun i => by rw [d_zero_belt]; exact Y1.zero⟩

lemma mono (hf : X α h C f) (hle : C ≤ C') : X α h C' f :=
  ⟨fun x hx => (hf.bound x hx).trans hle, fun i => (hf.der i).mono hle⟩

lemma congr (hf : X α h C f) (e : Set.EqOn f g belt) (nf : BeltNice f) (ng : BeltNice g) :
    X α h C g where
  bound x hx := by
    rw [← e hx]
    exact hf.bound x hx
  der i := (hf.der i).congr (D_congr_belt e nf ng i) (nf.D i) (ng.D i)

lemma smul (hf : X α h C f) (t : ℝ) : X α h (|t| * C) (t • f) where
  bound x hx := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf.bound x hx) (abs_nonneg _)
  der i := by
    rw [d_smul_belt]
    exact (hf.der i).smul t

lemma neg (hf : X α h C f) : X α h C (-f) := by
  simpa only [abs_neg, abs_one, one_mul, neg_smul, one_smul] using hf.smul (-1)

lemma add (hf : X α h C f) (hg : X α h C' g) (nf : BeltNice f) (ng : BeltNice g) :
    X α h (C+C') (f + g) where
  bound x hx := (norm_add_le ..).trans (add_le_add (hf.bound x hx) (hg.bound x hx))
  der i := ((hf.der i).add (hg.der i) (nf.D i) (ng.D i)).congr (D_add_belt nf ng i)
    ((nf.D i).add (ng.D i)) ((nf.add ng).D i)

lemma sub (hf : X α h C f) (hg : X α h C' g) (nf : BeltNice f) (ng : BeltNice g) :
    X α h (C+C') (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg nf ng.neg

end X

section Sources

variable {S T : FieldM} {H V : FieldV}

lemma SymM.zero : SymM 0 where
  symm _ := Matrix.isSymm_zero
  toric x := ⟨fun _ => rfl, fun _ => by simp⟩
  rev x := by simp [ReversibleAt]

lemma SymM.add (hs : SymM S) (ht : SymM T) : SymM (S + T) where
  symm x := (hs.symm x).add (ht.symm x)
  toric x := by
    refine ⟨fun t => congrArg₂ (· + ·) ((hs.toric x).time t) ((ht.toric x).time t), fun z => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, mul_add, add_mul, (hs.toric x).axial, (ht.toric x).axial]
  rev x := by
    unfold ReversibleAt
    rw [Pi.add_apply, Pi.add_apply, mul_add, add_mul, hs.rev x, ht.rev x]

lemma SymM.smul (hs : SymM S) (c : ℝ) : SymM (c • S) where
  symm x := (hs.symm x).smul c
  toric x := by
    refine ⟨fun t => congrArg (c • ·) ((hs.toric x).time t), fun z => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, (hs.toric x).axial]
  rev x := by
    unfold ReversibleAt
    rw [Pi.smul_apply, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, hs.rev x]

lemma SymV.zero : SymV 0 where
  time _ _ := rfl
  axial _ _ := by simp
  rev _ := by simp

lemma SymV.add (hh : SymV H) (hv : SymV V) : SymV (H + V) where
  time x t := congrArg₂ (· + ·) (hh.time x t) (hv.time x t)
  axial z x := by
    rw [Pi.add_apply, Pi.add_apply, Matrix.mulVec_add, hh.axial, hv.axial]
  rev x := by rw [Pi.add_apply, Pi.add_apply, Matrix.mulVec_add, hh.rev, hv.rev]

lemma SymV.smul (hh : SymV H) (c : ℝ) : SymV (c • H) where
  time x t := congrArg (c • ·) (hh.time x t)
  axial z x := by rw [Pi.smul_apply, Pi.smul_apply, Matrix.mulVec_smul, hh.axial]
  rev x := by rw [Pi.smul_apply, Pi.smul_apply, Matrix.mulVec_smul, hh.rev]

end Sources

section

variable {S T : FieldM}

lemma SymM.neg (hf : SymM S) : SymM (-S) := by
  simpa only [neg_smul, one_smul] using hf.smul (-1)

lemma SymM.sub (hf : SymM S) (hg : SymM T) : SymM (S - T) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma SourceM.zero : SourceM 0 :=
  ⟨SymM.zero, contDiff_const, by simp⟩

lemma SourceM.add (hf : SourceM S) (hg : SourceM T) : SourceM (S + T) :=
  ⟨hf.toSymM.add hg.toSymM, hf.cd.add hg.cd,
    (Function.support_add ..).trans (Set.union_subset hf.support hg.support)⟩

lemma SourceM.smul (hf : SourceM S) (c : ℝ) : SourceM (c • S) := by
  refine ⟨hf.toSymM.smul c, contDiff_const.smul hf.cd, fun x hx => hf.support ?_⟩
  intro e
  exact hx (by rw [Pi.smul_apply, e, smul_zero])

lemma SourceM.neg (hf : SourceM S) : SourceM (-S) := by
  simpa only [neg_smul, one_smul] using hf.smul (-1)

lemma SourceM.sub (hf : SourceM S) (hg : SourceM T) : SourceM (S - T) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end

section

variable {S T : FieldV}

lemma SymV.neg (hf : SymV S) : SymV (-S) := by
  simpa only [neg_smul, one_smul] using hf.smul (-1)

lemma SymV.sub (hf : SymV S) (hg : SymV T) : SymV (S - T) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma SourceV.zero : SourceV 0 :=
  ⟨SymV.zero, contDiff_const, by simp⟩

lemma SourceV.add (hf : SourceV S) (hg : SourceV T) : SourceV (S + T) :=
  ⟨hf.toSymV.add hg.toSymV, hf.cd.add hg.cd,
    (Function.support_add ..).trans (Set.union_subset hf.support hg.support)⟩

lemma SourceV.smul (hf : SourceV S) (c : ℝ) : SourceV (c • S) := by
  refine ⟨hf.toSymV.smul c, contDiff_const.smul hf.cd, fun x hx => hf.support ?_⟩
  intro e
  exact hx (by rw [Pi.smul_apply, e, smul_zero])

lemma SourceV.neg (hf : SourceV S) : SourceV (-S) := by
  simpa only [neg_smul, one_smul] using hf.smul (-1)

lemma SourceV.sub (hf : SourceV S) (hg : SourceV T) : SourceV (S - T) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end

namespace Allowed

variable {a a' Λ Λ' : ℝ} {S S' : FieldM} {H H' : FieldV}

lemma zero : Allowed α 0 h 0 0 0 0 :=
  ⟨SourceM.zero, SourceV.zero, by simp, by simp, Y.zero, Y1.zero⟩

lemma nonneg (u : Allowed α C h a Λ S H) : 0 ≤ C := (abs_nonneg _).trans u.spin

lemma mono (u : Allowed α C h a Λ S H) (hle : C ≤ C') : Allowed α C' h a Λ S H :=
  ⟨u.sourceS, u.sourceH, u.spin.trans hle, u.cosmo.trans hle, u.boundS.mono hle, u.boundH.mono hle⟩

lemma add (u : Allowed α C h a Λ S H) (v : Allowed α C' h a' Λ' S' H') :
    Allowed α (C+C') h (a+a') (Λ+Λ') (S+S') (H+H') :=
  ⟨u.sourceS.add v.sourceS, u.sourceH.add v.sourceH,
   (abs_add_le ..).trans (add_le_add u.spin v.spin),
   (abs_add_le ..).trans (add_le_add u.cosmo v.cosmo),
   u.boundS.add v.boundS,
   u.boundH.add v.boundH (.of_cd u.sourceH.cd) (.of_cd v.sourceH.cd)⟩

lemma smul (u : Allowed α C h a Λ S H) (c : ℝ) :
    Allowed α (|c| * C) h (c * a) (c * Λ) (c • S) (c • H) :=
  ⟨u.sourceS.smul c, u.sourceH.smul c,
   (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left u.spin (abs_nonneg _)),
   (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left u.cosmo (abs_nonneg _)),
   u.boundS.smul c, u.boundH.smul c⟩

lemma neg (u : Allowed α C h a Λ S H) :
    Allowed α C h (-a) (-Λ) (-S) (-H) := by
  simpa only [abs_neg, abs_one, neg_smul, one_smul, neg_mul, one_mul] using u.smul (-1)

lemma sub (u : Allowed α C h a Λ S H) (v : Allowed α C' h a' Λ' S' H') :
    Allowed α (C+C') h (a-a') (Λ-Λ') (S-S') (H-H') := by
  simpa only [sub_eq_add_neg] using u.add v.neg

end Allowed

lemma belt_srad_lip (x y : V 4) : |srad x - srad y| ≤ 2 * dist x y := by
  refine (abs_rad_sub_rad_le ..).trans ((rad_le _).trans ?_)
  rw [← dist_eq_norm]
  exact mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num) (dist_sp_le ..) dist_nonneg (by norm_num)

lemma radius_lip (h : ℝ) (x y : V 4) :
    |radius h x - radius h y| ≤ 3 * dist x y := by
  rw [radius, radius, add_sub_add_comm, add_sub_add_left_eq_sub, show (3:ℝ) = 2 + 1 by norm_num,
    add_mul, one_mul]
  refine (abs_add_le ..).trans (add_le_add
    ((abs_abs_sub_abs_le_abs_sub ..).trans ?_) ((abs_abs_sub_abs_le_abs_sub ..).trans ?_))
  · rw [sub_sub_sub_cancel_right]
    exact belt_srad_lip x y
  · rw [← Real.dist_eq]
    exact dist_le_pi_dist ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
