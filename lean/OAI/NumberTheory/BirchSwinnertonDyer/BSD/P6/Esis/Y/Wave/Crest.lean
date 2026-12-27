module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Marks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiDiff

/-!
# Elliptic functions on the torus

We put the analytic elliptic coordinates on the fixed real torus,
and prove their local properties. In particular a difference of
abscissas has explicit local equations valid in families (`Frame`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave

open BSD.Modular GF
open Edge UpperHalfPlane Filter Topology

variable {z : ℂ}

lemma per_surjective (hz : 0 < z.im) : Function.Surjective (per z) := by
  intro t
  obtain ⟨a,rfl⟩ := proj_surjective t
  exact ⟨_, per_coord hz a⟩

lemma per_lattice (τ : ℍ) (w) : per τ w = 0 ↔ w ∈ Ell.lattice τ := by
  rw [Ell.mem_lattice]
  constructor
  · intro h
    obtain ⟨n,e⟩ := (proj_eq_zero _).mp h
    exact ⟨n 0,n 1,(coord_cast τ n).symm.trans
      ((congrArg (coord τ) e.symm).trans (coord_pair τ.im_pos w))⟩
  · rintro ⟨a,b,rfl⟩
    change per τ (vz ![a,b] τ) = 0
    rw [← coord_cast,per_coord τ.im_pos,proj_cast]

lemma per_loc {D : ℕ} [NeZero D] (P : Mark D) (τ : ℍ) :
    per τ (Ell.loc P τ) = mark D P := by
  let n : Row ℤ := fun i => (P i).val
  have h : rowCast (ZMod D) n = P := by ext; simp [n]
  rw [← congrArg (mark D) h,mark_cast,← per_coord τ.im_pos]
  exact congrArg _ (by rw [Ell.loc,coord_apply]; simp only [n,Int.cast_natCast,Complex.ofReal_div,Complex.ofReal_natCast]; ring)

def rep (t : Tor) (z : ℂ) : ℂ := coord z (proj_surjective t).choose

lemma analytic_rep (t : Tor) (z) : AnalyticAt ℂ (rep t) z := by
  unfold rep
  simp only [coord_apply]
  fun_prop

lemma per_rep (t) (hz : 0 < z.im) : per z (rep t z) = t := by
  rw [rep, per_coord hz,(proj_surjective t).choose_spec]

lemma rep_mem (t) (τ : ℍ) : rep t τ ∈ Ell.lattice τ ↔ t = 0 := by
  rw [← per_lattice, per_rep _ τ.im_pos]

lemma rep_sub (τ : ℍ) (w) : rep (per τ w) τ - w ∈ Ell.lattice τ := by
  rw [← per_lattice,map_sub,per_rep _ τ.im_pos,sub_self]

def tx (z : ℂ) (t : Tor) := Ell.x (ofComplex z) (rep t z)

def ty (z : ℂ) (t : Tor) := Ell.y (ofComplex z) (rep t z)

lemma tx_rep (τ : ℍ) (t) : tx τ t = Ell.x τ (rep t τ) := by rw [tx,ofComplex_apply]
lemma ty_rep (τ : ℍ) (t) : ty τ t = Ell.y τ (rep t τ) := by rw [ty,ofComplex_apply]

lemma tx_per (τ : ℍ) (w) : tx τ (per τ w) = Ell.x τ w := by
  rw [tx_rep]
  exact Ell.x_eq (rep_sub τ w)

lemma ty_per (τ : ℍ) (w) : ty τ (per τ w) = Ell.y τ w := by
  rw [ty_rep]
  exact Ell.y_eq (rep_sub τ w)

lemma tx_fiber (hz : 0 < z.im) {s t} (hs : s ≠ 0) (ht : t ≠ 0) :
    tx z s = tx z t ↔ s = t ∨ s = -t := by
  let τ : ℍ := ⟨z,hz⟩
  rw [tx_rep τ,tx_rep τ,Ell.x_fiber (mt (rep_mem s τ).mp hs) (mt (rep_mem t τ).mp ht),
    ← per_lattice, ← per_lattice, map_add,map_sub,per_rep _ hz,per_rep _ hz,
    sub_eq_zero,add_eq_zero_iff_eq_neg]

lemma ty_zero (hz : 0 < z.im) (t) : ty z t = 0 ↔ t+t = 0 := by
  rw [ty_rep ⟨z,hz⟩,Ell.y_zero_iff,← per_lattice,map_add,per_rep _ hz]

lemma tx_ofComplex (hz : 0 < z.im) (w) :
    tx z (per z w) = Ell.x (ofComplex z) w := by
  rw [tx_per ⟨z,hz⟩, ofComplex_apply ⟨z,hz⟩]

lemma ty_ofComplex (hz : 0 < z.im) (w) :
    ty z (per z w) = Ell.y (ofComplex z) w := by
  rw [ty_per ⟨z,hz⟩, ofComplex_apply ⟨z,hz⟩]

lemma joint_tx (hz : 0 < z.im) (t) {w} (hw : t + per z w ≠ 0) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => tx v.1 (t + per v.1 v.2)) (z,w) := by
  have n : rep t z + w ∉ Ell.lattice ⟨z,hz⟩ := by rwa [← per_lattice,map_add,per_rep _ hz]
  have a : AnalyticAt ℂ (fun v : ℂ × ℂ => (v.1,rep t v.1 + v.2)) (z,w) :=
    analyticAt_fst.prod (((analytic_rep _ _).comp analyticAt_fst).add analyticAt_snd)
  refine ((Ell.joint_x n).comp_of_eq a rfl).congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually (near_pos hz)] with v hv
  rw [Function.comp_apply,← tx_ofComplex hv,map_add, per_rep _ hv]

lemma analytic_tx (hz : 0 < z.im) {w} (hw : per z w ≠ 0) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => tx v.1 (per v.1 v.2)) (z,w) := by
  simpa using joint_tx hz 0 (by simpa)

lemma analytic_ty (hz : 0 < z.im) {w} (hw : per z w ≠ 0) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => ty v.1 (per v.1 v.2)) (z,w) :=
  (Ell.joint_y (mt (per_lattice ⟨z,hz⟩ _).mpr hw)).congr
    ((continuous_fst.continuousAt.eventually (near_pos hz)).mono
      (fun _ h => (ty_ofComplex h _).symm))

lemma hol_tx (hz : 0 < z.im) {t : Tor} (ht : t ≠ 0) :
    AnalyticAt ℂ (fun v => tx v t) z := by
  have e : AnalyticAt ℂ (fun v => (v,(0 : ℂ))) z := analyticAt_id.prod analyticAt_const
  have := (joint_tx hz t (w := 0) (by simpa)).comp_of_eq e rfl
  simpa only [Function.comp_def,map_zero,add_zero] using this

lemma deriv_t {t : Tor} (ht : t ≠ 0) (hz : 0 < z.im) :
    HasDerivAt (fun w => tx z (t+per z w)) (rho * 2 * ty z t) 0 := by
  let τ : ℍ := ⟨z,hz⟩
  rw [ty_rep τ]
  have e := Ell.deriv_x (mt (rep_mem t τ).mp ht)
  have h : HasDerivAt (fun w => rep t τ + w) 1 0 :=
    (hasDerivAt_id' 0).const_add _
  have d := HasDerivAt.comp (h₂ := Ell.x τ) (h₂' := rho * 2 * Ell.y τ (rep t τ))
    0 (by simpa using e) h
  rw [mul_one] at d
  refine d.congr_of_eventuallyEq (.of_forall fun w => ?_)
  rw [Function.comp_apply,← tx_per,map_add,per_rep _ hz]

open BSD.Plate in
private lemma split (f : ℂ × ℂ → ℂ) (d : ℂ)
    (ha : AnalyticAt ℂ f (z,0)) (hd : HasDerivAt (fun w => f (z,w)) d 0) :
    ∃ g, AnalyticAt ℂ g (z,0) ∧ g (z,0) = d ∧
      ∀ᶠ v in 𝓝 (z,0), f v - f (v.1,0) = g v * v.2 := by
  let a (v : ℂ × ℂ) := (v,(v.1,(0 : ℂ)))
  let b : ℂ × ℂ := (0,1)
  have c : AnalyticAt ℂ a (z,0) := analyticAt_id.prod (analyticAt_fst.prod analyticAt_const)
  obtain ⟨g,ga,gd,ge⟩ : ∃ g : (ℂ × ℂ) × (ℂ × ℂ) → (ℂ × ℂ) →L[ℂ] ℂ,
      AnalyticAt ℂ g ((z,0),(z,0)) ∧ g ((z,0),(z,0)) = fderiv ℂ f (z,0) ∧
      ∀ᶠ p in 𝓝 ((z,0),(z,0)), f p.1 - f p.2 = g p (p.1 - p.2) :=
    ⟨_,analyticAt_diDiff (by intro _ _; simpa),diDiff_diag ..,eventually_diDiff ha⟩
  have h := ga.comp_of_eq c rfl
  refine ⟨fun v => g (v,(v.1,0)) b,
    ((ContinuousLinearMap.apply ℂ ℂ b).analyticAt _).comp h,?_,?_⟩
  · dsimp only
    rw [gd]
    have p : HasDerivAt (fun w : ℂ => (z,w)) b 0 :=
      (hasDerivAt_const ..).prodMk (hasDerivAt_id' 0)
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 p).unique hd
  · filter_upwards [c.continuousAt.eventually ge] with v e
    exact e.trans (by
      change g (v,(v.1,0)) (v - (v.1,0)) = _
      rw [show v - (v.1,0) = v.2 • b by ext <;> simp [b],
        map_smul,smul_eq_mul,mul_comm])

variable {p : Tor}

/-- Abscissa difference has the right order in families. -/
lemma factor (hz : 0 < z.im) (hp : p+p ≠ 0) (t : Tor) :
    ∃ g, AnalyticAt ℂ g (z,0) ∧ g (z,0) ≠ 0 ∧
      ∀ᶠ v in 𝓝 (z,0), t + per v.1 v.2 ≠ 0 →
        tx v.1 (t + per v.1 v.2) - tx v.1 p = g v * v.2 ^ ord p t := by
  have hp0 : p ≠ 0 := fun h => hp (by rw [h,zero_add])
  have pa : AnalyticAt ℂ (fun v : ℂ × ℂ => tx v.1 p) (z,0) :=
    (hol_tx hz hp0).comp_of_eq (analyticAt_fst (p := (z,(0 : ℂ)))) rfl
  have hpos := (continuous_fst (X := ℂ) (Y := ℂ)).continuousAt (x := (z,0))
    |>.eventually (near_pos hz)
  by_cases ht : t = 0
  · subst t
    obtain ⟨g,ga,_,ge⟩ := Ell.pole ⟨z,hz⟩
    refine ⟨fun v => 1/rho^2 + (g v - tx v.1 p)*v.2^2,
      analyticAt_const.add ((ga.sub pa).mul (analyticAt_snd.pow 2)),
      by simp [rho_ne], ?_⟩
    filter_upwards [hpos,ge] with v hv e n
    have : v.2 ≠ 0 := fun h => n (by rw [h,map_zero,zero_add])
    rw [zero_add,tx_ofComplex hv,e, show ord p 0 = -2 by simp [ord],
      zpow_neg,zpow_ofNat]
    field_simp [this,rho_ne]
    ring
  by_cases e : t = p ∨ t = -p
  · obtain ⟨g,ga,gd,ge⟩ := split _ _ (joint_tx hz t (w := 0) (by simpa))
      (deriv_t ht hz)
    refine ⟨g,ga,?_,?_⟩
    · have nt : t+t ≠ 0 := e.elim (fun h => by rwa [h])
        (fun h => by rwa [h,← neg_add,neg_ne_zero])
      rw [gd]
      exact mul_ne_zero (mul_ne_zero rho_ne (by norm_num)) (mt (ty_zero hz t).mp nt)
    · filter_upwards [hpos,ge] with v hv he _
      rw [show ord p t = 1 by simp [ord,ht,e],zpow_one,
        ← (tx_fiber hv ht hp0).mpr e]
      simpa only [map_zero,add_zero] using he
  · refine ⟨_,(joint_tx hz t (w := 0) (by simpa)).sub pa,?_,?_⟩
    · simp [sub_eq_zero,tx_fiber hz ht hp0,e]
    · exact .of_forall fun _ _ => by simp [ord,ht,e]

lemma frame (hp : p+p ≠ 0) (c : ℂ → ℂ)
    (hc : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ c z ∧ c z ≠ 0) :
    Frame p (fun z t => c z * tx z t - c z * tx z p) := by
  intro z hz a
  obtain ⟨g,ga,n,e⟩ := factor hz hp (proj a)
  have h := (hc z hz).1.comp_of_eq (analyticAt_fst (p := (z,(0:ℂ)))) rfl
  refine ⟨_,h.mul ga,mul_ne_zero (hc z hz).2 n,?_⟩
  have t : Tendsto (fun y : ℂ × Row ℝ => (y.1,coord y.1 (y.2-a))) (𝓝 (z,a)) (𝓝 (z,0)) := by
    have : Continuous (fun y : ℂ × Row ℝ => (y.1,coord y.1 (y.2-a))) := by
      simp only [coord_apply]
      fun_prop
    simpa using this.tendsto (z,a)
  filter_upwards [t.eventually e,continuous_fst.continuousAt.eventually (near_pos hz)] with
    y e' hy n'
  rw [per_coord hy,map_sub, add_sub_cancel] at e'
  dsimp only [Function.comp_def,Pi.mul_apply]
  rw [← mul_sub,e' n',mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave
