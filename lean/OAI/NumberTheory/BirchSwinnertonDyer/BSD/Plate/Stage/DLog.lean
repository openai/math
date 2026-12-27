module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Exterior
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageExp

/-!
# Logarithmic differentials

`M.dLog f = df/f`, closed and Good wherever f smooth nonvanishing.
Locality, naturality, product rule, behavior on exponentials.
`SmoothAt.df_logNormSq`: up to exact forms, conjugation negates dLog.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Stage

open Filter
open scoped Topology ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Stage X} {N : Stage Y} {x : X}
  {f g : X → ℂ}

/-- The logarithmic differential of a function. -/
def dLog (M : Stage X) (f : X → ℂ) : M.Form := f⁻¹ • M.df f

section
variable (M)

theorem dLog_apply (f x) : M.dLog f x = (f x)⁻¹ • M.df f x := rfl

theorem deg_dLog (f) : M.Deg 1 (M.dLog f) := by
  rw [dLog, ← fn_mul]; exact (M.deg_fn _).mul (M.deg_df _)

theorem odd_dLog (f) : M.odd (M.dLog f) = -M.dLog f := by
  rw [M.odd_of_deg (M.deg_dLog _)]; simp

theorem bar_dLog (f) : M.bar (M.dLog f) = M.dLog (fun x => conj (f x)) := by
  rw [dLog, ← fn_mul, map_mul, bar_fn, bar_df, fn_mul, dLog]
  congr 1
  funext x; simp

theorem dLog_congr (h : f =ᶠ[𝓝 x] g) : M.dLog f x = M.dLog g x := by
  rw [dLog_apply, dLog_apply, h.eq_of_nhds, M.df_congr h]

theorem agree_dLog_congr (h : f =ᶠ[𝓝 x] g) : M.Agree x (M.dLog f) (M.dLog g) :=
  h.eventuallyEq_nhds.mono fun _ => M.dLog_congr

theorem smul_dLog (h : f x ≠ 0) : f x • M.dLog f x = M.df f x :=
  smul_inv_smul₀ h _

theorem dLog_const (z : ℂ) : M.dLog (fun _ => z) = 0 := by
  rw [dLog, df_const, smul_zero]

theorem dLog_eq_zero (h : f x = 0) : M.dLog f x = 0 := by
  rw [dLog_apply, h, inv_zero, zero_smul]

theorem dLog_const_mul {z : ℂ} (h : z ≠ 0) (f) :
    M.dLog (fun x => z * f x) = M.dLog f := by
  funext x
  change M.dLog (z • f) x = _
  rw [dLog_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_inv_rev,
    Pi.smul_apply, mul_smul, inv_smul_smul₀ h, dLog_apply]

theorem dLog_neg (f) : M.dLog (-f) = M.dLog f := by
  simpa using! M.dLog_const_mul (z := -1) (by simp) f

end

namespace SmoothAt

theorem good_dLog (hf : M.SmoothAt (Room ℂ) f x) (h : f x ≠ 0) :
    M.Good (M.dLog f) x :=
  hf.good_df.smul_fn (hf.inv h)

theorem read_dLog (hf : M.SmoothAt (Room ℂ) f x) :
    Blade.read (M.dLog f x) = (f x)⁻¹ • M.dv f x := by
  rw [dLog_apply, map_smul, hf.read_df]

theorem pull_dLog {q : X → Y} {p} (hq : M.SmoothAt N q x)
    (hp : N.SmoothAt (Room ℂ) p (q x)) :
    M.pull N q (N.dLog p) x = M.dLog (fun x => p (q x)) x := by
  rw [dLog, pull_smul_fn, Pi.smul_apply', hq.pull_df hp]; rfl

theorem agree_pull_dLog {q : X → Y} {p} (hq : M.SmoothAt N q x)
    (hp : N.SmoothAt (Room ℂ) p (q x)) :
    M.Agree x (M.pull N q (N.dLog p)) (M.dLog (fun x => p (q x))) := by
  filter_upwards [hq.eventually, hq.continuousAt.eventually hp.eventually]
    with y hq hp using hq.pull_dLog hp

theorem df_cexp (hf : M.SmoothAt (Room ℂ) f x) :
    M.df (fun x => (f x).exp) x = (f x).exp • M.df f x := by
  rw [hf.cexp.df_apply, hf.dv_cexp, map_smul, hf.df_apply]

theorem dLog_cexp (hf : M.SmoothAt (Room ℂ) f x) :
    M.dLog (fun x => (f x).exp) x = M.df f x := by
  rw [dLog_apply, hf.df_cexp, inv_smul_smul₀ (Complex.exp_ne_zero _)]

theorem df_clog (hf : M.SmoothAt (Room ℂ) f x) (h : f x ∈ Complex.slitPlane) :
    M.df (fun x => (f x).log) x = M.dLog f x := by
  rw [(hf.clog h).df_apply, hf.dv_clog h, map_smul, dLog_apply, hf.df_apply]

theorem agree_dLog_cexp (hf : M.SmoothAt (Room ℂ) f x)
    (e : ∀ᶠ y in 𝓝 x, (f y).exp = g y) :
    M.Agree x (M.dLog g) (M.df f) :=
  (M.agree_dLog_congr (f := fun y => (f y).exp) e).symm.trans
    (hf.eventually.mono fun _ k => k.dLog_cexp)

theorem dLog_exact (hf : M.SmoothAt (Room ℂ) f x) (h : f x ≠ 0) :
    ∃ g, M.SmoothAt (Room ℂ) g x ∧ M.Agree x (M.dLog f) (M.df g) := by
  obtain ⟨g, hg, e⟩ := hf.exists_clog h
  exact ⟨g, hg, hg.agree_dLog_cexp e⟩

theorem agree_d_dLog (hf : M.SmoothAt (Room ℂ) f x) (h : f x ≠ 0) :
    M.Agree x (M.d (M.dLog f)) 0 := by
  obtain ⟨g, hg, e⟩ := hf.dLog_exact h
  exact e.d.trans hg.agree_d_df

theorem d_dLog (hf : M.SmoothAt (Room ℂ) f x) (h : f x ≠ 0) :
    M.d (M.dLog f) x = 0 :=
  (hf.agree_d_dLog h).eq

theorem dLog_mul (hf : M.SmoothAt (Room ℂ) f x) (hg : M.SmoothAt (Room ℂ) g x)
    (h : f x ≠ 0) (k : g x ≠ 0) :
    M.dLog (fun x => f x * g x) x = M.dLog f x + M.dLog g x := by
  rw [dLog_apply, hf.df_mul hg, smul_add, smul_smul, smul_smul, mul_inv,
    mul_assoc, inv_mul_cancel₀ k, mul_one, mul_right_comm, inv_mul_cancel₀ h, one_mul]
  rfl

theorem dLog_zpow (hf : M.SmoothAt (Room ℂ) f x) (n : ℤ) :
    M.dLog (fun x => f x ^ n) x = n • M.dLog f x := by
  by_cases h : f x = 0
  · by_cases hn : n = 0
    · simp [hn, dLog_const]
    rw [M.dLog_eq_zero h, smul_zero]; exact M.dLog_eq_zero (by rw [h, zero_zpow _ hn])
  rw [dLog_apply, hf.df_zpow n (.inl h), zpow_sub₀ h, zpow_one, div_eq_mul_inv,
    smul_smul, mul_left_comm, ← mul_assoc _ (f x ^ n), inv_mul_cancel₀ (zpow_ne_zero _ h),
    one_mul, mul_smul, Int.cast_smul_eq_zsmul]
  rfl

theorem dLog_pow (hf : M.SmoothAt (Room ℂ) f x) (n : ℕ) :
    M.dLog (fun x => f x ^ n) x = n • M.dLog f x := by
  simpa using hf.dLog_zpow n

theorem dLog_inv (hf : M.SmoothAt (Room ℂ) f x) :
    M.dLog (fun x => (f x)⁻¹) x = -M.dLog f x := by
  simpa using hf.dLog_zpow (-1)

theorem dLog_div (hf : M.SmoothAt (Room ℂ) f x) (hg : M.SmoothAt (Room ℂ) g x)
    (h : f x ≠ 0) (k : g x ≠ 0) :
    M.dLog (fun x => f x / g x) x = M.dLog f x - M.dLog g x := by
  simp only [div_eq_mul_inv]
  rw [hf.dLog_mul (hg.inv k) h (inv_ne_zero k), hg.dLog_inv, sub_eq_add_neg]

theorem dLog_prod {I : Type*} {s : Finset I} {p : I → X → ℂ}
    (hp : ∀ i ∈ s, M.SmoothAt (Room ℂ) (p i) x) (hn : ∀ i ∈ s, p i x ≠ 0) :
    M.dLog (fun x => ∏ i ∈ s, p i x) x = ∑ i ∈ s, M.dLog (p i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dLog_const]
  | @insert i s h ih =>
    simp only [Finset.forall_mem_insert] at hp hn
    simp only [Finset.prod_insert h, Finset.sum_insert h]
    rw [hp.1.dLog_mul (prod hp.2) hn.1 (Finset.prod_ne_zero_iff.mpr hn.2), ih hp.2 hn.2]

theorem dLog_normSq (hf : M.SmoothAt (Room ℂ) f x) (h : f x ≠ 0) :
    M.dLog (fun x => (Complex.normSq (f x) : ℂ)) x = M.dLog f x + M.bar (M.dLog f) x := by
  simp only [← Complex.mul_conj]
  rw [hf.dLog_mul hf.conj h (by simpa), bar_dLog]

theorem logNormSq (hf : M.SmoothAt (Room ℂ) f x) (h : f x ≠ 0) :
    M.SmoothAt (Room ℂ) (fun x => Real.log (Complex.normSq (f x))) x :=
  (hf.normSq.log (by simpa)).ofReal

theorem df_logNormSq (hf : M.SmoothAt (Room ℂ) f x) (h : f x ≠ 0) :
    M.df (fun x => Real.log (Complex.normSq (f x))) x =
      M.dLog f x + M.bar (M.dLog f) x := by
  rw [← hf.dLog_normSq h]
  symm
  refine ((hf.logNormSq h).agree_dLog_cexp ?_).eq
  filter_upwards [hf.continuousAt.eventually (eventually_ne_nhds h)] with y hy
  rw [← Complex.ofReal_exp, Real.exp_log (Complex.normSq_pos.mpr hy)]

end SmoothAt

namespace Smooth

theorem good_dLog (hf : M.Smooth (Room ℂ) f) (h : ∀ x, f x ≠ 0) (x) :
    M.Good (M.dLog f) x :=
  (hf x).good_dLog (h x)

theorem pull_dLog {q : X → Y} {p} (hq : M.Smooth N q)
    (hp : N.Smooth (Room ℂ) p) :
    M.pull N q (N.dLog p) = M.dLog (fun x => p (q x)) :=
  funext fun x => (hq x).pull_dLog (hp _)

theorem df_cexp (hf : M.Smooth (Room ℂ) f) :
    M.df (fun x => (f x).exp) = (fun x => (f x).exp) • M.df f :=
  funext fun x => (hf x).df_cexp

theorem dLog_cexp (hf : M.Smooth (Room ℂ) f) :
    M.dLog (fun x => (f x).exp) = M.df f :=
  funext fun x => (hf x).dLog_cexp

theorem df_clog (hf : M.Smooth (Room ℂ) f) (h : ∀ x, f x ∈ Complex.slitPlane) :
    M.df (fun x => (f x).log) = M.dLog f :=
  funext fun x => (hf x).df_clog (h x)

theorem d_dLog (hf : M.Smooth (Room ℂ) f) (h : ∀ x, f x ≠ 0) :
    M.d (M.dLog f) = 0 :=
  funext fun x => (hf x).d_dLog (h x)

theorem dLog_mul (hf : M.Smooth (Room ℂ) f) (hg : M.Smooth (Room ℂ) g)
    (h : ∀ x, f x ≠ 0) (k : ∀ x, g x ≠ 0) :
    M.dLog (f * g) = M.dLog f + M.dLog g :=
  funext fun x => (hf x).dLog_mul (hg x) (h x) (k x)

theorem dLog_zpow (hf : M.Smooth (Room ℂ) f) (n : ℤ) :
    M.dLog (f ^ n) = n • M.dLog f :=
  funext fun x => (hf x).dLog_zpow n

theorem dLog_pow (hf : M.Smooth (Room ℂ) f) (n : ℕ) :
    M.dLog (f ^ n) = n • M.dLog f :=
  funext fun x => (hf x).dLog_pow n

theorem dLog_inv (hf : M.Smooth (Room ℂ) f) :
    M.dLog f⁻¹ = -M.dLog f :=
  funext fun x => (hf x).dLog_inv

theorem dLog_div (hf : M.Smooth (Room ℂ) f) (hg : M.Smooth (Room ℂ) g)
    (h : ∀ x, f x ≠ 0) (k : ∀ x, g x ≠ 0) :
    M.dLog (f / g) = M.dLog f - M.dLog g :=
  funext fun x => (hf x).dLog_div (hg x) (h x) (k x)

theorem dLog_prod {I : Type*} {s : Finset I} {p : I → X → ℂ}
    (hp : ∀ i ∈ s, M.Smooth (Room ℂ) (p i)) (hn : ∀ i ∈ s, ∀ x, p i x ≠ 0) :
    M.dLog (∏ i ∈ s, p i) = ∑ i ∈ s, M.dLog (p i) := by
  rw [show ∏ i ∈ s, p i = (fun x => ∏ i ∈ s, p i x) from funext fun _ => Finset.prod_apply ..]
  funext x
  rw [Finset.sum_apply]
  exact SmoothAt.dLog_prod (fun i hi => hp i hi x) (fun i hi => hn i hi x)

theorem logNormSq (hf : M.Smooth (Room ℂ) f) (h : ∀ x, f x ≠ 0) :
    M.Smooth (Room ℂ) (fun x => Real.log (Complex.normSq (f x))) :=
  fun x => (hf x).logNormSq (h x)

theorem df_logNormSq (hf : M.Smooth (Room ℂ) f) (h : ∀ x, f x ≠ 0) :
    M.df (fun x => Real.log (Complex.normSq (f x))) = M.dLog f + M.bar (M.dLog f) :=
  funext fun x => (hf x).df_logNormSq (h x)

end Smooth

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
