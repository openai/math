module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# The logarithmic differential class of a smooth unit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Stage

open scoped ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Stage X} {N : Stage Y} {f g : X → ℂ}

/-- A smooth nonvanishing function. -/
structure SmoothUnit (M : Stage X) (f : X → ℂ) : Prop where
  smooth : M.Smooth (Room ℂ) f
  nz (x) : f x ≠ 0

theorem smoothUnit_const (M : Stage X) {c : ℂ} (h : c ≠ 0) :
    M.SmoothUnit (fun _ => c) := ⟨M.smooth_const _,fun _ => h⟩

theorem Smooth.unit_cexp (h : M.Smooth (Room ℂ) f) :
    M.SmoothUnit (fun x => (f x).exp) := ⟨h.cexp, fun _ => Complex.exp_ne_zero _⟩

namespace SmoothUnit

variable (h : M.SmoothUnit f)

include h

theorem pull {q} (s : N.Smooth M q) :
    N.SmoothUnit (fun y => f (q y)) :=
  ⟨s.trans h.smooth,fun _ => h.nz _⟩

theorem «conj» : M.SmoothUnit (fun x => conj (f x)) :=
  ⟨h.smooth.conj,fun x => by simpa using h.nz x⟩

theorem mul (k : M.SmoothUnit g) : M.SmoothUnit (f*g) :=
  ⟨h.smooth.mul k.smooth,fun x => mul_ne_zero (h.nz x) (k.nz x)⟩

theorem inv : M.SmoothUnit f⁻¹ :=
  ⟨h.smooth.inv h.nz,fun x => inv_ne_zero (h.nz x)⟩

theorem div (k : M.SmoothUnit g) : M.SmoothUnit (f/g) :=
  ⟨h.smooth.div k.smooth k.nz,fun x => div_ne_zero (h.nz x) (k.nz x)⟩

theorem pow (n : ℕ) : M.SmoothUnit (f ^ n) :=
  ⟨h.smooth.pow n,fun x => pow_ne_zero _ (h.nz x)⟩

theorem zpow (n : ℤ) : M.SmoothUnit (f ^ n) := by
  cases n
  · exact h.pow _
  · exact (h.pow _).inv

omit h in
theorem prod {I : Type*} {s : Finset I} {p : I → X → ℂ}
    (hp : ∀ i ∈ s, M.SmoothUnit (p i)) :
    M.SmoothUnit (∏ i ∈ s, p i) := by
  rw [show ∏ i ∈ s, p i = (fun x => ∏ i ∈ s, p i x) from funext fun _ => Finset.prod_apply ..]
  exact ⟨Smooth.prod fun i hi => (hp i hi).smooth,fun _ =>
    Finset.prod_ne_zero_iff.mpr fun i hi => (hp i hi).nz _⟩

/-- The logarithmic differential. -/
def omega : M.dR := ⟨M.dLog f,h.smooth.good_dLog h.nz⟩

@[simp] theorem omega_val : h.omega.val = M.dLog f := rfl

theorem deg : M.dR.Deg 1 h.omega := M.dR_deg.mpr (M.deg_dLog _)

theorem cycle : M.dR.Cycle h.omega := M.dR_cycle.mpr (h.smooth.d_dLog h.nz)

/-- Class of the logarithmic differential. -/
def cl : M.dR.H := M.dR.cl h.omega h.cycle

theorem degree : M.dR.H.Deg 1 h.cl := h.deg.cl _

theorem omega_congr (k : M.SmoothUnit g) (e : f = g) : h.omega = k.omega := by subst g; rfl
theorem cl_congr (k : M.SmoothUnit g) (e : f = g) : h.cl = k.cl := by subst g; rfl

theorem pull_omega {q} (s : N.Smooth M q) :
    N.dRPull M s h.omega = (h.pull s).omega :=
  N.dR_ext (s.pull_dLog h.smooth)

theorem pull_cl {q} (s : N.Smooth M q) :
    (N.dRPull M s).H h.cl = (h.pull s).cl := by
  rw [cl,DG.Hom.H_cl,cl]
  exact DG.cl_congr (h.pull_omega s)

theorem bar_omega : M.dRBar h.omega = h.conj.omega :=
  M.dR_ext (M.bar_dLog _)

theorem bar_cl : M.dRBar.H h.cl = -h.cl := by
  rw [cl,DG.Hom.H_cl,eq_neg_iff_add_eq_zero,← DG.cl_add,DG.cl_eq_zero]
  let k := h.smooth.logNormSq h.nz
  refine ⟨⟨_,fun x => (k x).good_fn⟩,?_⟩
  rw [add_comm]
  exact M.dR_ext (h.smooth.df_logNormSq h.nz)

theorem cl_conj : h.conj.cl = -h.cl := by
  rw [← h.bar_cl,cl,cl,DG.Hom.H_cl]
  exact DG.cl_congr h.bar_omega.symm

theorem omega_mul (k : M.SmoothUnit g) : (h.mul k).omega = h.omega + k.omega :=
  M.dR_ext (h.smooth.dLog_mul k.smooth h.nz k.nz)

theorem cl_mul (k : M.SmoothUnit g) : (h.mul k).cl = h.cl + k.cl := by
  rw [cl,cl,cl,← DG.cl_add]; exact DG.cl_congr (h.omega_mul k)

theorem omega_div (k : M.SmoothUnit g) : (h.div k).omega = h.omega - k.omega :=
  M.dR_ext (h.smooth.dLog_div k.smooth h.nz k.nz)

theorem cl_div (k : M.SmoothUnit g) : (h.div k).cl = h.cl - k.cl := by
  rw [cl,cl,cl,← DG.cl_sub]; exact DG.cl_congr (h.omega_div k)

theorem omega_inv : h.inv.omega = -h.omega :=
  M.dR_ext h.smooth.dLog_inv

theorem cl_inv : h.inv.cl = -h.cl := by
  rw [cl,cl,← DG.cl_neg]; exact DG.cl_congr h.omega_inv

theorem omega_zpow (n : ℤ) : (h.zpow n).omega = n • h.omega :=
  M.dR_ext (h.smooth.dLog_zpow _)

theorem omega_pow (n : ℕ) : (h.pow n).omega = n • h.omega :=
  M.dR_ext (h.smooth.dLog_pow _)

theorem cl_zpow (n : ℤ) : (h.zpow n).cl = n • h.cl := by
  rw [cl,cl,← DG.cl_smul]; exact DG.cl_congr (h.omega_zpow n)

theorem cl_pow (n : ℕ) : (h.pow n).cl = n • h.cl :=
  (h.cl_zpow n).trans (natCast_zsmul ..)

theorem cl_zero : h.cl = 0 ↔ ∃ a, (∀ x, M.Good a x) ∧ M.d a = M.dLog f := by
  rw [cl,DG.cl_eq_zero]
  exact ⟨fun ⟨a,e⟩ => ⟨a.val,a.prop,congrArg Subtype.val e⟩,
         fun ⟨a,k,e⟩ => ⟨⟨a,k⟩,M.dR_ext e⟩⟩

theorem cl_zero_of_exp (s : M.Smooth (Room ℂ) g) (e : ∀ x, f x = (g x).exp) :
    h.cl = 0 := by
  rw [h.cl_zero]
  exact ⟨M.fn g, fun x => (s x).good_fn, by rw [funext e,s.dLog_cexp]; rfl⟩

omit h

theorem omega_const (M : Stage X) {c : ℂ} (k : c ≠ 0) :
    (M.smoothUnit_const k).omega = 0 := M.dR_ext (M.dLog_const _)

theorem cl_const (M : Stage X) {c : ℂ} (k : c ≠ 0) :
    (M.smoothUnit_const k).cl = 0 := by
  rw [cl,← M.dR.cl_zero]
  exact DG.cl_congr (omega_const M k)

theorem omega_prod {I : Type*} (s : Finset I) {p : I → X → ℂ}
    (hp : ∀ i, M.SmoothUnit (p i)) :
    (prod (s:=s) (fun i _ => hp i)).omega = ∑ i ∈ s, (hp i).omega := by
  apply M.dR_ext
  rw [dR_sum_val]
  exact Smooth.dLog_prod (fun i _ => (hp i).smooth) (fun i _ => (hp i).nz)

theorem cl_prod {I : Type*} (s : Finset I) {p : I → X → ℂ}
    (hp : ∀ i, M.SmoothUnit (p i)) :
    (prod (s:=s) (fun i _ => hp i)).cl = ∑ i ∈ s, (hp i).cl := by
  simp only [cl]
  rw [← DG.cl_sum]
  exact DG.cl_congr (omega_prod s hp)

end SmoothUnit

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
