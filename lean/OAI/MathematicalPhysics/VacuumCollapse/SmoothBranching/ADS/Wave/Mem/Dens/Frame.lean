module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.DensAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Distant shelves of parameters

Reflecting proof, ADS hcell. Consequences of the reel hypotheses
and utilities for the principal cell and chamber laws.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow KArith
open ZoomCalc Ultra

open Hart Reel

variable {i : Species}

theorem active_ns (a : i ∈ active false) : i ≠ .sat :=
  (Finset.mem_erase.mp a).1

section
variable [Zoom]

theorem sign_abs (i : Species) : |i.σ| = 1 := by unfold Species.σ; split <;> simp

theorem sign_sq (i : Species) : i.σ^2 = 1 := by rw [← sq_abs, sign_abs, one_pow]

theorem parity_sq (i : Species) : i.parity^2 = 1 := by
  unfold Species.parity; split <;> norm_num

def fgrad : Species → K
  | .narrow => -mu
  | .outer (false, false) => mu
  | _ => 0

theorem fgrad_bound (i : Species) : fgrad i ≲ₖ 1 := by
  unfold fgrad; split <;> kgrow [mu_tiny]

theorem frac_eq (k : Kit) (i : Species) (x y) :
    k.frac x i - k.frac y i = fgrad i * (x-y) := by
  rcases i with (_|_|⟨_|_, _|_⟩|_) <;>
    simp [Kit.frac, Kit.mainFrac, Kit.weight, tunedOuter, fgrad] <;> karith

end

variable [Request] [Design] [Block]
  {p q : Reel}

def cost (p : Reel) := (K.sqrt p.Λ)⁻¹

def bare (ell ts σ j z : K) : Reel :=
  ⟨ell, ts, j, -K.log ell, 0, 1, σ, z⟩

def quiet (p : Reel) : Reel := bare p.ell p.ts p.σ 0 p.z

theorem used (p : Reel) (a : i ∈ active false) : p.used i := Or.inl (active_ns a)

variable [Selection]

abbrev Good := Reel.Reach

structure TwinReel (M : K) (p q : Reel) : Prop where
  left : Good p
  right : Good q
  ts : p.ts = q.ts
  sig : p.σ = q.σ
  j : p.j - q.j ≲ₖ[haze] M
  z : p.z - q.z ≲ₖ[haze] M

theorem mass_eq (a : i ∈ active false) :
    p.mass i = p.σ * p.piece i := by
  rw [Reel.mass, ite_eq_right (active_ns a), share, piece, part]
  karith

@[simp] theorem mass_sat : p.mass .sat = 1 := by simp [Reel.mass]

theorem freq_eq (t : p.ts = q.ts) : p.freq = q.freq := by unfold freq ghost; rw [t]

theorem pair_eq (t : p.ts = q.ts) (z : p.z = q.z) : p.pair = q.pair := by
  unfold pair; rw [freq_eq t, z]

namespace Good

variable (h : Good p)
include h

theorem sig_ok : p.σ ≐ₖ 1 := by kgrow [h.mass.1, h.mass.2]

theorem sig_pos : 0 < p.σ := by karith [h.mass.1]

theorem sig_ne : p.σ ≠ 0 := h.sig_pos.ne'

theorem s_abs : |p.s| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
  karith [h.circle, sq_nonneg p.c]

theorem c_bound : p.c ≲ₖ 1 := by
  have v : p.c^2 ≤ 1 := by karith [h.circle, sq_nonneg p.s]
  kgrow [v, sq_nonneg p.c]

theorem z_small : p.z ≺ₖ 1 := by kgrow [h.tune, Selection.small]

omit [Selection] h in
theorem s_size (p : Reel) : p.s ≲ₖ p.size :=
  (show p.s ≲ₖ |p.s| by kgrow []).trans
    (.of_le (abs_nonneg _) (le_add_of_nonneg_right (mon_pos _).le))

theorem size_bound : p.size ≲ₖ 1 := by unfold size plume; kgrow [h.s_abs]

theorem cost_pos : 0 < cost p := inv_pos.mpr (K.sqrt_pos.mpr h.Λ_pos)

theorem cost_small : cost p ≺ₖ[haze] 1 := by unfold cost; kgrow [h.root_large]

theorem j_cost : p.j ≲ₖ[haze] cost p := by unfold cost; kgrow [h.imbal, h.root_large]

theorem inv_cost : p.k⁻¹ ≲ₖ[haze] cost p := by unfold cost; kgrow [h.left, h.root_large]

theorem part_pos (i) : 0 < p.part i := by
  have t : -1 < i.σ * p.j := by kgrow [sign_abs i, h.j_small]
  unfold part
  karith [t]

theorem part_ok (i) : p.part i ≐ₖ 1 := by
  have t : i.σ * p.j ≺ₖ 1 := by kgrow [sign_abs i, h.j_small]
  unfold part; kgrow [t]
theorem mass_pos (i : Species) : 0 < p.mass i := by
  by_cases e : i = .sat
  · simp [e]
  have a : i ∈ active false := Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩
  rw [mass_eq a]
  exact mul_pos h.sig_pos (mul_pos (h.part_pos _)
    (Selection.plain.frac_pos h.z_small a))

theorem const_sweep [GenericAPI.SizeTheory] (n) : Sweep n (fun _ => p) :=
  ⟨fun _ _ => h, by intros;rfl, by intros;rfl, .constK h.j_cost, .constK h.tube,
    .constK (by kgrow [s_size p]), .constK (by kgrow [h.c_bound]),
    .constK (by kgrow [h.sig_ok]), .constK (by kgrow [h.z_small])⟩

theorem bare_good {σ j z}
    (a : σ ∈ Set.Icc 0.5 2) (b : j ≲ₖ[haze] cost p) (e : |z| ≤ Selection.margin) :
    Good (bare p.ell p.ts σ j z) := by
  let q := bare p.ell p.ts σ j z
  have l : p.Λ ≲ₖ[haze] q.k := by
    have s : j/2 ≺ₖ[haze] 1 := by kgrow [b, h.cost_small]
    have k : q.k = p.Λ * (1+j/2) := by
      change j*p.Λ / 2 + p.Λ * 1 = _
      karith
    rw [k]
    kgrow [s]
  refine ⟨h.widths, show (0:K)^2+1^2 = 1 by norm_num, show _ ≤ (0:K) by norm_num,
    show _ ≤ (1:K) by norm_num, a, ?_, ?_, ?_, l, e⟩
  · change j * K.sqrt p.Λ ≲ₖ[haze] _
    unfold cost at b
    kgrow [b, h.root_large]
  · change K.sqrt p.Λ ≲ₖ[haze] q.k
    kgrow [h.root_large, l, h.Λ_pos]
  · change Price _ p.Λ
    kgrow [h.Λ_same]

theorem quiet_twin : TwinReel p.j p (quiet p) :=
  ⟨h, h.bare_good h.mass .zero h.tune, rfl, rfl, (by change p.j - 0 ≲ₖ[haze] _;rw [sub_zero]),
    (by change p.z - p.z ≲ₖ[haze] _;kgrow [])⟩

theorem quiet_good : Good (quiet p) := h.quiet_twin.right

end Good

omit [Selection] in
theorem valid0 [GenericAPI.SizeTheory] : (0 : Modulation).Valid :=
  ⟨fun _ => Slow.const 0, fun _ => Slow.const 0,
    fun _ _ => (by simpa [Cart.size_zero] using sq_nonneg tol), fun _ => integralZ_zero _⟩

theorem fits : Selection.params.Fits := ⟨Selection.plain, Selection.small⟩

variable [Limit] [Hart.Theory]

theorem U_eq (t : p.ts = q.ts) (z : p.z = q.z) : p.U = q.U := by
  unfold U; rw [pair_eq t z]

def rootVal (p : Reel) := Hart.Theory.root p.freq

def rootBare (ell ts σ : K) := bare ell ts σ 0 (rootVal (bare ell ts 1 0 0))

def home (p : Reel) := rootBare p.ell p.ts p.σ

variable [Loom] [Stages]

namespace Good

variable (h : Good p) {x : Modulation}
include h

theorem distant (a : x.Valid) : Selection.params.Distant (p.pair x) :=
  (Stages.rates h a).allowed

theorem regular (a : x.Valid) : Regular Hart.Theory.service.toCrew false (p.pair x) :=
  Hart.Theory.laws.regular (h.distant a)

theorem branch (a : x.Valid) : BranchOK false (p.pair x) (p.U x) :=
  (h.regular a).branch

theorem sound (a : x.Valid) : (p.pair x).Sound false :=
  (h.distant a).sound fits

theorem uniform : ∃ c, UniformOK (p.pair 0) (p.U 0) c := by
  obtain ⟨_, _, k⟩ := Hart.Theory.laws.uniform
  unfold U
  rw [Stages.pair_zero]
  exact ⟨_, (k _ (Stages.tuned h) _ h.tune).2⟩

theorem sound0 : (p.pair 0).Sound false := by
  rw [Stages.pair_zero]
  exact Selection.plain.sound (Stages.tuned h) h.z_small

theorem freq_ok (a : i ∈ active false) : p.freq i ≐ₖ[haze] 1 := by
  have t := h.sound0.f a 0
  rw [Stages.pair_zero] at t
  exact t

theorem frac_ok (a : i ∈ active false) :
    Selection.frac p.z i ≐ₖ[haze] 1 := by
  have t := h.sound0.m a 0
  rw [Stages.pair_zero] at t
  exact t

theorem piece_ok (a : i ∈ active false) : p.piece i ≐ₖ[haze] 1 := by
  unfold piece; kgrow [h.part_ok i, h.frac_ok a]

theorem mass_ok (i : Species) : p.mass i ≐ₖ[haze] 1 := by
  by_cases e : i = .sat
  · rw [e, mass_sat]
  have a : i ∈ active false := Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩
  rw [mass_eq a]
  kgrow [h.sig_ok, h.piece_ok a]

theorem root_size : |rootVal p| ≤ Selection.margin / 4 :=
  (Hart.Theory.laws.stress (Stages.tuned h)).size

theorem road {σ} (a : σ ∈ Set.Icc 0.5 2) : Good (rootBare p.ell p.ts σ) :=
  h.bare_good a .zero (show |rootVal p| ≤ Selection.margin by
    karith [h.root_size, abs_nonneg (rootVal p)])

theorem home_good : Good (home p) := h.road h.mass

theorem home_twin (z : p.ζ ≲ₖ[haze] 1) : TwinReel (cost p) p (home p) := by
  refine ⟨h, h.home_good, rfl, rfl, ?_, ?_⟩
  · change p.j - 0 ≲ₖ[haze] _
    rw [sub_zero]; exact h.j_cost
  · change K.sqrt p.Λ * (p.z - (home p).z) ≲ₖ[haze] 1 at z
    unfold cost
    kgrow [z, h.root_large]

end Good

namespace TwinReel
variable {M : K} (t : TwinReel M p q)
include t

theorem piece_sub (a : i ∈ active false) : p.piece i - q.piece i ≲ₖ[haze] M := by
  have e : p.piece i - q.piece i =
      i.σ * (p.j-q.j) / 2 * Selection.frac p.z i +
      q.part i * (Selection.frac p.z i - Selection.frac q.z i) := by
    unfold piece part; karith
  rw [e, frac_eq]
  kgrow [t.j, t.z, fgrad_bound i, t.left.frac_ok a, t.right.part_ok i, sign_abs i]

theorem mass_sub (i : Species) : p.mass i - q.mass i ≲ₖ[haze] M := by
  by_cases e : i = .sat
  · rw [e, mass_sat, mass_sat, sub_self]
    exact .zero
  have a : i ∈ active false := Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩
  rw [mass_eq a, mass_eq a, t.sig, ← mul_sub]
  kgrow [t.piece_sub a, t.right.sig_ok]

theorem near : (p.pair 0).Near (q.pair 0) false M := by
  rw [Stages.pair_zero, Stages.pair_zero, freq_eq t.ts]
  refine ⟨?_, fun _ _ _ => ?_, fun i _ _ => ?_⟩
  · change 1 - 1 ≲ₖ[haze] _
    kgrow []
  · change q.freq _ - q.freq _ ≲ₖ[haze] _
    kgrow []
  · change Selection.frac _ _ - Selection.frac _ _ ≲ₖ[haze] _
    rw [frac_eq]
    kgrow [fgrad_bound i, t.z]

theorem state [GenericAPI.SizeTheory] (i φ) :
    SchwartzCap haze M (p.U 0 i φ - q.U 0 i φ) :=
  Hart.Theory.laws.near (t.left.distant valid0) (t.right.distant valid0) t.near i φ

end TwinReel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
