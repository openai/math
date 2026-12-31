module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Jets
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Analysis.Calculus.JetBounds.JetBoundOn.Chord
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Secant bills: nonlinear rules

We pay for nonlinearities by:

* linearization (including `smooth_load` on a fixed compact);
* a chord criterion;
* the diamond-triangular product rule (`Grade.remainder`);
* jet composition (varying fields).
-/

open OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Set
open scoped Analysis.NormEstimates.FastNormed

/-!
## Secant pricing through classical smooth maps

For elementary nonlinearities (pose coordinates, harmonic chart
changes, etc.) it saves calculation to appeal to classical smoothness
on a fixed compact. We don't need explicit constants for these.
-/

namespace Sec

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P : Sec} {A M N : ℝ}

/-- Pay the bend via a linearization on both prongs.
Supply bounds on the linearized bend and on each remainder. -/
theorem defect_linearize (P : Sec) {g : Fork → F} (q : Prong → F)
    (lin : ‖q .fst - P.t • q .snd‖ ≤ P.d * M)
    (rem : ∀ l, ‖chg l g - q l‖ ≤ P.cost l ^ 2 * N) :
    ‖bend P.t g‖ ≤ P.d * (M + 2 * N) := by
  have hN := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (rem .fst))
    (pow_pos (P.cost_pos _) _)
  have split : bend P.t g = q .fst - P.t • q .snd
      + ((chg .fst g - q .fst) - P.t • (chg .snd g - q .snd)) := by
    rw [bend, smul_sub]
    abel
  rw [split, two_mul, mul_add, mul_add]
  refine (norm_add_le ..).trans (add_le_add lin ((norm_sub_le ..).trans (add_le_add
    ((rem _).trans (mul_le_mul_of_nonneg_right P.sq_fst hN)) ?_)))
  rw [norm_smul, Real.norm_of_nonneg P.t_pos.le]
  refine (mul_le_mul_of_nonneg_left (rem _) P.t_pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right P.sq_snd hN

/-- It's enough to have Taylor estimates along the two probes. -/
theorem Bill.taylor {f : Fork → E} {g : Fork → F}
    (hf : P.Bill A f) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ M) (hN : 0 ≤ N)
    (hlip : ∀ l, ‖chg l g‖ ≤ M * ‖chg l f‖)
    (hrem : ∀ l, ‖chg l g - L (chg l f)‖ ≤ N * ‖chg l f‖ ^ 2) :
    P.Bill (M * A + 2 * N * A ^ 2) g := by
  have hM := (norm_nonneg _).trans hL
  constructor
  · intro l
    have := P.cost_pos l
    calc
      _ ≤ M * (P.cost l * A) := (hlip l).trans (by gcongr; exact hf.diff l)
      _ = P.cost l * (M * A) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · rw [mul_assoc 2]
    refine P.defect_linearize (fun l => L (chg l f)) ?_ ?_
    · rw [← map_smul, ← map_sub, mul_left_comm]
      exact (L.le_of_opNorm_le hL _).trans (by gcongr; exact hf.defect)
    · intro l
      rw [mul_left_comm, ← mul_pow]
      exact (hrem l).trans (by gcongr; exact hf.diff l)

/-- Uniform fee when mapping a billed fork in a fixed compact convex set. -/
theorem smooth_load [CompleteSpace F] {s : Set E} {f : E → F}
    (hs : Convex ℝ s) (hc : IsCompact s) (hf : ∀ y ∈ s, ContDiffAt ℝ 2 f y)
    (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Sec} {x : Fork → E}, P.Bill A x → (∀ b, x b ∈ s) →
      P.Load C C (fun b => f (x b)) := by
  let B := bcNorm 2 f s
  have hB : 0 ≤ B := jetSupNorm_nonneg ..
  have h : JetBoundOn 2 1 1 f s B := (bcOn_of_compact hc hf).bound
  refine ⟨max B (B * A + 2 * B * A ^ 2), le_max_of_le_left hB, fun {_ x} hx mem =>
    ⟨fun b => le_max_of_le_left (h _ (mem b)).norm_le, Bill.weaken ?_ (le_max_right ..)⟩⟩
  exact hx.taylor (fderiv ℝ f (x .base))
    (by simpa using (h _ (mem .base)).fderiv_le one_pos (by decide)) hB
    (fun _ => h.norm_sub_le_unit (by decide) hs (mem _) (mem _))
    (fun _ => h.linear_error hs (mem _) (mem _))

/-! ### Inversion

No neighborhood test. The two-point resolvent identity
supplies both Lipschitz and Taylor estimates at the forks.
-/

open ContinuousLinearMap in
theorem Bill.inverts {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {B : ℝ} {f x : Fork → R} (hf : P.Bill A f)
    (hfx : ∀ b, f b * x b = 1) (hxf : ∀ b, x b * f b = 1)
    (hx : ∀ b, ‖x b‖ ≤ B) :
    P.Load B (B ^ 2 * A + 2 * B ^ 3 * A ^ 2) x := by
  refine ⟨hx, ?_⟩
  have hB := (norm_nonneg _).trans (hx .base)
  let L := mulLeftRight ℝ R (-x .base)
  have bound (b) : ‖L (x b)‖ ≤ B ^ 2 := by
    refine (opNorm_mulLeftRight_apply_apply_le ..).trans ?_
    rw [norm_neg, sq]
    exact mul_le_mul (hx _) (hx _) (norm_nonneg _) hB
  have via (l) : chg l x = L (x (.tip l)) (chg l f) := by
    unfold L
    rw [chg, chg, mulLeftRight_apply,
      neg_mul, neg_mul, mul_sub, sub_mul, hxf, one_mul, mul_assoc, hfx, mul_one, neg_sub]
  have lip (l) : ‖chg l x‖ ≤ B ^ 2 * ‖chg l f‖ := by
    rw [via]
    exact le_of_opNorm_le _ (bound _) _
  refine hf.taylor _ (bound .base) (by positivity) lip fun l => ?_
  rw [via, ← sub_apply, ← map_sub]
  refine (le_of_opNorm_le _ (opNorm_mulLeftRight_apply_apply_le ..) _).trans ?_
  rw [norm_neg]
  calc
    _ ≤ B * (B ^ 2 * ‖chg l f‖) * ‖chg l f‖ := by
      gcongr
      · exact hx _
      · exact lip _
    _ = _ := by ring

theorem Bill.inv {B : ℝ} {f : Fork → ℝ} (hf : P.Bill A f)
    (hp : ∀ b, 0 < f b) (hi : ∀ b, (f b)⁻¹ ≤ B) :
    P.Load B (B ^ 2 * A + 2 * B ^ 3 * A ^ 2) (fun b => (f b)⁻¹) :=
  hf.inverts (fun b => mul_inv_cancel₀ (hp b).ne') (fun b => inv_mul_cancel₀ (hp b).ne')
    (fun b => (Real.norm_of_nonneg (inv_nonneg.mpr (hp b).le)).trans_le (hi b))

end Sec

/-!
## Chord to fork

Another way to pay the bend: insert an auxiliary point, for instance
the output at input interpolated *exactly* at fraction `t` of the chord
to the second tip. Need a quadratic chord error carrying a factor
`t`; no slopes.
-/

namespace Sec

variable {E F : Type*} (P : Sec)

section

variable [AddCommGroup E] [SMul ℝ E]

def mid (x : Fork → E) : E := x .base + P.t • chg .snd x

theorem bend_eq (x : Fork → E) : bend P.t x = x (.tip .fst) - P.mid x :=
  (sub_add_eq_sub_sub ..).symm

end

variable [SeminormedAddCommGroup E] [SMul ℝ E]
  [SeminormedAddCommGroup F] [SMul ℝ F]
variable {K N M : ℝ}

theorem of_chord (y : Fork → F) (mid : F)
    (lip : ∀ l, ‖chg l y‖ ≤ P.cost l * K)
    (near : ‖mid - y (.tip .fst)‖ ≤ P.d * K)
    (chord : ‖mid - y .base - P.t • chg .snd y‖ ≤ P.t * P.cost .snd ^ 2 * N) :
    P.Bill (K + N) y := by
  have hN := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans chord)
    (mul_pos P.t_pos (pow_pos (P.cost_pos _) _))
  refine ⟨fun l => (lip l).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hN) (P.cost_pos _).le), ?_⟩
  rw [norm_sub_rev] at near
  rw [P.bend_eq, mul_add]
  rw [← sub_add_eq_sub_sub] at chord
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans <|
    add_le_add near (chord.trans (mul_le_mul_of_nonneg_right P.sq_snd hN))

variable {P} {x : Fork → E}

theorem Bill.chord (hx : P.Bill M x)
    (hK : 0 ≤ K) (hN : 0 ≤ N)
    {D : E → Prop}
    (tips : ∀ b, D (x b)) (center : D (P.mid x))
    {f : E → F} (h : ∀ {a b}, D a → D b →
      ‖f b - f a‖ ≤ K * ‖b - a‖ ∧
      ‖f (a + P.t • (b - a)) - f a - P.t • (f b - f a)‖ ≤ N * P.t * ‖b - a‖ ^ 2) :
    P.Bill (K * M + N * M ^ 2) (fun b => f (x b)) := by
  apply P.of_chord _ (f (P.mid x))
  · intro l
    rw [mul_left_comm]
    exact (h (tips _) (tips _)).1.trans (mul_le_mul_of_nonneg_left (hx.diff l) hK)
  · rw [mul_left_comm]
    exact (h (tips _) center).1.trans (mul_le_mul_of_nonneg_left (by
      rw [norm_sub_rev, ← P.bend_eq]
      exact hx.defect) hK)
  · rw [show P.t * _ * _ = N * P.t * (P.cost .snd * M) ^ 2 from by rw [mul_pow]; ac_rfl]
    exact (h (tips _) (tips _)).2.trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hx.diff _) _) (mul_nonneg hN P.t_pos.le)

end Sec

/-!
## Products

For secants of solutions to a quadratic PDE. At each successive
grade we'll upgrade a sup bound to a high jet bound on **one**
coefficient at that grade. So we need a triangular product estimate
using only coefficients up to a given grade.

Use the diamond order on `Grade` (differences incomparable).
Dividing by prices gives *normalized coefficients*; the quadratic
weights in the defect formula are ≤ 1. Also isolate the principal
term: e.g., if the second factor contains two spatial derivatives,
we only want to estimate those derivatives at strictly lower grades.
This dictates an anchor for the first factor at each grade.
-/

namespace Grade

variable (g : Grade) (P : Sec)

/-! ### Triangular estimate -/

/-- Where to hold the first factor for the principal term at this grade. -/
def anchor (g : Grade) : Fork :=
  match g with
  | .diff l => .tip l
  | .base | .defect => .base

variable {E F U G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] U → G) (x : Fork → E) (y : Fork → F)
  {k : ℕ} {C₀ C : ℝ} {S : Set U}

/-- Product, less the principal (current-grade) term for the second factor. -/
theorem remainder (hc₀ : 0 ≤ C₀) (hc : 0 ≤ C)
    (h : ∀ r, r ≠ base → r ≤ g → ∀ s, s < g →
      JetBoundOn k 1 1 (B (r.read P x) (s.read P y)) S (s.pick C₀ C C)) :
    JetBoundOn k 1 1 (g.read P (fun b => B (x b) (y b)) - B (x g.anchor) (g.read P y))
      S (C₀ + 2 * C) := by
  cases g with
  | base =>
    rw [read, read, anchor, sub_self]
    exact fun _ _ => JetBoundAt.zero.weaken (by positivity)
  | diff l =>
    have e : (diff l).read P (fun b => B (x b) (y b)) - B (x (.tip l)) ((diff l).read P y) =
        B ((diff l).read P x) (base.read P y) := by
      simp only [read, chg, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
        smul_sub]
      abel
    rw [anchor, e]
    have low : base < diff l := Nat.zero_lt_one
    exact (h _ (by nofun) le_rfl _ low).weaken (le_add_of_nonneg_right (by positivity))
  | defect =>
    let D l := B (chg l x) (chg l y)
    have e : defect.read P (fun b => B (x b) (y b)) - B (x .base) (defect.read P y) =
        B (defect.read P x) (base.read P y) + P.d⁻¹ • (D .fst - P.t • D .snd) := by
      simp only [read, bend, chg, D, map_sub, map_smul, LinearMap.smul_apply,
        LinearMap.sub_apply, smul_sub]
      abel
    rw [anchor, e]
    have cross l : JetBoundOn k 1 1 (D l) S (P.cost l ^ 2 * C) := by
      unfold D
      rw [← read_diff P, ← read_diff P, map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← sq]
      have lt : diff l < defect := Nat.lt_succ_self 1
      exact ((h _ (by nofun) lt.le _ lt).const_smul _).weaken (by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact le_rfl)
    have low : base < defect := Nat.zero_lt_succ 1
    refine ((h _ (by nofun) le_rfl _ low).add
      (((cross _).sub ((cross _).const_smul P.t)).const_smul _)).weaken ?_
    rw [Real.norm_of_nonneg (inv_pos.mpr P.d_pos).le, Real.norm_of_nonneg P.t_pos.le,
      ← mul_assoc P.t, ← add_mul, ← mul_assoc]
    change C₀ + _ ≤ _
    gcongr
    rw [inv_mul_le_iff₀ P.d_pos]
    rw [mul_two]
    exact add_le_add P.sq_fst P.sq_snd

end Grade

/-! ### Linear map applied to a jet -/

namespace Sec

variable {P : Sec} {kb kd k : ℕ} {A₀ A B₀ B : ℝ}
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {S : Set E}

open ContinuousLinearMap

/-- Variation cost of a product. -/
abbrev prodFee (A₀ A B₀ B : ℝ) : ℝ := A₀ * B + (A * B₀ + 2 * (A * B))

private theorem post {f : E → F} (hf : JetBoundOn k 1 1 f S B)
    {L : F →L[ℝ] G} (hL : ‖L‖ ≤ A) :
    JetBoundOn k 1 1 (fun x => L (f x)) S (A * B) :=
  fun x hx => ((hf x hx).map L).weaken (mul_le_mul_of_nonneg_right hL (hf x hx).nonneg)

namespace Load

/-- Output operators varying with the fork (constant in space).
All three absolute bounds on the operator; field as in `Jets`. -/
theorem clm_jets {L : Fork → F →L[ℝ] G} {f : Fork → E → F}
    (hL : P.Load A₀ A L) (hf : P.Jets kb kd k B₀ B f S)
    (hb : kd ≤ kb) (hk : k ≤ kd) :
    P.Jets kb kd k (A₀ * B₀) (prodFee A₀ A B₀ B) (fun b x => L b (f b x)) S := by
  let act := LinearMap.mk₂ ℝ (fun (M : F →L[ℝ] G) (u : E → F) x => M (u x))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun M _ _ => funext fun _ => map_add M ..)
    (fun c M _ => funext fun _ => map_smul M c _)
  apply Jets.of_nonempty; intro hs
  refine .of_read fun g => ?_
  by_cases hg : g = .base
  · subst g; exact post hf.base (hL.bound _)
  rw [Grade.pick_of_ne_base hg]
  let head := act (L g.anchor) (g.read P f)
  rw [← add_sub_cancel head (g.read P _)]
  obtain ⟨hb₀, hd⟩ := hf.nonneg hs
  have ha := hL.nonneg.2
  refine (post (hf.variation hg) (hL.bound g.anchor)).add
    (g.remainder P act L f (mul_nonneg ha hb₀) (mul_nonneg ha hd) ?_)
  intro r hr _ s low
  rw [s.pick_mul]
  exact post ((hf.read s).order (Grade.pick_antitone hb hk low.le)) (hL.bill.read hr)

/-! ### Products of loads -/

-- This is a special case of the jet result (fields constant in space).
theorem clm_apply {v : Fork → E →L[ℝ] F} {w : Fork → E}
    (hv : P.Load A₀ A v) (hw : P.Load B₀ B w) :
    P.Load (A₀ * B₀) (prodFee A₀ A B₀ B) (fun b => v b (w b)) :=
  ⟨fun b => ((v b).le_opNorm _).trans
      (mul_le_mul (hv.bound b) (hw.bound b) (norm_nonneg _) hv.nonneg.1),
    (hv.clm_jets (.const (hw.bound _) hw.bill) (le_refl 0) le_rfl).eval (Set.mem_univ (0 : ℝ))⟩

theorem bilin {x : Fork → E} (hx : P.Load A₀ A x)
    (L : E →L[ℝ] F →L[ℝ] G) (hL : ‖L‖ ≤ 1) {y : Fork → F} (hy : P.Load B₀ B y) :
    P.Load (A₀ * B₀) (prodFee A₀ A B₀ B) (fun b => L (x b) (y b)) :=
  (hx.map L hL).clm_apply hy

theorem smul {v : Fork → ℝ} {w : Fork → E}
    (hv : P.Load A₀ A v) (hw : P.Load B₀ B w) :
    P.Load (A₀ * B₀) (prodFee A₀ A B₀ B) (fun b => v b • w b) :=
  hv.bilin (lsmul ℝ ℝ) opNorm_lsmul_le hw

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {v w : Fork → R}
    (hv : P.Load A₀ A v) (hw : P.Load B₀ B w) :
    P.Load (A₀ * B₀) (prodFee A₀ A B₀ B) (fun b => v b * w b) :=
  hv.bilin (ContinuousLinearMap.mul ℝ R) (opNorm_mul_le ..) hw

theorem smul_jets {r : Fork → ℝ} {g : Fork → E → F}
    (hr : P.Load A₀ A r) (hg : P.Jets kb kd k B₀ B g S) (hb : kd ≤ kb) (hk : k ≤ kd) :
    P.Jets kb kd k (A₀ * B₀) (prodFee A₀ A B₀ B)
      (fun b => r b • g b) S :=
  (hr.map (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) opNorm_lsmul_le).clm_jets hg hb hk

end Load

end Sec

/-!
## Secant chain rule on jets

For two fields varying across the fork, composition requires:

* outer field with two extra derivatives at base, one on changes;
* outer estimates along the address segments of the inner field
  (straight from base address to each tip address).

This gives a chain rule with **no net change in grading**. We'll apply to
varying pose of varying parcels. No comparative size condition on prices;
we require absolute bounds on inner jets through first-change grade even
at both tips (automatic when both prices are at most 1).
-/

section

variable {E F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Both straight chords made by `g` on `S` lie in `T`. -/
def ForksTo (g : Fork → E → F) (S : Set E) (T : Set F) : Prop :=
  ∀ x ∈ S, ∀ l, segment ℝ (g .base x) (g (.tip l) x) ⊆ T

namespace ForksTo

variable {g : Fork → E → F} {S : Set E} {T : Set F}

theorem base (h : ForksTo g S T) : MapsTo (g .base) S T :=
  fun _ hx => h _ hx .fst (left_mem_segment ..)

theorem tip (h : ForksTo g S T) (l : Prong) : MapsTo (g (.tip l)) S T :=
  fun _ hx => h _ hx l (right_mem_segment ..)

theorem nonempty (h : ForksTo g S T) (hs : S.Nonempty) : T.Nonempty :=
  hs.elim fun _ hx => ⟨_, h.base hx⟩

theorem univ : ForksTo g S univ :=
  fun _ _ _ => subset_univ _

theorem convex (h : Convex ℝ T) (hg : ∀ b, MapsTo (g b) S T) : ForksTo g S T :=
  fun _ hx _ => h.segment_subset (hg _ hx) (hg _ hx)

end ForksTo

end

namespace Sec.Jets

variable {P : Sec} {k : ℕ} {A₀ A B₀ B s : ℝ}
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {S : Set E} {T : Set F}

private theorem grow {f : F → G} (hs : 2 ≤ s) (hf : JetBoundOn k 1 1 f T A)
    (hk : k ≤ 10 ^ 7) :
    JetBoundOn k 1 s f T (s ^ (10 ^ 7) * A) := by
  intro x hx
  have h := one_le_two.trans hs
  simpa using ((hf x hx).scale h).weaken (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h hk) (hf x hx).nonneg)

/-- Graded chain rule. -/
theorem comp {f : Fork → F → G} {g : Fork → E → F}
    (hf : P.Jets (k + 2) (k + 1) k A₀ A f T)
    (hg : P.Jets (k + 2) (k + 1) k B₀ B g S)
    (hk : k ≤ 2 ^ 21)
    (ht : ∀ l, JetBoundOn (k + 1) 1 1 (g (.tip l)) S (B₀ + B))
    (maps : ForksTo g S T) :
    P.Jets (k + 2) (k + 1) k ((2 + B₀) ^ (10 ^ 7) * A₀)
      ((2 + B₀ + B) ^ (10 ^ 8) * (A + A₀ * B)) (fun b => f b ∘ g b) S := by
  apply of_nonempty; intro hS
  have hT := maps.nonempty hS
  have ha := hf.nonneg hT
  obtain ⟨hb₀, hb⟩ := hg.nonneg hS
  set s := 2 + B₀ + B
  have hs : 2 ≤ s := le_add_of_le_of_nonneg (le_add_of_nonneg_right hb₀) hb
  have hs' : B₀ + B ≤ s := add_le_add (le_add_of_nonneg_left (by norm_num)) le_rfl
  have hs₀ := (le_add_of_nonneg_right hb).trans hs'
  have base := (hg.base.weaken hs₀).order (Nat.le_succ (k + 1))
  have tip l := (ht l).weaken hs'
  -- Give outer jets radius s, big enough for inner jets.
  have pos : 0 < s := by positivity
  have hkℝ : (k : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hk
  have val := grow hs hf.base (by omega)
  have diff l := grow hs (hf.diff l) (by omega)
  have ch (l) : chg l (fun b => f b ∘ g b) =
      (chg l f) ∘ (g (.tip l)) + (f .base ∘ g (.tip l) - f .base ∘ g .base) := by
    funext x
    simp only [chg, Function.comp_apply, Pi.sub_apply, Pi.add_apply, sub_add_sub_cancel]
  refine ⟨?_, fun l => ?_, ?_⟩
  · exact (grow (le_add_of_nonneg_right hb₀) hf.base (by omega)).comp
      (hg.base.weaken (le_add_of_nonneg_left (by norm_num))) maps.base
  · rw [ch l]
    intro x hx
    have L := base x hx
    have R := tip l x hx
    have moved := (val.subset (maps x hx l)).comp_sub pos
      L.smooth R.smooth L.hle R.hle (hg.diff l x hx).le
    exact (((diff l _ (maps.tip l hx)).comp R).add moved).weaken (by
      rw [max_self, Nat.cast_add, Nat.cast_one]
      pay [ha, hb, hs, P.cost_pos l, hkℝ])
  · -- Linearize at base.
    let D := fderiv ℝ (f .base) ∘ g .base
    let err l :=
      (chg l f ∘ g (.tip l) - chg l f ∘ g .base) +
      (f .base ∘ g (.tip l) - f .base ∘ g .base - (fun x => D x (chg l g x)))
    have split : bend P.t (fun b => f b ∘ g b) =
        bend P.t f ∘ g .base + (fun x => D x (bend P.t g x))
        + (err .fst - P.t • err .snd) := by
      rw [bend, ch, ch]
      funext x
      simp [bend, err, smul_add, smul_sub]
      abel
    rw [split]
    have b := base.order k.le_succ
    have deriv := ((val.order (Nat.le_succ _)).fderiv pos).comp b maps.base
    have lin := ((grow hs hf.defect (by omega)).comp b maps.base).add
      (deriv.clm_apply hg.defect)
    intro x hx
    have L := b x hx
    have rem l :=
      let R := (tip l x hx).order k.le_succ
      let hd := ((hg.diff l x hx).order k.le_succ).le
      let chord := maps x hx l
      (((diff l).subset chord).comp_sub pos L.smooth R.smooth L.hle R.hle hd).add
        ((val.subset chord).comp_rem pos L.smooth R.smooth L.hle R.hle hd)
    exact ((lin x hx).add ((rem .fst).sub ((rem .snd).const_smul P.t))).weaken (by
      rw [max_self]
      pay [ha, hb₀, hb, hs, hkℝ, P.t_pos, P.d_pos, P.cost_pos .fst, P.cost_pos .snd,
        P.sq_fst, P.sq_snd])

end Sec.Jets

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
