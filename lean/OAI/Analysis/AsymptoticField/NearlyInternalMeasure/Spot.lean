module

public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.L2OperatorBounds
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Localization of operators in L²

Define a class for spaces with a smooth bump `spot r`, equal to 1
at distance < r, supported at distance ≤ r, with jet bound 1 at scale r.
Its squared L² norm (for a suitable choice of integration) is r^dim
even after bounded translations. Start with the scalar case and then take
products.

Use this to localize estimates for the operator norm of kernels.
See `localize` and especially `localize_corr`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
open Set Filter
open scoped Topology

namespace NearlyInternalMeasure
open scoped FastCol

/-! ## Integrating boundedly supported functions on padded intervals -/

section

namespace CIvl
variable [Scale] {r s : ℝ}

/-- Interior by more than r. -/
def Pads (I : CIvl) (c : 𝓡) (r : ℝ) :=
  c ∈ I.set ∧ r < ‖I.lo - c‖ ∧ r < ‖I.hi - c‖

variable {I J : CIvl} {c : 𝓡}

theorem Pads.mem (h : I.Pads c r) {x} (hx : ‖x - c‖ ≤ r) : x ∈ I.set := by
  constructor
  · by_contra! e
    refine h.2.1.not_ge (le_trans ?_ hx)
    rw [norm_sub_rev, norm_sub_rev x]
    exact norm_mono (sub_nonneg.mpr h.1.1) (sub_le_sub_left e.le _)
  · by_contra! e
    exact h.2.2.not_ge ((norm_mono (sub_nonneg.mpr h.1.2) (sub_le_sub_right e.le c)).trans hx)

theorem Pads.move (h : I.Pads c r) {x} (hx : ‖x - c‖ ≤ r) : I.Pads x r :=
  ⟨h.mem hx, lt_of_not_ge (fun e => h.2.1.not_ge (um_trans e hx)),
    lt_of_not_ge (fun e => h.2.2.not_ge (um_trans e hx))⟩

theorem Pads.mono (h : I.Pads c r) (hs : s ≤ r) : I.Pads c s :=
  ⟨h.1, hs.trans_lt h.2.1, hs.trans_lt h.2.2⟩

theorem pads_origin (r : ℝ) : ∃ I : CIvl, I.Pads 0 r := by
  obtain ⟨R, hR⟩ := exists_gt (max 0 r)
  obtain ⟨p, q⟩ := max_lt_iff.mp hR
  let a := cpowN (Real.log R)
  have ha : r < ‖a‖ := q.trans_eq (norm_cpowN_log p).symm
  have hp := (cpowN_pos (Real.log R)).le
  have hn : -a ≤ 0 := neg_nonpos.mpr hp
  exact ⟨⟨-a, a, hn.trans hp⟩, ⟨hn, hp⟩, by simpa, by simpa⟩

variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

theorem Pads.eq {f : 𝓡 → Y} (h : I.Pads c r) (g : J.Pads c r)
    (n : NearlyInternal f) (z : ∀ x, r < ‖x - c‖ → f x = 0) :
    intervalIntegral I.lo I.hi f = intervalIntegral J.lo J.hi f := by
  have outside {K : CIvl} (p : K.Pads c r) x (hx : x ∉ K.set) :=
    z x (lt_of_not_ge fun e => hx (p.mem e))
  exact (intervalIntegral_on_support (min_le_left _ _) (le_max_left ..) n (outside h)).symm.trans
    (intervalIntegral_on_support (min_le_right _ _) (le_max_right ..) n (outside g))

theorem Pads.shift {f : 𝓡 → Y} (h : I.Pads c r) (g : J.Pads 0 r)
    (n : NearlyInternal f) (z : ∀ x, r < ‖x‖ → f x = 0) :
    intervalIntegral I.lo I.hi (fun x => f (x - c)) = intervalIntegral J.lo J.hi f := by
  let K : CIvl := ⟨_, _, sub_le_sub_right I.le c⟩
  have p : K.Pads 0 r :=
    ⟨⟨sub_nonpos.mpr h.1.1, sub_nonneg.mpr h.1.2⟩,
      by rw [sub_zero]; exact h.2.1, by rw [sub_zero]; exact h.2.2⟩
  rw [g.eq p n (by simpa)]
  simpa only [K, sub_eq_add_neg, add_comm (-c)] using
    intervalIntegral_comp_add_left (a := I.lo) (b := I.hi) (c := -c) n.onSet

theorem Pads.norm_intervalIntegral {f : 𝓡 → 𝓡} (h : I.Pads 0 r) (hr : 0 < r)
    (n : NearlyInternal f) (one : ∀ x, ‖x‖ < r → f x = 1)
    (zero : ∀ x, r < ‖x‖ → f x = 0)
    (nn : ∀ x, 0 ≤ f x) (le : ∀ x, ‖f x‖ ≤ 1) :
    ‖intervalIntegral I.lo I.hi f‖ = r := by
  apply le_antisymm
  · rw [← I.intR_eq n.onSet]
    simpa using (CMeasure.Volume.ball I hr.le 0).real n.onSet zero_le_one (fun _ _ => le _)
      (fun x _ nz => by simpa using le_of_not_gt (fun e => nz (zero x e)))
  · by_contra! hlt
    obtain ⟨R, hR, hR'⟩ := exists_between hlt
    let d := cpowN (Real.log R)
    have dp : 0 ≤ d := (cpowN_pos _).le
    have de : ‖d‖ = R := norm_cpowN_log ((norm_nonneg _).trans_lt hR)
    have dr := de.trans_lt hR'
    have hi : d ≤ I.hi := (h.mem (by simpa using dr.le)).2
    apply hR.not_ge
    rw [← de, ← mul_one ‖d‖, ← sub_zero d]
    refine n.onSet.norm_intervalIntegral_rect (fun _ _ => nn _) h.1.1 dp hi (fun x hx => ?_)
    rw [one x ((norm_mono hx.1 hx.2).trans_lt dr), norm_one]

end CIvl

variable [Scale]

/-! ## Localization bumps -/

/-- Family of smooth cutoff functions as in module doc. -/
class Spot (X : Type) {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] where
  count : ℕ
  fn : ℝ → X → 𝓡
  reg' (r) : Regular (fn r)
  jet' {r} (hr : 0 < r) (x) : JetBound {v | ‖v‖ ≤ r} (fn r) x 1
  one' {r x} (h : ‖x‖ < r) : fn r x = 1
  zero' {r} (hr : 0 < r) {x} (h : r < ‖x‖) : fn r x = 0
  even' (r x) : fn r (-x) = fn r x

/-- Smooth bump at the origin. -/
abbrev spot {X} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Spot X] : ℝ → X → 𝓡 :=
  Spot.fn X₀

/-- Dimension parameter, used in `Spot.Full`. -/
abbrev Spot.dim (X) {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Spot X] : ℕ :=
  Spot.count X X₀

namespace Spot
variable {r : ℝ}

def radius (r : ℝ) := cpowN (Real.log r)

theorem radius_pos (r : ℝ) : 0 < radius r := cpowN_pos _

theorem norm_radius (hr : 0 < r) : ‖radius r‖ = r :=
  norm_cpowN_log hr

instance : Spot 𝓡 where
  count := 1
  fn r := ccut (radius r)
  reg' _ := regular_ccut _
  jet' hr := cjet_ccut_of_le (radius_pos _) (norm_radius hr).ge
  one' h := ccut_eq_one_of_lt (radius_pos _)
    (h.trans_eq (norm_radius ((norm_nonneg _).trans_lt h)).symm)
  zero' hr _ h := ccut_eq_zero_of_lt (radius_pos _) ((norm_radius hr).trans_lt h)
  even' _ _ := ccut_neg _ _

theorem real_nonneg (r) (x : 𝓡) : 0 ≤ spot r x :=
  ccut_nonneg _ _

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Spot X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Spot Y]

theorem one {x : X} (h : ‖x‖ < r) : spot r x = 1 := one' h

theorem zero (hr : 0 < r) {x : X} (h : r < ‖x‖) : spot r x = 0 := zero' hr h

theorem even (r) (x : X) : spot r (-x) = spot r x := even' r x

@[fun_prop] theorem reg (r) : Regular (spot r : X → _) := reg' r

theorem jetNorm (hr : 0 < r) (x : X) : JetBound {v | ‖v‖ ≤ r} (spot r) x 1 := jet' hr x

theorem loc (hr : 0 < r) {x : X} (h : spot r x ≠ 0) : ‖x‖ ≤ r :=
  le_of_not_gt fun e => h (zero hr e)

instance [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
    [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y] :
    Spot (X × Y) where
  count := dim X + dim Y
  fn r p := spot r p.1 * spot r p.2
  reg' r := ((reg r).after RegularOn.id.fst).mul ((reg r).after RegularOn.id.snd)
  even' r p := congrArg₂ (· * ·) (even r p.1) (even r p.2)
  one' h :=
    (congrArg₂ (· * ·) (one ((le_max_left ..).trans_lt h))
      (one ((le_max_right ..).trans_lt h))).trans (one_mul _)
  zero' hr _ h := (lt_max_iff.mp h).elim
    (fun g => mul_eq_zero_of_left (zero hr g) _)
    (fun g => mul_eq_zero_of_right _ (zero hr g))
  jet' hr p := by
    rw [← one_mul (1 : ℝ)]
    apply JetBound.mul
    · exact (jetNorm hr _).comp_linear (ContinuousLinearMap.fst 𝓡 X Y)
        (fun v h => (le_max_left ‖v.1‖ ‖v.2‖).trans h)
    · exact (jetNorm hr _).comp_linear (ContinuousLinearMap.snd 𝓡 X Y)
        (fun v h => (le_max_right ‖v.1‖ ‖v.2‖).trans h)

/-- Total integral of scalar spot. -/
def weight (r : ℝ) : 𝓡 :=
  let I := (CIvl.pads_origin r).choose
  intervalIntegral I.lo I.hi (spot r)

theorem norm_weight (hr : 0 < r) : ‖weight r‖ = r :=
  (CIvl.pads_origin r).choose_spec.norm_intervalIntegral hr (reg r).ni (fun _ => one)
    (fun _ => zero hr) (real_nonneg r) (fun x => (jetNorm hr x).norm)

theorem integral {I : CIvl} (hr : 0 < r) {c} (p : I.Pads c r) :
    I.vol.intR (fun x => spot r (x - c)) = weight r := by
  rw [I.intR_eq ((reg r).ni.after (NearlyInternalOn.id.sub (.const _)))]
  exact p.shift (CIvl.pads_origin r).choose_spec (reg r).ni (fun _ => zero hr)

end Spot

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Spot X]

/-- Translated bump (cast to 𝓒). -/
def spotC (r : ℝ) (c x : X) : 𝓒 := spot r (x - c)

namespace Spot
variable {r : ℝ} {c x : X}

@[fun_prop] theorem regC [ModelVectorSpace X X₀] (r) :
    Regular (fun p : X × X => spotC r p.1 p.2) := by
  unfold spotC; fun_prop

theorem symmC (r) (x c : X) : spotC r x c = spotC r c x := by
  rw [spotC, spotC, ← neg_sub x, even]

theorem oneC (h : ‖x - c‖ < r) : spotC r c x = 1 := by rw [spotC, one h, map_one]

theorem locC (hr : 0 < r) (h : spotC r c x ≠ 0) : ‖x - c‖ ≤ r :=
  loc hr (fun e => h (by rw [spotC, e, map_zero]))

theorem jetC [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] (hr : 0 < r) (c x : X) :
    JetBound {v | ‖v‖ ≤ r} (spotC r c) x 1 := by
  have h := ((jetNorm hr _).comp_affine (x := x) (P := {v | ‖v‖ ≤ r})
    (-c) (ContinuousLinearMap.id 𝓡 X) (fun _ => id)).ofReal
  unfold spotC
  simpa only [ContinuousLinearMap.id_apply, add_comm (-c), ← sub_eq_add_neg] using h

theorem normC (hr : 0 < r) (c x : X) : ‖spotC r c x‖ ≤ 1 := by
  simpa only [spotC, norm_algebraMap'] using (jetNorm hr (x - c)).norm

theorem integralC {I : CIvl} (hr : 0 < r) {c} (p : I.Pads c r) :
    I.vol.intC (spotC r c) = weight r := by
  unfold spotC; rw [CMeasure.intC_ofReal, integral hr p]

end Spot

/-- Volume property used for localization. -/
class Spot.Full (X : Type) {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Spot X] : Prop where
  mass (M : ℝ) : ∃ ρ : CMeasure X, ∀ r : ℝ, 0 < r → r ≤ M →
    ∀ c : X, ‖c‖ ≤ M → ρ.l2 (spotC r c) = √(r ^ Spot.dim X)

namespace Spot

instance : Full 𝓡 where
  mass M := by
    obtain ⟨I, hi⟩ := CIvl.pads_origin M
    refine ⟨I.vol, fun r hr hm c hc => ?_⟩
    let f (x : 𝓡) := spot r x ^ 2
    have n : NearlyInternal f := (reg r).ni.pow 2
    have z x (hx : r < ‖x‖) : f x = 0 := by simp [f, zero hr hx]
    have p := hi.mono hm
    change I.vol.l2 (spotC r c) = √(r ^ 1)
    unfold spotC
    rw [CMeasure.l2_ofReal, I.intR_eq (n.after (NearlyInternalOn.id.sub (.const _))),
      ((hi.move (by simpa)).mono hm).shift p n z,
      p.norm_intervalIntegral hr n (fun x hx => by simp [f, one hx]) z (fun _ => sq_nonneg _)
        (fun x => by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (jetNorm hr x).norm), pow_one]

variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Spot Y]

instance [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
    [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y]
    [fx : Full X] [fy : Full Y] : Full (X × Y) := by
  refine ⟨fun M => ?_⟩
  obtain ⟨μ, hx⟩ := fx.mass M
  obtain ⟨ν, hy⟩ := fy.mass M
  refine ⟨μ.prod ν, fun r hr h c hc => ?_⟩
  have mx := hx _ hr h c.1 ((le_max_left ..).trans hc)
  have my := hy _ hr h c.2 ((le_max_right ..).trans hc)
  rw [show dim (X × Y) = dim X + dim Y from rfl, pow_add, mul_comm,
    Real.sqrt_mul (pow_nonneg hr.le _), ← mx]
  apply μ.l2_fiber ν ((regC _).ni.after ((NearlyInternalOn.const c).prod NearlyInternalOn.id))
    ((regC _).ni.after ((NearlyInternalOn.const _).prod NearlyInternalOn.id)) (by positivity)
  intro x _
  simp_rw [show ∀ y, spotC r c (x, y) = spotC r c.1 x * spotC r c.2 y from
    fun _ => map_mul ..]
  rw [ν.l2_const_mul, my, mul_comm]

end Spot

end
variable [Scale]

/-!
## Localization for kernels and TT*

If the kernel has propagation less than R in some coordinates, and r<R,
one can crop on the left to width r at cost sqrt((R/r)^d). More precisely,
a uniform bound for all such crops implies a global bound on the operator,
up to the stated cost. The proof integrates the squared norms over crop
centers, inserting on test inputs a bump of width R when the output is cropped.

Suppose instead that the *correlation* has propagation less than R. Now a uniform
bound for crops of width R implies a global bound without loss. Indeed, for
any r<R we can crop the correlation on the left to width r; and there we
can replace the operator with its crop of width R.
Then take the limit r ↑ R.
-/

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  {μ : CMeasure X} {ν : CMeasure Y} {K : X × Y → 𝓒} {A : ℝ}

namespace OpBound

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [Spot Z]
  {u : X → Z} {v : Y → Z} {r R : ℝ}

private theorem slice_l2 {f} (nu_ : NearlyInternalOn u μ.base) (nf : NearlyInternalOn f μ.base)
    {ρ : CMeasure Z} (hr : 0 < r)
    (h : ∀ x ∈ μ.base, ρ.l2 (spotC r (u x)) = √(r ^ Spot.dim Z)) :
    (ρ.prod μ).l2 (fun p => spotC r p.1 (u p.2) * f p.2) =
      √(r ^ Spot.dim Z) * μ.l2 f := by
  have n := ((Spot.regC r).ni.after
    (NearlyInternalOn.id.fst.prod (nu_.liftRight (s := ρ.base)))).mul nf.liftRight
  rw [ρ.l2_swap μ n]
  apply μ.l2_fiber ρ n.swapPair nf (by positivity)
  intro x hx
  dsimp only
  simp_rw [← Spot.symmC _ (u x), mul_comm _ (f x)]
  rw [ρ.l2_const_mul, h x hx, mul_comm]

private theorem nearby {x y z : Z} (a : 0 < r) (b : r < R) (h : spotC r z x ≠ 0)
    (k : ‖x - y‖ < R) : spotC R z y = 1 := by
  have : IsUltrametricDist Z := ModelVectorSpace.ultraDist
  have p := Spot.locC a h
  apply Spot.oneC
  exact um_trans_lt (um_symm_lt k) (p.trans_lt b)

variable [full : Spot.Full Z]

private theorem ratio
    (xm : KSet μ.base) (ym : KSet ν.base)
      (xu : NearlyInternalOn u μ.base) (yv : NearlyInternalOn v ν.base)
    (ar : 0 < r) (br : r < R) (nk : NearlyInternalOn K (μ.base ×ˢ ν.base))
    (support : ∀ x ∈ μ.base, ∀ y ∈ ν.base, K (x, y) ≠ 0 → ‖u x - v y‖ < R)
    (crop : ∀ z, OpBound μ ν (fun p => spotC r z (u p.1) * K p) A)
    {f} (nf : NearlyInternalOn f ν.base) :
    √(r ^ Spot.dim Z) * μ.l2 (ν.op K f) ≤ √(R ^ Spot.dim Z) * (A * ν.l2 f) := by
  obtain ⟨m, hm⟩ := ((xm.image xu).union (ym.image yv)).isBounded.subset_closedBall 0
  let M := max R m
  have xm' x (hx : x ∈ μ.base) : ‖u x‖ ≤ M := le_max_of_le_right (by
    simpa using hm (Or.inl ⟨_, hx, rfl⟩))
  have ym' y (hy : y ∈ ν.base) : ‖v y‖ ≤ M := le_max_of_le_right (by
    simpa using hm (Or.inr ⟨_, hy, rfl⟩))
  obtain ⟨ρ, mass⟩ := full.mass M
  have hs := mass r ar (le_max_of_le_left br.le)
  have ht := mass R (ar.trans br) (le_max_left ..)
  have n := NearlyInternalOn.op nk nf
  rw [mul_left_comm _ A, ← slice_l2 xu n ar (fun _ hx => hs _ (xm' _ hx)),
    ← slice_l2 yv nf (ar.trans br) (fun _ hy => ht _ (ym' _ hy))]
  have n₁ := ((Spot.regC r).ni.after (NearlyInternalOn.id.fst.prod
    (xu.liftRight (s := ρ.base)))).mul n.liftRight
  have n₂ := ((Spot.regC R).ni.after (NearlyInternalOn.id.fst.prod
    (yv.liftRight (s := ρ.base)))).mul nf.liftRight
  apply ρ.l2_prod_le_mul μ ν n₁ n₂ (crop 0).nonneg
  intro z hz
  refine le_trans ?_ ((crop z).bound (n₂.holdLeft hz))
  apply le_of_eq
  apply μ.l2_congr
  intro x hx
  dsimp only [CMeasure.op]
  rw [← ν.intC_const_mul]
  apply ν.intC_congr
  intro y hy
  dsimp only
  rw [← mul_assoc]
  by_cases nz : spotC r z (u x) * K (x, y) = 0
  · rw [nz, zero_mul, zero_mul]
  rw [nearby ar br (left_ne_zero_of_mul nz)
    (support _ hx _ hy (right_ne_zero_of_mul nz)), one_mul]

/-- Localize a kernel with finite propagation. -/
theorem localize
    (xm : KSet μ.base) (ym : KSet ν.base)
      (xu : NearlyInternalOn u μ.base) (yv : NearlyInternalOn v ν.base)
    (ar : 0 < r) (br : r < R) (nk : NearlyInternalOn K (μ.base ×ˢ ν.base))
    (support : ∀ x ∈ μ.base, ∀ y ∈ ν.base, K (x, y) ≠ 0 → ‖u x - v y‖ < R)
    (crop : ∀ z, OpBound μ ν (fun p => spotC r z (u p.1) * K p) A) :
    OpBound μ ν K (√(R ^ Spot.dim Z) / √(r ^ Spot.dim Z) * A) := by
  refine ⟨nk, mul_nonneg (by positivity) (crop 0).nonneg, fun nf => ?_⟩
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  exact ratio xm ym xu yv ar br nk support crop nf

/-- If the correlation kernel is supported near the diagonal at scale R,
we can test the operator norm locally at scale R. -/
theorem localize_corr
    (xm : KSet μ.base) (xu : NearlyInternalOn u μ.base)
    (hR : 0 < R) (nk : NearlyInternalOn K (μ.base ×ˢ ν.base))
    (support : ∀ x ∈ μ.base, ∀ x' ∈ μ.base, ν.corr K (x, x') ≠ 0 → ‖u x - u x'‖ < R)
    (crop : ∀ z, OpBound μ ν (fun p => spotC R z (u p.1) * K p) A) :
    OpBound μ ν K A := by
  refine of_corr nk (crop 0).nonneg ⟨NearlyInternalOn.corr nk, sq_nonneg _, fun {f} nf => ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < √(R ^ Spot.dim Z) by positivity)
  apply le_of_tendsto ((((tendsto_nhdsWithin_of_tendsto_nhds (s := Iio R) tendsto_id).pow
    (Spot.dim Z)).sqrt).mul_const _)

  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  apply ratio xm xm xu xu hr.1 hr.2 (NearlyInternalOn.corr nk) support _ nf
  intro z
  have c := (crop z).corr.multiply ((Spot.regC r).ni.after ((NearlyInternalOn.const z).prod xu))
    (fun _ _ => Spot.normC hr.1 _ _)
  apply c.congr
  rintro ⟨x, x'⟩ ⟨hx, hx'⟩
  dsimp only
  by_cases nh : spotC r z (u x) = 0
  · rw [nh, zero_mul, zero_mul]
  congr 1
  have h := nearby hr.1 hr.2 nh (y := u x) (by rwa [sub_self, norm_zero])
  have e : ν.corr (fun p => spotC R z (u p.1) * K p) (x, x') =
      spotC R z (u x') * ν.corr K (x, x') := by
    simp only [CMeasure.corr, h, one_mul, mul_left_comm _ (spotC R z _), ν.intC_const_mul]
  rw [e]
  by_cases nz : ν.corr K (x, x') = 0
  · rw [nz, mul_zero]
  rw [nearby hr.1 hr.2 nh (support _ hx _ hx' nz), one_mul]

end OpBound

end NearlyInternalMeasure

end

end OAI.Analysis.AsymptoticField
