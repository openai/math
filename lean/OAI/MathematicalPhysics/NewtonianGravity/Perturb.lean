module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Analytic
public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticChains
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity
open Filter
open scoped Topology

open scoped FastNormed
open Asymptotics

variable {κ ι E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x y z : ι → E} {r v : ι → ℝ} {l : Filter ι}

namespace NC

variable {S : Late κ ι} {d : ℝ}

private theorem descend {P : ℝ → Prop} (hd : d < 0) (h₀ : P 0)
    (hstep : ∀ p ≤ 0, P p → P (p + d)) (b : ℝ) : ∃ p < b, p ≤ 0 ∧ P p := by
  have h (n : ℕ) : (n : ℝ) * d ≤ 0 ∧ P ((n : ℝ) * d) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact ⟨le_rfl, h₀⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ⟨add_nonpos ih.1 hd.le, hstep _ ih.1 ih.2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (b / d)
  exact ⟨_, (div_lt_iff_of_neg hd).mp hn, h n⟩

variable [Coord E]

/-- Improve cheap approximations, possibly with auxiliary conditions in `P`. -/
theorem Cheap.of_improve_aux
    {P : ℝ → Prop} (hm : S.Moderate v)
    (hd : d < 0) (h₀ : P 0) (hstep : ∀ p ≤ 0, P p → P (p + d))
    (h : ∀ p ≤ 0, P p → ∃ y, Cheap S y ∧
      (fun i => y i - x i) =O[S.l] (fun i => v i * S.L i ^ p)) :
    Cheap S x := by
  obtain ⟨c, hc⟩ := hm
  refine of_approx fun q => ?_
  obtain ⟨p, hp, hp0, hP⟩ := descend hd h₀ hstep (-q - c)
  obtain ⟨y, hy, he⟩ := h p hp0 hP
  refine ⟨y, hy, ?_⟩
  have he' : ∀ᶠ i in S.l, ‖y i - x i‖ ≤ S.L i ^ (-q) := by growth [he, hc, hp, S.tendsto_L]
  exact he'.mono fun i hi => (dist_comm ..).trans_le ((dist_eq_norm ..).trans_le hi)

/-- If any cheap approximation of `x` of quality `v` or better can be improved
by a power factor, and there is at least one approximation of quality `v`,
then `x` is itself cheap. Here the quality is up to fixed multiplicative constants.
E.g., one can use Picard iteration. -/
theorem Cheap.of_improve (hm : S.Moderate v)
    (hy : Cheap S y) (he : (fun i => y i - x i) =O[S.l] v)
    (hd : d < 0) (hstep : ∀ p ≤ 0, ∀ z, Cheap S z →
      (fun i => z i - x i) =O[S.l] (fun i => v i * S.L i ^ p) →
      ∃ z', Cheap S z' ∧
        (fun i => z' i - x i) =O[S.l] (fun i => v i * S.L i ^ (p + d))) :
    Cheap S x :=
  of_improve_aux (P := fun p => ∃ z, Cheap S z ∧
    (fun i => z i - x i) =O[S.l] (fun i => v i * S.L i ^ p)) hm hd
    ⟨y, hy, by simpa only [Real.rpow_zero, mul_one] using he⟩
    (by rintro p hp ⟨z, hz, hz'⟩; exact hstep p hp z hz hz') (fun _ _ h => h)

omit [Coord E] in
/-- Picard iteration. The map has variation at most a power-small fraction
of the radius. The computability assumption is actually on a readout `g`: if we
can compute `g(z)` then we can compute `g(f(z))`. For instance, we can work
analytically in scaled units, with `g` converting back to physical variables,
when we cannot assume the scales cheap. -/
theorem Cheap.fixed_readout [Coord F]
    {f : ι → E → E} {g : ι → E → F} {w : ι → ℝ}
    (hf : AMov S.l y r f v)
    (hd : d < 0) (hv : v =O[S.l] (fun i => r i * S.L i ^ d))
    (hg : AMov S.l y r g w) (hw : S.Moderate w)
    (he : (fun i => x i - y i) =o[S.l] r)
    (hx : ∀ᶠ i in S.l, f i (x i) = x i)
    (hy : Cheap S (fun i => g i (y i)))
    (h : ∀ z : ι → E, (fun i => z i - y i) =o[S.l] r →
      Cheap S (fun i => g i (z i)) → Cheap S (fun i => g i (f i (z i)))) :
    Cheap S (fun i => g i (x i)) := by
  let P (p : ℝ) := ∃ z : ι → E, Cheap S (fun i => g i (z i)) ∧
    (fun i => z i - y i) =o[S.l] r ∧
    (fun i => z i - x i) =O[S.l] (fun i => r i * S.L i ^ p)
  refine of_improve_aux (P := P) hw hd ?_ ?_ ?_
  · refine ⟨y, hy, ?_, ?_⟩
    · simp only [sub_self]
      exact isLittleO_zero _ _
    · simpa only [Real.rpow_zero, mul_one, neg_sub] using he.isBigO.neg_left
  · rintro p hp ⟨z, hc, hz, herr⟩
    have hstep : (fun i => f i (z i) - x i) =O[S.l] (fun i => r i * S.L i ^ (p + d)) := by
      have ht := hf.value_sub_bigO hz he
      refine IsBigO.trans (ht.congr' (hx.mono fun _ h => congrArg (_ - ·) h) (EventuallyEq.refl ..)) ?_
      have hpw (i) := Real.rpow_add (S.L_pos i) p d
      growth [hpw, herr, hv]
    have hsmall := S.tendsto_pow_zero (add_neg_of_nonpos_of_neg hp hd)
    have hs : (fun i => f i (z i) - x i) =o[S.l] r := by growth [hsmall, hstep]
    exact ⟨_, h z hz hc, (by simpa only [sub_add_sub_cancel] using hs.add he), hstep⟩
  · rintro p _ ⟨z, hc, hz, herr⟩
    exact ⟨_, hc, (hg.value_sub_bigO hz he).trans (by growth [herr])⟩

theorem Cheap.fixed {f : ι → E → E}
    (hf : AMov S.l y r f v) (hr : S.Moderate r)
    (hd : d < 0) (hv : v =O[S.l] (fun i => r i * S.L i ^ d))
    (he : (fun i => x i - y i) =o[S.l] r)
    (hx : ∀ᶠ i in S.l, f i (x i) = x i)
    (hy : Cheap S y)
    (h : ∀ z, Cheap S z → (fun i => z i - y i) =o[S.l] r →
      Cheap S (fun i => f i (z i))) :
    Cheap S x :=
  fixed_readout (g := fun _ z => z)
    hf hd hv (.id hf.pos) hr he hx hy (fun z h₁ h₂ => h z h₂ h₁)

end NC
end OAI.MathematicalPhysics.NewtonianGravity

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

namespace Perturb

open Set Asymptotics
open scoped FastNormed

variable {κ ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter ι} {S : Late κ ι} {m : ι → ℕ} {x : ι → E} {d : ℝ}

/-! ### Short chains of small steps -/

section

variable {r v : ι → ℝ} {g : ι → ℕ → E → E}

/-- Filter for uniform estimates over the steps. -/
abbrev steps (l : Filter ι) (m : ι → ℕ) := wide l (fun i => Iio (m i))

/-- Filter for uniform estimates over all prefixes. -/
abbrev points (l : Filter ι) (m : ι → ℕ) := wide l (fun i => Iio (m i + 1))

theorem point_le : ∀ᶠ p in points l m, p.2 ≤ m p.1 :=
  wide_mem.mono fun _ h => Nat.le_of_lt_succ h

theorem steps_le : steps l m ≤ points l m :=
  tendsto_id'.mp (tendsto_wide.mpr ⟨wide_fst, wide_mem.mono fun _ h => Nat.lt_succ_of_lt h⟩)

theorem points_succ : Tendsto (fun p => (p.1, p.2 + 1)) (steps l m) (points l m) :=
  tendsto_wide.mpr ⟨wide_fst, wide_mem.mono fun _ h => Nat.succ_lt_succ h⟩

omit [NormedSpace ℝ E] in
theorem sums_bigO {x : ι × ℕ → E}
    (hx : x =O[steps l m] (fun p => v p.1)) :
    (fun p => ∑ j ∈ Finset.range p.2, x (p.1, j))
      =O[points l m] (fun p => m p.1 * v p.1) := by
  obtain ⟨c, hc, h⟩ := hx.exists_pos
  refine isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [wide_fst.eventually (eventually_wide.mp h.bound), point_le] with p hx hp
  refine (norm_sum_le_of_le _ (fun j hj => hx j ((Finset.mem_range.mp hj).trans_le hp))).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_mul, Real.norm_natCast,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp)
    (norm_nonneg _)) hc.le

/-- The chain map for steps of the form id + gᵢ. -/
abbrev plusChain (g : ℕ → E → E) : ℕ → E → E :=
  chain (fun j z => z + g j z)

omit [NormedSpace ℝ E] in
theorem plusChain_sum (g : ℕ → E → E) (n : ℕ) (z : E) :
    z + ∑ j ∈ Finset.range n, g j (plusChain g j z) = plusChain g n z := by
  induction n with
  | zero => rw [Finset.sum_range_zero, add_zero]; rfl
  | succ _ ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; rfl

/-- When step displacement is controlled by v analytically on radius r, and
m v = o(r), prefix displacements are controlled by m v uniformly. -/
theorem plusChain_est
    (hr : ∀ᶠ i in l, 0 < r i)
    (hg : AEst (steps l m) (fun p => x p.1) (fun p => r p.1)
      (fun p => g p.1 p.2) (fun p => v p.1))
    (hs : (fun i => m i * v i) =o[l] r) :
    AEst (points l m) (fun p => x p.1) (fun p => r p.1)
      (fun p z => plusChain (g p.1) p.2 z - z) (fun p => m p.1 * v p.1) := by
  have hv := sums_bigO (m := m) (x := fun p => |v p.1|) (l := l) (v := v) (by growth)
  refine (AEst.chain_sub_id (l := points l m)
    (f := fun p j z => z + g p.1 j z) (r := fun p => r p.1) (ε := fun p _ => v p.1)
    (wide_fst.eventually hr) ?_ (hv.trans_isLittleO (hs.comp_tendsto wide_fst))).mono hv
  simp only [add_sub_cancel_left]
  refine hg.reindex (a := fun p : (ι × ℕ) × ℕ => (p.1.1, p.2))
    (tendsto_wide.mpr ⟨wide_fst.comp (f := Prod.fst) wide_fst, ?_⟩)
  filter_upwards [wide_mem, wide_fst.eventually point_le] with p hp hp'
  exact lt_of_lt_of_le hp hp'

/-- Prediction of prefixes on the index context (random access index of end
of prefix). Avoid the potentially high cost of serial prediction through
many steps, via improvement of approximants using prefix sums. The displacement
gain must be a power even after multiplying by the length. -/
theorem plusChain_cheap [Coord E]
    (hr : ∀ᶠ i in S.l, 0 < r i)
    (hg : AEst (steps S.l m) (fun p => x p.1) (fun p => r p.1)
      (fun p => g p.1 p.2) (fun p => v p.1))
    (hd : d < 0)
    (hs : (fun i => m i * v i) =O[S.l] (fun i => r i * S.L i ^ d))
    (hv : S.Moderate (fun i => m i * v i)) (hm : S.Short m)
    (hx : Cheap S x)
    (hc : ∀ z, Cheap (S.index m) z →
      (fun p => z p - x p.1) =o[steps S.l m] (fun p => r p.1) →
      Cheap (S.index m) (fun p => g p.1 p.2 (z p))) :
    Cheap (S.index (fun i => m i + 1))
      (fun p => plusChain (g p.1) p.2 (x p.1)) := by
  let W (i) := m i * v i
  change W =O[S.l] _ at hs
  let y (p : ι × ℕ) := plusChain (g p.1) p.2 (x p.1)
  have hw : W =o[S.l] r := by growth [hs, S.tendsto_pow_zero hd]
  have hy : (fun p => y p - x p.1) =O[points S.l m] (fun p => W p.1) :=
    (plusChain_est hr hg hw).isBigO
  change Cheap _ y
  refine Cheap.of_improve (hv.lift (.index S _)) (hx.index _) ?_ hd ?_
  · rw [Late.l_index]
    simpa only [neg_sub] using hy.neg_left
  intro q hq z hz he
  rw [Late.l_index] at he
  have err : (fun p => z p - y p) =O[steps S.l m] (fun p => W p.1 * S.L p.1 ^ q) :=
    he.mono steps_le
  have tinyY := (hy.mono steps_le).trans_isLittleO (hw.comp_tendsto wide_fst)
  have tinyZ : (fun p => z p - x p.1) =o[steps S.l m] (fun p => r p.1) := by
    have hq' : (fun i => W i * S.L i ^ q) =o[S.l] r := by growth [hq, hw, S.tendsto_L]
    have h := (err.trans_isLittleO (hq'.comp_tendsto wide_fst)).add tinyY
    simp only [sub_add_sub_cancel] at h
    exact h

  have hz' : Cheap (S.index m) z :=
    hz.lift ((Late.Ext.index S m).of_index (.idx hm.moderate) hm.idx.moderate
      (Late.mem_index.mono fun _ h => Nat.lt_succ_of_lt h))
  refine ⟨fun p => x p.1 + ∑ j ∈ Finset.range p.2, g p.1 j (z (p.1, j)),
    (hx.index _).add (Cheap.prefix_sums (x := fun i j => g i j (z (i, j))) hm
      (hc z hz' tinyZ)), ?_⟩

  rw [Late.l_index]
  have hi : (fun p => g p.1 p.2 (z p) - g p.1 p.2 (y p))
      =O[steps S.l m] (fun p => v p.1 * S.L p.1 ^ (q + d)) := by
    refine (hg.mov.value_sub_bigO tinyZ tinyY).trans ?_
    unfold steps
    have heq (p : ι × ℕ) := Real.rpow_add (S.L_pos p.1) q d
    growth [err, hs, heq]
  refine (sums_bigO (v := fun i => v i * S.L i ^ (q + d)) hi).congr ?_ ?_
  · intro p
    rw [Finset.sum_sub_distrib]
    conv => rhs; rhs; unfold y; rw [← plusChain_sum]
    rw [add_sub_add_left_eq_sub]
  · intro p
    exact (mul_assoc ..).symm

end

/-!
### Analytic correction of one step

Given a nominal prefix map q(z) and desired displacement e(z) at the output,
we want an input displacement δ(z) making

  q(z + δ(z)) = q(z) + e(z).

Use a right inverse B(z) of Dq(z). Write δ = B(z)w. Then solve

  w = e(z) - (q(z+δ)-q(z)-w).

The parenthesis is a linearization remainder, hence smaller; this gives a quick
fixed point procedure. The proof normalizes this by using

  w = e(z) + (ε/r)u,

where the input and error scales are r and ε. Thus u measured at the same scale
as z; it solves

  u = -(r/ε) • (q(z+δ)-q(z)-w).

With q and B at scales U and V, the RHS is at scale (r/ε) U (Vε/r)^2.
We require Vε ≪ r and U V² ε ≪ r². For prediction, the latter must have power
slack; then u gains a power on r, allowing cheap Picard iteration. We don't
require the scales themselves cheap: w (not u) is the readout we compute.
-/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def decode (r ε : ℝ) (e : E → X) (p : E × X) :=
  e p.1 + (ε / r) • p.2

def update (r ε : ℝ) (q e : E → X) (B : E → X →L[ℝ] E) (p : E × X) :=
  let w := decode r ε e p
  (r / ε) • (-(q (p.1 + B p.1 w) - q p.1 - w))

def aux (r ε : ℝ) (q e : E → X) (B : E → X →L[ℝ] E) (z : E) :=
  rootNear (fun u => u - update r ε q e B (z, u)) 0

def adjust (r ε : ℝ) (q e : E → X) (B : E → X →L[ℝ] E) (z : E) :=
  B z (decode r ε e (z, aux r ε q e B z))

private theorem decode_update {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (q e : E → X) (B : E → X →L[ℝ] E) (z : E) (u : X) :
    let w := decode r ε e (z, u)
    decode r ε e (z, update r ε q e B (z, u)) =
      e z + -(q (z + B z w) - q z - w) := by
  unfold update decode
  dsimp only
  have h : ε / r * (r / ε) = 1 := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ hr.ne', div_self hε.ne']
  rw [smul_smul, h, one_smul]

/-- `AEst.comp_mov` with arguments exchanged to infer center forwards. -/
theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.AMov.then_est {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r v w : ι → ℝ} {f : ι → E → X} {g : ι → X → Y}
    (hf : AMov l x r f v) (hg : AEst l (fun i => f i (x i)) v g w) :
    AEst l x r (fun i y => g i (f i y)) w := hg.comp_mov hf

structure Slot (l : Filter ι) (x : ι → E) (r U V ε : ι → ℝ)
    (q e : ι → E → X) (B : ι → E → X →L[ℝ] E) : Prop where
  motion : AMov l x r q U
  err : AEst l x r e ε
  linear : AEst l x r B V
  right : ∀ᶠ p in near l x r, ∀ w, fderiv ℝ (q p.1) p.2 (B p.1 p.2 w) = w
  pos : ∀ᶠ i in l, 0 < ε i
  fits : (fun i => V i * ε i) =o[l] r
  small : (fun i => U i * V i ^ 2 * ε i) =o[l] (fun i => r i ^ 2)

namespace Slot
variable {r U V ε : ι → ℝ} {q e : ι → E → X} {B : ι → E → X →L[ℝ] E}

variable (h : Slot l x r U V ε q e B)
include h

private theorem dec :
    AEst l (fun i => (x i, 0)) r (fun i => decode (r i) (ε i) (e i)) ε := by
  have hid := AMov.id (x := fun i => (x i, (0 : X))) h.err.pos
  refine (hid.fst.then_est h.err).add ?_
  have hs := hid.snd.toEst (isBigO_zero _ _)
  exact ((AEst.const h.err.pos (isBigO_refl (fun i => ε i / r i) _)).smul hs).mono (by growth)

private theorem upd : AEst l (fun i => (x i, (0 : X))) r
    (fun i => update (r i) (ε i) (q i) (e i) (B i)) (fun i => U i * V i ^ 2 * ε i / r i) := by
  let δ (i) (p : E × X) := B i p.1 (decode (r i) (ε i) (e i) p)
  have hfst := (AMov.id (x := (fun i => (x i, (0 : X)))) h.err.pos).fst
  have hδ : AEst l (fun i => (x i, (0 : X))) r δ (fun i => V i * ε i) :=
    (hfst.then_est h.linear).clm_apply h.dec
  have hre : AEst l (fun i => (x i, (0 : X))) r
      (fun i p => q i (p.1 + δ i p) - q i p.1 - fderiv ℝ (q i) p.1 (δ i p))
      (fun i => U i * ((V i * ε i) / r i) ^ 2) :=
    hfst.compose_remainder hδ h.fits h.motion
  refine (((AEst.const h.err.pos (isBigO_refl (fun i => r i / ε i) _)).smul hre.neg).mono
    (show _ =O[l] (fun i => U i * V i ^ 2 * ε i / r i) from by growth)).congr ?_
  filter_upwards [(hfst.tendsto h.err.pos).eventually h.right] with p hp
  dsimp only [update, δ]
  rw [hp]

private theorem gain_small : (fun i => U i * V i ^ 2 * ε i / r i) =o[l] r := by growth [h.small]

variable [CompleteSpace X]

private theorem aux_est :
    AEst l x r (fun i => aux (r i) (ε i) (q i) (e i) (B i)) (fun i => U i * V i ^ 2 * ε i / r i) :=
  (h.upd.fix_small h.gain_small).1

private theorem aux_eq :
    ∀ᶠ p in near l x r,
      let i := p.1
      let u := aux (r i) (ε i) (q i) (e i) (B i) p.2
      u = update (r i) (ε i) (q i) (e i) (B i) (p.2, u) :=
  (h.upd.fix_small h.gain_small).2.1

theorem est : AEst l x r (fun i => adjust (r i) (ε i) (q i) (e i) (B i)) (fun i => V i * ε i) := by
  have hpair := (AMov.id (x := x) h.err.pos).prodMk
    (h.aux_est.mov.mono h.gain_small.isBigO)
  refine h.linear.clm_apply (hpair.then_est (h.dec.move ?_))
  simp only [Prod.mk_sub_mk, sub_self, sub_zero]
  growth [h.gain_small, h.aux_est.isBigO]

theorem exact_step :
    ∀ᶠ p in near l x r,
      q p.1 (p.2 + adjust (r p.1) (ε p.1) (q p.1) (e p.1) (B p.1) p.2) = q p.1 p.2 + e p.1 p.2 := by
  filter_upwards [h.aux_eq, near_pos, tendsto_fst_near.eventually h.pos] with ⟨i, z⟩ hu hr hε
  have ht := decode_update hr hε (q i) (e i) (B i) z (aux (r i) (ε i) (q i) (e i) (B i) z)
  dsimp only at hu ht ⊢
  rw [← hu, neg_sub, ← add_sub_assoc] at ht
  -- w = e + w - (qnew - q)
  rw [eq_sub_iff_add_eq, add_comm, add_left_inj, sub_eq_iff_eq_add, add_comm (e i z)] at ht
  exact ht

omit h in
theorem cheap [Coord E] [Coord X] (h : Slot S.l x r U V ε q e B)
    (hd : d < 0)
    (hgain : (fun i => U i * V i ^ 2 * ε i)
      =O[S.l] (fun i => r i ^ 2 * S.L i ^ d))
    (hm : S.Moderate ε)
    (hc : ∀ z, Cheap S z → (fun i => z i - x i) =o[S.l] r →
      Cheap S (fun i => q i (z i)) ∧ Cheap S (fun i => e i (z i)) ∧
      Cheap S (fun i => B i (z i)))
    (z) (hz : Cheap S z) (hn : (fun i => z i - x i) =o[S.l] r) :
    Cheap S (fun i => adjust (r i) (ε i) (q i) (e i) (B i) (z i)) := by
  obtain ⟨hq, he, hB⟩ := hc z hz hn
  have hp := (AMov.const (x := fun _ => (0 : X)) (w := r) h.err.pos z).prodMk
    (AMov.id h.err.pos)
  have hnear : (fun i => (z i, (0 : X)) - (x i, 0)) =o[S.l] r := by growth [hn]
  have hdec := hp.then_est (h.dec.move hnear)
  refine hB.clm_apply (Cheap.fixed_readout (x := fun i => aux (r i) (ε i) (q i) (e i) (B i) (z i))
    (hp.then_est (h.upd.move hnear)).mov hd (by growth [hgain]) hdec.mov hm ?_ ?_ ?_ ?_)
  · simp only [sub_zero]
    exact (h.aux_est.move hn).isBigO.trans_isLittleO h.gain_small
  · exact ((tendsto_near h.err.pos hn).eventually h.aux_eq).mono fun _ hi => hi.symm
  · simpa only [decode, smul_zero, add_zero] using he
  · intro u hu hw
    have hδ := hB.clm_apply hw
    have hz' := hz.add hδ
    have hq' := (hc _ hz' (by
      have hv := (h.linear.move hn).isBigO
      have hw := (hdec.move hu).isBigO
      simp only [add_sub_right_comm]
      growth [hv, hw, h.fits, hn])).1
    refine (he.add (((hq'.sub hq).sub hw).neg)).congr ?_
    filter_upwards [h.err.pos, h.pos] with i hr hε
    exact (decode_update hr hε (q i) (e i) (B i) (z i) (u i)).symm

end Slot

/-! ### Perturbed prefixes -/

def residual (q : ι → ℕ → E → X) (f : ι → ℕ → X → X) (i) (j) (z) :=
  f i j (q i j z) - q i (j + 1) z

/-- Analytic hypotheses for perturbing prefixes. -/
structure Controlled (l : Filter ι) (m : ι → ℕ) (x : ι → E) (r U V ε : ι → ℝ)
    (q : ι → ℕ → E → X) (f : ι → ℕ → X → X) (B : ι → ℕ → E → X →L[ℝ] E) : Prop where
  pos : ∀ᶠ i in l, 0 < r i
  eps : ∀ᶠ i in l, 0 < ε i
  fits : (fun i => m i * (V i * ε i)) =o[l] r
  small : (fun i => U i * V i ^ 2 * ε i) =o[l] (fun i => r i ^ 2)
  motion : AMov (points l m) (fun p => x p.1) (fun p => r p.1)
    (fun p => q p.1 p.2) (fun p => U p.1)
  err : AEst (steps l m) (fun p => x p.1) (fun p => r p.1)
    (fun p => residual q f p.1 p.2) (fun p => ε p.1)
  linear : AEst (steps l m) (fun p => x p.1) (fun p => r p.1)
    (fun p => B p.1 p.2) (fun p => V p.1)
  right : ∀ᶠ a in near (steps l m) (fun p => x p.1) (fun p => r p.1), ∀ w,
    fderiv ℝ (q a.1.1 (a.1.2 + 1)) a.2 (B a.1.1 a.1.2 a.2 w) = w

variable {r U V ε : ι → ℝ} {q : ι → ℕ → E → X} {f : ι → ℕ → X → X}
variable {B : ι → ℕ → E → X →L[ℝ] E}

section
variable (r ε q f B)

def step (i) (j) :=
  adjust (r i) (ε i) (q i (j + 1)) (residual q f i j) (B i j)

def correct (i) := plusChain (step r ε q f B i)

theorem correct_zero (i) (z) : correct r ε q f B i 0 z = z := rfl

theorem correct_succ (i) (j) (z) :
    ∃ w, correct r ε q f B i (j + 1) z = correct r ε q f B i j z +
      B i j (correct r ε q f B i j z) w := by
  unfold correct plusChain
  rw [chain_succ]
  unfold step adjust
  exact ⟨_, rfl⟩

end

namespace Controlled
section
variable (h : Controlled l m x r U V ε q f B)
include h

private theorem slot :
    Slot (steps l m) (fun p => x p.1) (fun p => r p.1)
      (fun p => U p.1) (fun p => V p.1) (fun p => ε p.1)
      (fun p => q p.1 (p.2 + 1)) (fun p => residual q f p.1 p.2)
      (fun p => B p.1 p.2) where
  motion := h.motion.reindex points_succ
  err := h.err
  linear := h.linear
  right := h.right
  pos := wide_fst.eventually h.eps
  fits := by
    have hm : ∀ᶠ p in steps l m, 1 ≤ m p.1 :=
      wide_mem.mono fun _ hp => Nat.zero_le _ |>.trans_lt hp
    unfold steps
    growth [hm, h.fits]
  small := h.small.comp_tendsto wide_fst

private theorem fits' :
    (fun p => m p.1 * (V p.1 * ε p.1)) =o[points l m] (fun p => r p.1) :=
  h.fits.comp_tendsto wide_fst

variable [CompleteSpace X]

theorem correct_est :
    AEst (points l m) (fun p => x p.1) (fun p => r p.1)
      (fun p z => correct r ε q f B p.1 p.2 z - z)
      (fun p => m p.1 * (V p.1 * ε p.1)) :=
  plusChain_est (g := step r ε q f B) (v := fun i => V i * ε i)
    h.pos h.slot.est h.fits

private theorem takes_step :
    ∀ᶠ a in near (steps l m) (fun p => x p.1) (fun p => r p.1),
      let i := a.1.1
      let j := a.1.2
      let z := correct r ε q f B i
      q i (j + 1) (z (j + 1) a.2) = f i j (q i j (z j a.2)) := by
  have hδ := (h.correct_est.filter_mono steps_le).near.isBigO.trans_isLittleO
    ((h.fits'.mono steps_le).comp_tendsto tendsto_fst_near)
  let N := near (steps l m) (fun p => x p.1) (fun p => r p.1)
  have ht : Tendsto (fun a => (a.1, correct r ε q f B a.1.1 a.1.2 a.2)) N N := by
    refine tendsto_near_iff.mpr ⟨tendsto_fst_near, near_pos, ?_⟩
    have ht := hδ.add littleO_near
    simp only [sub_add_sub_cancel] at ht
    exact ht
  filter_upwards [ht.eventually h.slot.exact_step] with a ha
  rw [residual, add_sub_cancel] at ha
  exact ha

theorem readout :
    ∀ᶠ a in near (points l m) (fun p => x p.1) (fun p => r p.1),
      let i := a.1.1
      let j := a.1.2
      chain (f i) j (q i 0 a.2) = q i j (correct r ε q f B i j a.2) := by
  obtain ⟨c, hc, ht⟩ := eventually_near.mp h.takes_step
  refine eventually_near.mpr ⟨c, hc, eventually_wide.mpr ?_⟩
  filter_upwards [eventually_wide.mp ht] with i hi
  intro j hj z hz
  change j < m i + 1 at hj
  change chain (f i) j (q i 0 z) = q i j (correct r ε q f B i j z)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [chain_succ, ih (Nat.lt_of_succ_lt hj)]
    exact (hi j (Nat.lt_of_succ_lt_succ hj) z hz).symm

/-- Stability at every prefix: analytic proximity at the predicted scale. -/
theorem estimate :
    AEst (points l m) (fun p => x p.1) (fun p => r p.1)
      (fun p z => chain (f p.1) p.2 (q p.1 0 z) - q p.1 p.2 z)
      (fun p => U p.1 * (m p.1 * (V p.1 * ε p.1)) / r p.1) := by
  refine (AMov.comp_sub (l := points l m) (b := fun _ z => z)
      (a := fun p => correct r ε q f B p.1 p.2)
    h.motion (AMov.id h.motion.pos) h.correct_est h.fits').congr ?_
  filter_upwards [h.readout] with a ha
  rw [ha]

end

variable [CompleteSpace X] [Coord E] [Coord X]
variable (h : Controlled S.l m x r U V ε q f B)
variable (hd : d < 0)
variable (hs : (fun i => m i * (V i * ε i)) =O[S.l] (fun i => r i * S.L i ^ d))
variable (hgain : (fun i => U i * V i ^ 2 * ε i)
  =O[S.l] (fun i => r i ^ 2 * S.L i ^ d))
variable (hv : S.Moderate (fun i => m i * (V i * ε i))) (he : S.Moderate ε)
variable (hm : S.Short m) (hx : Cheap S x)
variable (hc : ∀ z, Cheap (S.index m) z →
  (fun p => z p - x p.1) =o[steps S.l m] (fun p => r p.1) →
    Cheap (S.index m) (fun p => q p.1 (p.2 + 1) (z p)) ∧
    Cheap (S.index m) (fun p => residual q f p.1 p.2 (z p)) ∧
    Cheap (S.index m) (fun p => B p.1 p.2 (z p)))
include h hd hs hgain hv he hm hx hc

theorem correct_cheap :
    Cheap (S.index (fun i => m i + 1))
      (fun p => correct r ε q f B p.1 p.2 (x p.1)) := by
  refine plusChain_cheap (g := step r ε q f B) (v := fun i => V i * ε i)
    h.pos h.slot.est hd hs hv hm hx ?_
  intro z hz hn
  have hl : steps S.l m = (S.index m).l := (Late.l_index ..).symm
  have hslot := h.slot
  rw [hl] at hslot hc hn
  refine hslot.cheap hd ?_ (he.lift (.index S m)) hc z hz hn
  exact hgain.comp_tendsto (Late.Ext.index S m).tendsto

/-- Prediction of every true prefix. The smallness assumptions of
`Controlled` need power slack here, and we need moderateness, short
length, and cheapness of the inputs. `hc`, `hq` assume cheap evaluation
at arbitrary cheap points near x; the former uniformly for slots and
the latter uniformly for prefixes. -/
theorem cheap
    (hq : ∀ z, Cheap (S.index (fun i => m i + 1)) z →
      (fun p => z p - x p.1) =o[points S.l m] (fun p => r p.1) →
      Cheap (S.index (fun i => m i + 1)) (fun p => q p.1 p.2 (z p))) :
    Cheap (S.index (fun i => m i + 1))
      (fun p => chain (f p.1) p.2 (q p.1 0 (x p.1))) := by
  refine (hq _ (h.correct_cheap hd hs hgain hv he hm hx hc)
    (h.correct_est.isBigO.trans_isLittleO h.fits')).congr ?_
  rw [Late.l_index]
  exact ((tendsto_center_near h.motion.pos).eventually h.readout).mono fun _ h => h.symm

end Controlled
end Perturb
end OAI.MathematicalPhysics.NewtonianGravity.NC
