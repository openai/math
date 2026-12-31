module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.GameDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm.WaveSpectralFredholmDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Mild
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.PolyAt
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralRealExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugParameter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralQuasi

/-!
# Internal interface to the slab theory

The analysis of the wave/slot system, and its dependence on both initial
values and parameters, is performed on a single slab, of full period length.

Here is the data we will use later for the periodic problem:

* A nonlinear IVP-relation on the negligible monad; we keep its output
  path (recorded at low orders) and augmented states.
* Smooth mapping properties through 14 derivatives, with a loss for the
  state. In fact the state is the sum of a high regularity smooth map plus
  the action of the para evolutor on the initial data.
* Tangency at periodic solutions: state and path differentials realize
  exactly the linear wave evolutions.
* If the seam closes for the IVP, we can realize it as a candidate; and
  conversely all nearby candidates are captured (without monitoring seam
  norms a priori).

This allows us to separate the wave analysis on the slab from solving with
the seam. By treating both the ordinary and polynomial-cost problems on
negligible monads we don't have to do this twice.

Below: first general analysis (through moderate inversion); then
"The slab theory" with the interface (`Game.Model`). Existence and
other slab results are in `Resolution` and `Arrivals`, respectively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

/-!
## Hilbert scale estimates with polynomial losses

For the augmented evolution we work with integer levels, in the ambient
scale. In particular we use the ambient frequency cutoffs.

A recurring device: if on high frequencies some iterate is small, a
forced fixed point (or eigenvector) gains regularity. Indeed we can
invert a high-frequency block by contraction. We get a polynomial
bound at the higher regularity requiring only a *very low norm* bound
a priori. This file packages this device and similar ones.

For readability below use `Mild` and `Tiny`, specialized versions
of `ModtH` and `NeglH` (integer levels, fixed ambient space) with
direct `.has` and `.norm`.
-/

section
open scoped VPrice

open Set Function Filter HScale

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable (K : Scale) (S : HScale E)

variable {K S} {k j : ℕ} {x y : ℋ E} {r : ℋ ℝ}

def MildOp (K : Scale) (S : HScale E) (k : ℕ) (A : ℋ (E → E)) :=
  ∃ M : ℋ ℝ, K.Modt M ∧ Ev (S.Op k S k A M)

namespace MildOp
variable {A : ℋ (E → E)}

theorem ev (h : MildOp K S k A) : Ev (∃ r, S.Op k S k A r) :=
  let ⟨_, _, h⟩ := h; h.mono fun h => ⟨_, h⟩

theorem mild (h : MildOp K S k A) (hx : Mild K S k x) : Mild K S k (A x) := by
  obtain ⟨_, m, h⟩ := h
  refine .bd ?_ (m.mul hx.norm)
  evt [h, hx.has] with h hx
  exact h.bd hx.bd

theorem tiny (h : MildOp K S k A) (hx : Tiny K S k x) : Tiny K S k (A x) := by
  obtain ⟨_, m, h⟩ := h
  refine .bd ?_ (m.mul_negl hx.norm)
  evt [h, hx.has] with h hx
  exact h.bd hx.bd

theorem iterate (h : MildOp K S k A) (n : ℕ) : MildOp K S k (A^[n]) := by
  induction n with
  | zero => exact ⟨1, Scale.const_m _, Ev.all (S.op_lower le_rfl)⟩
  | succ n ih =>
    obtain ⟨_, m, g⟩ := ih
    obtain ⟨_, l, h⟩ := h
    refine ⟨_, m.mul l, ?_⟩
    evt [g, h]
    exact g.comp h

end MildOp

/-- Moderate operator with small iterated high-frequency action. -/
structure Contract (K : Scale) (S : HScale E) (k : ℕ) (A : ℋ (E → E)) : Prop where
  level : 0 < k
  op : MildOp K S k A
  hf {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℋ E, Ev (S.Bd k x 1) → Tiny K S 0 x →
      Ev (S.Bd k (A^[n] x) ε)

namespace Contract
variable {A : ℋ (E → E)}

section Solid
open scoped Sat.Tactic
variable [S.Solid]

private theorem tail_small (hk : 0 < k) {R : ℋ ℝ} (hR : Ev (0 < R))
    (h : K.Negl R⁻¹) (hx : Ev (S.Bd k x 1)) :
    Ev (S.Bd k (S.tail R x) 1) ∧ Tiny K S 0 (S.tail R x) := by
  refine ⟨?_, Tiny.bd ?_ h⟩
  · evt [hx]
    exact ((S.solid_op_tail _ _).bd hx).mono (one_mul _).le
  · evt [hx, hR]
    have hb := hx.lower (show (1:ℝ) ≤ k by exact_mod_cast hk)
    have h := (S.solid_op_tail_down hR (by norm_num : (↑(0:ℕ) : ℝ) ≤ 1)).bd hb
    simpa only [Nat.cast_zero, zero_sub, Real.rpow_neg hR.le,
      Real.rpow_one, mul_one] using h

/-- Small on high frequency inputs, at **all sufficiently high polynomial**
cutoff scales. Indeed first test an infinite cutoff above all powers;
come back to polynomial scales by overspill. -/
theorem tail (h : Contract K S k A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ b : ℝ in atTop,
      Ev (S.Op k S k (A^[n] ∘ S.tail (K.val ^ b)) ε) := by
  filter_upwards [h.hf he] with n hn
  obtain ⟨d, hd⟩ := Scale.Negl.overspill
    (P := fun R : ℋ ℝ => Ev (0 < R → ∀ x, S.Bd k x 1 → S.Bd k (A^[n] (S.tail R x)) ε))
    (f := fun R => R⁻¹) (K := K) (by sati) (by
      intro R hnegl
      refine Ev.imp_iff.mpr fun hR => Ev.forall_dep.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
      have hs := tail_small h.level hR hnegl hx
      exact hn _ hs.1 hs.2)
  filter_upwards [eventually_ge_atTop (-d)] with b hb
  evt [hd (K.val ^ b) (((K.pow_mag b).inv.bd).mono (neg_le.mp hb)), (h.op.iterate n).ev]
    with hd ho
  obtain ⟨_, ho⟩ := ho
  let ht := ho.comp (S.solid_op_tail _ (K.val ^ b))
  refine op_of_clm ht.clm (ContinuousLinearMap.opNorm_le_of_unit_norm he.le ?_)
    ht.clm_val
  intro x hx
  exact (hd (Real.rpow_pos_of_pos K.pos _) _ (x.bd.mono hx.le)).norm_le

/-- High-pass estimate, polynomial cutoff. -/
theorem high_pass (h : Contract K S k A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ R : ℋ ℝ, K.Modt R ∧
      Ev (1 ≤ R ∧ S.Op k S k (fun x => A^[n] (x - S.cut R x)) ε) := by
  filter_upwards [h.tail he] with n hn
  obtain ⟨b, hb, hb'⟩ := (hn.and (eventually_ge_atTop 0)).exists
  refine ⟨K.val ^ b, (K.pow_mag b).bd.modt, ?_⟩
  evt [hb]
  exact ⟨Real.one_le_rpow K.one_lt.le hb', hb.congr fun _ hx =>
    congrArg _ (eq_sub_iff_add_eq'.mpr (hx.cut_add_tail _))⟩

private theorem cut_op (K : Scale) (S : HScale E) [S.Solid] (k : ℕ) (b : ℝ) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (S.Op (0:ℕ) S k (S.cut (K.val ^ b)) M) := by
  refine ⟨_, (K.pow_mag (b * (k - (0:ℕ)))).bd.modt, ?_⟩
  evt []
  rw [Real.rpow_mul K.pos.le]
  exact S.solid_op_cut_up (Real.rpow_nonneg K.pos.le _) (Nat.cast_le.mpr (Nat.zero_le _))

/-- Squeeze estimate on full inputs. -/
theorem squeeze (h : Contract K S k A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ M : ℋ ℝ, K.Modt M ∧
      Ev (∀ x, S.Has k x → S.norm k (A^[n] x) ≤ ε*S.norm k x + M*S.norm (0:ℕ) x) := by
  filter_upwards [h.tail he] with n hn
  obtain ⟨b, hb⟩ := hn.exists
  obtain ⟨m, hm, ho⟩ := h.op.iterate n
  obtain ⟨l, hl, hc⟩ := cut_op K S k b
  refine ⟨_, hm.mul hl, ?_⟩
  evt [hb, ho, hc]
  intro x hx
  have hu := hb.bd hx.bd
  have hv := (ho.comp hc).bd (hx.lower (Nat.cast_le.mpr (Nat.zero_le _))).bd
  have hsum := (hu.add hv).norm_le
  rw [comp_apply, comp_apply, ← ho.add (hx.tail _) (hx.cut _),
    add_comm (S.tail _ x), hx.cut_add_tail] at hsum
  exact hsum

omit [S.Solid] in
private theorem boost_half {B : E → E} {u : E} (jk : j ≤ k)
    (hj : S.Op j S j B (1/2)) (hk : S.Op k S k B (1/2))
    (hu : S.Has j u) {r} (hv : S.Bd k (u - B u) r) : S.Bd k u (2 * r) := by
  have bij {i : ℕ} (h : S.Op i S i B (1/2)) :
      Bijective (1 - h.clm : S.Space i →L[ℂ] S.Space i) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp
      (Units.oneSub _ (h.norm_clm_le.trans_lt (by norm_num))).isUnit
  let v : S.Space k := ⟨_, hv.has⟩
  obtain ⟨w, hw⟩ := (bij hk).surjective v
  have he : S.incl (Nat.cast_le.mpr jk) w = ⟨u, hu⟩ :=
    (bij hj).injective (Space.ext (show w.val - B w.val = u - B u from
      congrArg Space.val hw))
  rw [← show w.val = u from congrArg Space.val he]
  refine w.bd.mono ?_
  change w - hk.clm w = v at hw
  vprice only [hw, hk.norm_clm_le, show ‖v‖ ≤ r from hv.norm_le]

/-- Regularity and bound by inverting a high-frequency piece.
We can take the *same* piece contracting on both levels. -/
private theorem boost_bound (h : Contract K S j A) (g : Contract K S k A)
    (jk : j ≤ k) (hx : Ev (S.Has j x)) (hd : Ev (S.Has k (x - A x))) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (S.Bd k x (M * (S.norm (0:ℕ) x + S.norm k (x - A x)))) := by
  have he : 0 < (1:ℝ)/2 := by norm_num
  obtain ⟨n, hj, hk⟩ := ((h.tail he).and (g.tail he)).exists
  obtain ⟨b, hj, hk⟩ := (hj.and hk).exists
  -- Preparing the residual for the contracting iterate-after-tail:
  -- zᵢ = x − Aⁱ tail(x) satisfies z₀ = cut(x), zᵢ₊₁ = (x − Ax) + A zᵢ.
  let R : ℋ ℝ := K.val ^ b
  let r : ℋ ℝ := S.norm (0:ℕ) x + S.norm k (x - A x)
  have hb (i : ℕ) : ∃ M : ℋ ℝ, K.Modt M ∧ Ev (S.Bd k (x - A^[i] (S.tail R x)) (M*r)) := by
    induction i with
    | zero =>
      obtain ⟨_, hm, hc⟩ := cut_op K S k b
      refine ⟨_, hm, ?_⟩
      evt [hc, hx]
      rw [iterate_zero_apply, sub_eq_of_eq_add (hx.cut_add_tail _).symm]
      exact hc.bd ((hx.lower (Nat.cast_le.mpr (Nat.zero_le _))).bd.mono
        (le_add_of_nonneg_right (S.norm_nonneg ..)))
    | succ i ih =>
      obtain ⟨M, hm, ih⟩ := ih
      obtain ⟨N, hn, hg⟩ := g.op
      refine ⟨_, (Scale.const_m 1).add (hn.mul hm), ?_⟩
      evt [ih, hx, hd, hg, h.op.ev] with ih hx hd hg ho
      have e := ho.choose_spec.sub hx (ih.has.lower (Nat.cast_le.mpr jk))
      rw [sub_sub_cancel] at e
      rw [iterate_succ_apply', e, sub_sub_eq_add_sub, add_sub_right_comm,
        add_mul, one_mul, mul_assoc]
      exact (hd.bd.mono (le_add_of_nonneg_left (S.norm_nonneg ..))).add (hg.bd ih)
  obtain ⟨_, hm, hb⟩ := hb n
  refine ⟨_, (Scale.const_m 2).mul hm, ?_⟩
  evt [hb, hj, hk, hx]
  rw [mul_assoc]
  exact boost_half jk hj hk hx hb

/-- Regularity gain for fixed points, given even just a level-zero bound. -/
theorem boost (h : Contract K S j A) (g : Contract K S k A)
    (jk : j ≤ k) (hx : Ev (S.Has j x)) (hl : Mild K S 0 x)
    (hd : Mild K S k (x - A x)) : Mild K S k x := by
  obtain ⟨_, hm, hb⟩ := h.boost_bound g jk hx hd.has
  exact .bd hb (hm.mul (hl.norm.add hd.norm))

/-- For approximate fixed points, going from negligible in low
norm to negligible at the level of the equation. -/
theorem rescue (h : Contract K S k A)
    (hx : Ev (S.Has k x)) (hl : Tiny K S 0 x)
    (hd : Tiny K S k (x - A x)) : Tiny K S k x := by
  obtain ⟨_, hm, hb⟩ := h.boost_bound h le_rfl hx hd.has
  exact .bd hb (hm.mul_negl (hl.norm.add hd.norm))

end Solid

/-- Stability under terms compact on the poly scale. -/
theorem perturb (h : Contract K S k A) {B : ℋ (E → E)} (hb : MildOp K S k B)
    (hp : ∀ x : ℋ E, Mild K S k x → Tiny K S 0 x →
      Tiny K S 0 (A x) ∧ Tiny K S k (B x - A x)) :
    Contract K S k B := by
  refine ⟨h.level, hb, ?_⟩
  intro ε he
  filter_upwards [h.hf (half_pos he)] with n hn
  intro x hx hl
  have hm : Mild K S k x := .bd hx (Scale.const_m _)
  have hd (i : ℕ) : Tiny K S 0 (A^[i] x) ∧ Tiny K S k (B^[i] x - A^[i] x) := by
    induction i with
    | zero => exact ⟨hl, Tiny.zero.congr (Ev.all (sub_self x).symm)⟩
    | succ i ih =>
      have ha := (h.op.iterate i).mild hm
      have step := hp _ ha ih.1
      refine ⟨step.1.congr (Ev.all (iterate_succ_apply' ..).symm),
        ((hb.tiny ih.2).add step.2).congr ?_⟩
      evt [hb.ev, ((hb.iterate i).mild hm).has, ha.has] with hb h1 h2
      rw [hb.choose_spec.sub h1 h2, sub_add_sub_cancel, iterate_succ_apply', iterate_succ_apply']
  evt [(hd n).2.small (half_pos he), hn x hx hl] with h g
  simpa only [sub_add_cancel, add_halves] using h.add g

theorem smul (h : Contract K S k A) {z : ℋ ℂ} (hz : Ev (‖z‖ ≤ 1)) :
    Contract K S k (fun x => z • A x) := by
  refine ⟨h.level, ?_, ?_⟩
  · obtain ⟨_, m, g⟩ := h.op
    refine ⟨_, ((Scale.const_m _).mono_norm hz).norm.mul m, g.mono fun g => g.smul_op z⟩
  intro ε he
  filter_upwards [h.hf he] with n hn
  intro x hx hl
  evt [hn x hx hl, h.op.ev, hx, hz] with hn ho hx hz
  obtain ⟨_, ho⟩ := ho
  have aux (i : ℕ) : S.Has k (A^[i] x) ∧
      (fun x => z • A x)^[i] x = z^i • A^[i] x := by
    induction i with
    | zero => exact ⟨hx.has, by rw [pow_zero, one_smul]; rfl⟩
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih.2, ho.smul _ ih.1, smul_smul, pow_succ']
      exact ⟨ho.has ih.1, rfl⟩
  rw [(aux n).2]
  refine (hn.smul _).mono ?_
  rw [norm_pow]
  exact mul_le_of_le_one_left he.le (pow_le_one₀ (_root_.norm_nonneg _) hz)

/-- Use the high-pass estimate and compact embedding
to have quasi-compactness at radius 1. -/
theorem fredholm [S.Solid] (h : Contract K S k A) (hp : S.Proper) :
    Ev (∀ L : S.Space k →L[ℂ] S.Space k, (∀ x, (L x).val = A x.val) →
      Fredholm (1 - L) 0) := by
  obtain ⟨n, ⟨b, _, hb⟩, hn⟩ := ((h.high_pass (show (0:ℝ)<1/2 by norm_num)).and
    (eventually_gt_atTop 0)).exists
  evt [hb]
  intro L hL
  have hk : (k : ℝ) < k + 1 := lt_add_one _
  let Q := (S.incl hk.le).comp (S.solid_op_cut_up (zero_le_one.trans hb.1) hk.le).clm
  suffices h : QuasiCompact L 1 by simpa using h.fredholm (z := 1) (by simp)
  refine ⟨one_pos, n, (L^n).comp Q, hn, ?_, ?_⟩
  · exact ((hp.compact_incl hk).comp_clm _).clm_comp _
  · rw [one_pow]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ) ≤ 1/2)
      ?_) (by norm_num)
    intro x
    change ‖(L^n) x - (L^n) (Q x)‖ ≤ _
    have hl : Semiconj Space.val L A := hL
    rw [← map_sub, FunLike.coe_pow_eq_iterate, Space.norm_def, hl.iterate_right]
    exact hb.2.norm_le x.property

end Contract

/-! ## Bundling

We use the raw scale for estimates. We bundle when we want actual normed
spaces, especially for Fréchet calculus. `Leaf` is a short name with its
instances to streamline the real arguments. It's the real space at
an integer level, kept here as a separate type for performance.
-/

def Leaf (S : HScale E) (k : ℕ) : Type := (S.reality k).real

namespace Leaf

instance : NormedAddCommGroup (Leaf S k) := inferInstanceAs (NormedAddCommGroup (S.reality k).real)
instance : NormedSpace ℝ (Leaf S k) := inferInstanceAs (NormedSpace ℝ (S.reality k).real)
instance : CompleteSpace (Leaf S k) := inferInstanceAs (CompleteSpace (S.reality k).real)

def inc : Leaf S k →L[ℝ] S.Space k := (S.reality k).real.subtypeL

variable (u : Leaf S k)

def val := (inc u).val

theorem has : S.Has k u.val := (inc u).property

theorem real : S.bar u.val = u.val :=
  congrArg Space.val ((S.reality k).mem_real.mp u.2)

@[ext] theorem ext {u v : Leaf S k} (h : u.val = v.val) : u = v :=
  Subtype.ext (Space.ext h)

theorem zero : (0 : Leaf S k).val = 0 := rfl
theorem add (v) : (u+v).val = u.val + v.val := rfl
theorem sub (v) : (u-v).val = u.val - v.val := rfl

def re : S.Space k →L[ℝ] Leaf S k := (S.reality k).re

def im : S.Space k →L[ℝ] Leaf S k := (S.reality k).im

theorem re_inc : re (inc u) = u := (S.reality k).re_coe u

def lower (le : j ≤ k) : Leaf S k →L[ℝ] Leaf S j :=
  (S.reality _).restrict _ (S.incl (Nat.cast_le.mpr le)) (fun _ => Space.ext rfl)

theorem lower_val (le : j ≤ k) : (lower le u).val = u.val := rfl

theorem compact_lower (hp : S.Proper) (lt : j < k) :
    IsCompactOperator (lower lt.le : Leaf S k →L[ℝ] Leaf S j) := by
  have eq : (lower lt.le : Leaf S k →L[ℝ] Leaf S j) =
      re.comp (((S.incl (Nat.cast_lt.mpr lt).le).restrictScalars ℝ).comp inc) :=
    ContinuousLinearMap.ext fun _ => (re_inc _).symm
  rw [eq]
  exact ((hp.compact_incl (Nat.cast_lt.mpr lt)).comp_clm inc).clm_comp re

theorem split (v : S.Space k) : (re v).val + Complex.I • (im v).val = v.val :=
  congrArg Space.val ((S.reality _).re_add_I_im v)

def pack (S : HScale E) (k : ℕ) (x : E) : Leaf S k := re (S.pack k x)

theorem pack_val {x : E} (hx : S.Has k x) (hr : S.bar x = x) :
    (pack S k x).val = x := by
  let v : Leaf S k := ⟨⟨_, hx⟩, Space.ext hr⟩
  have h : S.pack k x = inc v := Space.ext hx.pack_val
  rw [pack, h, re_inc]; rfl

theorem pack_self : pack S k u.val = u := ext (pack_val u.has u.real)

end Leaf

open Leaf

theorem mild_space {u : ℋ (S.Space k)} : Mild K S k u.val ↔ K.Modt u :=
  ⟨fun h => h.norm.mono_norm (Ev.all le_rfl), fun h => ⟨Ev.all u.property, h.norm⟩⟩

theorem tiny_space {u : ℋ (S.Space k)} : Tiny K S k u.val ↔ K.Negl u :=
  ⟨fun h => h.norm.mono_norm (Ev.all le_rfl), fun h => ⟨Ev.all u.property, h.norm⟩⟩

theorem mild_leaf {u : ℋ (Leaf S k)} : Mild K S k u.val ↔ K.Modt u :=
  mild_space (u := inc u)

theorem tiny_leaf {u : ℋ (Leaf S k)} : Tiny K S k u.val ↔ K.Negl u :=
  tiny_space (u := inc u)

theorem Mild.pack (h : Mild K S k x) (hr : Ev (S.bar x = x)) :
    K.Modt (Leaf.pack S k x) :=
  mild_leaf.mp (h.congr (h.has.mp (hr.mono fun r h => (pack_val h r).symm)))

theorem Tiny.pack (h : Tiny K S k x) (hr : Ev (S.bar x = x)) :
    K.Negl (Leaf.pack S k x) :=
  tiny_leaf.mp (h.congr (h.has.mp (hr.mono fun r h => (pack_val h r).symm)))

def RealOp (S : HScale E) (k : ℕ) (A : E → E) :=
  ∀ x, S.Has k x → A (S.bar x) = S.bar (A x)

def realOp (S : HScale E) (k : ℕ) (A : E → E) : Leaf S k →L[ℝ] Leaf S k :=
  Classical.epsilon fun L => ∀ x, (L x).val = A x.val

theorem RealOp.val {A : E → E} {m} (h : RealOp S k A) (g : S.Op k S k A m) :
    ∀ x, (realOp S k A x).val = A x.val :=
  Classical.epsilon_spec (show ∃ L : Leaf S k →L[ℝ] Leaf S k,
    ∀ x, (L x).val = A x.val from ⟨(S.reality _).restrict (S.reality _) g.clm
      (fun x => Space.ext (h _ x.property)), fun _ => rfl⟩)

theorem Contract.real_fredholm [S.Solid] {A : ℋ (E → E)}
    (h : Contract K S k A) (hp : S.Proper) (hr : Ev (RealOp S k A)) :
    Ev (Fredholm (1 - realOp S k A) 0) := by
  evt [h.fredholm hp, h.op.ev, hr] with hf ho hr
  obtain ⟨_, g⟩ := ho
  exact (S.reality k).fredholm_real (S.reality k) (1 - g.clm)
    (fun x => Space.ext (congrArg (x.val.val - ·) (hr.val g x))) (hf _ g.clm_val)

/-! ## Moderate inversion -/

section Inversion
open ContinuousLinearMap

/-- Invertible with moderate inverse. -/
def Strong (K : Scale) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℋ (F →L[ℝ] F)) :=
  Ev (IsUnit L) ∧ K.Modt (Ring.inverse L)

namespace Strong

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : ℋ (F →L[ℝ] F)}

theorem left (h : Strong K L) :
    Ev (LeftInverse (fun x => (Ring.inverse L) x) L) :=
  h.1.mono fun h => DFunLike.congr_fun (Ring.inverse_mul_cancel _ h)

theorem right (h : Strong K L) :
    Ev (RightInverse (fun x => (Ring.inverse L) x) L) :=
  h.1.mono fun h => DFunLike.congr_fun (Ring.mul_inverse_cancel _ h)

private theorem lift {L : F →L[ℝ] F} {m : ℝ}
    (h : ∀ x, ‖x‖ = 1 → m ≤ ‖L x‖) (x : F) : m * ‖x‖ ≤ ‖L x‖ := by
  rcases eq_or_ne x 0 with rfl|hne
  · simp
  have hx := norm_pos_iff.mpr hne
  have hh : ‖‖x‖⁻¹ • x‖ = 1 := by vprice only [hx]
  vprice only [hx, h _ hh]

private theorem uniform [CompleteSpace F] {L : F →L[ℝ] F} {m : ℝ}
    (hf : Fredholm L 0) (hm : 0 < m)
    (h : ∀ x, ‖x‖ = 1 → m ≤ ‖L x‖) : IsUnit L ∧ ‖Ring.inverse L‖ ≤ m⁻¹ := by
  have hi : Injective L := by
    intro x y he
    vprice only [he, lift h (x-y), hm]
  have hu := isUnit_iff_bijective.mpr ⟨hi, hf.injective_iff_surjective.mp hi⟩
  refine ⟨hu, (Ring.inverse L).opNorm_le_bound (by positivity) fun x => ?_⟩
  rw [← mul_le_mul_iff_right₀ hm, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  have he : L ((Ring.inverse L) x) = x := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) x
  exact (lift h _).trans_eq (congrArg Norm.norm he)

/-- Moderate inversion test via negligible classes. -/
theorem test [CompleteSpace F] (hf : Ev (Fredholm L 0))
    (h : ∀ x : ℋ F, K.Modt x → K.Negl (L x) → K.Negl x) :
    Strong K L := by
  -- Uniform lower bound on the sphere by overspill in `m`.
  obtain ⟨b, hb⟩ := Scale.monad_overspill (K := K) (x := 0)
    (p := fun m => ∀ x, ‖x‖ = 1 → ¬ ‖L x‖ < m) (by
      intro m hm
      refine Ev.forall_dep.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
      refine Ev.imp_iff.mpr fun he => ?_
      have hz := h x ((Scale.const_m _).mono_norm (hx.mono fun h => h.le))
        ((Scale.negl_sub_origin.mp hm).mono_norm (he.mono fun h => h.le))
      evt [hx, hz.norm.cv.eventually (gt_mem_nhds one_pos)] with hx hz
      exact hz.ne hx)
  have hh : Ev (IsUnit L ∧ ‖Ring.inverse L‖ ≤ (K.val ^ b)⁻¹) := by
    evt [hb, hf]
    have hpos := Real.rpow_pos_of_pos K.pos b
    simp only [not_lt] at hb
    exact uniform hf hpos (hb _ (by simp [Metric.mem_closedBall, abs_of_pos hpos]))
  exact ⟨hh.mono And.left, (K.pow_mag b).inv.bd.modt.mono_norm (hh.mono And.right)⟩

end Strong
end Inversion

end

/-! ## The slab theory -/

open Set Function Filter Topology
open Source (Config)
variable {c : Config}

namespace Venue
variable {K : Scale} {s : Stage} {p : ℋ (Play c)} {m : Bool} {B : Set (X 3)}

/-- The zero-based game. -/
theorem game (h : Venue K s p m) (hB : Box B)
    {l : ℕ} (hl : c.r+501 ≤ l ∧ l ≤ forceReg c) (f : Bool) :
    Game.Valid ⟨s, B, l, m, f⟩ K p 0 :=
  ⟨h, hB, hl, Ev.all ⟨le_rfl, h.valid.pos.le⟩, fun _ => Ev.all rfl⟩

/-- Full setting: coupled, full force regularity. -/
theorem fullGame [c.Ready] (h : Venue K s p m) (hB : Box B) :
    Game.Valid ⟨s, B, forceReg c, m, false⟩ K p 0 :=
  h.game hB (by costs c []) false

end Venue

set_option backward.isDefEq.respectTransparency.types false in
instance levelSolid (c : Config) : (level c).Solid := by
  unfold level deskScale Wave.Y
  infer_instance

/-- Real state leaf. -/
abbrev Board (c : Config) (k : ℕ) := Leaf (level c) k

-- Performance: shortcuts to avoid repeated unification on large
-- instance parameters of Leaf.

namespace BoardMemo
variable {k : ℕ}
@[reducible] scoped instance (priority := 3000) :
    NormedAddCommGroup (Board c k) := inferInstance
@[reducible] scoped instance (priority := 3000) :
    NormedSpace ℝ (Board c k) := inferInstance
end BoardMemo
open scoped BoardMemo

namespace Game
variable (g : Game c)

/-- Entry spaces at various levels. -/
abbrev Entry (k : ℕ) := Drive c g.B g.h × Board c k

def lower {j k : ℕ} (le : j ≤ k) : g.Entry k →L[ℝ] g.Entry j :=
  (ContinuousLinearMap.id _ _).prodMap (Leaf.lower le)

theorem lower_val {j k : ℕ} (le : j ≤ k) (d : g.Entry k) :
    (g.lower le d).2.val = d.2.val := Leaf.lower_val d.2 le

/-- Drive and seam increments. -/
abbrev In := g.Entry (base c)

/-- Nearby play matching the input increments. In the free case we require
the anchor itself. -/
structure Hit (K : Scale) (p : ℋ (Play c)) (a : ℋ ℝ)
    (q : ℋ (Play c)) {k : ℕ} (d : ℋ (g.Entry k)) : Prop extends Guest K p g.move q where
  compat : g.free = true → Ev (q = p)
  feed_eq : Ev (q.feed = p.feed + d.1.send g.move)
  state : Ev (d.2.val = q.state a - p.state a)
  small : K.Negl d

/-- Levels at which we will view the evolution as a smooth map
(input state level k, output state level j, record order r). -/
structure View (k j r : ℕ) : Prop where
  input : c.r+1 ≤ k
  output : 10 ≤ j
  room : j ≤ roof c g.h
  gap : j+18 ≤ k
  order : c.W ≤ r
  limit : r ≤ 4*c.W

variable {k j r : ℕ}

theorem View.enter {g : Game c} (v : g.View k j r) : base c ≤ k := by
  unfold base; have := v.input; omega

theorem View.le {g : Game c} (v : g.View k j r) : j ≤ k := by
  have := v.gap; omega

/-- Data resulting from solutions of the IVP: low path, affine
propagation data for computing the state at each time. -/
structure IVP (a : ℝ) where
  record (r : ℕ) : g.In → Record c ℝ g.s (g.I a) r
  prop : ℝ → g.In → State c → State c
  bias : ℝ → g.In → Board c (roof c g.h)

namespace IVP
variable {g} {a : ℝ} (F : g.IVP a)

/-- State change at time t, as a function of input increments. -/
def predict (t : ℝ) (d : g.In) :=
  F.prop t d d.2.val + (F.bias t d).val

/-- Propagator at one level. -/
def roll (t : ℝ) (k : ℕ) (d : g.In) : Board c k →L[ℝ] Board c k :=
  realOp _ k (F.prop t d)

/-- Bundled output: state change at t, and path record. -/
def display (v : g.View k j r) (t : ℝ) (d : g.Entry k) :
    Board c j × Record c ℝ g.s (g.I a) r :=
  let z := g.lower v.enter d
  (Leaf.lower v.le (F.roll t k z d.2) + Leaf.lower v.room (F.bias t z),
   F.record r z)

abbrev push (v : g.View k j r) (t : ℝ) (d : g.Entry k) :=
  fderiv ℝ (F.display v t) d

/-- Smoothing part of the state differential at zero. -/
abbrev slope (t : ℝ) := fderiv ℝ (F.bias t) 0

end IVP

/-- Periodic gluing result supplied *after* the basic linear theory:
passed to one clause of the interface to keep dependencies simple. -/
def Glue (c : Config) : Prop :=
  ∀ p : Play c, p.Sol p.block → p.Valid → p.Settings → p.feed.Good c →
    p.Reg p.block (5*c.W) p.path → Cyl.Periodic p.force p.L →
    Snap.Agree (p.slice 0) (p.snap 0) (p.snap p.L) →
    ∃ x : Run c ℝ,
      let q := p.withVars p.feed x
      p.Same p.block p.path x ∧ q.Periodic ∧ q.Sol univ ∧ q.Reg univ (4*c.W) x

structure Regular (K : Scale) (p : ℋ (Play c)) (a : ℋ ℝ) (F : ℋ (g.IVP a)) : Prop
    extends g.Valid K p a where
  record {r : ℕ} (hr : r ≤ 4*c.W) : K.PolyAt 14 (F.record r) 0
  bias {t : ℋ ℝ} (ht : Ev (t ∈ g.I a)) : K.PolyAt 14 (F.bias t) 0
  prop {t : ℋ ℝ} (ht : Ev (t ∈ g.I a)) {d : ℋ g.In} (hd : K.Negl d)
      {k : ℕ} (hk : 10 ≤ k) :
    MildOp K (level c) k (F.prop t d) ∧ Ev (RealOp (level c) k (F.prop t d))
  contract (ha : Ev (a = 0)) {d : ℋ g.In} (hd : K.Negl d) {k : ℕ} (hk : k ∈ testLevels c) :
    Contract K (level c) k (F.prop g.s.L d)
  packed {t : ℋ ℝ} (ht : Ev (t ∈ g.I a)) {j k : ℕ} (hj : 10 ≤ j) (le : j+18 ≤ k)
      (x : ℋ (Board c k)) (hx : K.Modt x) :
    K.PolyAt 15 (fun d => Leaf.pack (level c) j (F.prop t d x.val)) 0

/-- Differential realizes genuine linearized solutions through q. -/
def IVP.Tangent {g : Game c} {a : ℝ} (F : g.IVP a) (v : g.View k j r) (d : g.Entry k) (q : Play c) :=
  ∀ w : g.Entry k, let u := w.1.send g.move; ∃ x : Run c ℝ,
    q.LinWith g.free (g.I a) u x ∧
    q.Reg (g.I a) (5*c.W) x ∧
    Snap.Agree (g.s.slice a) (q.linSnap u x a).ofReal w.2.val.decode ∧
    ∀ t ∈ g.I a, let out := F.push v t d w
      g.s.Holds j t (q.linSnap u x t).ofReal out.1.val ∧
      q.linTrace g.s (g.I a) r x = out.2

/-- Successful slab model: estimates, capture, tangency and closure. -/
structure Model (K : Scale) (p : ℋ (Play c)) (a : ℋ ℝ) (F : ℋ (g.IVP a))
    : Prop extends g.Regular K p a F where

  capture {q : ℋ (Play c)} {d : ℋ g.In} (h : g.Hit K p a q d)
      {r : ℕ} (hr : r ≤ 4*c.W) :
    Ev (F.record r d = q.trace g.s (g.I a) r ∧
      ∀ t ∈ g.I a, F.predict t d = q.state t - p.state t)

  tangent {q : ℋ (Play c)} {k j r : ℕ} (v : g.View k j r)
      {d : ℋ (g.Entry k)} (h : g.Hit K p a q d) :
    Ev (F.Tangent v d q)

  close (glue : Glue c) (hc : g.free = false) (hf : g.h = forceReg c)
      {d : ℋ g.In} (hd : K.Negl d)
      (hw : Ev (d.2.val.Has (c.r+1)))
      (he : Ev (Cyl.Periodic (d.1.send g.move).force g.s.L))
      (hfix : Ev (F.predict g.s.L d = d.2.val)) :
    ∃ q, g.Hit K p a q d

end Game

open Scale

theorem deriv_through
    {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {D : V →L[ℝ] W} (df : HasFDerivAt f D 0) (L : U →L[ℝ] V) :
    HasFDerivAt (fun x => f (L x)) (D ∘L L) 0 :=
  (show HasFDerivAt f D (L 0) from L.map_zero.symm ▸ df).comp _ L.hasFDerivAt

namespace Game
variable {K : Scale} {p : ℋ (Play c)}
variable {g : Game c} {a t : ℋ ℝ} {F : ℋ (g.IVP a)}
variable {k j r : ℕ}

theorem Valid.low [c.Ready] (h : g.Valid K p a) (hk : c.r+1 ≤ k) :
    g.View k 10 (4*c.W) :=
  ⟨hk, le_rfl, by costs c [h.budget], by costs c [hk], by omega, le_rfl⟩

theorem Valid.last (h : g.Valid K p a) (ha : Ev (a = 0)) : Ev (g.s.L ∈ g.I a) :=
  ha.mono fun ha => ⟨ha ▸ h.valid.pos.le, by rw [ha, zero_add]⟩

theorem Valid.refl (h : g.Valid K p a) : g.Hit K p a p (k := k) 0 := by
  refine ⟨h.toVenue.refl, fun _ => Ev.all rfl, ?_, Ev.all (sub_self _).symm, .zero⟩
  evt []
  rw [Prod.fst_zero, Drive.zero, add_zero]

theorem Hit.lower {q : ℋ (Play c)} {d : ℋ (g.Entry k)}
    (hit : g.Hit K p a q d) (le : j ≤ k) :
    g.Hit K p a q (g.lower le d) :=
  ⟨hit.toGuest, hit.compat, hit.feed_eq,
   hit.state.mono ((g.lower_val le d).trans ·), hit.small.fixL _⟩

namespace Regular

variable {d : ℋ g.In}
    (h : g.Regular K p a F) (ht : Ev (t ∈ g.I a))

include h ht

theorem roll_val (hd : K.Negl d) (hk : 10 ≤ k) :
    Ev (∀ x, (F.roll t k d x).val = F.prop t d x.val) := by
  obtain ⟨hm, hr⟩ := h.prop ht hd hk
  evt [hm.ev, hr] with hm hr
  exact hr.val hm.choose_spec

theorem roll_test (hj : 10 ≤ j) (le : j+18 ≤ k)
    {x : ℋ (Board c k)} (hx : K.Modt x) :
    K.PolyAt 15 (fun d => Leaf.lower (by omega : j ≤ k) (F.roll t k d x)) 0 := by
  refine (h.packed ht hj le x hx).congr fun d hd => ?_
  evt [h.roll_val ht (negl_sub_origin.mp hd) (by omega : 10 ≤ k)] with he
  rw [← he x, ← Leaf.lower_val _ (by omega : j ≤ k), Leaf.pack_self]

theorem roll (hj : 10 ≤ j) (le : j+18 ≤ k) :
    K.PolyAt 14 (fun d => (Leaf.lower (by omega : j ≤ k)).comp (F.roll t k d)) 0 :=
  poly_op fun _ hx => h.roll_test ht hj le ((const_m _).mono_norm hx)

theorem slope : K.Modt (F.slope t) := ((h.bias ht).has (by decide)).2

variable (v : g.View k j r)

theorem display_val {d : ℋ (g.Entry k)} (hd : K.Negl d) :
    Ev ((F.display v t d).1.val = F.predict t (g.lower v.enter d)) := by
  evt [h.roll_val ht (hd.fixL (g.lower v.enter)) (v.output.trans v.le)] with hr
  simp only [IVP.display, IVP.predict, Leaf.add, Leaf.lower_val, hr, lower_val]

theorem display : K.PolyAt 14 (F.display v t) 0 :=
  let L := g.lower v.enter
  let a := PolyAt.id (x := (0 : ℋ (g.Entry k))) (n := 14) (K := K) Modt.zero
  let e := (h.roll ht v.output v.gap).preL_zero L
  let b := ((h.bias ht).preL_zero L).fixL (Leaf.lower v.room)
  ((e.clm_apply a.snd).add b).prodMk ((h.record v.limit).preL_zero L)

/-- At zero there is no contribution from differentiating the propagator. -/
theorem center :
    Ev (∀ w, (F.push v t 0 w).1.val =
      F.prop t 0 w.2.val + (F.slope t (g.lower v.enter w)).val) := by
  let L := g.lower v.enter
  evt [((h.roll ht v.output v.gap).has (by decide)).1, ((h.bias ht).has (by decide)).1,
    ((h.display ht v).has (by decide)).1, h.roll_val ht Negl.zero (v.output.trans v.le)]
    with de db d he
  have de := (deriv_through de L).clm_apply hasFDerivAt_snd
  simp only [Prod.snd_zero, ContinuousLinearMap.map_zero, add_zero] at de
  have db := (Leaf.lower v.room).hasFDerivAt.comp _ (deriv_through db L)
  intro w
  have e : (F.push v t 0 w).1 =
      Leaf.lower v.le (F.roll t k 0 w.2) + Leaf.lower v.room (F.slope t (L w)) := by
    simpa only [add_apply, ContinuousLinearMap.comp_apply] using!
      DFunLike.congr_fun (d.fst.unique (de.add db)) w
  rw [e, Leaf.add, Leaf.lower_val, Leaf.lower_val, he]

end Regular
end Game

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
