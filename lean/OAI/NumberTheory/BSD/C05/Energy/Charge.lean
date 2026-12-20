module
public import OAI.NumberTheory.BSD.C05.Energy.Optimize
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Charge stability

Adding a PSD matrix charge at a regular flag preserves EI (with the
prescribed price correction), assuming Closed. For simple regular
charge one doesn't need Closed.

The charged comparisons transfer to ones in the original system,
with matching mixed tax payment on probes. For Basic, the probe
criterion asks also for a probe against a general test Y. In this
case we split off from Y a probe capturing its interaction with the
first probe, to match the payment and apply EI with enlarged test.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints

namespace Paint
open scoped Matrix

variable (P : Paint)

/-- Split off a probe capturing a specified value of the quadratic form. -/
lemma exists_probe_saturating {Y : P.Swatch} (hY : 0 ≤ Y)
    (i : P.I) (z : P.axis i → ℝ) :
    ∃ y, P.probe i y ≤ Y ∧ P.probe i z ⬝ₘ Y = P.probe i z ⬝ₘ P.probe i y := by
  let d := P.probe i z ⬝ₘ Y
  have hd : 0 ≤ d := P.nonneg_iff_probe.mp hY i z
  rcases hd.eq_or_lt with h|h
  · refine ⟨0, ?_⟩
    simpa only [probe_zero, dot_zero_right] using And.intro hY h.symm
  let v := (Y i).mat *ᵥ z
  obtain ⟨y,e⟩ := P.exists_probe_smul i v (inv_nonneg.mpr hd)
  have formula (w) :
      P.probe i w ⬝ₘ P.probe i y = d⁻¹ * (P.mix i w z ⬝ₘ Y)^2 := by
    rw [e, dot_smul_right, ← mix_self P i w, mix_dot, probe_self,
      Herm.mat_outer, star_trivial, Matrix.vecMulVec_mulVec, dotProduct_smul,
      dotProduct_comm v, mix_dot, sq]
    rfl
  refine ⟨y, P.le_iff_probe.mpr ?_, ?_⟩
  · intro j w
    by_cases hj : j = i
    · subst j
      rw [formula, inv_mul_le_iff₀ h, mul_comm]
      exact P.mix_dot_sq_le hY i w z
    · exact le_trans (by simp [probe_dot, hj, Herm.quad_eq]) (P.nonneg_iff_probe.mp hY j w)
  · rw [formula, mix_self, sq, inv_mul_cancel_left₀ h.ne']

lemma spark_probe_left (n m : P.Swatch) (i : P.I) (x : P.axis i → ℝ) (Y : P.Swatch) :
    P.spark n m (P.probe i x) Y =
      P.k i * (P.mix i ((n i).mat *ᵥ x) ((m i).mat *ᵥ x) ⬝ₘ Y) := by
  rw [spark_apply, Finset.sum_eq_single i]
  · rw [probe_self, Herm.mat_outer, star_trivial, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.mulVec_transpose, (n i).transpose_mat, Matrix.vecMulVec_mul,
      Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, mix_dot]
  · intro j _ h
    simp [h]
  · simp

/-- Probe capturing the price interaction. -/
lemma exists_probe_spark {Y : P.Swatch} (hY : 0 ≤ Y)
    (i : P.I) (x : P.axis i → ℝ) (m : P.Swatch) :
    ∃ y, P.probe i y ≤ Y ∧ ∀ n : P.Swatch,
      P.spark n m (P.probe i x) Y = P.spark n m (P.probe i x) (P.probe i y) := by
  obtain ⟨y,hy,h⟩ := P.exists_probe_saturating hY i ((m i).mat *ᵥ x)
  refine ⟨y, hy, fun n => ?_⟩
  rw [← sub_eq_zero, ← Biform.sub_right, spark_probe_left]
  apply mul_eq_zero_of_right
  apply sq_eq_zero_iff.mp
  refine le_antisymm ((P.mix_dot_sq_le (sub_nonneg.mpr hy) i _ _).trans ?_) (sq_nonneg _)
  rw [dot_sub_right, dot_sub_right, h, sub_self, mul_zero]

end Paint

open HeckeWeil.AR

variable {P : Paint} {L : Type*} [RankLat L] {q r u : Request P L}
  {i : P.I} {x y : P.axis i → ℝ}

/-! ## Transporting requests -/

namespace Request

variable (F : ShaFiniteness.F L) (m : P.Swatch)

/-- Add the charge at F of weight given by testing m. -/
def garnish (q : Request P L) : Request P L := q + atom F (q.1 ⬝ₘ m)

@[simp] lemma garnish_fst (q : Request P L) : (q.garnish F m).1 = q.1 := add_zero _

lemma garnish_add (q r : Request P L) :
    (q+r).garnish F m = q.garnish F m + r.garnish F m := by
  rw [garnish, Prod.fst_add, Paint.dot_add_left, atom_add]
  exact add_add_add_comm ..

lemma tally_garnish (q : Request P L) (f : ShaFiniteness.F L → ℝ) :
    (q.garnish F m).tally f = q.tally f + (q.1 ⬝ₘ m) * f F := by
  rw [garnish, add_tally, atom_tally]

variable {m}

lemma garnish_nonneg (hm : 0 ≤ m) (hq : 0 ≤ q) : 0 ≤ q.garnish F m :=
  add_nonneg hq (atom_nonneg F (P.dot_nonneg hq.1 hm))

lemma Joint.garnish {p : ShaFiniteness.F L → Prop} (j : q.Joint p r u)
    {F} (hF : p F) (hm : 0 ≤ m)
    (hx : P.probe i x ≤ q.1) (hy : P.probe i y ≤ r.1) (ez : u.1 = P.mix i x y) :
    (q.garnish F m).Joint p (r.garnish F m) (u.garnish F m) := by
  refine j.add (joint_atom hF (P.dot_nonneg j.left.nonneg.1 hm)
    (P.dot_nonneg j.right.nonneg.1 hm) ?_)
  rw [ez]
  refine (P.mix_dot_sq_le hm i x y).trans (mul_le_mul (P.dot_mono_left hx hm)
    (P.dot_mono_left hy hm) (P.dot_nonneg (P.probe_nonneg i y) hm)
    (P.dot_nonneg j.left.nonneg.1 hm))

end Request

namespace MatrixDegree

/-! ## The charged degree -/

variable (D : MatrixDegree P L) (F : ShaFiniteness.F L) {m : P.Swatch} (hm : 0 ≤ m)

/-- Add a matrix charge. -/
def charge (hm : 0 ≤ m) : MatrixDegree P L :=
  D.addRegular (fun x => pair (ShaFiniteness.indic x) F • m)
    (by rw [ShaFiniteness.indic, ind_bot, pair_zero_left, zero_smul])
    (fun x y => by
      rw [← add_smul, ← add_smul]
      apply P.smul_mono_left _ hm
      unfold ShaFiniteness.indic
      rw [ind_inf, ind_sup]
      exact pair_supermod ..)
    ⟨(Real.sqrt (total L) * size F) • m, fun x =>
      P.smul_mono_left ((pair_le ..).trans (mul_le_mul_of_nonneg_right
        (Real.le_sqrt_of_sq_le (by rw [ShaFiniteness.indic, size_sq_ind]; exact len_le_total x))
        (size_nonneg F))) hm⟩

@[simp] lemma reg_charge : (D.charge F hm).reg = D.reg := rfl

lemma d_charge {x} (hx : D.reg x) :
    (D.charge F hm).d x = D.d x + pair (ShaFiniteness.indic x) F • m :=
  D.d_addRegular hx

lemma Closed.charge {D : MatrixDegree P L} (h : D.Closed) : (D.charge F hm).Closed := by
  have h0 : Continuous (fun x : L => (ShaFiniteness.indic x, F)) :=
    (continuous_ind (X := ShaFiniteness.F L)).prodMk continuous_const
  have hc := continuous_pair.comp h0
  change Continuous (fun x : L => pair (ShaFiniteness.indic x) F) at hc
  exact h.addRegular (hc.smul continuous_const)

variable {G : ShaFiniteness.F L}

@[simp] lemma simple_charge : (D.charge F hm).Simple G ↔ D.Simple G := by
  rw [simple_iff, simple_iff, reg_charge]

open MeasureTheory Filter

private lemma layer_charge (hx : ∀ᵐ t, D.reg (cut G t)) :
    (D.charge F hm).layer G =ᵐ[volume] fun t =>
      D.layer G t + HeckeWeil.AR.layer (fun x => pair (ind x) F) G t • m := by
  filter_upwards [hx] with t ht
  rw [layer, D.d_charge F hm ht, D.d_charge F hm D.reg_top, layer, HeckeWeil.AR.layer]
  split
  · rw [add_sub_add_comm, sub_smul]
  · simp [ShaFiniteness.indic]

@[simp] lemma regular_charge : (D.charge F hm).Regular G ↔ D.Regular G := by
  have hi0 : Integrable (HeckeWeil.AR.layer (fun x => pair (ind x) F) G) := integrable_layer_pair G F
  have hi := hi0.smul_const m
  constructor
  · intro h
    refine ⟨h.reg, ?_⟩
    have hg := (h.int.congr (D.layer_charge F hm h.reg)).sub hi
    simpa only [add_sub_cancel_right, Pi.sub_def] using hg
  · intro h
    exact ⟨h.reg, (h.int.add hi).congr (D.layer_charge F hm h.reg).symm⟩

lemma spread_charge (h : D.Regular G) :
    (D.charge F hm).spread G = D.spread G + pair G F • m := by
  rw [spread, spread, integral_congr_ae (D.layer_charge F hm h.reg),
    integral_add h.int ((integrable_layer_pair G F).smul_const m),
    integral_smul_const, integral_layer_pair]

lemma eval_charge (q : Request P L) (h : D.Regular G) :
    (D.charge F hm).eval q G = D.eval (q.garnish F m) G := by
  rw [Request.garnish, eval_add, eval_atom, eval, eval, D.spread_charge F hm h,
    Paint.dot_add_right, Paint.dot_smul_right, pair_comm F, mul_comm, add_right_comm]

lemma channel_charge (hq : 0 ≤ q) :
    (D.charge F hm).channel q = D.channel (q.garnish F m) := by
  refine Degree.ext _ _ (fun _ => .rfl) fun x hx => ?_
  rw [(D.charge F hm).d_channel hq hx, D.d_channel (Request.garnish_nonneg F hm hq) hx,
    Request.garnish_fst, D.d_charge F hm hx, Paint.dot_add_right, Paint.dot_smul_right,
    Request.garnish, Request.add_toll, Request.atom_toll, pair_comm F,
    mul_comm, add_right_comm, add_assoc]

lemma Finite.charge {D : MatrixDegree P L} (h : D.Finite) : (D.charge F hm).Finite := by
  intro X hX
  rw [← channel_bare, D.channel_charge F hm (bare_nonneg hX)]
  exact (h.ok (Request.garnish_nonneg F hm (bare_nonneg hX))).finite

lemma energy_charge (hq : 0 ≤ q) :
    (D.charge F hm).energy q = D.energy (q.garnish F m) := by
  rw [energy, energy, D.channel_charge F hm hq]

lemma opt_charge (hq : 0 ≤ q) :
    (D.charge F hm).opt q = D.opt (q.garnish F m) := by
  rw [opt, opt, D.channel_charge F hm hq]

/-! ## Pay transfer -/

/-- Euler correction when charging. -/
def chargeFee (m : P.Swatch) : P.Euler :=
  P.twin m (D.spread F) + P.twin (D.spread F) m + size F ^ 2 • P.price m

lemma chargeFee_symm (m X Y : P.Swatch) :
    D.chargeFee F m X Y = D.chargeFee F m Y X := by
  simp only [chargeFee, Biform.add_apply, Biform.smul_apply]
  rw [P.price_symm, P.twin_comm, P.twin_comm _ m X, add_comm (P.twin _ m Y X)]

-- Equivalent raw correction before removing sparks.
private def rawFee (m X Y : P.Swatch) : ℝ :=
  (X ⬝ₘ m) * (Y ⬝ₘ D.spread F) + (X ⬝ₘ D.spread F) * (Y ⬝ₘ m) +
    size F ^ 2 * (X ⬝ₘ m) * (Y ⬝ₘ m)

private lemma raw_transfer
    (hq : ∀ G ∈ q.2.support, D.Regular G) (hr : ∀ G ∈ r.2.support, D.Regular G) :
    D.pay 0 (q.garnish F m) (r.garnish F m) =
      (D.charge F hm).pay 0 q r + rawFee D F m q.1 r.1 := by
  have h : r.tally (fun G => q.1 ⬝ₘ (D.charge F hm).spread G) =
      r.tally (fun G => q.1 ⬝ₘ D.spread G) + (q.1 ⬝ₘ m) * r.toll F := by
    rw [Request.toll, ← Request.tally_mul, ← Request.tally_add]
    refine Request.tally_congr (fun G hG => ?_)
    rw [D.spread_charge F hm (hr G hG), Paint.dot_add_right, Paint.dot_smul_right, mul_comm]
  have h' : q.tally ((D.charge F hm).eval r) = q.tally (D.eval (r.garnish F m)) :=
    Request.tally_congr (fun G hG => D.eval_charge F hm r (hq G hG))
  rw [pay_eq_left, pay_eq_left, Request.garnish_fst, Request.garnish_fst,
    Request.tally_garnish, Request.tally_garnish, h, h', rawFee]
  have he : D.eval (r.garnish F m) F =
      r.1 ⬝ₘ D.spread F + r.toll F + (r.1 ⬝ₘ m) * size F ^ 2 := by
    rw [Request.garnish, eval_add, eval_atom, pair_self, eval]
  rw [he]
  cash only

-- When interaction captured by x,y, removing sparks amounts
-- to raw correction on the mixed pair.
private lemma raw_eq {X Y : P.Swatch}
    (hs : ∀ n : P.Swatch, P.spark n m X Y = P.spark n m (P.probe i x) (P.probe i y)) :
    rawFee D F m X Y =
      D.chargeFee F m X Y + P.k i * rawFee D F m (P.mix i x y) (P.mix i x y) := by
  simp only [rawFee, chargeFee, Biform.add_apply, Biform.smul_apply,
    Paint.twin_apply, Paint.price_apply]
  rw [P.spark_comm, hs, hs]
  simp only [Paint.spark_probe]
  ring

lemma charge_pay_transfer (e : P.Euler) (j : q.Joint D.Regular r u)
    (hs : ∀ n : P.Swatch, P.spark n m q.1 r.1 = P.spark n m (P.probe i x) (P.probe i y))
    (ez : u.1 = P.mix i x y) :
    (D.charge F hm).pay (e + D.chargeFee F m) q r - P.k i * (D.charge F hm).tax u =
      D.pay e (q.garnish F m) (r.garnish F m) - P.k i * D.tax (u.garnish F m) := by
  have hu : ∀ G ∈ u.2.support, D.Regular G := fun G hG => j.left.good G (j.cross.support hG)
  rw [pay_euler, D.pay_euler e, tax, tax, D.raw_transfer F hm j.left.good j.right.good,
    D.raw_transfer F hm hu hu, ez, D.raw_eq F hs, Request.garnish_fst, Request.garnish_fst,
    Biform.add_apply]
  ring

/-! ## Charge stability -/

namespace EI
variable {D F} {e : P.Euler}

private lemma charge_mix (h : D.EI e) (hF : D.Simple F ∨ D.Closed ∧ D.Regular F)
    (j : q.Joint D.Simple r u)
    (hx : P.probe i x ≤ q.1) (hy : P.probe i y ≤ r.1) (ez : u.1 = P.mix i x y)
    (hs : ∀ n : P.Swatch, P.spark n m q.1 r.1 = P.spark n m (P.probe i x) (P.probe i y)) :
    (D.charge F hm).energy q +
      ((D.charge F hm).pay (e + D.chargeFee F m) q r - P.k i * (D.charge F hm).tax u)
    ≤ (D.charge F hm).energy (q+r) := by
  rw [D.energy_charge F hm j.left.nonneg, D.energy_charge F hm (j.left.add j.right).nonneg,
    Request.garnish_add, D.charge_pay_transfer F hm e j.regular hs ez]
  have gx : P.probe i x ≤ (q.garnish F m).1 := by rwa [Request.garnish_fst]
  have gy : P.probe i y ≤ (r.garnish F m).1 := by rwa [Request.garnish_fst]
  have gz : (u.garnish F m).1 = P.mix i x y := by rwa [Request.garnish_fst]
  rcases hF with hF|⟨hc,hF⟩
  · exact h.mix_simple (j.garnish hF hm hx hy ez) gx gy gz
  · exact h.mix_regular hc (j.regular.garnish hF hm hx hy ez) gx gy gz

private lemma charge_aux (h : D.EI e) (hF : D.Simple F ∨ D.Closed ∧ D.Regular F) :
    (D.charge F hm).EI (e + D.chargeFee F m) where
  toBasic := by
    refine basic_of_probe (h.finite.charge F hm) ?_ ?_
    · intro X Y
      rw [Biform.add_apply, Biform.add_apply, h.symm, chargeFee_symm]
    · intro ι _ U hU i x Y hY a b ha hb
      obtain ⟨y,hy,hs⟩ := P.exists_probe_spark hY i x m
      simpa only [tax_bare, mul_zero, sub_zero] using h.charge_mix hm hF
        ((D.on_bid hU (P.probe_nonneg i x) ha).joint_bare (D.on_bid hU hY hb) _).simple
        le_rfl hy rfl hs
  mix hU i x y _ _ _ ha hb hc :=
    h.charge_mix hm hF
      (D.joint_bid hU (P.probe_nonneg i x) (P.probe_nonneg i y) _ ha hb hc).simple
      le_rfl le_rfl rfl (fun _ => rfl)

/-- Charge stability for simple regular flags. -/
lemma charge_simple (h : D.EI e) (hF : D.Simple F) (hm : 0 ≤ m) :
    (D.charge F hm).EI (e + D.chargeFee F m) :=
  h.charge_aux hm (.inl hF)

/-- Charge stability for all regular flags in a closed system. -/
lemma charge (h : D.EI e) (hc : D.Closed) (hF : D.Regular F) (hm : 0 ≤ m) :
    (D.charge F hm).EI (e + D.chargeFee F m) :=
  h.charge_aux hm (.inr ⟨hc,hF⟩)

end EI
end MatrixDegree
end OAI.NumberTheory.BSD.Paints
