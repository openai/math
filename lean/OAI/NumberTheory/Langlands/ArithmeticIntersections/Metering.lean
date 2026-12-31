module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Neutral.ArrayNeutral
public import OAI.NumberTheory.Langlands.ArrayBasic
public import OAI.NumberTheory.Langlands.RawPP.Height
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PackRect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
public import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.NumberTheory.Langlands.CutsGap
import Mathlib.Basic.ENNReal.Inv
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.DegreePin

/-!
# Height on arrays and the co-rectangle inequality

The co-rectangle inequality needs only submodularity and a rectangle equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac ENNReal

namespace ArithmeticIntersections.Arith.Bundle

open Packet

variable {R : Arith} {A B : R.Bundle} {m n : Mat}

def arrayMeter (A : R.Bundle) (x : A.arrayPP.pred m) : ℝ≥0∞ :=
  (A.array m).height x / ENNReal.ofReal A.rank

theorem height_add_eq (h : A.Neutral) (k : B.Neutral) (x : A.Cut) (y : B.Cut) :
    A.height x + B.height y = (-(A.d x+B.d y)).toENNReal := by
  rw [EReal.neg_add (.inr ((k.nonpos y).trans_lt (by simp)).ne)
    (.inl ((h.nonpos x).trans_lt (by simp)).ne), sub_eq_add_neg,
    EReal.toENNReal_add (EReal.neg_nonneg.mpr (h.nonpos x)) (EReal.neg_nonneg.mpr (k.nonpos y))]
  rfl

theorem height_submod_array (h : A.Neutral) (x y : A.Cut) :
    A.height (x ⊔ y)+A.height (x ⊓ y) ≤ A.height x + A.height y := by
  rw [height_add_eq h h, height_add_eq h h]
  apply EReal.toENNReal_le_toENNReal
  rw [EReal.neg_le_neg_iff]
  simpa using (A.integral_map A (aid _)).exchange x y

theorem height_gen_iso (u : IsoA A.inB B.inB) (x : A.Cut) :
    B.height ((R.gen.iso u).hom.push x) = A.height x := by
  unfold height
  erw [A.d_map_iso B (R.obj.iso u)]

theorem height_array_top (h : A.Neutral) : A.height ⊤ = 0 := by
  have : A.d ⊤ = 0 := le_antisymm (h.nonpos _) (by
    simpa [show R.deg A.obj = 0 from h.deg] using A.deg_le_d_fiber ⊤)
  simp [height, this]

def Neutral.arrayHeight (h : A.Neutral) : A.arrayPP.Height where
  val x := A.arrayMeter x
  bot {m} := by
    change (-(A.array m).d ⊥).toENNReal / _ = 0
    simp
  top {m} := by
    change (A.array m).height ⊤ / _ = 0
    rw [height_array_top (h.array m), ENNReal.zero_div]
  submod {m} x y := by
    unfold arrayMeter
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    exact ENNReal.div_le_div_right (height_submod_array (h.array m) x y) _
  graph {m n} f := by
    let X := A.array m
    let Y := A.array (Langlands.bip m n)
    let F := A.arrays.seq R.gen
    have d (g : Mor m (Langlands.bip m n)) : (X.Integral Y (F.map g)) := X.integral_map Y _
    have r : (Y.Integral X (F.map (bip.fst : Mor (Langlands.bip m n) m))) := Y.integral_map X _
    change (-Y.d ((F.map (bip.lift (aid m) f)).push ⊤)).toENNReal / _ = 0
    erw [(d (bip.lift (aid m) f)).d_retract r (by erw [← AF.map_seq, bip.lift_fst, AF.map_aid]; rfl)]
    change (A.array m).height ⊤ / _ = _
    rw [height_array_top (h.array m), ENNReal.zero_div]
  add {m n} x y := by
    let X := A.array m
    let Y := A.array n
    let Z := A.array (Langlands.bip m n)
    let u : IsoA Z.inB (X.bip Y).inB := A.arrays.bipIso m n
    let p : Z.Cut := A.arrayPP.prod x y
    let q : (X.bip Y).Cut := Sb.prod x y
    have el : ((R.gen.iso u).hom ≫ₐ bip.fst) = R.gen.map (A.arrays.map bip.fst) := by
      erw [← A.arrays.bipIso_hom_fst m n, R.gen.map_seq]
      exact congrArg ((R.gen.iso u).hom ≫ₐ ·) (X.map_fst Y).symm
    have er : ((R.gen.iso u).hom ≫ₐ bip.snd) = R.gen.map (A.arrays.map bip.snd) := by
      erw [← A.arrays.bipIso_hom_snd m n, R.gen.map_seq]
      exact congrArg ((R.gen.iso u).hom ≫ₐ ·) (X.map_snd Y).symm
    have hp : (R.gen.iso u).hom.pull q = p := by
      unfold q
      erw [Sb.prod, Mor.pull_inf, ← Mor.seq_pull, ← Mor.seq_pull, el, er]
      rfl
    change Z.height p / _ = X.height x / _ + Y.height y / _
    erw [← height_gen_iso u, ← hp, (R.gen.iso u).hom_epic.push_pull,
      ← ENNReal.add_div, height_add_eq (h.array m) (h.array n)]
    erw [height, X.d_prod Y]

theorem Neutral.arrayHeight_val (h : A.Neutral) (x : A.arrayPP.pred m) :
    h.arrayHeight x = A.arrayMeter x := rfl

end ArithmeticIntersections.Arith.Bundle

namespace ArithmeticIntersections.Packet

variable {S T : UnitPP ℝ} {U : PP Mat}
  (hs : S.Height) (ht : T.Height) (hu : U.Height)
  (f : S.Hom U) (g : T.Hom U) {m n : Mat}

/-- General co-rectangle inequality by cancelling the rectangle. -/
theorem corect_of_rect
    (h : ∀ (x : S.pred m) (y : T.pred n),
      hu (U.rect (f x) (g y)) =
        ENNReal.ofReal (S.len x) * ht y + ENNReal.ofReal (T.len y) * hs x)
    (x : S.pred m) (y : T.pred n) :
    hu (U.corect (f x) (g y)) ≤
      ENNReal.ofReal (S.len (⊤ : S.pred m) - S.len x) * ht y +
      ENNReal.ofReal (T.len (⊤ : T.pred n) - T.len y) * hs x := by
  rcases (le_top (a := x)).eq_or_lt with rfl|lx
  · simp
  rcases (le_top (a := y)).eq_or_lt with rfl|ly
  · simp
  have dx := sub_pos.mpr (S.strict lx)
  have dy := sub_pos.mpr (T.strict ly)
  by_cases fx : hs x = ⊤
  · rw [fx, ENNReal.mul_top (ENNReal.ofReal_pos.mpr dy).ne', add_top]
    exact le_top
  by_cases fy : ht y = ⊤
  · rw [fy, ENNReal.mul_top (ENNReal.ofReal_pos.mpr dx).ne', top_add]
    exact le_top
  have fin : hu (U.rect (f x) (g y)) ≠ ⊤ := by
    rw [h]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top fy, ENNReal.mul_ne_top ENNReal.ofReal_ne_top fx⟩
  apply (ENNReal.add_le_add_iff_right fin).mp
  apply (hu.submod (U.cols n (f x)) (U.rows m (g y))).trans
  have a := h x ⊤
  have b := h ⊤ y
  simp at a b
  rw [a, b, h, add_comm (_ * hs x)]
  refine le_of_eq ((add_add_add_comm _ _ _ _).trans ?_).symm
  rw [← add_mul, ← add_mul,
    ← ENNReal.ofReal_add dx.le (S.strict.mono.nonneg x),
    ← ENNReal.ofReal_add dy.le (T.strict.mono.nonneg y),
    sub_add_cancel, sub_add_cancel]

end ArithmeticIntersections.Packet
end OAI.NumberTheory.Langlands

end
end

/-!
# Heights on array rectangles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Packet
open scoped Ac ENNReal

variable {R : Arith} [ChargeTensorAPI] [Ambient R]
variable {A B C : R.Bundle}

theorem height_product (na : A.Neutral) (nb : B.Neutral) (x : A.Cut) (y : B.Cut) :
    (A.tensor B).height (x.tensor y) =
      ENNReal.ofReal (Ranked.rk x) * B.height y +
      ENNReal.ofReal (Ranked.rk y) * A.height x := by
  have ex := EReal.coe_nonneg.mpr (rk_nonneg x)
  have ey := EReal.coe_nonneg.mpr (rk_nonneg y)
  have fx := mul_nonpos_of_nonpos_of_nonneg (na.nonpos x) ey
  have fy := mul_nonpos_of_nonpos_of_nonneg (nb.nonpos y) ex
  rw [height, d_tensor_all,
    EReal.neg_add (.inr (fy.trans_lt (by simp)).ne) (.inl (fx.trans_lt (by simp)).ne),
    sub_eq_add_neg,
    EReal.toENNReal_add (EReal.neg_nonneg.mpr fx) (EReal.neg_nonneg.mpr fy),
    ← EReal.neg_mul, ← EReal.neg_mul, EReal.toENNReal_mul' ey, EReal.toENNReal_mul' ex,
    add_comm, mul_comm _ (EReal.toENNReal ↑(Ranked.rk x)), mul_comm _ (EReal.toENNReal ↑(Ranked.rk y))]
  rfl

variable {m n : Mat} (u : IsoA (A.inB ⊗ₒ B.inB) C.inB)

omit [ChargeTensorAPI] [Ambient R] in
theorem packLen (x : A.arrayPP.pred m) (y : B.arrayPP.pred n) :
    C.arrayLen (C.arrayPP.rect ((packL u).arrayPP x) ((packR u).arrayPP y)) =
      A.arrayLen x * B.arrayLen y := by
  have e := Port.passive_rank_mul (A := A) (D := B) (B := C) (R.obj.iso u)
  rw [arrayLen_eq, arrayLen_eq, arrayLen_eq, pack_rect, div_mul_div_comm, e]
  apply congrArg (· / _)
  apply ((len R.G).sb_push_monic (R.gen.iso (packIso u m n)).hom_monic _).trans
  erw [Sb.tensor_eq_inf]
  exact (Sb.pair _ _).rk_rect ..

theorem packMeter (na : A.Neutral) (nb : B.Neutral) (ha : 0 < A.rank) (hb : 0 < B.rank)
    (x : A.arrayPP.pred m) (y : B.arrayPP.pred n) :
    C.arrayMeter (C.arrayPP.rect ((packL u).arrayPP x) ((packR u).arrayPP y)) =
      ENNReal.ofReal (A.arrayLen x) * B.arrayMeter y +
      ENNReal.ofReal (B.arrayLen y) * A.arrayMeter x := by
  have e := Port.passive_rank_mul (A := A) (D := B) (B := C) (R.obj.iso u)
  change (C.array _).height (C.arrayCut _ (C.arrayPP.rect ((packL u).arrayPP x) ((packR u).arrayPP y))) / _ = _
  rw [pack_rect]
  erw [height_gen_iso (A := (A.array m).tensor (B.array n)) (B := C.array _) (packIso u m n),
    height_product (na.array _) (nb.array _)]
  rw [arrayLen_eq, arrayLen_eq, arrayMeter, arrayMeter, ENNReal.ofReal_div_of_pos ha,
    ENNReal.ofReal_div_of_pos hb, ← e, ENNReal.ofReal_mul ha.le]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top), add_mul,
    mul_mul_mul_comm, mul_comm (ENNReal.ofReal A.rank)⁻¹,
    mul_mul_mul_comm _ ((A.array m).height _)]
  rfl

theorem packMeter_co (na : A.Neutral) (nb : B.Neutral) (nc : C.Neutral)
    (ha : 0 < A.rank) (hb : 0 < B.rank)
    (x : A.arrayPP.pred m) (y : B.arrayPP.pred n) :
    C.arrayMeter (C.arrayPP.corect ((packL u).arrayPP x) ((packR u).arrayPP y)) ≤
      ENNReal.ofReal (A.arrayLen (⊤ : A.arrayPP.pred m) - A.arrayLen x) * B.arrayMeter y +
      ENNReal.ofReal (B.arrayLen (⊤ : B.arrayPP.pred n) - B.arrayLen y) * A.arrayMeter x :=
  corect_of_rect (S := A.unitPP ha) (T := B.unitPP hb)
    (U := C.arrayPP) na.arrayHeight nb.arrayHeight nc.arrayHeight
    (packL u).arrayPP (packR u).arrayPP (fun _ _ => packMeter u na nb ha hb ..) x y

omit [ChargeTensorAPI] [Ambient R] in
theorem readPackL (x : A.arrayPP.pred m) :
    C.arrayCut _ ((packL u).arrayPP x) =
      (R.gen.iso (Mat.liftRight A.arrays C.arrays u m)).sub
        ((tRight B.gen).sub (A.arrayCut _ x)) := by
  unfold packL
  erw [Port.arrayPP_apply, Mat.liftPort_mk, TensorPP.port_mk, R.genTensor_cyl]
  rfl

theorem height_tRight (nb : B.Neutral) (x : A.Cut) :
    (A.tensor B).height ((tRight B.gen).sub x) = ENNReal.ofReal B.rank * A.height x := by
  rw [height, nb.d_tRight, mul_comm, ← EReal.neg_mul, mul_comm,
    EReal.toENNReal_mul (EReal.coe_nonneg.mpr (show 0 ≤ B.rank from R.rank_nonneg _))]
  rfl

theorem arrayMeter_packL (na : A.Neutral) (nc : C.Neutral)
    (ha : 0 < A.rank) (hc : 0 < C.rank) (x : A.arrayPP.pred m) :
    C.arrayMeter ((packL u).arrayPP x) = A.arrayMeter x := by
  have i := R.obj.iso u
  have e := Port.passive_rank_mul (A := A) (D := B) (B := C) i
  have hb := Port.passive_pos (D := B) ha hc i
  have nb := Port.passive_neutral (D := B) na ha nc i
  let v : IsoA ((A.array m).inB ⊗ₒ B.inB) (C.array m).inB :=
    Mat.liftRight A.arrays C.arrays u m
  change (C.array _).height (C.arrayCut _ ((packL u).arrayPP x)) / _ = _
  rw [readPackL]
  change (C.array m).height ((R.gen.iso v).hom.push _) / _ = _
  erw [height_gen_iso (A := (A.array m).tensor B) (B := C.array m) v,
    height_tRight nb, ← e, ENNReal.ofReal_mul ha.le, mul_comm,
    ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top]
  rfl

theorem arrayMeter_port (na : A.Neutral) (nb : B.Neutral)
    (ha : 0 < A.rank) (hb : 0 < B.rank) (p : Port A.inB B.inB) (x : A.arrayPP.pred m) :
    B.arrayMeter (p.arrayPP x) = A.arrayMeter x := by
  induction p with | mk Z u =>
  exact arrayMeter_packL (B := Z) u na nb ha hb x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle


end
end

/-!
# No loss in passive extension limits

The raw height is also lower semicontinuous across passive extensions, with a
radius not depending on the extension. Use ambient convolution: every fixed
linear-penalty infimum of height plus penalized distance is preserved by all extensions
(with normalization). Before extension this infimum tends to height as penalty grows.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Packet _root_.Topology
open Filter (Tendsto atTop)
open scoped NNReal ENNReal Ac

variable {R : Arith} [ChargeTensorAPI] [Ambient R]
variable {A B C : R.Bundle}

private noncomputable def soft (A : R.Bundle) (x : A.Cut) (r : ℝ≥0) : ℝ≥0∞ :=
  (-(A.degree.pinProfit x x r 0 : EReal)).toENNReal

omit [ChargeTensorAPI] in section

set_option backward.isDefEq.respectTransparency.types false in
private theorem tends (x : A.Cut) : Tendsto (soft A x) atTop (𝓝 (A.height x)) := by
  have t := A.degree.tendsto_pinProfit x x 0
  simp [degree_apply] at t
  exact (EReal.continuous_toENNReal.tendsto _).comp t.neg

private theorem soft_le (n : A.Neutral) (x y : A.Cut) (r : ℝ≥0) :
    soft A x r ≤ A.height y + ENNReal.ofReal (r * dist x y) := by
  have hn : 0 ≤ ((r * dist x y : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (mul_nonneg r.coe_nonneg dist_nonneg)
  rw [soft, Degree.coe_pinProfit, height, ← EReal.real_coe_toENNReal,
    ← EReal.toENNReal_add (EReal.neg_nonneg.mpr (n.nonpos y)) hn]
  apply EReal.toENNReal_le_toENNReal
  rw [← neg_neg ((r * dist x y : ℝ) : EReal), ← EReal.coe_neg,
    ← sub_eq_add_neg, ← EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)), EReal.neg_le_neg_iff]
  exact le_iSup_of_le y (by rw [Degree.net_zero, degree_apply, mul_neg, dist_eq_rdist, rdist])

end

private theorem soft_tensor (x : A.Cut) (n : B.Neutral) (r : ℝ≥0) :
    soft (A.tensor B) ((tRight B.gen).sub x) r = soft A x r * ENNReal.ofReal B.rank := by
  have sc : Ranked.rk ((tRight B.gen).sub x) = Ranked.rk x * B.rank := by
    apply ((Sb.pair A.gen B.gen).rk_left x).trans
    rw [Sb.rk_top]
    rfl
  have p := n.profit_bonus_tRight A (CutTilt.pin x x r) (0+r)
  change ((A.tensor B).degree.pin ((tRight B.gen).sub x) ((tRight B.gen).sub x) r).profit _ =
    B.rank * (A.degree.pin x x r).profit _ at p
  rw [soft, soft, Degree.pinProfit, Degree.pinProfit, p, sc,
    ← EReal.real_coe_toENNReal, ← EReal.toENNReal_mul'
      (EReal.coe_nonneg.mpr (show 0 ≤ B.rank from R.rank_nonneg _)),
    EReal.neg_mul, ← EReal.coe_mul]
  congr 3
  ring


omit [ChargeTensorAPI] in
private theorem dist_map (i : IsoA A.inB B.inB) (x y : A.Cut) :
    dist ((R.gen.iso i).sub x) ((R.gen.iso i).sub y) = dist x y := by
  have r (x : A.Cut) : Ranked.rk ((R.gen.iso i).sub x) = Ranked.rk x :=
    (len R.G).sb_push_monic (R.gen.iso i).hom_monic x
  rw [dist_eq_rdist, rdist_eq, ← map_sup, ← map_inf, r, r, ← rdist_eq, ← dist_eq_rdist]

private theorem soft_passive (u : IsoA (A.inB ⊗ₒ B.inB) C.inB)
    (na : A.Neutral) (nb : B.Neutral) (x : A.Cut) (r : ℝ≥0) (z : C.Cut) :
    soft A x r * ENNReal.ofReal B.rank ≤ C.height z +
      ENNReal.ofReal (r * dist ((R.gen.iso u).sub ((tRight B.gen).sub x)) z) := by
  obtain ⟨y, rfl⟩ := (R.gen.iso u).sub.surjective z
  erw [dist_map (A := A.tensor B) (B := C), ← soft_tensor x nb,
    show C.height ((R.gen.iso u).sub y) = (A.tensor B).height y
      from height_gen_iso (A := A.tensor B) u y]
  exact soft_le (na.tensor nb) _ _ _

variable {m : Mat}

omit [ChargeTensorAPI] [Ambient R] in
theorem dist_unitCut (ha : 0 < A.rank) (x y : (A.unitPP ha).pred m) :
    dist x y = dist (A.unitCut ha m x) (A.unitCut ha m y) / A.rank := by
  rw [RankPP.dist_eq, RawPP.Length.dist, unitPP_len, unitPP_len, dist_eq_rdist, rdist_eq, sub_div]
  rfl

private theorem soft_array
    (na : A.Neutral) (nc : C.Neutral) (ha : 0 < A.rank) (hc : 0 < C.rank)
    (x : A.arrayPP.pred m) (r : ℝ≥0)
    (p : Port A.inB C.inB) (z : (C.unitPP hc).pred m) :
    soft (A.array m) (A.arrayCut _ x) r / ENNReal.ofReal A.rank ≤ C.arrayMeter z +
      ENNReal.ofReal (r * @dist ((C.unitPP hc).pred m) _ (p.arrayPP x) z) := by
  induction p with | mk Z u =>
  let B : R.Bundle := Z
  have e := Port.passive_rank_mul (D := B) (A := A) (B := C) (R.obj.iso u)
  have hb := Port.passive_pos (D := B) ha hc (R.obj.iso u)
  have nb := Port.passive_neutral (D := B) na ha nc (R.obj.iso u)
  erw [← ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul ha.le, e, arrayMeter, dist_unitCut hc,
    ← mul_div_assoc, ENNReal.ofReal_div_of_pos hc, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  change _ ≤ _ + ENNReal.ofReal (r * dist (C.arrayCut _ ((packL (B := B) u).arrayPP x))
    (C.arrayCut _ z))
  rw [readPackL]
  exact soft_passive (C := C.array m) _ (na.array m) nb (A.arrayCut _ x) r (C.arrayCut _ z)

set_option backward.isDefEq.respectTransparency.types false in
/-- Uniform lower semicontinuity across passive extensions. -/
theorem arrayMeter_port_lsc (na : A.Neutral) (ha : 0 < A.rank) (x : A.arrayPP.pred m)
    (c : ℝ≥0∞) (lt : c < A.arrayMeter x) :
    ∃ δ > 0, ∀ (C : R.Bundle), C.Neutral → ∀ (hc : 0 < C.rank)
      (p : Port A.inB C.inB) (z : (C.unitPP hc).pred m),
        @dist ((C.unitPP hc).pred m) _ (p.arrayPP x) z < δ → c < C.arrayMeter z := by
  rw [arrayMeter, ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.ofReal_pos.mpr ha).ne')
    (.inl ENNReal.ofReal_ne_top)] at lt
  obtain ⟨r, hr⟩ := ((tends (A := A.array m) x).eventually (lt_mem_nhds lt)).exists
  let g (s : ℝ) := c + ENNReal.ofReal (r*s)
  have cg : Continuous g :=
    continuous_const.add (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have hg : g 0 < soft (A.array m) x r / ENNReal.ofReal A.rank := by
    rw [ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.ofReal_pos.mpr ha).ne')
      (.inl ENNReal.ofReal_ne_top)]
    simpa [g] using hr
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp ((cg.tendsto 0).eventually (gt_mem_nhds hg))
  refine ⟨δ, hδ, fun C nc hc p z d => ?_⟩
  apply lt_of_add_lt_add_right
  apply lt_of_lt_of_le _ (soft_array na nc ha hc x r p z)
  exact h (by simpa)
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

end
