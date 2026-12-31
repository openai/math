module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild.ReversalProtoAdd
public import OAI.NumberTheory.Langlands.AbelOp
public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AFExact

/-!
# Opposite tensor proto-degrees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild

open CategoryTheory.Langlands

open scoped Ac

variable {g : Gen}

@[instance_reducible] def opGen (g : Gen) : Gen where
  G := g.G.op
  exact_leftG X := (AF.exact_op _).mpr (g.exact_leftG X.unop)
  rank X := g.rank X.unop
  rank_exact _ _ _ _ _ h := (g.rank_exact (ShortExactA.unop_iff.mpr h)).trans (add_comm ..)
  rank_pos X h := g.rank_pos (show ¬ IsZeroA X.unop from h)
  rank_unit := g.rank_unit
  rank_tensor X Y := g.rank_tensor X.unop Y.unop

local instance (g : Gen) : TensorExact g.G where
  tLeft_exact := g.exact_leftG
  tRight_exact X := (g.exact_leftG X).of_iso ⟨tBraid X, fun _ => tBraid_nat ..⟩

private theorem rankIso {X Y : g.G} (e : IsoA X Y) : g.rank X = g.rank Y := by
  have h : g.rank 0 = 0 := by simpa using (g.rank_exact (isoshort (IsoA.refl 0))).symm
  simpa [h] using (g.rank_exact (isoshort e)).symm

theorem op_rank {X : g.G.op} (U : Sb X) :
    (opGen g).rank U.obj = g.rank X.unop - g.rank U.unop.obj := by
  rw [← rankIso U.unopObjIso, eq_sub_iff_add_eq]
  exact ((opGen g).rank_exact U.short).symm

section Cross

variable {X Y : g.G}

def cross (U : Sb X) (V : Sb Y) := U.tensor ⊤ ⊔ (⊤ : Sb X).tensor V

theorem cross_mono {U U' : Sb X} {V V' : Sb Y} (h : U ≤ U') (k : V ≤ V') :
    cross U V ≤ cross U' V' :=
  sup_le_sup (Sb.tensor_mono h le_rfl) (Sb.tensor_mono le_rfl k)

variable (P : ProtoTensor g) (x : P.Sym X) (y : P.Sym Y)

theorem d_tensor (U : Sb X) (V : Sb Y) (h : P.d x U ≠ ⊥) (k : P.d y V ≠ ⊥) :
    P.d (P.tensor x y) (U.tensor V) = g.rank U.obj * P.d y V + P.d x U * g.rank V.obj :=
  P.d_rect x y U V h k

private theorem d_rect_finite (U : Sb X) (V : Sb Y) (h : P.d x U ≠ ⊥) (k : P.d y V ≠ ⊥) :
    P.d (P.tensor x y) (U.tensor V) ≠ ⊥ := by
  rw [d_tensor P x y U V h k, ← EReal.coe_toReal (P.d_ne_top _ _) h,
    ← EReal.coe_toReal (P.d_ne_top _ _) k, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add]
  exact EReal.coe_ne_bot _

theorem cross_sum (U : Sb X) (V : Sb Y) (h : P.d x U ≠ ⊥) (k : P.d y V ≠ ⊥) :
    P.d (P.tensor x y) (cross U V) + P.d (P.tensor x y) (U.tensor V) =
      P.d (P.tensor x y) (U.tensor ⊤) + P.d (P.tensor x y) ((⊤ : Sb X).tensor V) :=
  P.d_strip x y U ⊤ V ⊤ le_top le_top h (P.d_top_ne_bot _) k (P.d_top_ne_bot _)

theorem cross_strip (U U' : Sb X) (V V' : Sb Y) (hu : U' ≤ U) (hv : V' ≤ V)
    (h : P.d x U ≠ ⊥) (k : P.d y V ≠ ⊥) :
    P.d (P.tensor x y) (cross U V' ⊓ cross U' V) + P.d (P.tensor x y) (cross U V) =
      P.d (P.tensor x y) (cross U V') + P.d (P.tensor x y) (cross U' V) := by
  have hl := cross_mono (le_refl U) hv
  have hr := cross_mono hu (le_refl V)
  have j : cross U V' ⊔ cross U' V = cross U V :=
    le_antisymm (sup_le hl hr) (sup_le (le_sup_left.trans le_sup_left)
      (le_sup_right.trans le_sup_right))
  rw [add_comm, ← j]
  refine enlarge₂ P.toProtoAdd _
    (U := U.tensor ⊤) (V := (⊤ : Sb X).tensor V)
    ?_ (d_rect_finite _ _ _ _ _ h (P.d_top_ne_bot _)) le_sup_left hl
    (d_rect_finite _ _ _ _ _ (P.d_top_ne_bot _) k) le_sup_right hr
  have e : U.tensor V = U.tensor ⊤ ⊓ (⊤ : Sb X).tensor V := by
    rw [Sb.tensor_top, Sb.top_tensor]
    exact Sb.tensor_eq_inf ..
  rw [← e]
  exact cross_sum P x y U V h k

private theorem rankTop (X : g.G) : g.rank (⊤ : Sb X).obj = g.rank X :=
  rankIso ((Sb.incl_monic _).isIso (Mor.epic_iff_range.mpr (Sb.range_incl _))).iso

theorem d_cross (U : Sb X) (V : Sb Y) (h : P.d x U ≠ ⊥) (k : P.d y V ≠ ⊥) :
    P.d (P.tensor x y) (cross U V) - P.d (P.tensor x y) ⊤ =
      ↑(g.rank X - g.rank U.obj) * (P.d y V - P.d y ⊤)
        + (P.d x U - P.d x ⊤) * ↑(g.rank Y - g.rank V.obj) := by
  have e : P.d (P.tensor x y) (cross U V) =
      P.d (P.tensor x y) (U.tensor ⊤) + P.d (P.tensor x y) ((⊤ : Sb X).tensor V)
      - P.d (P.tensor x y) (U.tensor V) := by
    rw [← cross_sum P x y U V h k, ← EReal.coe_toReal (P.d_ne_top _ _)
      (d_rect_finite P x y U V h k), EReal.add_sub_cancel_right]
  have a := P.d_top_ne_bot x
  have b := P.d_top_ne_bot y
  rw [e, ← Sb.top_tensor_top X Y,
    d_tensor _ _ _ _ _ h b, d_tensor _ _ _ _ _ a k,
    d_tensor _ _ _ _ _ h k, d_tensor _ _ _ _ _ a b, rankTop, rankTop,
    ← EReal.coe_toReal (P.d_ne_top _ _) h,
    ← EReal.coe_toReal (P.d_ne_top _ _) k,
    ← EReal.coe_toReal (P.d_ne_top _ _) a,
    ← EReal.coe_toReal (P.d_ne_top _ _) b]
  simp only [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul]
  congr 1
  ring

end Cross

variable (P : ProtoTensor g) {X Y : g.G.op}

theorem unop_rect (U : Sb X) (V : Sb Y) :
    ((opGen g).rect U V).unop = cross U.unop V.unop := by
  let : TensorExact g.G.op := inferInstanceAs (TensorExact (opGen g).G)
  change (U.tensor V).unop = _
  rw [Sb.tensor_eq_inf, Sb.unop_inf, (tRight_exact Y).unop_sub, (tLeft_exact X).unop_sub]
  exact (show (tRight Y.unop).sub U.unop ⊔ (tLeft X.unop).sub V.unop = _ from by
    rw [cross, Sb.tensor_top, Sb.top_tensor])

def dprod (x : P.Sym X.unop) (y : P.Sym Y.unop) (T : Sb (X ⊗ₒ Y)) : EReal :=
  oppD (X := X ⊗ₒ Y) P.toProtoAdd (P.tensor x y) T

theorem dprod_rect (x : P.Sym X.unop) (y : P.Sym Y.unop) (U : Sb X) (V : Sb Y)
    (h : oppD P.toProtoAdd x U ≠ ⊥) (k : oppD P.toProtoAdd y V ≠ ⊥) :
    dprod (X := X) (Y := Y) P x y ((opGen g).rect U V) =
      (opGen g).rank U.obj * oppD P.toProtoAdd y V +
        oppD P.toProtoAdd x U * (opGen g).rank V.obj := by
  rw [oppD_ne_bot] at h k
  erw [dprod, oppD, unop_rect, op_rank, op_rank]
  exact d_cross P x y U.unop V.unop h k

theorem dprod_strip (x : P.Sym X.unop) (y : P.Sym Y.unop)
    (U U' : Sb X) (V V' : Sb Y) (hu : U ≤ U') (hv : V ≤ V')
    (h : oppD P.toProtoAdd x U ≠ ⊥) (k : oppD P.toProtoAdd y V ≠ ⊥) :
    let d := dprod (X := X) (Y := Y) P x y
    let rect := (opGen g).rect (X := X) (Y := Y)
    d (rect U V' ⊔ rect U' V) + d (rect U V) = d (rect U V') + d (rect U' V) := by
  rw [oppD_ne_bot] at h k
  dsimp only
  simp only [dprod, oppD, Sb.unop_sup, unop_rect]
  erw [← EReal.add_sub_add_comm (.inl (P.d_top_ne_bot _)) (.inl (P.d_ne_top _ _)),
    ← EReal.add_sub_add_comm (.inl (P.d_top_ne_bot _)) (.inl (P.d_ne_top _ _))]
  congr 1
  exact cross_strip P x y U.unop U'.unop V.unop V'.unop (Sb.unop_le_unop.mpr hu)
    (Sb.unop_le_unop.mpr hv) h k

@[instance_reducible] def oppositeTensor (h : Signed P.toProtoAdd) :
    ProtoTensor (opGen g) where
  toProtoAdd := oppositeAdd P.toProtoAdd h
  unit := P.unit
  tensor x y := P.tensor x y
  lunit x := by
    apply (respects_opposite ..).mpr
    exact P.lunit x
  runit x := by
    apply (respects_opposite ..).mpr
    exact P.runit x
  braid x y := by
    apply (respects_opposite ..).mpr
    exact P.braid x y
  assoc x y z := by
    apply (respects_opposite ..).mpr
    exact P.assoc x y z
  distrib x y z := by
    apply (respects_opposite ..).mpr
    exact P.distrib x y z
  d_rect {X Y} x y U V := dprod_rect (X := X) (Y := Y) P x y U V
  d_strip {X Y} x y U U' V V' hu hv hU _ hV _ :=
    dprod_strip (X := X) (Y := Y) P x y U U' V V' hu hv hU hV

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild
