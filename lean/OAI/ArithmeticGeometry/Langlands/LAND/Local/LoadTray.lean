module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Tray.Wrap
public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Layout
import OAI.NumberTheory.Langlands.FiniteArrowSums

/-! # Shelf trays from a layout -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open ArithmeticIntersections _root_.Filter _root_.Topology
open scoped Ac

open Measurements
open scoped NNRat

namespace Layout

variable {I : Type} {c : Clock I} (L : Layout c)
    {C : Ac.{0}} [Tensor C] (K : Ribbon C) {t u : ℚ≥0} {i : I}

def leg (h : L.Ok t i) (a : L.idx t i) :=
  (shelf K (c.binary t) i).incl (L.lab h a)

lemma wheel_leg [QLinear C] (h : L.Ok t i) (g : Gate c t) (a : L.idx t i) :
    L.leg K h a ≫ₐ (g.shelfIso K (i := i) trivial).hom =
    ∑ᶠ b, (L.gate h g).mat b a • L.leg K h b := by
  refine (shelf K (c.binary t) i).ext_in fun j => ?_
  obtain ⟨b, rfl⟩ := (L.lab h).surjective j
  rw [Mor.finsum_seq, finsum_eq_single _ b]
  · change ((shelf K (c.binary t) i).incl _ ≫ₐ shelfMap K _ _ _ _) ≫ₐ _ = _
    rw [Mor.seq_assoc, shelfMap_spec, K.change_self, Mor.qsmul_seq, leg, L.gate_mat,
      BiproData.diag]
  · intro a' hne
    rw [Mor.qsmul_seq, leg, BiproData.off _ ((L.lab h).injective.ne hne), smul_zero]

def clasp (h : L.Ready t u i) :
    IsoA (K.obj ((c.binary t).energy i) ⊗ₒ K.obj ((c.binary u).energy i))
      (K.obj ((c.binary (t+u)).energy i)) :=
  (K.mul _ _).trans (K.changeIso h.energy)

set_option backward.isDefEq.respectTransparency.types false in
lemma join_leg [QLinear C] (h : L.Ready t u i) (a : L.idx t i) (b : L.idx u i) :
    L.leg K h.left a ⊗ₐ L.leg K h.right b ≫ₐ ((L.relay t u).combineIso K h).hom =
    (L.clasp K h).hom ≫ₐ L.leg K h.both (L.splice h (a,b)) := by
  change _ ≫ₐ (shelfMul K _ _ i).hom ≫ₐ shelfMap K _ _ i ((L.relay t u).m i) = _
  rw [leg, leg, raₐ% shelfMul_incl, L.relay_m h]
  erw [shelfMap_move, L.stitch_lab, ← Mor.seq_assoc]
  rfl

end Layout

namespace Stage

attribute [local instance] Seat.regular
variable [LMS.RevalueAPI.{0}] [Serre.Available.{0}]
    {I J : Type} {c : Clock I} {V : UFrame J}
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    (K : Ribbon C) (hK : Tempered K)
    {R : Arith} [R.Full] {v : R.Place} {e : v.Eval}
    (s : Loom c.U V C e) (L : Layout c) (j : J)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Ω" => bean c K hK
local notation "i₀" => s.σ j
variable {t u : ℚ≥0}

@[instance_reducible] def batch (a : Bean c.U C) : Row R.B :=
  Seat.val (Hall.atRow (a.wire s) j)

@[instance_reducible] def see : AF C R.B := s.demo.toAF.seq (Seat.drop _)

def tensors (X Y : C) : IsoA (see s X ⊗ₒ see s Y) (see s (X ⊗ₒ Y)) :=
  (Seat.drop _).iso (s.demo.mul X Y)

omit [Serre.Available] [TensorMeasured C] [QLinear C] in
lemma tensors_nat {X Y X' Y' : C} (f : Mor X X') (g : Mor Y Y') :
    (see s).map f ⊗ₐ (see s).map g ≫ₐ (tensors s X' Y').hom =
      (tensors s X Y).hom ≫ₐ (see s).map (f ⊗ₐ g) :=
  congrArg (Seat.drop e.system).map (s.demo.mul_nat f g)

@[instance_reducible] def strand (hK : Tempered K) (r : ℝ) : Row R.B :=
  ⟨see s (K.obj r), (), by
    change 0 < len R.N (s.F (K.obj r))
    rw [s.scales.len_eq, hK]
    exact Real.exp_pos _⟩

omit [Serre.Available] [TensorMeasured C] [QLinear C] in
lemma strand_dim (r : ℝ) : (strand K s hK r).dim = Real.exp (-r) :=
  (s.scales.len_eq _).trans (hK r)

@[instance_reducible] def tray (h : L.Ok t i₀) : Tray (batch s j (Ω t)) (L.idx t i₀) :=
  Tray.ofData (strand K s hK ((c.binary t).energy i₀))
    ((see s).mapBipro ((shelf K (c.binary t) i₀).reindex (L.lab h)))
    (batch s j (Ω t)).active

local notation "T" => tray K hK s L j

def joiner (a b : Bean c.U C) :
    (batch s j a * batch s j b).Iso (batch s j (a*b)) :=
  ⟨(Seat.drop _).iso ((s.demoAt j).mul a.X b.X), rfl⟩

omit [Serre.Available] [QLinear C] in
lemma joiner_hom (a b : Bean c.U C) :
    (joiner s j a b).hom = (tensors s (Spool.eval c.U C i₀ a.X)
      (Spool.eval c.U C i₀ b.X)).hom :=
  congrArg (Seat.drop e.system).map (s.demoAt_mul a.X b.X j)

@[instance_reducible] def pair (h : L.Ok t i₀) (k : L.Ok u i₀) :
    Tray (batch s j (Ω t * Ω u)) (L.idx t i₀ × L.idx u i₀) :=
  (T h).pair (T k) (joiner s j (Ω t) (Ω u))

def lock (h : L.Ready t u i₀) :
    (pair K hK s L j h.left h.right).cell.Iso (T h.both).cell :=
  ⟨(tensors s _ _).trans ((see s).iso (L.clasp K h)), rfl⟩

lemma lock_leg (h : L.Ready t u i₀) (a : L.idx t i₀) (b : L.idx u i₀) :
    (pair K hK s L j h.left h.right).leg (a,b) ≫ₐ
      (see s).map ((L.relay t u).combineIso K h).hom =
      (lock K hK s L j h).hom ≫ₐ (T h.both).leg (L.splice h (a,b)) := by
  unfold pair
  rw [Tray.pair_leg, joiner_hom]
  change ((see s).map (L.leg K h.left a) ⊗ₐ (see s).map (L.leg K h.right b) ≫ₐ
      (tensors s _ _).hom) ≫ₐ _ = (_ ≫ₐ _) ≫ₐ _
  rw [tensors_nat, Mor.seq_assoc, ← (see s).map_seq, L.join_leg K h,
    (see s).map_seq, ← Mor.seq_assoc]
  rfl

lemma gate_leg (h : L.Ok t i₀) (g : Layout.Gate c t) (a : L.idx t i₀) :
    (T h).leg a ≫ₐ (see s).map (g.shelfIso K trivial).hom =
      ∑ᶠ b, (L.gate h g).mat b a • (T h).leg b := by
  change (see s).map (L.leg K h a) ≫ₐ _ = _
  rw [← (see s).map_seq, L.wheel_leg, AF.map_finsum]
  exact finsum_congr fun _ => (see s).map_qsmul _ _

end Stage
end OAI.ArithmeticGeometry.Langlands.LAND.Local
