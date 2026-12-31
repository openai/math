module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.ArrayLift
public import OAI.NumberTheory.Langlands.TensorPortBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Array extension of a port

The unique lift from `one`, applied to the isomorphism part of the port.
For two arrays `F G`, use `Mat.liftPort F G`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat

open scoped Ac

variable {C : Ac} [Tensor C] (F G H : AF Mat C) {Z : C} {a b : Mat}

/-- Extend the isomorphism part of a port. -/
def liftRight (e : IsoA (F one ⊗ₒ Z) (G one)) (a : Mat) : IsoA (F a ⊗ₒ Z) (G a) :=
  liftIso (F.seq (tRight Z)) G e a

@[simp] theorem liftRight_one (e : IsoA (F one ⊗ₒ Z) (G one)) :
    liftRight F G e one = e :=
  liftIso_one (F.seq (tRight Z)) G e

@[simp] theorem liftRight_pr (e : IsoA (F one ⊗ₒ Z) (G one)) (i : Idx a) :
    (liftRight F G e a).hom ≫ₐ G.map (pr i) = F.map (pr i) ▷ₐ Z ≫ₐ e.hom :=
  lift_pr (F.seq (tRight Z)) G e.hom i

theorem liftRight_nat [QLinear C] (e : IsoA (F one ⊗ₒ Z) (G one)) (r : Mor a b) :
    F.map r ▷ₐ Z ≫ₐ (liftRight F G e b).hom = (liftRight F G e a).hom ≫ₐ G.map r :=
  lift_nat (F.seq (tRight Z)) G e.hom r


/-- Extend a port along array coordinates. -/
def liftPort (p : Port (F one) (G one)) (a : Mat) : Port (F a) (G a) :=
  Port.lift (fun _ e => .mk _ (liftRight F G e a)) (by
    intro X e Y e' i h
    refine Port.mk_eq_mk.mpr ⟨i, ext_pr G fun j => ?_⟩
    rw [Mor.seq_assoc, liftRight_pr, liftRight_pr, ← Mor.seq_assoc,
      wl_seq_wr, ← wr_seq_wl, Mor.seq_assoc, h]) p

theorem liftPort_mk (e : IsoA (F one ⊗ₒ Z) (G one)) (a : Mat) :
    liftPort F G (.mk Z e) a = .mk Z (liftRight F G e a) := rfl

@[simp] theorem liftPort_one (p : Port (F one) (G one)) : liftPort F G p one = p := by
  cases p; rw [liftPort_mk, liftRight_one]

theorem liftPort_ofIso (e : IsoA (F one) (G one)) (a : Mat) :
    liftPort F G (.ofIso e) a = .ofIso (liftIso F G e a) := by
  rw [Port.ofIso, Port.ofIso, liftPort_mk]
  refine congrArg (Port.mk _) (IsoA.ext (ext_pr G fun i => ?_))
  rw [liftRight_pr, IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, tRUnit_nat, Mor.seq_assoc,
    Mor.seq_assoc]
  rw [← lift_pr]; rfl

@[simp] theorem liftPort_refl (a : Mat) :
    liftPort F F (.refl _) a = .refl _ := by
  rw [Port.refl, Port.refl, liftPort_ofIso]
  exact congrArg Port.ofIso (IsoA.ext (lift_aid F a))


theorem liftPort_trans (p : Port (F one) (G one)) (q : Port (G one) (H one)) (a : Mat) :
    liftPort F H (p.trans q) a = (liftPort F G p a).trans (liftPort G H q a) := by
  induction p with | mk X f =>
  induction q with | mk Y g =>
  rw [Port.trans_mk, liftPort_mk, liftPort_mk, liftPort_mk, Port.trans_mk]
  refine congrArg (Port.mk _) (IsoA.ext (ext_pr H fun i => ?_))
  rw [liftRight_pr]
  simp only [IsoA.trans_hom, IsoA.symm_hom, IsoA.tensor_hom, IsoA.refl_hom, Mor.seq_assoc,
    liftRight_pr]
  have hn := tAssoc_inv_nat (F.map (pr i)) (aid X) (aid Y)
  rw [tMap_aid] at hn
  rw [← Mor.seq_assoc, hn, Mor.seq_assoc]
  congr 1
  rw [← Mor.seq_assoc, ← wr_seq, ← Mor.seq_assoc, ← wr_seq, liftRight_pr]

/-- Extension commutes with tensor functors. -/
theorem liftPort_map {D : Ac} [Tensor D] (p : Port (F one) (G one)) (L : TFun C D) (a : Mat) :
    liftPort (F.seq L.toAF) (G.seq L.toAF) (p.map L) a = (liftPort F G p a).map L := by
  induction p with | mk X f =>
  rw [Port.map_mk, liftPort_mk, liftPort_mk, Port.map_mk]
  refine congrArg (Port.mk _) (IsoA.ext (ext_pr (G.seq L.toAF) fun i => ?_))
  rw [liftRight_pr]
  change L.map _ ▷ₐ (L X) ≫ₐ _ ≫ₐ L.map _ = (_ ≫ₐ L.map _) ≫ₐ L.map _

  have hn := L.mul_nat (F.map (pr i)) (aid X)
  rw [L.map_aid] at hn
  rw [← Mor.seq_assoc, hn, Mor.seq_assoc, Mor.seq_assoc, ← L.map_seq, ← L.map_seq, liftRight_pr]

