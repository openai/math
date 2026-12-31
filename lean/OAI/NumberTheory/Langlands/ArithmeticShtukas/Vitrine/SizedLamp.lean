module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse.Play
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Sized
import OAI.NumberTheory.Langlands.Tether

/-!
# Exact slots on film
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications

open scoped WindowOp

variable [Wires.ExtensionKit.{0,0}]
  {A : Cloud} [A.Central]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)]

theorem Film.sizedThrough [QLinear A.C] {F : TFun A.armor.B.N (FB C)}
    (m : Film A F) (s : ∀ d, Sized (m.amp d) (A.armor.ctrl d))
    (i) {X Y} (a : A.armor.B.Arr X Y) :
    A.armor.B.s.Supports (m.book.loc i) a ↔ ∃ f, m.run i f = a := by
  constructor
  · intro h
    refine m.of_presentations i a fun d => (s d i _).mp ?_
    exact ((A.armor.socket d).fit.supports_graph_iff _ _).mpr ((A.armor.eye d).supports_map h)
  · rintro ⟨f,rfl⟩ _ _ eq
    apply Film.all_views
    intro d
    rw [Bench.Eye.map_move, Bench.Eye.map_move,
      ← (A.armor.socket d).fit.move, ← (A.armor.socket d).fit.move]
    exact ((s d).arrows i _).mpr ⟨_,(m.films i f d).symm⟩ eq

variable [StarTensor C] [WindowTensor C] [QLinear A.op.C]
    {F : TFun A.N (FB C)} {D : Low.Dock A F}
    (L : LampHouse D) (V : D.Burst)

theorem LampHouse.sized (d) :
    Sized ((L.film V).amp d) (A.op.armor.ctrl d) := by
  intro i X x
  constructor
  · obtain ⟨Y,rfl⟩ : ∃ Y : A.N, A.op.armorInner.incl Y.op = X := ⟨_,rfl⟩
    obtain ⟨p,rfl⟩ := A.turnCut_surjective d (Y := Y) x
    intro h
    have hp : (A.R.controller d).Supports (V.D.loc i) p := by
      intro m n e
      have g := h e
      rw [A.move_turnCut,A.move_turnCut] at g
      have g := congrArg ((A.op.armorCompare d).sb (X := Y.op)) g
      rw [A.armorCompare_turnCut,A.armorCompare_turnCut] at g
      exact (Sb.unop_op _).symm.trans ((congrArg Sb.unop g).trans (Sb.unop_op _))
    obtain ⟨y,rfl⟩ := (V.supports_iff d.property i p).mp hp
    exact ⟨_,L.closes V d i y⟩
  · rintro ⟨y,rfl⟩
    exact ((L.film V).dances d).support i y

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
