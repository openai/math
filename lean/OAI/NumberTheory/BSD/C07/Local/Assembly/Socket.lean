module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Cone
public import OAI.NumberTheory.BSD.C07.Pair.HorizSplit
public import OAI.NumberTheory.BSD.C07.Horiz.Action
public import OAI.NumberTheory.BSD.Central.Point.Tensor
import OAI.NumberTheory.BSD.Central.Point.TensorCuts
import OAI.NumberTheory.BSD.Cat.IsoCut

/-!
# Identifying the pit with a width-wise Board fiber
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet OrderDual

abbrev singleW (w : ℚ) (_ : Unit) := w

section

variable {A : AC} [A.Tensor] (P : A.Point)
variable {X X' Y Y' : A.Bundle}
variable {H H' : P.D.Obj}

def dock (X : A.Bundle) (e : P.obj Y ≅ₒ H) :
    P.obj (X ⊗ᵦ Y) ≅ₒ P.obj X ⊗ₒ H :=
  (P.tensIso X Y).trans ((Iso.refl _).tens e)

variable (e : P.obj Y ≅ₒ H) (e' : P.obj Y' ≅ₒ H')

theorem dockOp (f : P.obj X ⟶ₒ P.obj X')
    {g : P.obj Y ⟶ₒ P.obj Y'} {h : H ⟶ₒ H'} (sq : Sq e.hom e'.hom g h) :
    Sq (dock P X e).hom (dock P X' e').hom (P.tensHom f g) (f ⊗ₕ h) :=
  (P.tensHom_sq f g).vert ((Sq.vid f).tens sq)

theorem dockY (f : X ⟶ᵦ X') :
    Sq (dock P X e).hom (dock P X' e).hom
      (P.map (f ⊗ₕᵦ Y.id)) (P.map f ⊗ₕ H.id) := by
  rw [P.map_tens, P.map_id]
  exact dockOp P e e _ (.hid _)

theorem dockH (X : A.Bundle)
    {g : Y ⟶ᵦ Y'} {h : H ⟶ₒ H'} (sq : Sq e.hom e'.hom (P.map g) h) :
    Sq (dock P X e).hom (dock P X e').hom (P.map (X.id ⊗ₕᵦ g)) ((P.obj X).id ⊗ₕ h) := by
  rw [P.map_tens, P.map_id]
  exact dockOp P e e' _ sq

private theorem dockBox (U : X.DCut) (V : Y.DCut) :
    (dock P X e).hom.map (P.spec _ (ofDual (U ⊗ᵈ V))) =
      (P.spec _ (ofDual U)).cross (e.hom.map (P.spec _ (ofDual V))) := by
  change (((P.obj X).id ⊗ₕ e.hom) ∘ₒ (P.tensIso X Y).hom).map _ = _
  rw [DCut.ofDual_tens, Hom.comp_map, P.map_spec_cross,
    Hom.map_cross_of_surjective
      (show Function.Surjective (P.obj X).id from fun x => ⟨x,rfl⟩) e.surjective, Hom.id_map]

private theorem dockBoxV (U : X.DCut) :
    (dock P X e).hom.map (P.spec _ (ofDual (U ⊗ᵈ (⊤ : Y.DCut)))) =
      P.spec _ (ofDual U) ⊗ₛ ⊤ := by
  rw [dockBox, ofDual_top, P.spec_bot, Hom.map_bot, Cut.cross_bot]

private theorem dockBoxH (X : A.Bundle) (V : Y.DCut) :
    (dock P X e).hom.map (P.spec _ (ofDual ((⊤ : X.DCut) ⊗ᵈ V))) =
      ⊤ ⊗ₛ e.hom.map (P.spec _ (ofDual V)) := by
  rw [dockBox, ofDual_top, P.spec_bot, Cut.bot_cross]

end

open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

namespace Beacon

variable (b : Beacon S E p ω)

def jack (w : ℚ) : b.pt.obj (horizObj S.coord (singleW w)) ≅ₒ b.horiz w :=
  b.pt.mapIso (horizOne S.coord (singleW w))

theorem jack_op (m : Axis) (w w' : ℚ) (s : MarkVal) :
    Sq (b.jack w).hom (b.jack w').hom
      (b.pt.map (horizOp S.coord E m () (singleW w) (singleW w') s))
      (b.march m w w' s) := by
  constructor
  rw [jack, jack, b.pt.mapIso_hom, b.pt.mapIso_hom, march, Frob.action,
    ← b.pt.map_comp, ← b.pt.map_comp, horizOp_def, horizOne_nat]
  rfl

theorem jack_cut (w : ℚ) (g : Dyad) (d : ℝ) :
    (b.jack w).hom.map
        (b.pt.spec _ (ofDual (horizPkt S.coord E (singleW w) () g d))) =
      b.pitH w g d := by
  rw [jack, b.pt.mapIso_map_spec]
  rw [show horizPkt S.coord E (singleW w) () g d = _ from
    (dmap_horizOne S.coord (singleW w) E g d).symm,
    Hom.ofDual_dmap, Iso.hom_comap_eq, Iso.hom_symm_map]

end Beacon

variable [RFClosed] {κ : Type} [Finite κ]

abbrev Veil.table (v : Veil κ) (D : Kit S E ⊤ κ) (q w : ℚ) : Board S E κ Unit :=
  D.pkt.board v.B v.w (v.width q) (singleW w)

namespace Beacon

variable (b : Beacon S E p ω) (D : Kit S E ⊤ κ) (v : Veil κ)
variable (q w : ℚ)

abbrev socket :
    b.pt.obj (v.table D q w).obj ≅ₒ b.pit D v q w :=
  dock b.pt _ (b.jack w)

private theorem socket_slot (C : Box) :
    (b.socket D v q w).hom.map (ofDual ((v.table D q w).slotAt b.pt C)) =
      b.pitBox D v q C ⊗ₛ ⊤ :=
  dockBoxV b.pt (b.jack w) ((D.pkt.R (v.width q)).slotCut v.B v.w C)

private theorem socket_v (g d) :
    (b.socket D v q w).hom.map (ofDual ((v.table D q w).vAt b.pt v.u g d)) =
      b.pitV D v q g d ⊗ₛ ⊤ :=
  dockBoxV b.pt (b.jack w) (D.pkt.Y (v.width q) v.B v.w v.u g d)

private theorem socket_h (g d) :
    (b.socket D v q w).hom.map (ofDual ((v.table D q w).hAt b.pt () g d)) =
      ⊤ ⊗ₛ b.pitH w g d := by
  rw [← b.jack_cut]
  exact dockBoxH b.pt (b.jack w) _ _

private theorem socket_stone (r) (g) (k : Ray.tri r v.B) :
    (b.socket D v q w).hom.map
      (ofDual ((v.table D q w).slotAt b.pt k.b) ⊔
        (ofDual ((v.table D q w).vAt b.pt v.u g k.d) ⊔
          ofDual ((v.table D q w).hAt b.pt () (g+r.τ) k.k))) =
        b.stone D v q w r g k := by
  rw [Hom.map_sup, Hom.map_sup, socket_slot, socket_v, socket_h,
    stone, Cut.cross, Cut.sup_tens, sup_assoc]

omit [RFClosed] in
private theorem iinf {C : Stage} [C.Full] {X Y : C.Obj} (e : X ≅ₒ Y)
    {α : Type} {U : α → X.DCut} {V : α → Y.Cut}
    (h : ∀ i, e.hom.map (ofDual (U i)) = V i) :
    e.hom.map (ofDual (⨆ i, U i)) = ⨅ i, V i :=
  (e.cut.map_iInf (fun i => ofDual (U i))).trans (iInf_congr h)

theorem socket_diag (r : Ray) :
    (b.socket D v q w).hom.map
      (ofDual ((v.table D q w).diagAt b.pt v.u () r.τ r.l r.e)) =
        b.kernel D v q w r := by
  unfold Board.diagAt diagCut triCut kernel
  exact iinf _ fun g => iinf _ fun k => b.socket_stone D v q w r g k

end Beacon
end OAI.NumberTheory.BSD.C07.Local
