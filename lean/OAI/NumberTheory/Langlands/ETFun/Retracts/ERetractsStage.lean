module

public import OAI.NumberTheory.Langlands.ETFun.EStage
public import OAI.NumberTheory.Langlands.EMeasuredRetract
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Reframed comparison to a return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ETFun

open scoped Ac

open Filter

variable {I : Type} {l : Filter I} {A B C : Ac.{0}} [Tensor A] [Tensor B] [Tensor C]

namespace Retracts

variable {G : ETFun l B C} {D : TFun C B} (r : G.Retracts D)

open Classical in
def anchor (X : C) : G.Frame (D X) (fun _ => X) where
  e i := if h : (r.back X i).IsIso then h.iso.inv else 0
  iso := by
    filter_upwards [r.iso X] with i h
    rw [dite_eq_left h]
    exact h.iso.inv_isIso

theorem anchor_back (X : C) :
    ∀ᶠ i in l, (r.anchor X).e i ≫ₐ r.back X i = aid _ := by
  filter_upwards [r.iso X] with i h
  dsimp only [anchor]
  rw [dite_eq_left h]; exact h.iso.inv_hom

theorem anchor_map {X Y} (f : Mor X Y) :
    (r.anchor X).Link (r.anchor Y) (D.map f) (fun _ => f) := by
  filter_upwards [r.anchor_back X,r.anchor_back Y,r.natural f,r.iso Y] with i a b h s
  rw [← s.cancel_right, Mor.seq_assoc, b, Mor.seq_aid, Mor.seq_assoc, h,
    ← Mor.seq_assoc, a, Mor.aid_seq]

theorem anchor_mul (X Y) :
    ((r.anchor X).mul (r.anchor Y)).Link (r.anchor (X ⊗ₒ Y)) (D.mul X Y).hom (fun _ => aid _) := by
  filter_upwards [r.anchor_back X,r.anchor_back Y,r.anchor_back (X ⊗ₒ Y),
    r.mul X Y,r.iso (X ⊗ₒ Y)] with i a b c h s
  dsimp only [Frame.mul]
  rw [Mor.aid_seq, ← s.cancel_right, c, Mor.seq_assoc, Mor.seq_assoc, h, tMap_seq_tMap,
    a,b,tMap_aid]

theorem anchor_unit :
    G.unitFrame.Link (r.anchor (tUnit C)) D.unit.hom (fun _ => aid _) := by
  filter_upwards [r.anchor_back _, r.unit,r.iso (tUnit C)] with i a h s
  rw [Mor.aid_seq, ← s.cancel_right, a, Mor.seq_assoc]
  exact h.symm

variable {d : TFun C A} {F : TFun A B} {o : A → I → C}

/-- A comparison D ≅ Fd makes any framed pullback along F a return on d. -/
def restage (x : ∀ X, G.Frame (F X) (o X)) (a : TI (d.seq F) D) :
    (stage F x).Retracts d where
  back X := (x (d X)).lift (r.anchor X) (a.app X).hom
  iso X := (Frame.link ..).isIso (a.app X).hom_isIso
  natural f :=
    ((stage_map F x _).seq (Frame.link ..)).equal
      ((Frame.link ..).seq (r.anchor_map f)) (a.natural f)
  mul X Y := by
    have b (X) := (x (d X)).link (r.anchor X) (a.app X).hom
    have h :=
      ((stage_mul F x ..).seq ((stage_map F x (d.mul X Y).hom).seq (b _))).equal
        (((b X).tensor (b Y)).seq (r.anchor_mul X Y))
        ((Mor.seq_assoc ..).symm.trans (a.mul X Y))
    exact h.mono fun i hi => hi.trans (Mor.seq_aid _)
  unit :=
    ((stage_unit F x).seq ((stage_map F x d.unit.hom).seq (Frame.link ..))).equal
      r.anchor_unit ((Mor.seq_assoc ..).symm.trans a.unit)

end Retracts
end OAI.NumberTheory.Langlands.ETFun
