module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Journey.Express
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bridge

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Route core chart along express line

Conjugating isos are packets of the year-round ones.
-/

open Filter RaceFrames
open scoped Ac

namespace Journey

@[instance_reducible]
def mate {I : Type} {D : UFrame I} {A : Ac} [Abel A] [Measured A] [Serre.Available]
    (X : (Stack D A).cat) {y : I → A} (f : ∀ i, IsoA (X.rep i) (y i)) :
    (Stack D A).cat :=
  (Stack D A).obj y (by
    obtain ⟨b,h⟩ := (D.ranked_ok _ _).mp ((Stack D A).ok_rep X)
    exact (D.ranked_ok _ _).mpr ⟨b,h.mono fun i e => ((len A).iso (f i)).symm.le.trans e⟩)

@[instance_reducible]
def twin {I K : Type} {D : UFrame I} {F : UFrame K} {A : Ac} [Abel A] [Measured A]
    [Serre.Available] (X : (Gate.Duo D F A).cat) {y : I → K → A}
    (f : ∀ i k, IsoA ((X.rep i).rep k) (y i k)) :
    (Gate.Duo D F A).cat :=
  mate X (y := fun i => mate (X.rep i) (f i))
    (fun i => (Stack F A).iso _ _ (f i))

variable {E : RaceFrames} {Δ : Type} {D : UFrame Δ}
  {K A B : Ac.{0}} [Tensor K]
  [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
  [Abel B] [Measured B] [Tensor B] [TensorMeasured B]
  [Serre.Available.{0}] {Ω : Store.{0}}
  {x : Case K A Ω} {y : Case K B Ω} {u : x.w.F.Scales 1} {v : y.w.F.Scales 1}
  [x.w.Sound]
  (j : Journey E D y.w v) (s : Session E.sF x.w u)
  {g : Gate x.w j.q.stock} {c : Chart E.Field x y}
  (b : Bridge j.q g c)

variable (X Y : x.Obj E.sF)

@[instance_reducible]
def east : (Hub E D B).cat :=
  twin ((j.mid s g).j X.get) (fun i _ => b.iso (X.val i))

@[instance_reducible]
def arrival : y.Obj (E.tableF D) :=
  ⟨fun k => X.val k.1.1, (Stack _ _).ok_rep (j.go.j (j.east s b X))⟩

def visa : IsoA ((j.press s g).j X.get) (j.arrival s b X).get :=
  j.pktIso ((j.mid s g).j X.get) (j.east s b X) (fun i _ => b.iso (X.val i))

theorem visa_hom :
    (j.visa s b X).hom = j.pkt ((j.mid s g).j X.get) (j.east s b X)
      (fun i _ => (b.iso (X.val i)).hom) := rfl

theorem visa_unit :
    (j.press s g).j.unit.hom ≫ₐ
      (j.press s g).j.map (x.unity E.sF).hom ≫ₐ
        (j.visa s b (x.unit E.sF)).hom =
      (y.unity (E.tableF D)).hom := by
  let X := x.unit E.sF
  have e : (y.unity (E.tableF D)).hom =
      j.pkt (tUnit _) (j.east s b X) (fun _ _ => (y.unity E.fieldF).hom) :=
    (j.raw_passive (tUnit _) (j.east s b X) (fun _ _ _ => y.wire.unit.hom)).symm
  rw [j.press_unit, visa_hom, show (x.unity E.sF).hom =
    (Stack E.sF A).map (tUnit _) X.get (fun _ => x.wire.unit.hom) from rfl,
    j.press_passive]
  erw [j.pkt_seq,j.pkt_seq]
  exact (j.pkt_congr _ _ (fun _ _ => b.unit)).trans e.symm

theorem visa_mul :
    ((j.press s g).j.mul X.get Y.get).hom ≫ₐ
      (j.press s g).j.map (Case.mul X Y).hom ≫ₐ
        (j.visa s b (Case.tensor X Y)).hom =
      (j.visa s b X).hom ⊗ₐ (j.visa s b Y).hom ≫ₐ
        (Case.mul (j.arrival s b X) (j.arrival s b Y)).hom := by
  have e : (Case.mul (j.arrival s b X) (j.arrival s b Y)).hom =
      j.pkt (j.east s b X ⊗ₒ j.east s b Y) (j.east s b (Case.tensor X Y))
        (fun i _ =>
          (Case.mul (y.tag E.fieldF (X.val i)) (y.tag E.fieldF (Y.val i))).hom) :=
    (j.raw_passive (j.east s b X ⊗ₒ j.east s b Y) (j.east s b (Case.tensor X Y))
      (fun i _ _ => (y.wire.mul (X.val i) (Y.val i)).hom)).symm
  rw [j.press_mul,visa_hom,visa_hom,visa_hom,e,show (Case.mul X Y).hom =
    (Stack E.sF A).map (X.get ⊗ₒ Y.get) (Case.tensor X Y).get
      (fun i => (x.wire.mul (X.val i) (Y.val i)).hom) from rfl, j.press_passive]
  erw [j.pkt_tensor,j.pkt_seq,j.pkt_seq,j.pkt_seq]
  exact j.pkt_congr _ _ (fun i _ => b.tensor (X.val i) (Y.val i))

variable [y.w.Sound]

theorem visa_natural (f : ∀ i, x.stock.arr (X.val i) (Y.val i))
    (f' : ∀ k : E.Table Δ, y.stock.arr (X.val k.1.1) (Y.val k.1.1))
    (h : Clears (E.tableF D) (c ∘ erase) (fun k => f k.1.1) f') :
    (j.press s g).map (Case.lift s X Y f) ≫ₐ j.t.stock.F.map (j.visa s b Y).hom =
      j.t.stock.F.map (j.visa s b X).hom ≫ₐ
        Case.lift j.t (j.arrival s b X) (j.arrival s b Y) f' := by
  choose a hc he using fun i => b.aligns (f i)
  have h' : Clears (E.tableF D) (c ∘ erase) (fun k => f k.1.1)
      (fun k => a k.1.1 (erase k)) := by
    intro N hN
    apply (E.table_eventually D).mpr
    exact Eventually.of_forall fun i => Eventually.of_forall fun _ => hc i hN
  have e : Case.lift j.t (j.arrival s b X) (j.arrival s b Y) f' =
      j.pkg (j.east s b X) (j.east s b Y)
        (fun i _ => Case.lift j.q (y.tag E.fieldF (X.val i)) (y.tag E.fieldF (Y.val i)) (a i)) :=
    ((clears_iff j.t _ (j.arrival s b X) (j.arrival s b Y) _ _ _ h').mp h).symm.trans
      (j.raw (j.east s b X) (j.east s b Y) (fun i _ => a i)).symm
  rw [visa_hom,visa_hom,e,show Case.lift s X Y f = s.roll X.get Y.get f from rfl,j.press_roll]
  erw [j.map_pkt,j.map_pkt,j.pkg_seq,j.pkg_seq]
  exact j.pkg_congr _ _ (fun i _ => he i)

def route (b : Bridge j.q g c) :
    (j.press s g).Reads (fun k => k.1.1) (c ∘ erase) where
  ok X := (j.arrival s b X).property
  iso := j.visa s b
  unit := j.visa_unit s b
  tensor := j.visa_mul s b
  natural X Y := j.visa_natural s b X Y

end Journey
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
