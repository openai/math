module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Journey
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Gate.StepGate

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Table packets sent over a field-field/year address
-/

open RaceFrames
namespace Journey
open Filter
open scoped Ac

variable {E : RaceFrames} {Δ : Type} {D : UFrame Δ}
  {B : Ac.{0}} [Abel B] [Measured B] [Tensor B] [TensorMeasured B]
  [Serre.Available.{0}]
  {Ω : Store.{0}} {V : Stock B Ω} {v : V.F.Scales 1}


abbrev InBox (X Y : (Hub E D B).cat) :=
  ∀ i d, Mor ((X.rep i).rep d) ((Y.rep i).rep d)

variable (j : Journey E D V v)

section
variable (X Y Z W : (Hub E D B).cat)

def pkt (f : InBox X Y) : Mor (j.go.j X) (j.go.j Y) :=
  j.go.j.map ((Hub E D B).double _ X Y f)

theorem pkt_congr {f g : InBox X Y} (h : ∀ i d, f i d = g i d) :
    j.pkt X Y f = j.pkt X Y g :=
  congrArg _ (funext fun i => funext (h i))

theorem pkt_id : j.pkt X X (fun _ _ => aid _) = aid _ := by
  simp only [pkt,ULPlan.double,ULPlan.map_aid,AF.map_aid]

theorem pkt_seq (f : InBox X Y) (g : InBox Y Z) :
    j.pkt X Y f ≫ₐ j.pkt Y Z g = j.pkt X Z (fun i d => f i d ≫ₐ g i d) := by
  unfold pkt ULPlan.double
  rw [← AF.map_seq,← ULPlan.map_seq]
  congr 1
  apply ULPlan.map_congr
  intro i
  rw [← ULPlan.map_seq]

theorem pkt_tensor (f : InBox X Y) (g : InBox Z W) :
    j.pkt X Y f ⊗ₐ j.pkt Z W g =
      j.pkt (X ⊗ₒ Z) (Y ⊗ₒ W) (fun i d => f i d ⊗ₐ g i d) := by
  unfold pkt
  rw [ULPlan.double_tensor _ _ X Y Z W]
  have h := j.go.j.mul_nat ((Hub E D B).double _ X Y f) ((Hub E D B).double _ Z W g)
  erw [j.mul,j.mul,Mor.seq_aid,Mor.aid_seq] at h
  exact h

def pktIso (f : ∀ i d, IsoA ((X.rep i).rep d) ((Y.rep i).rep d)) :
    IsoA (j.go.j X) (j.go.j Y) where
  hom := j.pkt X Y (fun i d => (f i d).hom)
  inv := j.pkt Y X (fun i d => (f i d).inv)
  hom_inv := by simp [pkt_seq,pkt_id]
  inv_hom := by simp [pkt_seq,pkt_id]

abbrev ActiveBox := ∀ i d, j.q.stock.arr ((X.rep i).rep d) ((Y.rep i).rep d)

def pkg (f : j.ActiveBox X Y) : j.t.stock.arr (j.go.j X) (j.go.j Y) :=
  j.go.map (Gate.doubleRoll j.p j.h X Y f)

theorem pkg_congr {f g : j.ActiveBox X Y} (h : ∀ i d, f i d = g i d) :
    j.pkg X Y f = j.pkg X Y g := congrArg _ (funext fun i => funext (h i))

theorem pkg_seq (f : j.ActiveBox X Y) (g : j.ActiveBox Y Z) :
    j.pkg X Y f ≫ₐ j.pkg Y Z g = j.pkg X Z (fun i d => f i d ≫ₐ g i d) := by
  unfold pkg Gate.doubleRoll
  rw [← Gate.map_seq,← Session.roll_seq]
  congr 1
  apply Session.congr
  intro i
  rw [← Session.roll_seq]

theorem map_pkt (f : InBox X Y) :
    j.t.stock.F.map (j.pkt X Y f) = j.pkg X Y (fun i d => j.q.stock.F.map (f i d)) := by
  unfold pkg pkt
  rw [← j.go.passive,Gate.double_passive]

end

variable {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
  {U : Stock A Ω} {u : U.F.Scales 1} [U.Sound]
  (s : Session E.sF U u) (g : Gate U j.q.stock)
variable (X Y : (Stack E.sF A).cat)

/-- Travel as far as the hub. -/
@[instance_reducible]
def mid := (g.seq (Gate.diag j.p)).step s j.h

/-- Express line from sessions over a field gate. -/
@[instance_reducible]
def press := (j.mid s g).seq j.go

theorem press_roll (f : ∀ i, U.arr (X.rep i) (Y.rep i)) :
    (j.press s g).map (s.roll X Y f) =
      j.pkg ((j.mid s g).j X) ((j.mid s g).j Y) (fun i _ => g.map (f i)) := by
  unfold press mid
  rw [Gate.seq_map,Gate.step_roll]
  rfl

theorem press_passive (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (j.press s g).j.map ((Stack E.sF A).map X Y f) =
      j.pkt ((j.mid s g).j X) ((j.mid s g).j Y) (fun i _ => g.j.map (f i)) := by
  apply congrArg j.go.j.map
  refine ((g.seq (Gate.diag j.p)).jump_raw s j.h X Y f).trans ?_
  unfold ULPlan.double
  apply ULPlan.map_congr
  intro i
  exact D.rankedDiag_map _ (g.j.map (f i))

omit [U.Sound] [Abel A] [Measured A] [TensorMeasured A] in
private theorem seqUnit :
    (g.seq (Gate.diag j.p)).j.unit.hom =
      (Stack D _).map _ _ (fun _ => g.j.unit.hom) := by
  let d := D.rankedDiagT (Stack E.fieldF B).cat
  change d.unit.hom ≫ₐ d.map _ = _
  unfold d
  rw [D.rankedDiagT_unit,IsoA.refl_hom,Mor.aid_seq]
  exact D.rankedDiag_map _ g.j.unit.hom

theorem press_unit :
    (j.press s g).j.unit.hom =
      j.pkt (tUnit _) ((j.mid s g).j (tUnit _)) (fun _ _ => g.j.unit.hom) := by
  change j.go.j.unit.hom ≫ₐ j.go.j.map ((j.mid s g).j.unit.hom) = _
  erw [j.unit,Mor.aid_seq]
  apply congrArg j.go.j.map
  refine ((g.seq (Gate.diag j.p)).jump_unit s j.h).trans ?_
  unfold ULPlan.double
  apply ULPlan.map_congr
  intro i
  exact seqUnit j g

omit [U.Sound] [Abel A] [Measured A] [TensorMeasured A] in
private theorem seqMul (Z W : A) :
    ((g.seq (Gate.diag j.p)).j.mul Z W).hom =
      (Stack D _).map _ _ (fun _ => (g.j.mul Z W).hom) := by
  let d := D.rankedDiagT (Stack E.fieldF B).cat
  change (d.mul _ _).hom ≫ₐ d.map _ = _
  unfold d
  erw [D.rankedDiagT_mul,IsoA.refl_hom,Mor.aid_seq]
  exact D.rankedDiag_map _ (g.j.mul Z W).hom

theorem press_mul :
    ((j.press s g).j.mul X Y).hom =
      j.pkt ((j.mid s g).j X ⊗ₒ (j.mid s g).j Y) ((j.mid s g).j (X ⊗ₒ Y))
        (fun i _ => (g.j.mul (X.rep i) (Y.rep i)).hom) := by
  change (j.go.j.mul _ _).hom ≫ₐ j.go.j.map ((j.mid s g).j.mul X Y).hom = _
  erw [j.mul,Mor.aid_seq]
  apply congrArg j.go.j.map
  refine ((g.seq (Gate.diag j.p)).jump_mul s j.h X Y).trans ?_
  unfold ULPlan.double
  apply ULPlan.map_congr
  intro i
  exact seqMul j g _ _

end Journey
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
