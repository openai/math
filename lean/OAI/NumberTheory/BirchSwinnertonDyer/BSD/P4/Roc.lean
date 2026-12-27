module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Fixture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Loft

/-!
# Preparing the augmentation of arithmetic vertical output

`Roc`: choosing marks on a loft. We lift the vertical output and keep
track of columns (marking cycles) for later augmentation.
`Roc.pre`: the pre-graph pair.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rec.Stack

variable {C : Type*} [Category* C] [Preadditive C] (R : Stack C)

/-- Identification of Lie with the zeroth slot. -/
def foot (s : ℝ) : R.J ≅ (R.slot s).term 0 where
  hom := (R.lie s).hom ≫ ((R.slot s).sum 0).inr
  inv := ((R.slot s).sum 0).snd ≫ (R.lie s).inv
  hom_inv_id := by simp
  inv_hom_id := by
    apply ((R.slot s).sum 0).hom_ext'
    · exact (R.neg s (by decide)).eq_of_src _ _
    · simp

@[reassoc]
lemma foot_slide (s t : ℝ) :
    (R.foot s).hom ≫ R.slide s t 0 = (R.foot t).hom := by
  simp [foot, slide]

lemma map_foot {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] (s : ℝ) :
    F.mapIso (R.foot s) = (R.image F).foot s := by
  ext
  exact F.map_comp _ _

end BSD.P4.Rec.Stack

namespace BSD.P4.Graph

open Rec Depth

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} {r : Regime}
  [T.Law] [T.RankComplete] [T.integral.RankComplete]
  {R : Stack (RCat T r)} {q : Reactor R}

/-- A loft with an `ι`-family of marking cycles. -/
structure Roc (ι : Type) [Fintype ι] (W : SCat T r) (L : Loft q) where
  cost : L.Outlay
  pot : q.Potent
  mark : ι → ((SCat.forget T r).obj W ⟶ L.slot.term 1)
  potent (j) : (mark j).Potent
  cycle (j) : mark j ≫ L.vert.d 1 = 0

namespace Roc

variable {ι : Type} [Fintype ι] {W : SCat T r} {L : Loft q}
variable (a : Roc ι W L)

abbrev stack := R.raiseStrong a.pot.stack

abbrev D : Slots (SCat T r) :=
  L.P.raiseStrong ⟨a.cost.P.easy.sum.potent⟩

abbrev X : Slots (SCat T r) :=
  L.slot.raiseStrong ⟨a.cost.slot.easy.sum.potent⟩

abbrev low : Slots (SCat T r) :=
  a.stack.slot L.start

@[instance_reducible]
def base : Layers a.D a.low a.X where
  lane i := (L.legs.lane i).raiseStrong (a.cost.legs.potent i)

lemma forget_base : a.base.image (SCat.forget T r) = L.legs := rfl

def raised (j : ι) : W ⟶ a.X.term 1 :=
  (a.mark j).raiseStrong (a.potent j)

def d (i : ℤ) : a.X.term i ⟶ a.X.term (i+1) :=
  (L.vert.d i).raiseStrong (a.cost.d.potent i)

local notation "π" => SCat.forget T r

lemma forget_d (i : ℤ) : (π).map (a.d i) = L.vert.d i := rfl
lemma forget_raised (j : ι) : (π).map (a.raised j) = a.mark j := rfl
lemma forget_seat (i : ℤ) : (a.base.seat i).image π = L.legs.seat i :=
  a.base.image_seat _ _

lemma sq (i : ℤ) : a.d i ≫ a.d (i+1) = 0 :=
  viaForget (L.vert.sq i)

lemma cycle_v (j : ι) : a.raised j ≫ a.d 1 = 0 :=
  viaForget (a.cycle j)

lemma lowD {n : ℤ} (h : n ≤ 0) : IsZero (a.D.lane n) :=
  zero_raiseStrong (a.cost.P.easy.lane.integral n) (a.cost.lowP h)

lemma zeroD : IsZero (a.D.term 0) :=
  a.D.term_zero _ (a.lowD (by decide)) (a.lowD le_rfl)

lemma lowX {n : ℤ} (h : n < 0) : IsZero (a.X.lane n) := by
  rw [IsZero.iff_id_eq_zero]
  apply (a.base.lane n).hom_ext
  · exact (a.lowD h.le).eq_of_tgt _ _
  · exact (a.stack.neg L.start h).eq_of_tgt _ _

lemma negX {i : ℤ} (h : i < 0) : IsZero (a.X.term i) :=
  a.X.term_zero _ (a.lowX (by omega)) (a.lowX h)

/-! ## Pre interface

After boosting to strong arithmetic, map to strong lattice depth. -/

variable {P : Probe.{0}} [P.Saturated] (F : SCat T r ⥤ Strong P) [F.Additive]

@[instance_reducible]
def pre : Pre (a.low.image F) where
  D := a.D.image F
  X := a.X.image F
  base := a.base.image F
  d i := F.map (a.d i)
  sq i := by rw [← F.map_comp, a.sq, F.map_zero]
  zero := F.map_isZero a.zeroD

variable {p : Nat.Primes} (K : Landing.Fleet P p .H)

lemma cx_d (i : ℤ) :
    ((a.pre F).cx K).d i (i+1) = (F ⋙ K.rev).map (a.d i) :=
  (a.pre F).cx_d K i

lemma frame (i : ℤ) :
    (a.pre F).frame K i = (a.base.seat i).image (F ⋙ K.rev) :=
  (a.base.image_seat i (F ⋙ K.rev)).symm

lemma d_zero : a.d 0 = 0 :=
  viaForget a.cost.pad

end Roc
end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
