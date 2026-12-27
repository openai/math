module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WideBead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotColumns

/-!
# Luggage and moving-leg actions

Let E be a jet-coordinatized object on pool P (the luggage). At a bead B
with disjoint reserve, it gives an object on the bead, by external tensor
with B's scalar line. We use tight knots to present this external product
(called a Camp).

If the bead moves (moves along a mask test to another bead), ask for a
bridge on the bead objects whose p-adic is the tensor of the scalar leg
motion with 1 in jet coordinates. This condition is inherited by split
subs and quotients; it is this interval condition which will also give the
desired mask action on E itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

open Log P4 Bead

variable {C : Context} {P : Pool C}

structure Lug (P : Pool C) where
  X : Raw C.R.AQ
  over : X.over (C.R.paletteAQ.live P.supp)
  V (p : Nat.Primes) : Type
  [add (p : Nat.Primes) : AddCommGroup (V p)]
  [moduleInst (p : Nat.Primes) : Module ℚ_[p] (V p)]
  jet (p : Nat.Primes) : Columns ℚ_[p] (V p) (OneWire C.R p) (X.toFinite p)
  lit (p : Nat.Primes) : (jet p).Over ((C.R.paletteFPlus p).live P.supp)

attribute [instance] Lug.add Lug.moduleInst

namespace Lug

structure Camp (L : Lug P) (B : HeadBead C) where
  X : Raw C.R.AQ
  k : Knot B.S L.X X
  tight : k.Tight
  away : Disjoint B.supp P.supp

variable {L M : Lug P} {B B' : HeadBead C}

lemma hasCamp (L : Lug P) (d : Disjoint B.supp P.supp) : Nonempty (L.Camp B) :=
  let c := (C.R.paletteAQ.live).crossUnion d
  let x : RawOver (C.R.paletteAQ.live B.supp) := RawOver.lift _ B.S_over
  let y : RawOver (C.R.paletteAQ.live P.supp) := RawOver.lift _ L.over
  ⟨⟨_, _, Knot.tight_ofIso (A := x) (B := y) c (.refl _), d⟩⟩

namespace Camp

variable (A : L.Camp B) (D : M.Camp B)

/-- Jet coordinates on the leg via the horizontal identification. -/
def jet (p : Nat.Primes) : Columns ℚ_[p] (L.V p) (B.S.toFinite p) (A.X.toFinite p) :=
  (A.tight.push (C.R.af p)).columns ((Pool.simple_unit_finite C p).tight _)
    (((C.R.paletteFPlus p).live).crossUnion A.away) (B.S_over.toFinitePlus p) (L.lit p)

def map (a : L.X ⟶ M.X) : A.X ⟶ D.X := A.k.map D.k (𝟙 _) a

lemma map_section (a : L.X ⟶ M.X) (s : M.X ⟶ L.X) (e : a ≫ s = 𝟙 _)
    (hs : s.over (C.R.paletteAQ.live P.supp)) :
    A.map D a ≫ D.map A s = 𝟙 _ := by
  rw [map, map, D.tight.map_comp _ _ ((C.R.paletteAQ.live).crossUnion D.away) B.S_over B.S_over.id hs,
    Category.id_comp, e, A.tight.map_id]

section
variable {a : L.X ⟶ M.X} (ha : a.over (C.R.paletteAQ.live P.supp)) (p : Nat.Primes)
include ha

lemma map_col {v w}
    (h : (L.jet p).col v ≫ a.toFinite p = (M.jet p).col w) :
    (A.jet p).col v ≫ (A.map D a).toFinite p = (D.jet p).col w := by
  have b := B.S_over.toFinitePlus p
  rw [jet, jet, Knot.Tight.columns_col, Knot.Tight.columns_col, map, Proj.Hom.toFinite,
    Knot.push_map, (Raw.baseChange _).map_id,
    (A.tight.push _).map_comp _ _ (((C.R.paletteFPlus p).live).crossUnion A.away) b b.id (ha.toFinitePlus p),
    h, Category.id_comp]

end

variable (U : C.R.sat.C)

def chart (p : Nat.Primes) :
    Columns ℚ_[p] (L.V p) ((faceFunctor U p).obj B.S) ((faceFunctor U p).obj A.X) :=
  (A.jet p).push (nearFunctor C.R U p)

lemma natural (p : Nat.Primes) {a : L.X ⟶ M.X} (ha : a.over (C.R.paletteAQ.live P.supp))
    (r : L.V p →ₗ[ℚ_[p]] M.V p)
    (h : ∀ v, (L.jet p).col v ≫ a.toFinite p = (M.jet p).col (r v)) :
    (faceFunctor U p).map (A.map D a) =
      (A.chart U p).tensor (D.chart U p) (𝟙 _) r := by
  refine (A.chart U p).col_ext (fun v => ?_)
  rw [Columns.col_tensor, Category.id_comp]
  exact ((nearFunctor C.R U p).map_comp ..).symm.trans
    (congrArg (nearFunctor C.R U p).map (A.map_col D ha p (h v)))

variable {U} (A' : L.Camp B') (D' : M.Camp B') (f : Bridge U B.S B'.S)

def lift (p : Nat.Primes) :=
  (A.chart U p).tensor (A'.chart U p) (f.face p) .id

/-- There is a bridge realizing the tensor action in jet coordinates. -/
def Crosses : Prop :=
  ∃ g : Bridge U A.X A'.X, ∀ p, g.face p = A.lift A' f p

variable {A A' D D' f}

section
variable {a : L.X ⟶ M.X} {s : M.X ⟶ L.X}
  (ha : a.over (C.R.paletteAQ.live P.supp)) (hs : s.over (C.R.paletteAQ.live P.supp))
  (r : ∀ p : Nat.Primes, L.V p →ₗ[ℚ_[p]] M.V p)
  (h : ∀ p v, (L.jet p).col v ≫ a.toFinite p = (M.jet p).col (r p v))
include ha h

lemma lift_square (p) :
    A.lift A' f p ≫ (faceFunctor U p).map (A'.map D' a) =
      (faceFunctor U p).map (A.map D a) ≫ D.lift D' f p := by
  rw [A'.natural _ U p ha _ (h p), A.natural _ U p ha _ (h p),
    lift, lift, Columns.tensor_comp, Columns.tensor_comp, Category.comp_id, Category.id_comp]
  rfl

lemma Crosses.quot (e : s ≫ a = 𝟙 _) (k : A.Crosses A' f) : D.Crosses D' f := by
  obtain ⟨g, hg⟩ := k
  obtain ⟨g', _, hg'⟩ := Bridge.desc _ _ (D.map_section A _ _ e ha)
    (g.comp (Bridge.send U (A'.map D' a))) (D.lift D' f)
    (fun p => by rw [Bridge.face_comp, Bridge.face_send, hg]; exact lift_square ha r h p)
  exact ⟨_, hg'⟩

include hs in
lemma Crosses.sub (e : a ≫ s = 𝟙 _) (k : D.Crosses D' f) : A.Crosses A' f := by
  obtain ⟨g, hg⟩ := k
  obtain ⟨g', _, hg'⟩ := Bridge.lift _ _ (A'.map_section D' _ _ e hs)
    ((Bridge.send U (A.map D a)).comp g) (A.lift A' f)
    (fun p => by rw [Bridge.face_comp, Bridge.face_send, hg]; exact (lift_square ha r h p).symm)
  exact ⟨_, hg'⟩

end

lemma Crosses.change {W : L.Camp B} {W' : L.Camp B'}
    (k : A.Crosses A' f) : W.Crosses W' f :=
  k.quot L.over.id (fun _ => .id)
    (fun p v => by
      rw [Proj.Hom.toFinite, (Raw.baseChange _).map_id, Category.comp_id]; rfl)
    (Category.id_comp _)

end Camp

end Lug
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
