module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Bow
public import OAI.NumberTheory.Langlands.StorageFinite
public import OAI.NumberTheory.Langlands.LatticeModifications.Rezone

/-!
# Bays for auxiliary storage

Use a fixed move to uncompress storage on print edges.
When its image is exactly the seed bay, this supports full staff
operations. Working on the same plate permits using both identity
and exact compression (and e.g. working with a smaller plate in a
larger bay).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}

/-- Arrow level uncompression (when available). -/
def free {N C : Ac} [Tensor N] {F : AF N C} {A : Active F}
    (D : Stored S A) (m : S.Move) {X Y} :
    Mor (F X) (F Y) → Mor (F X) (F Y) :=
  Function.invFun (D.move m)

section
omit [Serre.Available]
variable {N C : Ac} [Tensor N] {F : AF N C} {A : Active F}
    (D : Stored S A) (m : S.Move) {X Y} (f : Mor (F X) (F Y))

theorem free_move : free D m (D.move m f) = f := Function.leftInverse_invFun (D.move_injective m) f

theorem free_one : free D 1 f = f := by simpa using free_move D 1 f

theorem move_free [S.Pulls] (hf : D.Supports (S.act m ⊤) f) :
    D.move m (free D m f) = f := by
  obtain ⟨g, _, e⟩ := hf.storage.pull
  change D.move m g = f at e
  rw [←e, free_move]

end

/-- The move contains the seed region. -/
def Bay (L : Layout S) (m : S.Move) : Prop := L.regionSeed ≤ S.act m ⊤

/-- Exact compression. -/
def Snug (L : Layout S) (m : S.Move) : Prop := L.regionSeed = S.act m ⊤

omit [Serre.Available] in
theorem bay_one (L : Layout S) : Bay L 1 := by simp [Bay]

namespace Bow

variable (z F L)

abbrev Edge (u v : z.Cell F L) := (z.plate F L).edge u v

abbrev atom (u : z.Cell F L) (i : I) :=
  (z.grain u.y u.X).atom i

def trace {u v} (e : z.Edge F L u v) (i : I) :
    Ent (z.gear i) (x.B i).A (z.atom F L u i) (z.atom F L v i) :=
  ((z.grove F L).shoot _ e).val i

theorem legal' {a c} (e : (z.seeds F L).edge a c) :
    (z.hedge F L).Legal ((z.grove F L).shoot _ e) := by
  cases e with
  | horizontal f _ => exact f.legal
  | vertical =>
    refine ⟨.of_forall fun _ => le_rfl, .of_forall ?_, .of_forall fun _ => trivial⟩
    intro i
    let Z := Bench.Zone.placed (x.B i) L.regionSeed
    exact Z.ofEq (t := 0) rfl ((x.B i).s.supports_aid _ _)

variable {z F L}

@[instance_reducible]
def read {u v} (e : z.Edge F L u v) : z.Arrow F L u v where
  shoot := z.trace F L e
  legal := legal' z F L e

namespace Arrow

variable {u v w : z.Cell F L}

abbrev atYear (e : z.Arrow F L u v) (i : I) :
    Ent (z.gear i) (x.B i).A (z.atom F L u i) (z.atom F L v i) :=
  e.shoot.val i

def seq (e : z.Arrow F L u v) (f : z.Arrow F L v w) : z.Arrow F L u w where
  shoot := e.shoot.seq f.shoot
  legal := {
    width := (e.legal.width.and f.legal.width).mono fun _ h => le_trans h.1 h.2
    supports := (e.legal.supports.and f.legal.supports).mono fun i h =>
      (Bench.Zone.placed _ _).ent_seq (f' := e.atYear i) (t' := f.atYear i) h.1 h.2
    accepts := .of_forall fun _ => trivial
  }

def lay (e : z.Arrow F L u v) (V : x.Spool) : z.Arrow F L (u.lay V) (v.lay V) where
  shoot i := (e.atYear i).whiskL (V.1 i)
  legal := {
    width := e.legal.width
    supports := e.legal.supports.mono fun i h =>
      (Bench.Zone.placed _ _).whiskL (t := e.atYear i) h _
    accepts := .of_forall fun _ => trivial
  }

end Arrow

end Bow

/-- An annual representative in the seed region. -/
structure Parcel (L : Layout S) (V W : x.Spool) where
  val : Bench.Thread.Arr V W
  supports : ∀ᶠ i in U.f, (x.B i).s.Supports L.regionSeed (val i)

namespace Parcel

variable {V W : x.Spool}

def arr (f : Parcel L V W) : x.Ws.arr V W := x.cast V W f.val

theorem supports_arr (f : Parcel L V W) :
    x.Ws.stored.Supports (U.std L.regionSeed) f.arr :=
  x.supports_cast _ _ _ _ f.supports

def arrow (f : Parcel L V W) (y : z.Y F L) : z.Arrow F L ⟨y, V⟩ ⟨y, W⟩ where
  shoot := Shoot.fromWire _ _ _ rfl f.val
  legal := {
    width := .of_forall fun _ => le_rfl
    supports := f.supports.mono fun _ h => (Bench.Zone.placed _ _).ofEq (t := 0) (by rfl) h
    accepts := .of_forall fun _ => trivial
  }

variable {m : S.Move} (hm : S.act m ⊤ ≤ L.regionSeed)

def pack (f : x.Ws.arr V W) : Parcel L V W where
  val i := (x.B i).s.move m ((x.cast_surj _ _ f).choose i)
  supports := .of_forall fun _ => (Stored.supports_move ..).mono hm

theorem arr_pack (f : x.Ws.arr V W) :
    (pack hm f).arr = x.Ws.stored.move (U.std m) f := by
  unfold arr pack
  dsimp only
  rw [x.cast_move, (x.cast_surj _ _ f).choose_spec]
  rfl

end Parcel

namespace Bow

variable {m : S.Move}

def steer (hm : Snug L m) (n : (Brine.store S U).Move) {u v}
    (e : z.Arrow F L u v) : z.Arrow F L u v where
  shoot i := .mk ((x.B i).s.move m ((x.B i).s.move (UFrame.Germ.rep n i)
    (free (x.B i).s m (e.atYear i).arr)))
  legal := {
    width := e.legal.width
    supports := .of_forall fun _ => (Stored.supports_move ..).mono hm.symm.le
    accepts := .of_forall fun _ => trivial
  }

variable (z F L)

/-- Fixed chain syntax. -/
def chain : (z.plate F L).Chain where
  seq e f := z.write F L ((read e).seq (read f))

/-- Fixed staff syntax. -/
def staff (hm : Snug L m) : Press.Staff x.Ws (z.plate F L) where
  emit y _ _ f := z.write F L ((Parcel.pack hm.symm.le f).arrow y)
  move n _ _ e := z.write F L (steer hm n (read e))
  lay V _ _ e := z.write F L ((read e).lay V)

end Bow
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
