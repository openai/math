module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Layout.Reblock
public import OAI.NumberTheory.Langlands.PPLengthBasic
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.RawPP.Over
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
import OAI.NumberTheory.Langlands.RankPP.RankRescale

/-!
# Reading physical predicates in normalized blocked systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Layout

open Mat

variable (L : Layout) {X Y Z : Word} {a b : Mat}

def size (X : Word) : ℝ := Fintype.card (Idx (L.mat X))

theorem pos (X : Word) : 0 < L.size X := Nat.cast_pos.mpr Fintype.card_pos

theorem size_pair (X Y : Word) : L.size (X.pair Y) = L.size X * L.size Y := by
  unfold size
  rw [← Nat.cast_mul, ← Fintype.card_prod]
  rfl

theorem size_target (f : X.Ar Y) : L.size Y = Fintype.card (L.Copy f) * L.size X := by
  let u : L.Copy f × Idx (L.mat X) → Idx (L.mat Y) := fun p => p.1.run p.2
  have h : Function.Bijective u := by
    constructor
    · exact fun _ _ e => Prod.ext (joint e).1 (joint e).2
    · intro y
      obtain ⟨v, x, rfl⟩ := L.exists_copy f y
      exact ⟨(v, x), rfl⟩
  unfold size
  rw [← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr (Equiv.ofBijective u h)]

theorem len_extend (S : RankPP Mat) (f : X.Ar Y) (p : S.pred (L.block X a)) :
    S.len (L.extend S.toPP f p) = Fintype.card (L.Copy f) * S.len p :=
  (S.len.block_sum (L.split f a) (fun _ => p)).trans (by simp [nsmul_eq_mul])

/-- A normalized copy of a subsystem in physical arrays. -/
structure Booth (S : RankPP Mat) (X : Word) (U : S.Closed) where
  store : RankPP Mat
  view : store.Over (L.block X) S
  inj {a : Mat} : Function.Injective (view.app (X := a))
  mem {a : Mat} (p : store.pred a) : U.mem (view p)
  onto {a : Mat} {x : S.pred (L.block X a)} : U.mem x → ∃ p, view p = x
  len {a : Mat} (p : store.pred a) : S.len (view p) = L.size X * store.len p

theorem exists_booth (S : RankPP Mat) (X : Word) (U : S.Closed) :
    Nonempty (L.Booth S X U) := by
  let T := U.rankPP.pull (L.block X)
  let i := (U.incl.pull (L.block X)).asOver
  exact ⟨{
    store := ⟨T.toPP, _, T.strict_rescale _ (inv_pos.mpr (L.pos X))⟩
    view := i
    inj := fun h => U.incl_injective h
    mem := fun p => p.2
    onto := fun {a x} h => ⟨⟨x, h⟩, rfl⟩
    len := fun p => (mul_inv_cancel_left₀ (L.pos X).ne' (S.len (U.incl p))).symm
  }⟩

/-- Use choice to hide the predicate copy carrying a rescaled length,
to avoid instance diamonds. -/
def booth (S : RankPP Mat) (X : Word) (U : S.Closed) : L.Booth S X U :=
  Classical.choice (L.exists_booth S X U)

namespace Booth

variable {L} {S : RankPP Mat} {U V : S.Closed}
variable (B : L.Booth S X U)

def wrap (x : S.pred (L.block X a)) (h : U.mem x) : B.store.pred a :=
  (B.onto h).choose

@[simp] theorem view_wrap (x : S.pred (L.block X a)) (h : U.mem x) :
    B.view (B.wrap x h) = x := (B.onto h).choose_spec

theorem injective : B.view.toHom.Injective := fun {_} => B.inj

theorem le_iff {p q : B.store.pred a} : B.view p ≤ B.view q ↔ p ≤ q :=
  B.injective.le_iff

theorem gap_view (p q : B.store.pred a) :
    S.len.gap (B.view p) (B.view q) = L.size X * B.store.len.gap p q := by
  simp only [RawPP.Length.gap, ← B.view.app_inf, B.len, mul_sub]

theorem dist_view (p q : B.store.pred a) :
    dist (B.view p) (B.view q) = L.size X * dist p q := by
  rw [S.dist_eq, B.store.dist_eq]
  simp only [RawPP.Length.dist, ← B.view.app_inf, ← B.view.app_sup, B.len, mul_sub]

variable (C : L.Booth S Y V)

/-- Pass along a word embedding acting on the physical arrays by renaming
wires, then passive copying. -/
structure Passage (f : X.Ar Y) (g : S.Hom S) where
  hom : B.store.Hom C.store
  view {a : Mat} (p : B.store.pred a) :
    C.view (hom p) = L.extend S.toPP f (g (B.view p))

theorem Passage.len {f : X.Ar Y} {g : S.Hom S}
    (hg : ∀ {a} (x : S.pred a), S.len (g x) = S.len x)
    (P : B.Passage C f g) (p : B.store.pred a) :
    C.store.len (P.hom p) = B.store.len p := by
  apply mul_left_cancel₀ (L.pos Y).ne'
  rw [← C.len, P.view, L.len_extend, hg, B.len, L.size_target f, mul_assoc]

def pass (f : X.Ar Y) (g : S.Hom S)
    (h : ∀ {a} (p : B.store.pred a), V.mem (L.extend S.toPP f (g (B.view p)))) :
    B.Passage C f g :=
  let k := (L.hom S.toPP f).comp ((g.pull _).comp B.view.toHom)
  have r : k.range ≤ C.view.toHom.range := by
    rintro a _ ⟨p, rfl⟩
    exact C.onto (h p)
  ⟨k.liftThrough C.view.toHom C.injective r,
    fun p => k.app_liftThrough C.view.toHom C.injective r p⟩

variable {S' : UnitPP ℝ} {U' : S'.Closed}

theorem size_one (B : L.Booth S'.toRankPP X U') :
    B.store.len (⊤ : B.store.pred Mat.one) = 1 := by
  apply mul_left_cancel₀ (L.pos X).ne'
  rw [← B.len, B.view.app_top, S'.len_top, mul_one]
  change (Fintype.card (Unit × Idx (L.mat X)) : ℝ) = _
  rw [Fintype.card_prod, Fintype.card_unit, one_mul]
  rfl

end Booth
end Layout
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
