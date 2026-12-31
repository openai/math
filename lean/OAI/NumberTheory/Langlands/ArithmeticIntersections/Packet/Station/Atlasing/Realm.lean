module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Layout.Booth.Vault
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.WordWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobileSupports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Local.Locality
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Word kit on finite contexts using physical block coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

/-- Common-unit presentation to read as a system on words.
Assign a physical wire to each position, consistently up to renaming. -/
structure Realm where
  L : Layout
  S : Space
  axis (X : Word) : X.pos → Wire
  inj (X) : Function.Injective (axis X)
  perm {X Y : Word} (f : X.Ar Y) : Sym
  perm_axis {X Y : Word} (f : X.Ar Y) (i) : perm f • axis X i = axis Y (f i)

namespace Realm

open Layout
open scoped Pointwise ENNReal

variable (R : Realm) {X Y Z : Word} {a b : Mat}

/-- Context subsystem on each word. -/
abbrev context (X : Word) := R.S.supportedOn (range (R.axis X))

abbrev desk (X : Word) := R.L.booth R.S.toRankPP X (R.context X)

@[implicit_reducible]
def sys (X : Word) : UnitPP ℝ where
  toRankPP := (R.desk X).store
  len_one := Booth.size_one (S' := R.S.toUnitPP) _

/-- The actual predicate in its physical block. -/
abbrev view : (R.sys X).Over (R.L.block X) R.S := (R.desk X).view

theorem supp (p : (R.sys X).pred a) :
    Supports (range (R.axis X)) (R.view p) := (R.desk X).mem _

/-- Place at the correct names for the embedding (before passively extending). -/
def move (f : X.Ar Y) (p : (R.sys X).pred a) : R.S.pred (R.L.block X a) :=
  R.perm f • R.view p

theorem supp_move (f : X.Ar Y) (p : (R.sys X).pred a) :
    Supports (range (R.axis Y ∘ f)) (R.move f p) := by
  refine ((R.supp p).smul (R.perm f)).mono ?_
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨i, (R.perm_axis f _).symm⟩

theorem len_move (f : X.Ar Y) (p : (R.sys X).pred a) :
    R.S.len (R.move f p) = R.L.size X * (R.sys X).len p :=
  (R.S.len_smul _ _).trans ((R.desk X).len p)

theorem codim_move (f : X.Ar Y) (p : (R.sys X).pred a) :
    R.S.len (⊤ : R.S.pred (R.L.block X a)) - R.S.len (R.move f p) =
      R.L.size X * ((R.sys X).len (⊤ : (R.sys X).pred a) - (R.sys X).len p) := by
  rw [← (R.desk X).view.app_top, (R.desk X).len, R.len_move, mul_sub]
  rfl

theorem move_apart (p : (R.sys X).pred a) (q : (R.sys Y).pred b) :
    Apart (R.move (X.inl Y) p) (R.move (X.inr Y) q) := by
  refine ⟨_, _, ?_, ?_, R.supp_move _ _, R.supp_move _ _, disjoint_left.mpr ?_⟩
  · exact Local.of_finite (finite_range _)
  · exact Local.of_finite (finite_range _)
  · rintro _ ⟨i, rfl⟩ ⟨j, e⟩
    cases R.inj _ e

theorem smul_extend (f : X.Ar Y) (g : Sym) (x : R.S.pred (R.L.block X a)) :
    g • R.L.extend R.S.toPP f x = R.L.extend R.S.toPP f (g • x) :=
  R.L.app_extend _ f (R.S.rename g) x

theorem supp_extended (f : X.Ar Y) (p : (R.sys X).pred a) :
    Supports (range (R.axis Y)) (R.L.extend R.S.toPP f (R.move f p)) := by
  intro g hg
  rw [R.smul_extend, R.supp_move _ _ g (fun _ ⟨i, e⟩ => hg _ ⟨f i, e⟩)]

def passage (f : X.Ar Y) :
    (R.desk X).Passage (R.desk Y) f (R.S.rename (R.perm f)) :=
  Booth.pass _ _ _ _ (R.supp_extended f)

def cyl (f : X.Ar Y) : (R.sys X).Hom (R.sys Y) :=
  (R.passage f).hom

theorem view_cyl (f : X.Ar Y) (p : (R.sys X).pred a) :
    R.view (R.cyl f p) = R.L.extend R.S.toPP f (R.move f p) :=
  (R.passage f).view _

theorem view_inj : Function.Injective ((R.view (X := X)).app (X := a)) :=
  (R.desk X).inj

theorem cyl_refl (p : (R.sys X).pred a) : R.cyl X.refl p = p := by
  apply R.view_inj
  rw [view_cyl, R.L.extend_refl]
  exact R.supp _ _ (by rintro _ ⟨i, rfl⟩; exact R.perm_axis _ _)

theorem cyl_seq (f : X.Ar Y) (g : Y.Ar Z) (p : (R.sys X).pred a) :
    R.cyl (f.seq g) p = R.cyl g (R.cyl f p) := by
  have m : R.move (f.seq g) p = R.perm g • R.move f p := by
    rw [move, move, ← mul_smul]
    apply (R.supp _).smul_eq
    rintro _ ⟨i, rfl⟩
    rw [mul_smul, R.perm_axis, R.perm_axis, R.perm_axis]
    rfl
  apply R.view_inj
  rw [view_cyl, view_cyl, m, move, move, view_cyl, R.smul_extend, R.L.extend_seq]
  rfl

theorem view_rect (p : (R.sys X).pred a) (q : (R.sys Y).pred b) :
    R.view ((R.sys (X.pair Y)).rect (R.cyl (X.inl Y) p) (R.cyl (X.inr Y) q)) =
      R.S.pre (R.L.zip X Y a b).hom
        (R.S.rect (R.move (X.inl Y) p) (R.move (X.inr Y) q)) :=
  Booth.view_rect (R.view_cyl ..) (R.view_cyl ..)

theorem view_corect (p : (R.sys X).pred a) (q : (R.sys Y).pred b) :
    R.view ((R.sys (X.pair Y)).corect (R.cyl (X.inl Y) p) (R.cyl (X.inr Y) q)) =
      R.S.pre (R.L.zip X Y a b).hom
        (R.S.corect (R.move (X.inl Y) p) (R.move (X.inr Y) q)) :=
  Booth.view_corect (R.view_cyl ..) (R.view_cyl ..)

theorem len_view (p : (R.sys X).pred a) :
    R.S.len (R.view p) = R.L.size X * (R.sys X).len p :=
  (R.desk X).len _

theorem len_rect (p : (R.sys X).pred a) (q : (R.sys Y).pred b) :
    (R.sys (X.pair Y)).len ((R.sys (X.pair Y)).rect
      (R.cyl (X.inl Y) p) (R.cyl (X.inr Y) q)) =
      (R.sys X).len p * (R.sys Y).len q := by
  apply mul_left_cancel₀ (R.L.pos (X.pair Y)).ne'
  rw [← len_view, view_rect, R.S.len.pre_iso_hom,
    R.S.len_rect _ _ (R.move_apart ..), R.len_move, R.len_move,
    R.L.size_pair, mul_mul_mul_comm]

/-- The system as a word kit. -/
@[implicit_reducible] def kit : WordKit where
  sys := R.sys
  cyl := R.cyl
  cyl_refl := R.cyl_refl
  cyl_seq f g := R.cyl_seq f g
  len_cyl f _ p := (R.passage f).len _ _ (R.S.len_rename _) p
  len_rect := R.len_rect

end Realm
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
