module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Scene
public import OAI.Probability.Langlands.GridSpectrum

/-!
# Seatings

A stage consists of a block with infinitely many row and column slots.
Given a seating of some blocks and individual extra rows, read the full array
as label. Relate this to Cross and Extra labels on block-pairs
or single blocks with extra row.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

open NumberTheory.Langlands

open Mosaic

open Probability.Langlands.GridSpectrum
open MeasureTheory Function Port
open scoped Ac
open Badge

variable {W : Ac.{0}} [Tensor W] {B : WireSys W} {X Y D : W} {p : Button B}

structure Stage (p : Button B) where
  story : Story p
  D : W
  block : Scene p D ℕ ℕ

variable {I E : Type}

/-- A seating of blocks and extra rows. -/
structure Seating (g : Stage p) (X : W) (I E : Type) where
  mass : B.mass X = 1
  table : Sleeve (fun _ : I => g.D) X
  spot : Sleeve (fun _ : E => p.R) X
  apart i k : (table.p i).Apart (spot.p k)

/-- Grid including extra rows. -/
abbrev Film (I E : Type) := Pic ((I × ℕ) ⊕ E) (I × ℕ)

namespace Seating

variable {g : Stage p} (s : Seating g X I E)

def nest (a : Sleeve (fun _ : ℕ => Y) g.D) : Sleeve (fun _ : I × ℕ => Y) X where
  p i := (a.p i.2).trans (s.table.p i.1)
  apart := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    rcases eq_or_ne i j with rfl|hne
    · exact (a.apart (fun e => h (congrArg _ e))).post _
    · exact (s.table.apart hne).through ⟨_, rfl⟩ ⟨_, rfl⟩

def house : Scene p X ((I × ℕ) ⊕ E) (I × ℕ) where
  mass := s.mass
  r := {
    p := Sum.elim (s.nest g.block.r).p s.spot.p
    apart := by
      rintro (i|i) (k|k) h
      · exact (s.nest g.block.r).apart (fun e => h (congrArg _ e))
      · exact ((s.apart i.1 k).symm.right ⟨_, rfl⟩).symm
      · exact (s.apart k.1 i).symm.right ⟨_, rfl⟩
      · exact s.spot.apart (fun e => h (congrArg _ e))
  }
  c := s.nest g.block.c
  apart := by
    rintro (⟨i, x⟩|e) ⟨j, y⟩
    · rcases eq_or_ne i j with rfl|h
      · exact (g.block.apart x y).post _
      · exact (s.table.apart h).through ⟨_, rfl⟩ ⟨_, rfl⟩
    · exact (s.apart j e).symm.right ⟨_, rfl⟩

end Seating

namespace Film

def doubles (i j : I) : Bool × ℕ → I × ℕ :=
  fun a => (cond a.1 j i, a.2)

def singles (i : I) (e : E) : Option ℕ → ((I × ℕ)⊕E) :=
  fun a => a.elim (.inr e) (fun k => .inl (i, k))

theorem two {i j : I} (h : i ≠ j) : Injective (doubles i j) := by
  rintro ⟨_|_, m⟩ ⟨_|_, n⟩ <;> simp [doubles, h, Ne.symm h]

theorem one (i : I) (e : E) : Injective (singles i e) := by
  rintro (_|a) (_|b) <;> simp [singles]

def pair (i j : I) : Film I E → Cross := crop (Sum.inl ∘ doubles i j) (doubles i j)

def solo (i : I) (e : E) : Film I E → Extra := crop (singles i e) (Prod.mk i)

-- Coordinates within a test.
variable (t : Test) (ix : I → ℕ) (ex : E → Bool)

def shoot : Pattern → Film I E :=
  crop (t.row ∘ Sum.map (Prod.map ix id) ex) (t.col ∘ Prod.map ix id)

theorem pair_shoot (z : Pattern) (i j : I) :
    (shoot t ix ex z).pair i j = t.cross (ix i) (ix j) z := by
  funext ⟨a, k⟩ ⟨b, l⟩
  cases a <;> cases b <;> rfl

theorem solo_shoot (z : Pattern) (i : I) (e : E) :
    (shoot t ix ex z).solo i e = t.extra (ix i) (ex e) z := by
  funext a k
  cases a <;> rfl

end Film

def vacant (D X : W) : Sleeve (fun _ : Empty => D) X := ⟨Empty.elim, fun {i} => i.elim⟩

def single (q : Port D X) : Sleeve (fun _ : Unit => D) X :=
  ⟨fun _ => q, fun _ _ h => absurd (Subsingleton.elim ..) h⟩

def pairOf {a b : Port D X} (h : a.Apart b) : Sleeve (fun _ : Bool => D) X :=
  ⟨fun i => cond i b a, by
    rintro (_|_) (_|_) ne
    · exact (ne rfl).elim
    · exact h
    · exact h.symm
    · exact (ne rfl).elim⟩

namespace Stage
variable (g : Stage p)

def doubleSeat : Seating g (g.D ⊗ₒ g.D) Bool Empty :=
  ⟨by simp [g.block.mass], pairOf (Apart.both ..), vacant .., fun _ i => i.elim⟩

def singleSeat : Seating g (p.R ⊗ₒ g.D) Unit Unit :=
  ⟨by simp [p.massR, g.block.mass], single (.inr ..), single (.inl ..),
    fun _ _ => (Apart.both ..).symm⟩

def pairScene := g.doubleSeat.house.sub Sum.inl id Sum.inl_injective injective_id

def soloScene := g.singleSeat.house.sub _ (Prod.mk ()) (Film.one () ()) (Prod.mk_right_injective _)

variable [B.Complete]

def pair : B.Label (g.D ⊗ₒ g.D) Cross := g.pairScene.panel g.story

def solo : B.Label (p.R ⊗ₒ g.D) Extra := g.soloScene.panel g.story

end Stage

namespace Seating

variable [B.Complete] {g : Stage p} [Countable I] [Countable E] [Nonempty I] (s : Seating g X I E)

def screen : B.Label X (Film I E) := s.house.panel g.story

theorem shoot (t : Test) (ix : I → ℕ) (ex : E → Bool) (hi : Injective ix) (he : Injective ex) :
    MeasurePreserving (Film.shoot t ix ex) g.story.μ s.screen.measure :=
  s.house.shot g.story _ _
    (t.row.injective.comp ((hi.prodMap injective_id).sumMap he))
    (t.col.injective.comp (hi.prodMap injective_id))

open Film

private theorem leg {b : Port D Y} {q : Port Y X} {r : Port D X} (h : b.trans q = r)
    {V : W} (v : Port V D) : (v.trans b).trans q = v.trans r := by rw [trans_assoc, h]

theorem reads_solo (i : I) (e : E) (q : Port (p.R ⊗ₒ g.D) X)
    (j : RankHom (B.pred (p.R ⊗ₒ g.D)) (B.pred X))
    (eq : ∀ x, j x = B.ten.port q x) (l : (inl ..).trans q = s.spot.p e)
    (r : (inr ..).trans q = s.table.p i) :
    s.screen.Read (g.solo.push j) (solo i e) := by
  refine g.soloScene.reads s.house g.story q j eq _ _ (one i e) (Prod.mk_right_injective _) ?_ ?_
  · rintro (_|x)
    · exact l
    · exact leg r (g.block.r.p x)
  · exact fun y => leg r (g.block.c.p y)

theorem reads_pair (i k : I) (ne : i ≠ k) (q : Port (g.D ⊗ₒ g.D) X)
    (j : RankHom (B.pred (g.D ⊗ₒ g.D)) (B.pred X)) (eq : ∀ x, j x = B.ten.port q x)
    (l : (inl ..).trans q = s.table.p i) (r : (inr ..).trans q = s.table.p k) :
    s.screen.Read (g.pair.push j) (pair i k) := by
  refine g.pairScene.reads s.house g.story q j eq _ _ (Sum.inl_injective.comp (two ne))
    (two ne) ?_ ?_
  · rintro ⟨_|_, x⟩
    · exact leg l (g.block.r.p x)
    · exact leg r (g.block.r.p x)
  · rintro ⟨_|_, y⟩
    · exact leg l (g.block.c.p y)
    · exact leg r (g.block.c.p y)

end Seating
end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
