module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
public import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Blue hour

Internal protocol, passive day comparison and promotion.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

section
variable {D : Cloud} {L : D.N}

namespace Span

variable (s : Span D L) (t d : ℝ)

structure Fair : Prop where
  low : s.cut t 0 = ⊥
  top : s.cut t s.n = ⊤
  grade_mono (k : ℕ) (hk : k < s.n) :
    s.cut t (k+1) ⊓ (D.W.coeff (s.port k) t).ker = s.cut t k
  high_supports (k : ℕ) : D.R.stored.Supports ⊥ (s.high k)
  port_supports (k : ℕ) : D.R.stored.Supports ⊥ (s.port k)
  mass : ∑ k ∈ Finset.range s.n, D.W.rank (s.V k) = 1 + 2 * d / t

def Filtered {X Y : D.N} (h : D.W.Mat (X ⊗ₒ L) (Y ⊗ₒ L)) : Prop :=
  ∀ (k : ℕ) (_ : k ≤ s.n),
    (D.W.coeff h t).push (s.onLeft t X k) ≤ s.onLeft t Y k

end Span

end

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    {G H : Stock K S}

structure Key (H : Stock K S) where
  E : K
  e : IsoA (H.F (tUnit K)) (H.F E)

def Key.ascend (l : Key H) (X : K) : IsoA (H.F X) (H.F (l.E ⊗ₒ X)) :=
  (H.F.iso (tLUnit X).symm).trans (H.A.wrIso l.e X)

def Key.opens (l : Key H) {X Y} (f : H.arr X Y) : H.arr (l.E ⊗ₒ X) (l.E ⊗ₒ Y) :=
  (l.ascend X).inv ≫ₐ f ≫ₐ (l.ascend Y).hom

variable {σ : SpoolData K} {s : Stage σ S} {O : Orchestra σ G H} {t : ℝ}

namespace Stage.Day

variable (j : s.Day t) (d : ℝ)

def Includes (b : s.Floor H.F) {X Y} (f : H.arr X Y) : Prop :=
  j.Sun X Y (b.fixed f)
    (s.D.R.active.wr (b.fixed f) j.big)
    (s.D.R.active.wr (b.fixed f) j.small)

def Spans : Prop :=
  ∃ w : ℕ → Span s.D j.small,
    (∀ n, (w n).Fair t d) ∧
    ∀ {X Y f g h}, j.Sun X Y f g h →
      (∀ n, (w n).Filtered t h) ∧
      Tendsto (fun n => ∑ k ∈ Finset.range (w n).n, (w n).flaw t f h k) atTop (𝓝 0)

structure Dawn (b : s.Floor H.F) (p : s.Score O.motif) : Prop where
  rank_big : s.D.W.rank j.big = 1
  rank_small : s.D.W.rank j.small = d/t
  supports_inc : s.D.R.stored.Supports ⊥ j.inc
  split_inc : ∃ r : s.D.W.Mat j.big j.small, s.D.R.stored.Supports ⊥ r ∧ j.inc ≫ₐ r = aid _
  mono_inc (e : ℝ) : (s.D.W.coeff j.inc e).Monic
  square {X Y f g h} : j.Sun X Y f g h →
    j.incX X ≫ₐ g = h ≫ₐ j.incX Y
  wire {X Y} (f : Mor X Y) :
    j.Sun X Y (s.D.W.wire.map (s.root.map f))
      (s.D.W.wire.map (s.root.map f ▷ₐ j.big))
      (s.D.W.wire.map (s.root.map f ▷ₐ j.small))
  seq {X Y Z f g h a b c} :
    j.Sun X Y f g h → j.Sun Y Z a b c →
    j.Sun X Z (f ≫ₐ a) (g ≫ₐ b) (h ≫ₐ c)
  add {X Y f g h a b c} :
    j.Sun X Y f g h → j.Sun X Y a b c →
    j.Sun X Y (f + a) (g + b) (h + c)
  left (Z) {X Y f g h} :
    j.Sun X Y f g h →
    j.Sun (Z ⊗ₒ X) (Z ⊗ₒ Y) (s.D.R.active.wl (s.root Z) f)
      (s.extendRay Z g) (s.extendRay Z h)
  tied_len {X a b} : j.Tied X a b → len s.D.C a.obj = len s.D.C b.obj
  tied_bot (X) : j.Tied X ⊥ ⊥
  tied_top (X) : j.Tied X ⊤ ⊤
  tied_inf {X a b a' b'} : j.Tied X a b → j.Tied X a' b' →
    j.Tied X (a ⊓ a') (b ⊓ b')
  tied_sup {X a b a' b'} : j.Tied X a b → j.Tied X a' b' →
    j.Tied X (a ⊔ a') (b ⊔ b')
  tied_mark (X) :
    j.Tied X (Depths.D (t-d) _) (s.D.W.coeff (j.incX X) t).range
  tied_push {X Y f g h} (hf : j.Sun X Y f g h) {a b} (hab : j.Tied X a b) :
    j.Tied Y ((s.D.W.coeff f t).push a) ((s.D.W.coeff g t).push b)
  tied_pull {X Y f g h} (hf : j.Sun X Y f g h) {a b} (hab : j.Tied Y a b) :
    j.Tied X ((s.D.W.coeff f t).pull a) ((s.D.W.coeff g t).pull b)
  inc : ∃ x, b.hmat _ _ x = j.inc
  big {X Y f g h} (hs : j.Sun X Y f g h) : ∃ x, b.hmat _ _ x = g
  small {X Y f g h} (hs : j.Sun X Y f g h) : ∃ x, b.hmat _ _ x = h
  supports {X Y f g h} (hs : j.Sun X Y f g h) :
    s.D.R.stored.Supports ⊥ f ∧ s.D.R.stored.Supports ⊥ g ∧ s.D.R.stored.Supports ⊥ h
  spans : j.Spans d
  /-- Every horizontal arrow is typically included after opening. -/
  unlocks : ∃ U : Filter (Key H), U.NeBot ∧
    ∀ {X Y} (f : H.arr X Y), ∀ᶠ l in U, j.Includes b (l.opens f)
  /-- Every library arrow occurs after some opening. -/
  contains {X Y} (f : O.Arrow X Y) :
    ∃ l : Key H, ∃ g h, j.Sun _ _
      (b.fixed (l.ascend X).inv ≫ₐ p.fixed f ≫ₐ b.fixed (l.ascend Y).hom) g h

end Stage.Day

class BlueHourKit : Prop where
  morning [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
      {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
      {σ : SpoolData K} {s : Stage σ S} {O : Orchestra σ G H} {r : Tie G H}
      {k : Sky s G H} {p : s.Score O.motif} (laws : O.Laws r) (cover : p.Covered r k)
      {t d : ℝ} (hd : 0 < d) (ht : d < t) {j : s.Day t} (dawn : j.Dawn d k.floor p) :
    ∃ j' : s.Day t, j'.Laws d ∧ j'.Horizontal k.floor ∧ j'.Extracts k.exp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
