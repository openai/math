module

public import OAI.NumberTheory.BSD.C07.Pair.One.Results

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

open HeckeWeil.AR

section

variable {G : Type*} {L : Type*} [RankLat L] {L' : Type*} [RankLat L']

/-- Shortening in one panel. -/
structure Shaves (Y : Panel L G) (Y' : Panel L' G) (g : G) (d : ℝ) (f : L → L') : Prop where
  width : Y.width = Y'.width + d
  map_sup (x y) : f (x ⊔ y) = f x ⊔ f y
  len_map (x) : len (f x) = gap x (Y.pkt g d)
  pkt (c) : f (Y.pkt g c) = Y'.pkt g (c - d)
  pkt_of_ne (i) (hi : i ≠ g) (c) : f (Y.pkt i c) = Y'.pkt i c

namespace Coupling

def Upper (p : Coupling L G) (a : Age L) (ν : ℝ) : Prop :=
  ∀ (u cap e : ℝ), 0 ≤ u → u ≤ cap → cap ≤ a.height →
    e - ν * u ≤ min p.v.width p.h.width →
    gap (p.diag a cap ν e) (a.boxlet u) ≤
      total L * (primitive ν e cap - primitive ν e u) /
        (a.height * harm p.v.width p.h.width)

/-- Directness with vertical anchor, on an interval from `lo` to `hi`. -/
def DirectAt (p : Coupling L G) (lo hi : L) : Prop :=
  ∀ (s : Finset G) (b c : G → ℝ) (g : G) (_ : g ∉ s) (d : ℝ),
    0 ≤ d → d < p.v.width →
    (∀ i ∈ s, 0 ≤ b i) →
    (∀ i ∈ s, 0 ≤ c i) →
    (∀ i ∈ s, b i + c i ≤ harm (p.v.width - d) p.h.width) →
    (∑ i ∈ s, b i ≤ p.v.width - d + p.h.width) →
    gap ((hi ⊓ p.v.pkt g d) ⊔
        s.sup (fun i => hi ⊓ p.rect i (b i) (c i))) lo =
      (len hi - len lo) * (d * p.h.width + ∑ i ∈ s, b i * c i) /
        (p.v.width * p.h.width)

structure Shortens (p : Coupling L G) (p' : Coupling L' G)
    (g : G) (d : ℝ) (f : L → L') : Prop extends Shaves p.h p'.h g d f where
  vwidth : p.v.width = p'.v.width
  vpkt (i b) : f (p.v.pkt i b) = p'.v.pkt i b

structure Appends (p : Coupling L G) (p' : Coupling L' G)
    (w : ℝ) (f : L → L') : Prop where
  map_sup (x y) : f (x ⊔ y) = f x ⊔ f y
  map_inf (x y) : f (x ⊓ y) = f x ⊓ f y
  len_map (x) : len (f x) = w * len x
  vwidth : p.v.width = p'.v.width
  vpkt (i b) : f (p.v.pkt i b) = p'.v.pkt i b
  hwidth : p.h.width = p'.h.width
  hpkt (i c) : f (p.h.pkt i c) = p'.h.pkt i c

structure ShortensAge (p : Coupling L G) (a : Age L)
    (p' : Coupling L' G) (a' : Age L')
    (g : G) (d : ℝ) (f : L → L') : Prop extends p.Shortens p' g d f where
  height : a.height = a'.height
  age (u) : f (a.boxlet u) = a'.boxlet u

structure AppendsTrial (p : Coupling L G) (a : Age L)
    (q : Coupling L' G) (a' : Age L') (Y : Panel L' G)
    (w : ℝ) (f : L → L') : Prop extends p.Appends ⟨q.v, Y⟩ w f where
  width : q.h.width = w
  height : a.height = a'.height
  age (u) : f (a.boxlet u) = a'.boxlet u
  vy : q.v.Comm Y
  xy : q.h.Comm Y
  stable (u) : Y.Stable (a'.boxlet u)
  direct (u t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ a'.height) :
    DirectAt ⟨q.h, Y⟩ (a'.boxlet u) (a'.boxlet t)

structure Fits (p : Coupling L G) (a : Age L) : Prop where
  vh : p.v.Comm p.h
  stable (u) : p.Stable (a.boxlet u)

end Coupling

end

universe u

/-- Closed system of coupled pairs. -/
structure DiagSystem (G : Type*) (ν : ℝ) where
  pos : 0 < ν
  valid {L : Type u} [RankLat L] (p : Coupling L G) (a : Age L) : Prop
  fits {L} [RankLat L] {p : Coupling L G} {a : Age L} (h : valid p a) : p.Fits a
  upper {L} [RankLat L] {p : Coupling L G} {a : Age L} (h : valid p a) : p.Upper a ν
  widen {L} [RankLat L] {p : Coupling L G} {a : Age L} (h : valid p a)
    (d : ℚ) (hd : 0 < d) :
    ∃ (L' : Type u) (_ : RankLat L') (q : Coupling L' G) (a' : Age L'),
      valid q a' ∧ ∀ g, ∃ f, q.ShortensAge a' p a g d f
  narrow {L} [RankLat L] {p : Coupling L G} {a : Age L} (h : valid p a)
    (d : ℚ) (hd : 0 < d) (hd' : (d : ℝ) < p.h.width) :
    ∃ (L' : Type u) (_ : RankLat L') (q : Coupling L' G) (a' : Age L'),
      valid q a' ∧ ∀ g, ∃ f, p.ShortensAge a q a' g d f
  trial {L} [RankLat L] {p : Coupling L G} {a : Age L} (h : valid p a)
    (w : ℚ) (hw : p.v.width < w) :
    ∃ (L' : Type u) (_ : RankLat L') (q : Coupling L' G) (a' : Age L'), ∃ Y f,
      valid q a' ∧ p.AppendsTrial a q a' Y w f

class PairOneGood : Prop where
  diagGood {G : Type} [Infinite G] {ν : ℝ}
    {L : Type 1} [RankLat L] {p : Coupling L G} {a : Age L}
    (S : DiagSystem G ν) (h : S.valid p a) : p.DiagGood a ν

end OAI.NumberTheory.BSD.C07
