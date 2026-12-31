module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Rig
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed

/-!
# Scalar grounds

Under the ambient priming/chord and Affix comparisons, all the scalar
handles, turns and crops needed for decoding are available, uniformly
on Fans.


-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

abbrev soil (A : Stage K) (p : ℕ) [Fact p.Prime] (x : ℕ) (L : Set (Paint K)) : Node K A.E.R :=
  ⟨A.spools.warp p,L,x⟩

structure Grounds (A : Stage K) : Prop where
  primed : A.Primed
  chord (M) : (A.F M).Chord
  converts (M) {X Y : Fan} : X ≤ Y → ∀ d, (A.F M).To (Y.cut K) d (X.cut K) d

lemma grounds (h : A.Primed) (c : ∀ M, (A.F M).Chord)
    {W : Nominal A.E.R} {B : Album W} {G : Affix A.F B} (g : G.Credible) :
    Grounds A :=
  ⟨h,c,fun M X Y i => g.place_to M (G.uncolored Y) (G.uncolored X) (Fan.test_mono i)⟩


namespace Grounds
variable (g : Grounds A)
include g

lemma canopy (M T) : Canopy (A.F M) A.bed T where
  loom := g.primed.loom M
  boost := g.primed.boost M
  rug i _ := (g.primed.pos i).le
  pole _ := rfl
  mass _ := rfl

variable (p)
lemma flat : (A.spools.warp p).Flat p :=
  g.primed.vertical.warp_flat p

lemma handle {X : Fan} {x} (hx : x ∈ X.face) {L} (e : X.cut K = L) :
    (soil A p x L).Handle p X.face := by
  subst L
  exact ⟨⟨g.flat p,fun _ => ⟨A.bed,g.canopy _ _⟩⟩,fan_loom K X,hx⟩

variable {p}
lemma same {q : Bench A p I} {x r T L} (h : (q.socket x r L).Handle p T) :
    (soil A p x L).Handle p T :=
  ⟨⟨g.flat p,fun _ => ⟨A.bed,g.canopy _ _⟩⟩,h.tree,h.axis⟩

variable (p)
lemma crop {X Y : Fan} (i : X ≤ Y) {L L'} (e : Y.cut K = L) (e' : X.cut K = L') (x) :
    (soil A p x L).Crop L' := by
  subst L L'
  exact fun _ d => (g.converts _ i d).2


open Board
lemma turn {J : Finset ℕ} (b : Board) (e : Edge J) (u) :
    (soil A p e.y (b.rim K e)).Turn u e.y e.x :=
  fun _ => (g.chord _).coTimer' u (side_nonneg K (b.win e))
    (side_compact ..) (Set.mem_singleton _)

end Grounds

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
