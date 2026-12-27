module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Graph


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat

namespace BSD.P2

/-- Admissible seams for cutting in the marked forest formula. In applications:
time bounded above, with orientation from the leaf towards the root. -/
class ParentEdges (S : Type*) where
  toParent : S → Prop

export ParentEdges (toParent)

variable {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]
  [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [Mass S ℝ]

structure Twist.Balanced (D : Twist I P S) (s t : Finset I) : Prop where
  subset : t ⊆ s
  card : s.card = 2 * t.card
  width (i) : i ∈ t → D.width i = 0
  null : D.seam.NullOn t

namespace SlotStat

variable (b : SlotStat (Twist I P S))
  [IsOrderedAddMonoid S] [Apart S] [RREnergy S] [ParentEdges S]
  [IsOrderedAddMonoid P]

open scoped Classical

/-- Riemann–Roch conclusions after imposing certain cuts `ps`. Inertia on
active axes; Euler characteristic for peelable graphs (including forests);
and invariance under increases away from the zero-width axes in balanced cases. -/
structure Matches (s : Finset I) (ps : List (Cut (Twist I P S))) (c : ℝ) : Prop where
  isLES : b.IsLES
  nonneg : 0 ≤ c
  lower {D : Twist I P S} {u : Finset I} (hu : u ⊆ s) (h : (-D).BigOn u 0)
    {k : ℤ} (hk : k < u.card) : b.betti ps D k = 0
  upper {D : Twist I P S} {u : Finset I} (hu : u ⊆ s) (h : D.BigOn u 0)
    {k : ℤ} (hk : (s.card : ℤ) - u.card < k) : b.betti ps D k = 0
  rr {D : Twist I P S} (h : D.Peels s) :
    b.euler ps D = c * D.rrDet s
  balanced {D : Twist I P S} {t : Finset I} (h : D.Balanced s t)
    (A : Cut (Twist I P S)) (hA : A.val.support ⊆ (s : Set I) \ t) :
    b.Vanishes (A :: ps) D

/-- Auxiliary for `Agrees` (closure of the answers under marking operations). -/
structure Closed
    (p : Finset I → List (Cut (Twist I P S)) → ℝ → Prop) : Prop where
  rr {s ps c} : p s ps c → b.Matches s ps c
  perm {s ps c} : p s ps c → ∀ ⦃ps'⦄, ps.Perm ps' → p s ps' c
  root {s ps c} : p s ps c → ∀ {i}, i ∈ s → ∀ (q : Cut P) (A : Cut (Twist I P S)),
    A.val = Twist.unary i q.val → p (s.erase i) (A :: ps) (c * mass q.val)
  leaf {s ps c} : p s ps c → ∀ {i}, i ∈ s → ∀ {j}, j ∉ s → ∀ (q : Cut S), toParent q.val →
    ∀ (A : Cut (Twist I P S)),
    A.val = Twist.pair i j q.val → p (s.erase i) (A :: ps) (c * mass q.val)

/-- Riemann–Roch after imposing cuts, persistently.

Start with `Agrees univ [] c`, where `c` is the unit-rectangle constant.
Each time we add a unary cut at an active `i`, the new data again satisfy
`Agrees`, erasing `i` from the active set and multiplying the normalization
by the mass of the cut (`Agrees.root`). Similarly with a seam cut from
active `i` to inactive `j`, if supported in time bounded above, using the mass
at `i` (`Agrees.leaf`). This describes the case where the cuts form a forest,
with a root mark in each tree. -/
structure Agrees (s : Finset I) (ps : List (Cut (Twist I P S))) (c : ℝ) : Prop
    extends b.Matches s ps c where
  witness : ∃ p, b.Closed p ∧ p s ps c

variable {b} {s : Finset I} {ps ps' : List (Cut (Twist I P S))} {c : ℝ}

lemma Closed.agrees {p} (h : b.Closed p) (hp : p s ps c) : b.Agrees s ps c :=
  ⟨h.rr hp, p, h, hp⟩

lemma Agrees.perm (h : b.Agrees s ps c) (hp : ps.Perm ps') : b.Agrees s ps' c :=
  let ⟨_,hp',hp0⟩ := h.witness
  hp'.agrees (hp'.perm hp0 hp)

lemma Agrees.root_of_eq (h : b.Agrees s ps c) {i} (hi : i ∈ s) (q : Cut P)
    {A : Cut (Twist I P S)} (he : A.val = Twist.unary i q.val) :
    b.Agrees (s.erase i) (A :: ps) (c * mass q.val) :=
  let ⟨_,hp,hp0⟩ := h.witness
  hp.agrees (hp.root hp0 hi q A he)

lemma Agrees.leaf_of_eq (h : b.Agrees s ps c) {i j} (hi : i ∈ s) (hj : j ∉ s)
    (q : Cut S) (hq : toParent q.val)
    {A : Cut (Twist I P S)} (he : A.val = Twist.pair i j q.val) :
    b.Agrees (s.erase i) (A :: ps) (c * mass q.val) :=
  let ⟨_,hp,hp0⟩ := h.witness
  hp.agrees (hp.leaf hp0 hi hj q hq A he)

end SlotStat
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
