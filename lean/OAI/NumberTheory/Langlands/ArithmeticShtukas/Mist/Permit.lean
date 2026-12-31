module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist.Link.Crest

/-!
# Sailing permits

We work with predicates on arrows in air specified by
predicates on representative annual arrows.
Thus we want satisfaction of those annual predicates,
almost everywhere. This is a wrapper for `Link.static`
and `Link.ticket`, keeping that evidence as we go.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
open scoped Ac
open Filter LatticeModifications Icarus

/-- Dependent witness choice with defaults. -/
theorem seek {ι : Type} {l : Filter ι} {A : ι → Type}
    [∀ i, Nonempty (A i)] {P : ∀ i, A i → Prop}
    (h : ∀ᶠ i in l, ∃ x, P i x) :
    ∃ f : ∀ i, A i, ∀ᶠ i in l, P i (f i) := by
  classical
  refine ⟨fun i => if h : ∃ x, P i x then h.choose else Classical.ofNonempty, ?_⟩
  filter_upwards [h] with i hx
  simpa only [dite_eq_left hx] using hx.choose_spec

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable [Serre.Available.{0}]

section
variable {C : J → Ac.{0}} [∀ j, Abel (C j)] {H : ULPlan V C}

abbrev Tide (D E : H.cat) :=
  ∀ j, Mor (D.rep j) (E.rep j) → Prop

abbrev Permit {D E : H.cat} (k : Tide D E) (g : Mor D E) :=
  ∃ t : ∀ j, Mor (D.rep j) (E.rep j),
    g = H.map D E t ∧ ∀ᶠ j in V.f, k j (t j)

abbrev Cascade {D E : H.cat} (k : Tide D D) (s : Tide D E) (g : Mor D E) :=
  ∃ h : Mor D D, h.IsIso ∧ Permit k h ∧ Permit s (h ≫ₐ g)

end

variable {K : Ac.{0}} [Tensor K]
variable {S : Beacon K U} {T : Beacon K V} {b : U.Branch V} {θ : Dispatch S T b}
variable {X Y : Straws I K}

abbrev Annual (S : Beacon K U) (X Y : Straws I K) :=
  ∀ i, Mor (S.f i (X i)) (S.f i (Y i))

abbrev event (S : Beacon K U) {X Y : Straws I K} (f : Annual S X Y) :=
  S.plan.map (S.send X) (S.send Y) f

namespace Link

variable {A A' : S.world} {D D' : T.world}
variable (l : Link θ) (p : Foil θ X A D) (q : Foil θ Y A' D')

theorem static_permit (g : Mor X Y) (s : Tide D D')
    (h : ∀ᶠ j in V.f, ∃ t, s j t ∧ p.post j ≫ₐ t =
      (T.f j).map ((Ac.eval _ (b.base j)).map g) ≫ₐ q.post j) :
    Permit s (l.walk p q (S.send.map g)) := by
  obtain ⟨t,ht⟩ := seek h
  exact ⟨t, l.static p q _ _ (ht.mono fun _ a => a.2), ht.mono fun _ a => a.1⟩

end Link

/-- Annual predicate for pair reading of a peg and a numerator.
On canvas wires we have operators with given pair range `y`;
through the door (maps `p,q`) these correspond to
operators meeting the two requirements `k,s`. -/
abbrev Passage {c : Canvas K} {X Y : K} {D E : c.H.C}
    (p : Mor (c.see X) D) (q : Mor (c.see Y) E)
    (k : Mor D D → Prop) (s : Mor D E → Prop)
    (y : Sb (c.see (bip X Y))) :=
  ∃ a n g w, k a ∧ s n ∧
    g ≫ₐ p = p ≫ₐ a ∧ w ≫ₐ q = p ≫ₐ n ∧ icon c g w = y

namespace Link
variable {A A' : S.world} {D D' : T.world}
variable (l : Link θ) (p : Foil θ X A D) (q : Foil θ Y A' D')

theorem ticket_permit (f : Annual S X Y) (k : Tide D D) (s : Tide D D')
    {x : S.Cuts (bip X Y)} {y : T.Cuts (cull b K (bip X Y))}
    (h : Tracks θ x y)
    (old : ∀ᶠ i in U.f, (S.f i).graphSb (f i) = x i)
    (dst : ∀ᶠ j in V.f, Passage (c := T.c j) (p.post j) (q.post j) (k j) (s j) (y j)) :
    Cascade k s (l.walk p q (event S f)) := by
  unfold Passage at dst
  obtain ⟨a,ha⟩ := seek dst
  obtain ⟨n,hn⟩ := seek ha
  have w := l.ticket p q f a n h old (by
    filter_upwards [hn] with j ⟨g,w,_,_,e⟩
    exact ⟨g,w,e⟩)
  refine ⟨_, w.iso, ⟨a,rfl,?_⟩, n,w.seq,?_⟩
  · filter_upwards [hn] with j ⟨_,_,e,_⟩
    exact e
  · filter_upwards [hn] with j ⟨_,_,_,e,_⟩
    exact e

end Link
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
