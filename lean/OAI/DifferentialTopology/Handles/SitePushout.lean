module

public import OAI.DifferentialTopology.Handles.BoundaryCompatibility

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z W A B M L P Q I T U V : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]
 [TopologicalSpace B] [CompactSpace B] [T2Space B]
 [TopologicalSpace M] [CompactSpace M] [T2Space M]
 [TopologicalSpace L] [CompactSpace L] [T2Space L]
 [TopologicalSpace P] [CompactSpace P] [T2Space P]
 [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
 [TopologicalSpace I] [CompactSpace I] [T2Space I]
 [TopologicalSpace T] [CompactSpace T] [T2Space T]
 [TopologicalSpace U] [CompactSpace U] [T2Space U]
 [TopologicalSpace V] [CompactSpace V] [T2Space V]

variable {ma : M → A} {mb : M → B} {a : A → W} {b : B → W}
  {x : X → A} {u : U → A} {v : V → B}
  {s : U → T} {t : V → T}
  {c : P → T} {h : T → W}

omit [CompactSpace X] [T2Space X] [CompactSpace W] [T2Space W] [CompactSpace A] [T2Space A]
    [CompactSpace B] [T2Space B] [CompactSpace M] [T2Space M] [CompactSpace P] [T2Space P]
    [CompactSpace T] [T2Space T] [TopologicalSpace U] [CompactSpace U] [T2Space U]
    [TopologicalSpace V] [CompactSpace V] [T2Space V] in
lemma SurgerySite.transfer_site
    (g : CompactPushout ma mb a b)
    (ax : ContinuousInjection x)
    (hc : JointlySurjective x u) (hc' : JointlySurjective mb v)
    (n : ContinuousInjection h) (d : JointlySurjective s t)
    (i : ∀ z, h (s z) = a (u z)) (j : ∀ z, h (t z) = b (v z))
    (p : ContinuousInjection c)
    (q : ∀ z, u z ∈ range x ↔ s z ∈ range c)
    (r : ∀ z, t z ∉ range s → (v z ∈ range mb ↔ t z ∈ range c)) :
    SurgerySite c (a ∘ x) h := by
  have cov z : a z ∈ range (a ∘ x) ∨ a z ∈ range h := by
    rcases hc z with ⟨w, rfl⟩|⟨y, rfl⟩
    · exact .inl ⟨w, rfl⟩
    · exact .inr ⟨s y, i _⟩
  refine ⟨n, ax.join g.leftInjection,?_, p,?_⟩
  · intro z
    rcases g.cover z with ⟨z, rfl⟩|⟨z, rfl⟩
    · exact cov _
    rcases hc' z with ⟨z, rfl⟩|⟨z, rfl⟩
    · rw [← g.eqn]
      exact cov _
    · exact .inr ⟨t z, j _⟩
  intro z
  by_cases m : z ∈ range s
  · obtain ⟨z, rfl⟩ := m
    rw [i, range_comp, g.leftInjection.injective.mem_set_image, q]
  obtain ⟨z, rfl⟩ := (d z).resolve_left m
  rw [j,← r _ m]
  constructor
  · rintro ⟨k, e⟩
    obtain ⟨y,-, e⟩ := (g.intersection _ _).mp e
    exact ⟨y, e⟩
  rintro ⟨w, e⟩
  rcases hc (ma w) with ⟨k, d⟩|⟨k, d⟩
  · exact ⟨k, by rw [comp_apply, d, g.eqn, e]⟩
  exact (m ⟨k, n.injective (by rw [i, d, g.eqn, e, j])⟩).elim

variable {ml : L → M} {mq : Q → M} {mu : L → U} {mv : Q → V}
         {cd : P → L} {ce : P → Q} {k : P → U} {e : P → V}

omit [CompactSpace W] [T2Space W] [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B]
    [CompactSpace M] [T2Space M] [TopologicalSpace L] [CompactSpace L] [T2Space L]
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [TopologicalSpace Q] [CompactSpace Q]
    [T2Space Q] [CompactSpace U] [T2Space U] [CompactSpace V] [T2Space V] in
lemma GluedEmbeddings.panel (ha : GluedEmbeddings ml mu ma u) (hb : GluedEmbeddings mq mv mb v)
    (g : CompactPushout ma mb a b)
    (d : HasExactIntersection cd ce ml mq)
    (u1 : ∀ z, mu (cd z) = k z) (v1 : ∀ z, mv (ce z) = e z) :
    GluedEmbeddings k e (a ∘ u) (b ∘ v) := by
  refine ⟨ha.rightInjection.join g.leftInjection, hb.rightInjection.join g.rightInjection, fun z w => (g.intersection _ _).trans ?_⟩
  constructor
  · rintro ⟨s, p, l⟩
    obtain ⟨r, rfl, rfl⟩ := (ha.intersection _ _).mp p
    obtain ⟨t, h, rfl⟩ := (hb.intersection _ _).mp l
    obtain ⟨y, rfl, rfl⟩ := (d _ _).mp h.symm
    exact ⟨y, (u1 y).symm, (v1 y).symm⟩
  rintro ⟨z, rfl, rfl⟩
  have m := (d _ _).mpr ⟨z, rfl, rfl⟩
  rw [← u1,← v1]
  exact ⟨ml (cd z), ha.eqn _, m ▸ hb.eqn _⟩

omit [CompactSpace A] [T2Space A] [CompactSpace M] [T2Space M] [CompactSpace L] [T2Space L]
    [CompactSpace U] [T2Space U] in
lemma CompactPushout.range_iff {s : L → M} {t : L → U} (h : CompactPushout s t ma u) (z) :
    u z ∈ range ma ↔ z ∈ range t := by
  exact ⟨by
    rintro ⟨y, e⟩
    obtain ⟨k,-, v⟩ := (h.intersection _ _).mp e
    exact ⟨k, v⟩,
    by rintro ⟨k, rfl⟩; exact ⟨_, h.eqn k⟩⟩

omit [CompactSpace A] [T2Space A] [CompactSpace L] [T2Space L] [CompactSpace M] [T2Space M]
    [CompactSpace U] [T2Space U] in
lemma CompactPushout.idprod {s : L → M} {t : L → U} (h : CompactPushout s t ma u)
    (I : Type) [TopologicalSpace I] :
    CompactPushout (prodMapRight I s) (prodMapRight I t) (prodMapRight I ma) (prodMapRight I u) := by
  refine ⟨⟨continuousInjection_prodMapRight I h.leftInjection, continuousInjection_prodMapRight I h.rightInjection,?_⟩, continuousInjection_prodMapRight I h.leftInterface,
    continuousInjection_prodMapRight I h.rightInterface, fun z => ?_⟩
  · intro x y
    constructor
    · intro k
      obtain ⟨e1, e2⟩ := Prod.mk.inj k
      obtain ⟨w, c, d⟩ := (h.intersection _ _).mp e2
      exact ⟨(x.1, w), Prod.ext rfl c, Prod.ext e1 d⟩
    · rintro ⟨z, rfl, rfl⟩; exact Prod.ext rfl (h.eqn _)
  · rw [range_prodMapRight, range_prodMapRight]; exact h.cover z.2
end DifferentialTopology.Handles

end

end

end OAI
