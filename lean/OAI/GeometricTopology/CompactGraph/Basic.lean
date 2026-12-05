module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

namespace OAI

@[expose] public section

/-!
# Compact graphs for point-set algebra of handle constructions

All statements made by pasting such tiles avoid local/global transversality or
existence axioms. This file is just point-set topology.
-/

namespace GeometricTopology
open Set Function Topology TopologicalSpace

set_option autoImplicit false
noncomputable section

variable {X Y Z X' Y' ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace X'] [TopologicalSpace Y']
  {U U' U'' : Set X} {V V' V'' : Set Y} {W W' : Set Z} {R R' : Set X'} {S S' : Set Y'}

/-- Homeo of compact subspaces given by its graph. Facilitates finite pasting. -/
structure CompactGraph (U : Set X) (V : Set Y) where
  rel : X → Y → Prop
  compact : IsCompact {x : X × Y | rel x.1 x.2}
  source_iff {x} : (∃ y, rel x y) ↔ x ∈ U
  target_iff {y} : (∃ x, rel x y) ↔ y ∈ V
  injective_iff {x y x' y'} : rel x y → rel x' y' → (x = x' ↔ y = y')

namespace CompactGraph
variable (p : CompactGraph U V)

abbrev graph := {x : X × Y | p.rel x.1 x.2}

theorem mem_source {x y} (u : p.rel x y) : x ∈ U := p.source_iff.mp ⟨_, u⟩
theorem mem_target {x y} (u : p.rel x y) : y ∈ V := p.target_iff.mp ⟨_, u⟩
theorem unique_right {x y y'} (u : p.rel x y) (v : p.rel x y') : y = y' :=
  (p.injective_iff u v).mp rfl
theorem unique_left {x x' y} (u : p.rel x y) (v : p.rel x' y) : x = x' :=
  (p.injective_iff u v).mpr rfl

def cast (u : U = U') (v : V = V') : CompactGraph U' V' where
  rel := p.rel
  compact := p.compact
  source_iff := u ▸ p.source_iff
  target_iff := v ▸ p.target_iff
  injective_iff := p.injective_iff

def symm : CompactGraph V U where
  rel x y := p.rel y x
  compact := (Homeomorph.prodComm Y X).isCompact_preimage.mpr p.compact
  source_iff := p.target_iff
  target_iff := p.source_iff
  injective_iff h k := (p.injective_iff h k).symm

def trans [T2Space Y] (q : CompactGraph V W) : CompactGraph U W where
  rel x z := ∃ y, p.rel x y ∧ q.rel y z
  compact := by
    let E : Set ((X × Y) × (Y × Z)) := (p.graph ×ˢ q.graph) ∩ {r | r.1.2 = r.2.1}
    have h : IsCompact E := (p.compact.prod q.compact).inter_right
      (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_snd))
    let f (x : (X × Y) × (Y × Z)) : X × Z := (x.1.1, x.2.2)
    have e : {x : X × Z | ∃ y, p.rel x.1 y ∧ q.rel y x.2} = f '' E := by
      ext ⟨x, z⟩; constructor
      · rintro ⟨y, a, b⟩; exact ⟨((x, y), (y, z)), ⟨⟨a, b⟩, rfl⟩, rfl⟩
      rintro ⟨⟨⟨x, y⟩, ⟨u, v⟩⟩, ⟨⟨a, b⟩, r⟩, l⟩
      cases l; obtain rfl : y = u := r; exact ⟨y, a, b⟩
    rw [e]; exact h.image (by unfold f; fun_prop)
  source_iff := ⟨fun ⟨z, y, r, _⟩ => p.mem_source r, fun h => by
    obtain ⟨y, v⟩ := p.source_iff.mpr h; obtain ⟨z, r⟩ := q.source_iff.mpr (p.mem_target v); exact ⟨z, y, v, r⟩⟩
  target_iff := ⟨fun ⟨x, y, _, r⟩ => q.mem_target r, fun h => by
    obtain ⟨y, v⟩ := q.target_iff.mpr h; obtain ⟨x, r⟩ := p.target_iff.mpr (q.mem_source v); exact ⟨x, y, r, v⟩⟩
  injective_iff := fun ⟨_, a, b⟩ ⟨_, r, s⟩ => (p.injective_iff a r).trans (q.injective_iff b s)

def prod (q : CompactGraph R S) : CompactGraph (U ×ˢ R) (V ×ˢ S) where
  rel x y := p.rel x.1 y.1 ∧ q.rel x.2 y.2
  compact := by
    let f (x : (X × Y) × (X' × Y')) : (X × X') × Y × Y' :=
      ((x.1.1, x.2.1), (x.1.2, x.2.2))
    have m : {x : (X × X') × Y × Y' | p.rel x.1.1 x.2.1 ∧ q.rel x.1.2 x.2.2}
        = f '' (p.graph ×ˢ q.graph) := by
      ext ⟨⟨x, y⟩, ⟨a, b⟩⟩; constructor
      · rintro z; exact ⟨_, show ((x, a), (y, b)) ∈ p.graph ×ˢ q.graph from z, rfl⟩
      rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, m, e⟩; cases e; exact m
    rw [m]; exact (p.compact.prod q.compact).image (by unfold f; fun_prop)
  source_iff := ⟨fun ⟨y, m, r⟩ => ⟨p.mem_source m, q.mem_source r⟩, fun ⟨m, r⟩ => by
    obtain ⟨x, u⟩ := p.source_iff.mpr m; obtain ⟨y, v⟩ := q.source_iff.mpr r; exact ⟨(x, y), u, v⟩⟩
  target_iff := ⟨fun ⟨y, m, r⟩ => ⟨p.mem_target m, q.mem_target r⟩, fun ⟨m, r⟩ => by
    obtain ⟨x, u⟩ := p.target_iff.mpr m; obtain ⟨y, v⟩ := q.target_iff.mpr r; exact ⟨(x, y), u, v⟩⟩
  injective_iff u v := by rw [Prod.ext_iff, Prod.ext_iff, p.injective_iff u.1 v.1, q.injective_iff u.2 v.2]

def Matches (U' : Set X) (V' : Set Y) := ∀ ⦃x y⦄, p.rel x y → (x ∈ U' ↔ y ∈ V')

theorem matches_all : p.Matches U V := fun _ _ t => iff_of_true (p.mem_source t) (p.mem_target t)

theorem matchesSymm (h : p.Matches U' V') : p.symm.Matches V' U' := fun _ _ t => (h t).symm

theorem matchesTrans [T2Space Y] (q : CompactGraph V W) (h : p.Matches U' V') (k : q.Matches V' W') :
    (p.trans q).Matches U' W' := fun _ _ ⟨_, a, b⟩ => (h a).trans (k b)

theorem matchesTensor (q : CompactGraph R S) (h : p.Matches U' V') (k : q.Matches R' S') :
    (p.prod q).Matches (U' ×ˢ R') (V' ×ˢ S') := fun _ _ ⟨a, b⟩ => and_congr (h a) (k b)

theorem matchesUnion (h : p.Matches U' V') (k : p.Matches U'' V'') :
    p.Matches (U' ∪ U'') (V' ∪ V'') := fun _ _ t => or_congr (h t) (k t)

theorem matchesInter (h : p.Matches U' V') (k : p.Matches U'' V'') :
    p.Matches (U' ∩ U'') (V' ∩ V'') := fun _ _ t => and_congr (h t) (k t)

theorem matchesComplement (h : p.Matches U' V') :
    p.Matches (U'ᶜ) (V'ᶜ) := fun _ _ t => not_congr (h t)

def restrict (h : U' ⊆ U) (k : V' ⊆ V) (u : p.Matches U' V') (c : IsClosed U') :
    CompactGraph U' V' where
  rel x y := p.rel x y ∧ x ∈ U'
  compact := p.compact.inter_right (c.preimage continuous_fst)
  source_iff := ⟨fun ⟨_, _, r⟩ => r, fun d => by obtain ⟨y, a⟩ := p.source_iff.mpr (h d); exact ⟨y, a, d⟩⟩
  target_iff := ⟨fun ⟨_, a, b⟩ => (u a).mp b, fun d => by
    obtain ⟨y, a⟩ := p.target_iff.mpr (k d); exact ⟨y, a, (u a).mpr d⟩⟩
  injective_iff a b := p.injective_iff a.1 b.1

/-- `p.Enlarges q` says the same mapping on every point of the latter graph. -/
def Enlarges (q : CompactGraph U' V') : Prop := q.graph ⊆ p.graph

variable {p} in
theorem Enlarges.maps {q : CompactGraph U' V'} (e : p.Enlarges q) {x y} (h : q.rel x y) : p.rel x y :=
  e (show (x, y) ∈ q.graph from h)

variable {p} in
theorem Enlarges.trans {q : CompactGraph U' V'} {t : CompactGraph U'' V''} (e : p.Enlarges q)
    (h : q.Enlarges t) : p.Enlarges t := subset_trans h e

variable {p} in
theorem Enlarges.matches {q : CompactGraph U' V'} (e : p.Enlarges q) : p.Matches U' V' := by
  intro x y h; constructor
  · intro k; obtain ⟨z, b⟩ := q.source_iff.mpr k; exact p.unique_right (e.maps b) h ▸ q.mem_target b
  intro k; obtain ⟨z, b⟩ := q.target_iff.mpr k; exact p.unique_left (e.maps b) h ▸ q.mem_source b

theorem enlarges_restrict (h : U' ⊆ U) (k : V' ⊆ V) (u : p.Matches U' V') (c : IsClosed U') :
    p.Enlarges (p.restrict h k u c) := fun _ v => v.1

/-- Pasting via compatibility of ALL shared points, in both directions. -/
def Agrees (q : CompactGraph U' V') := ∀ ⦃x y x' y'⦄, p.rel x y → q.rel x' y' → (x = x' ↔ y = y')

def glueUnion (q : CompactGraph U' V') (e : p.Agrees q) : CompactGraph (U ∪ U') (V ∪ V') where
  rel x y := p.rel x y ∨ q.rel x y
  compact := p.compact.union q.compact
  source_iff := exists_or.trans (or_congr p.source_iff q.source_iff)
  target_iff := exists_or.trans (or_congr p.target_iff q.target_iff)
  injective_iff h k := match h, k with
    | Or.inl a, Or.inl b => p.injective_iff a b
    | Or.inr a, Or.inr b => q.injective_iff a b
    | Or.inl a, Or.inr b => e a b
    | Or.inr a, Or.inl b => eq_comm.trans ((e b a).trans eq_comm)

variable {p} in
theorem Agrees.symm {q : CompactGraph U' V'} (e : p.Agrees q) : q.Agrees p :=
  fun _ _ _ _ a b => eq_comm.trans ((e b a).trans eq_comm)

/-- Can paste if both extend a common mapping of exactly the join. -/
theorem agrees_compare (q : CompactGraph U' V') (e : CompactGraph U'' V'') (a : p.Enlarges e)
    (b : q.Enlarges e) (c : U ∩ U' ⊆ U'') (d : V ∩ V' ⊆ V'') : p.Agrees q := by
  rintro x y z w h k; constructor <;> rintro rfl
  · obtain ⟨l, v⟩ := e.source_iff.mpr (c ⟨p.mem_source h, q.mem_source k⟩)
    exact (p.unique_right h (a.maps v)).trans (q.unique_right (b.maps v) k)
  obtain ⟨l, v⟩ := e.target_iff.mpr (d ⟨p.mem_target h, q.mem_target k⟩)
  exact (p.unique_left h (a.maps v)).trans (q.unique_left (b.maps v) k)

theorem enlarges_left (q : CompactGraph U' V') (e : p.Agrees q) : (p.glueUnion q e).Enlarges p :=
  fun _ z => Or.inl z

theorem enlarges_right (q : CompactGraph U' V') (e : p.Agrees q) : (p.glueUnion q e).Enlarges q :=
  fun _ z => Or.inr z

def empty (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    CompactGraph (∅ : Set X) (∅ : Set Y) where
  rel _ _ := False
  compact := by simp
  source_iff := by simp
  target_iff := by simp
  injective_iff h := False.elim h

def glueFamily {A : ι → Set X} {B : ι → Set Y} {I : Set ι} (h : I.Finite)
    (m : ∀ i : ι, CompactGraph (A i) (B i)) (e : ∀ i ∈ I, ∀ j ∈ I, (m i).Agrees (m j)) :
    CompactGraph (⋃ i ∈ I, A i) (⋃ i ∈ I, B i) where
  rel x y := ∃ i ∈ I, (m i).rel x y
  compact := by
    have E : {r : X × Y | ∃ i ∈ I, (m i).rel r.1 r.2} = ⋃ i ∈ I, (m i).graph := by
      ext; simp [graph]
    rw [E]; exact h.isCompact_biUnion (fun i _ => (m i).compact)
  source_iff := by
    intro x; simp only [mem_iUnion]; constructor
    · rintro ⟨_, i, m', v⟩; exact ⟨i, m', (m i).mem_source v⟩
    rintro ⟨i, g, k⟩; obtain ⟨y, v⟩ := (m i).source_iff.mpr k; exact ⟨y, i, g, v⟩
  target_iff := by
    intro y; simp only [mem_iUnion]; constructor
    · rintro ⟨_, i, m', v⟩; exact ⟨i, m', (m i).mem_target v⟩
    rintro ⟨i, g, k⟩; obtain ⟨x, v⟩ := (m i).target_iff.mpr k; exact ⟨x, i, g, v⟩
  injective_iff := fun ⟨i, v, s⟩ ⟨j, w, k⟩ => e i v j w s k

/-- Construct from any pair of maps defined on the same compact parameter set, with
source and target hitting exactly the right cells, even if the parametrization is singular
as long as equalities match. -/
def ofImages {E : Set Z} (c : IsCompact E) (f : Z → X) (g : Z → Y) (u : ContinuousOn f E)
    (v : ContinuousOn g E) (e : f '' E = U) (d : g '' E = V)
    (h : ∀ x ∈ E, ∀ y ∈ E, f x = f y ↔ g x = g y) : CompactGraph U V where
  rel x y := ∃ a ∈ E, f a = x ∧ g a = y
  compact := by
    have a : {z : X × Y | ∃ a ∈ E, f a = z.1 ∧ g a = z.2} = (fun a => (f a, g a)) '' E := by
      ext ⟨x, y⟩; simp
    rw [a]; exact c.image_of_continuousOn (u.prodMk v)
  source_iff := by intro x; rw [← e]; simp [Set.mem_image]
  target_iff := by intro y; rw [← d]; simp [Set.mem_image]
  injective_iff a b := by rcases a with ⟨w, u, rfl, rfl⟩; rcases b with ⟨z, v, rfl, rfl⟩; exact h w u z v

def ofInjection (h : IsCompact U) (f : X → Y) (c : ContinuousOn f U) (eq : f '' U = V)
    (inj : InjOn f U) : CompactGraph U V :=
  ofImages h id f continuous_id.continuousOn c (Set.image_id _) eq
    (fun _ a _ b => ⟨(congrArg f ·), inj a b⟩)

def refl (h : IsCompact U) : CompactGraph U U :=
    ofInjection h id continuous_id.continuousOn (Set.image_id _) (injOn_id _)

theorem ofInjection_iff {h : IsCompact U} {f : X → Y} {c : ContinuousOn f U} {eq : f '' U = V}
    {inj : InjOn f U} {x y} : (ofInjection h f c eq inj).rel x y ↔ x ∈ U ∧ f x = y := by
  change (∃ z ∈ _, z = x ∧ _) ↔ _; simp

theorem refl_iff {h : IsCompact U} {x y} : (refl h).rel x y ↔ x ∈ U ∧ x = y := ofInjection_iff

include p in
theorem dom_compact : IsCompact U := by
  have e : IsCompact (Prod.fst '' p.graph) := p.compact.image continuous_fst
  convert! e
  ext x; rw [← p.source_iff]; simp [graph, Set.mem_image]

include p in
theorem ran_compact : IsCompact V := p.symm.dom_compact

-- actual homeomorphism
def sourcePoint (x : p.graph) : U := ⟨x.val.1, p.mem_source x.prop⟩
def targetPoint (x : p.graph) : V := ⟨x.val.2, p.mem_target x.prop⟩

def sourceEquiv [T2Space X] : p.graph ≃ₜ U := by
  letI := isCompact_iff_compactSpace.mp p.compact
  have f : IsEmbedding p.sourcePoint := ((continuous_fst.comp continuous_subtype_val).subtype_mk
    (fun x => p.mem_source x.prop)).isClosedEmbedding (by
      intro x y h
      have h : x.val.1 = y.val.1 := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext h ((p.injective_iff x.prop y.prop).mp h))) |>.toIsEmbedding
  exact f.toHomeomorphOfSurjective (by
    intro x; obtain ⟨y, b⟩ := p.source_iff.mpr x.prop; exact ⟨⟨(x.val, y), b⟩, rfl⟩)

def targetEquiv [T2Space Y] : p.graph ≃ₜ V := by
  letI := isCompact_iff_compactSpace.mp p.compact
  have f : IsEmbedding p.targetPoint := ((continuous_snd.comp continuous_subtype_val).subtype_mk
    (fun x => p.mem_target x.prop)).isClosedEmbedding (by
      intro x y h
      have h : x.val.2 = y.val.2 := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext ((p.injective_iff x.prop y.prop).mpr h) h)) |>.toIsEmbedding
  exact f.toHomeomorphOfSurjective (by
    intro y; obtain ⟨x, b⟩ := p.target_iff.mpr y.prop; exact ⟨⟨(x, y.val), b⟩, rfl⟩)

def map [T2Space X] [T2Space Y] : U ≃ₜ V := p.sourceEquiv.symm.trans p.targetEquiv

theorem graph_map [T2Space X] [T2Space Y] (x : U) : p.rel x.val (p.map x).val := by
  have Q := (p.sourceEquiv.symm x).prop
  change p.rel ((p.sourceEquiv (p.sourceEquiv.symm x)).val) _ at Q
  rw [Homeomorph.apply_symm_apply] at Q
  exact Q

theorem map_eq [T2Space X] [T2Space Y] {x : U} {y} (h : p.rel x.val y) :
    (p.map x).val = y := p.unique_right (p.graph_map x) h

def ofMap (h : IsCompact U) (f : U ≃ₜ V) : CompactGraph U V := ofImages
    (show IsCompact (univ : Set U) from by let := isCompact_iff_compactSpace.mp h; exact isCompact_univ)
    Subtype.val (Subtype.val ∘ f) continuous_subtype_val.continuousOn
    (continuous_subtype_val.comp f.continuous).continuousOn (by simp)
    (by rw [Set.image_comp, image_univ, f.surjective.range_eq]; simp)
    (fun _ _ _ _ => Subtype.val_injective.eq_iff.trans
      (Subtype.val_injective.comp f.injective).eq_iff.symm)

theorem ofMap_send (h : IsCompact U) (f : U ≃ₜ V) (x : U) :
    (ofMap h f).rel x.val (f x).val := ⟨x, mem_univ _, rfl, rfl⟩

end CompactGraph

end
end GeometricTopology

end

end OAI
