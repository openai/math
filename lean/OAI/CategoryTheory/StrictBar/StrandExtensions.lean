import OAI.CategoryTheory.StrictBar.ReducedSubdiagram

/-!
A site context extends by extra actor slots with a chosen section of the projection back to the
sites.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace StrandProjection
open DG.SubstitutionSystem

omit [∀ i, StrandGrammar (C i)] [FunctorialWiring C] in
lemma pre_fiberIncl {i : I} {a b : TermContext (C i)} {z : TotalContext C}
    (k : a ⟶ b) (g : (fiberIncl C i).obj b ⟶ z) :
    (fiberIncl C i).map k ≫ g =
      ⟨g.base, ((IndexedSubstitution.indexedCat C).act g.base).map k ≫ g.fiber⟩ :=
  Grothendieck.ext (id_comp _) (Grothendieck.fiberInclusion_pre ..)

lemma recover_fiberIncl {i : I} {a b : TermContext (C i)} {z : TotalContext C}
    (k : a ⟶ b) (p : b ⟶ a) (e : k ≫ p = 𝟙 _)
    (hk : ∀ j, shape (b.color j) ≠ strand → (p ≫ k).term j = var b j)
    (f : (fiberIncl C i).obj a ⟶ z) (F : Slot z → Wiring b.Pos)
    (validF : ∀ j, (F j).Valid (portShape ((fiberIncl C i).obj b)) (portShape z j))
    (sepa : DisjointSupports fun j => (F j).used)
    (read : ∀ j, (F j).sub (forest ((fiberIncl C i).map k)) = forest f j) :
    ∃! g, (fiberIncl C i).map k ≫ g = f ∧ ∀ j, forest g j = F j := by
  rcases f with ⟨h, f⟩
  let R := (IndexedSubstitution.indexedCat C).act h
  have hk' (j : b.Pos) (neq : shape ((R.obj b).color j) ≠ strand) :
      (R.map p ≫ R.map k).term j = var (R.obj b) j := by
    rw [← R.map_comp]
    change (IndexedSubstitution.rename h).term ((p ≫ k).term j) = _
    rw [hk, SubstitutionMap.variable_eq]
    rfl
    exact fun n => neq ((FunctorialWiring.shape_carry h _).trans n)
  have one (j : Slot z) :=
    StrandGrammar.recover (R.map k) (R.map p) (by rw [← R.map_comp, e, R.map_id]) hk' (f.term j) (F j)
      (by
        have vv : (fun j : b.Pos => shape ((R.obj b).color j)) =
            portShape ((fiberIncl C i).obj b) := funext fun _ => FunctorialWiring.shape_carry h _
        erw [vv]; exact validF j)
      (by
        have tt : (fun l => wiring ((R.map k).term l)) = forest ((fiberIncl C i).map k) :=
          funext fun l => (FunctorialWiring.wiring_carry h (k.term l)).trans (forest_fiberIncl ..).symm
        rw [tt]
        exact read j)
  choose t forest_t sub_t using fun j => (one j).exists
  let g : R.obj b ⟶ z.fiber := ⟨t, by simp_rw [← support, forest_t]; exact sepa⟩
  refine ⟨⟨h, g⟩, ⟨?_, forest_t⟩, ?_⟩
  · rw [pre_fiberIncl]
    exact congrArg (Grothendieck.Hom.mk h) (TermContext.hom_ext sub_t)
  · rintro ⟨h', g'⟩ ⟨e', forest_g'⟩
    rw [pre_fiberIncl] at e'
    obtain rfl : h' = h := congrArg (fun u => u.base) e'
    have r : R.map k ≫ g' = f := by injection e'
    refine congrArg (DG.Grothendieck.Hom.mk _) (TermContext.hom_ext fun j =>
      (one j).unique ⟨forest_g' j, congrArg (fun u => u.term j) r⟩ ⟨forest_t j, sub_t j⟩)

variable {x y z : TotalContext C}

lemma recover {p : y ⟶ x} (hp : StrandProjection p) (hx : SitesOnly x)
    (d : x ⟶ y) (ed : d ≫ p = 𝟙 _)
    (f : x ⟶ z) (F : Slot z → Wiring (Slot y))
    (validF : ∀ j, (F j).Valid (portShape y) (portShape z j))
    (sepa : DisjointSupports fun j => (F j).used)
    (read : ∀ j, (F j).sub (forest d) = forest f j) :
    ∃! g, d ≫ g = f ∧ ∀ j, forest g j = F j := by
  have h := hp
  rcases h with ⟨⟨_, r, hr⟩, w⟩
  rw [Grothendieck.live_fiberInclusion, TermContext.pick_live] at w
  obtain ⟨k, e⟩ := section_pick _ r hr.injective w
  have ee : d = (fiberIncl C _).map k := hp.ext_head hx (by
    rw [ed, ← Functor.map_comp, e, CategoryTheory.Functor.map_id])
  subst d
  refine recover_fiberIncl k _ e ?_ f F validF sepa read
  intro j hj
  obtain ⟨i,rfl⟩ : j ∈ Set.range r := by by_contra n; exact hj (w _ n)
  have t := congrArg (fun u => u.term i) e
  simp [TermContext.term_comp] at t
  rw [TermContext.term_comp, t]
  simp

end StrandProjection

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

structure StrandExtension (x : WeightedSites C true) where
  context : TotalContext C
  drop : context ⟶ x.context
  strandProjection : StrandProjection drop
  baseSlot : Slot x → Slot context
  baseSlot_slotMap (i) : DG.slotMap drop (baseSlot i) = some i
  fill : x.context ⟶ context
  ok : fill ≫ drop = 𝟙 _

namespace StrandExtension

variable {x y z : WeightedSites C true} (E : StrandExtension x)

abbrev Extra := {k // k ∉ Set.range E.baseSlot}

lemma cases (k : Slot E.context) : (∃ i, k = E.baseSlot i) ∨ (∃ a : E.Extra, k = a.val) :=
  (Classical.em (k ∈ Set.range E.baseSlot)).imp
    (fun ⟨i, h⟩ => ⟨i, h.symm⟩) (fun h => ⟨⟨k, h⟩, rfl⟩)

lemma injective : Function.Injective E.baseSlot := by
  intro i j h
  exact Option.some.inj ((E.baseSlot_slotMap i).symm.trans ((congrArg _ h).trans
        (E.baseSlot_slotMap j)))

lemma ne (i) (a : E.Extra) : E.baseSlot i ≠ a.val := fun e => a.2 ⟨i, e⟩

lemma fromSite {k i} (h : DG.slotMap E.drop k = some i) : k = E.baseSlot i :=
  (HasProjections.proj_inert E.strandProjection.proj i).unique h (E.baseSlot_slotMap i)

lemma shape_baseSlot (i) : portShape E.context (E.baseSlot i) = portShape x.context i :=
  (forest_proj E.strandProjection.proj (E.baseSlot_slotMap i)).1

lemma strandSlots (a : E.Extra) : portShape E.context a.val = strand :=
  E.strandProjection.omittedStrands _ (fun ⟨i, h⟩ => a.2 ⟨i, (E.fromSite h).symm⟩)

lemma fill_slotMap (i) : slotMap E.fill i = some (E.baseSlot i) := by
  have w : slotMap (E.fill ≫ E.drop) i = some i := by rw [E.ok,slotMap_id]
  rw [slotMap_comp, Option.bind_eq_some_iff] at w
  obtain ⟨k, h, w⟩ := w
  exact E.fromSite w ▸ h

lemma fill_baseSlot (i) : forest E.fill (E.baseSlot i) = Wiring.var (portShape x.context) i := by
  have id_plot := (forest_proj (proj_id _) (slotMap_id (x := x.context) i)).2
  have h := forest_comp E.fill E.drop i
  rw [E.ok, id_plot, (forest_proj E.strandProjection.proj (E.baseSlot_slotMap i)).2,
    Wiring.var_sub (forest_valid E.fill _)] at h
  exact h.symm

lemma fill_extra (a : E.Extra) : forest E.fill a.val = Wiring.strands [] :=
  (congrArg wiring (eq_nulla (E.strandSlots a) _ (StrandProjection.empty_use E.fill _
          (E.strandSlots a) x.site))).trans
    (wiring_nulla ..)

abbrev vacant (x : WeightedSites C true) : StrandExtension x where
  context := x.context
  drop := 𝟙 _
  strandProjection := ⟨proj_id _, by simp [live_id]⟩
  baseSlot i := i
  baseSlot_slotMap := slotMap_id
  fill := 𝟙 _
  ok := id_comp _

instance (x : WeightedSites C true) : IsEmpty (vacant x).Extra where
  false a := a.2 ⟨_, rfl⟩

variable {T : I ⥤ I}

abbrev mirrorExtension (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s) :
    StrandExtension ((WeightedSites.mirrorIndex s hs).obj x) where
  context := s.totalMap.obj E.context
  drop := s.totalMap.map E.drop
  strandProjection := ⟨s.strictOnSlots.proj E.strandProjection.proj, fun i h => by
    rw [portShape_flip s hs]
    exact mirror_strand_iff.mpr
      (E.strandProjection.omittedStrands i (fun ⟨j, w⟩ => h ⟨j, (slotMap_move s E.drop i).trans w⟩))⟩
  baseSlot := E.baseSlot
  baseSlot_slotMap i := (slotMap_move ..).trans (E.baseSlot_slotMap i)
  fill := s.totalMap.map E.fill
  ok := by rw [← s.totalMap.map_comp,E.ok,s.totalMap.map_id]; rfl

lemma arrange (x : WeightedSites C true) (α : Type*) [Finite α] :
    ∃ D : StrandExtension x, Nonempty (α ≃ D.Extra) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let m := x.context.fiber.len
  let c : TermContext (C x.context.base) :=
    ⟨m+n, Fin.append x.context.fiber.color (fun _ => StrandGrammar.strand)⟩
  let s := Fin.castAdd (n := m) n
  have hc i : c.color (s i) = x.context.fiber.color i := by simp [c,s]
  have hd j : shape (c.color (Fin.natAdd m j)) = strand := by simp [c,StrandGrammar.strand_shape]
  let p := c.select x.context.fiber s (Fin.strictMono_castAdd n).injective hc
  let q := (fiberIncl C _).map p
  have w (i) : slotMap q (s i) = some i := by
    unfold q
    rw [Grothendieck.slotMap_fiberInclusion, TermContext.slotMap_some_iff]
    simp [p, TermContext.select]
  have gap : StrandProjection q := ⟨(Grothendieck.strictOnSlots_fiberInclusion _ _).proj
      (TermContext.projects_select (x := c) (y := x.context.fiber) s (Fin.strictMono_castAdd n) hc),
    Fin.addCases (fun i h => (h ⟨i, w i⟩).elim) (fun j _ => hd j)⟩
  obtain ⟨f, hf⟩ := gap.exists_section
  refine ⟨⟨_, q, gap, s, w, f, hf⟩, ⟨e.trans ?_⟩⟩
  change Fin n ≃ {k // k ∉ Set.range s}

  refine Equiv.ofBijective (fun j => ⟨Fin.natAdd m j, ?_⟩) ⟨?_, ?_⟩
  · rintro ⟨i, r⟩
    have : i.val = m + j.val := congrArg Fin.val r
    omega
  · intro _ _ h; exact Fin.natAdd_injective _ _ (congrArg Subtype.val h)
  · rintro ⟨k, hk⟩
    cases k using Fin.addCases
    · exact (hk ⟨_, rfl⟩).elim
    · exact ⟨_, rfl⟩

/-- Square with fills. -/
def LiesOver (D : StrandExtension y) (f : x ⟶ y) (g : E.context ⟶ D.context) : Prop :=
  E.fill ≫ g = f.context ≫ D.fill

namespace LiesOver

lemma id : E.LiesOver E (𝟙 x) (𝟙 E.context) :=
  (comp_id _).trans (id_comp _).symm

variable {E} {D : StrandExtension y} {H : StrandExtension z}
  {f : x ⟶ y} {g : E.context ⟶ D.context}

lemma comp {p : y ⟶ z} {q : D.context ⟶ H.context}
    (hg : E.LiesOver D f g) (hq : D.LiesOver H p q) :
    E.LiesOver H (f ≫ p) (g ≫ q) := by
  unfold LiesOver
  rw [← assoc, hg, assoc, hq, ← assoc]; rfl

lemma mirrorExtension (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)
    (hg : E.LiesOver D f g) :
    (E.mirrorExtension s hs).LiesOver (D.mirrorExtension s hs)
      ((WeightedSites.mirrorIndex s hs).map f) (s.totalMap.map g) :=
  (s.totalMap.map_comp ..).symm.trans
    ((congrArg _ hg).trans (s.totalMap.map_comp ..))

lemma baseSlot (hg : E.LiesOver D f g) (i) :
    slotMap g (E.baseSlot i) = (slotMap f i).map D.baseSlot := by
  have h := slotMap_comp E.fill g i
  rw [hg, E.fill_slotMap, slotMap_comp] at h
  change (slotMap f i).bind (fun j => slotMap D.fill j) = slotMap g (E.baseSlot i) at h
  rw [← h]
  cases slotMap f i
  · rfl
  · exact D.fill_slotMap _

lemma baseSlot_iff (hg : E.LiesOver D f g) (i j) :
    slotMap g (E.baseSlot i) = some (D.baseSlot j) ↔ slotMap f i = some j := by
  rw [hg.baseSlot, Option.map_eq_some_iff]
  simp [D.injective.eq_iff]

lemma baseSlot_live (hg : E.LiesOver D f g) (i) :
    E.baseSlot i ∈ live g ↔ i ∈ live f := by
  change (∃ k, slotMap g _ = some k) ↔ ∃ j, slotMap f _ = some j
  rw [hg.baseSlot]
  cases slotMap f i <;> simp

lemma ext {g' : E.context ⟶ D.context} (hg : E.LiesOver D f g) (hg' : E.LiesOver D f g')
    (h : ∀ k, forest g k = forest g' k) : g = g' :=
  (E.strandProjection.recover x.site E.fill E.ok _ (forest g) (forest_valid g)
    (fun _ _ _ h₁ h₂ => Option.some.inj (((forest_slotMap ..).mp h₁).symm.trans
          ((forest_slotMap ..).mp h₂)))
    (fun k => by rw [← forest_comp,hg])).unique ⟨hg,fun _ => rfl⟩ ⟨hg',fun k => (h k).symm⟩

end LiesOver

end StrandExtension

end

end OAI.CategoryTheory.StrictBar
