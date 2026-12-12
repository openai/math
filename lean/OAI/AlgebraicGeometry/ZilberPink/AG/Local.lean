module

import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import OAI.AlgebraicGeometry.ZilberPink.AG.LocalDefs
public import OAI.AlgebraicGeometry.ZilberPink.AG.Cover

/-!
# Regularity at a point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]
  {f : X → Y} {g : Y → Z} {x : X} {s : Set X}

lemma mem_znhds : s ∈ znhds x ↔ ∃ u ⊆ s, ZO u ∧ x ∈ u :=
  @mem_nhds_iff X (zar X) _ _

lemma ZO.mem_znhds (h : ZO s) (hx : x ∈ s) : s ∈ znhds x :=
  AG.mem_znhds.mpr ⟨_,Subset.rfl,h,hx⟩

lemma nhds_le_znhds : 𝓝 x ≤ znhds x :=
  fun _ h =>
    let ⟨_,k,hu,hx⟩ := mem_znhds.mp h
    mem_of_superset (hu.isOpen.mem_nhds hx) k

lemma self_of_znhds {P : X → Prop} (h : ∀ᶠ y in znhds x, P y) : P x :=
  (h.filter_mono nhds_le_znhds).self_of_nhds

lemma MorphAt.mk [Fact (ZLC s)] (hs : ZO s) (hx : x ∈ s) (hf : Morph (s.domRestrict f)) :
    MorphAt f x := ⟨s,hs,hx,hf⟩

@[fun_prop] lemma Morph.morphAt (hf : Morph f) (x : X) : MorphAt f x :=
  have : Fact (ZLC (univ : Set X)) := ⟨zo_univ.zlc⟩
  ⟨univ,zo_univ,trivial,hf.comp morph_val⟩

lemma Morph.of_morphAt (h : ∀ x, MorphAt f x) : Morph f := by
  choose s hs hx hf using h
  have : ∀ x, Fact (ZLC (s x)) := fun x => ⟨(hs x).zlc⟩
  exact .of_iUnion s hs (fun x => ⟨x,hx x⟩) hf

lemma morph_iff : Morph f ↔ ∀ x, MorphAt f x :=
  ⟨Morph.morphAt,Morph.of_morphAt⟩

lemma MorphAt.eventually (h : MorphAt f x) : ∀ᶠ y in znhds x, MorphAt f y :=
  let ⟨_,hs,hx,hf⟩ := h
  mem_of_superset (hs.mem_znhds hx) (fun _ hy => ⟨_,hs,hy,hf⟩)

lemma zo_morphAt : ZO {x | MorphAt f x} :=
  @isOpen_iff_mem_nhds X (zar X) _ |>.mpr (fun _ hx => MorphAt.eventually hx)

lemma MorphAt.regAt {k} (h : MorphAt f x) : RegAt k f x := by
  obtain ⟨s,hs,hx,hf⟩ := h
  have : Fact (ZLC s) := ⟨hs.zlc⟩
  exact (regAt_restrict (x := ⟨x,hx⟩) (hs.isOpen.mem_nhds hx)).mp
    ((show Morph _ from hf).regAt _)

lemma MorphAt.holAt (h : MorphAt f x) : HolAt f x := h.regAt

lemma MorphAt.continuousAt (h : MorphAt f x) : ContinuousAt f x := h.holAt.continuousAt

lemma OpenImm.morphAt (hf : OpenImm f) (h : Morph (fun x => g (f x))) :
    MorphAt g (f x) := by
  let i : range f → X := fun y => y.2.choose
  have hi (y) : f (i y) = y.val := y.2.choose_spec
  have : Fact (ZLC (range f)) := ⟨hf.zo_range.zlc⟩
  have mi : Morph i := hf.imm.morph_of_comp (morph_val.congr (fun _ => (hi _).symm))
  exact .mk hf.zo_range (mem_range_self x)
    ((h.comp mi).congr (fun y => congrArg g (hi y)))

lemma OpenImm.morphAt_of_comp (hf : OpenImm f) (h : MorphAt (fun x => g (f x)) x) :
    MorphAt g (f x) := by
  obtain ⟨s,hs,hx,h⟩ := h
  have : Fact (ZLC s) := ⟨hs.zlc⟩
  exact (show OpenImm _ from MorphWith.comp hf hs.openImm_val).morphAt (x := ⟨x,hx⟩) h

lemma MorphAt.comp_morph (hg : MorphAt g (f x)) (hf : Morph f) :
    MorphAt (fun x => g (f x)) x := by
  obtain ⟨t,ht,hx,hg⟩ := hg
  have hs := ht.preimage hf
  have : Fact (ZLC t) := ⟨ht.zlc⟩
  have : Fact (ZLC (f ⁻¹' t)) := ⟨hs.zlc⟩
  exact .mk hs hx ((show Morph _ from hg).comp
    ((hf.comp morph_val).subtype_mk Subtype.property))

@[fun_prop] lemma MorphAt.comp (hg : MorphAt g (f x)) (hf : MorphAt f x) :
    MorphAt (fun x => g (f x)) x := by
  obtain ⟨s,hs,hx,hf⟩ := hf
  have : Fact (ZLC s) := ⟨hs.zlc⟩
  refine hs.openImm_val.morphAt_of_comp (g := fun x => g (f x)) (x := ⟨x,hx⟩) ?_
  exact MorphAt.comp_morph (f := s.domRestrict f) (x := ⟨x,hx⟩) hg hf

lemma morph_restrict [Fact (ZLC s)] (h : ∀ x ∈ s, MorphAt f x) :
    Morph (s.domRestrict f) :=
  .of_morphAt (fun x => (h x x.2).comp_morph morph_val)

lemma morph_restrict_iff [Fact (ZLC s)] (hs : ZO s) :
    Morph (s.domRestrict f) ↔ ∀ x ∈ s, MorphAt f x :=
  ⟨fun h _ hx => .mk hs hx h,morph_restrict⟩

lemma OpenImm.morphAt_comp_iff (hf : OpenImm f) :
    MorphAt (fun x => g (f x)) x ↔ MorphAt g (f x) :=
  ⟨hf.morphAt_of_comp, fun h => h.comp_morph hf.morph⟩

lemma MorphAt.congr (h : MorphAt f x) {f' : X → Y}
    (he : f =ᶠ[znhds x] f') : MorphAt f' x := by
  obtain ⟨s,hs,ho,hx⟩ := mem_znhds.mp (h.eventually.and he)
  have : Fact (ZLC s) := ⟨ho.zlc⟩
  exact .mk ho hx ((morph_restrict (s := s) (fun _ hy => (hs hy).1)).congr
    (fun y => (hs y.2).2))

lemma Imm.morphAt_of_comp (ig : Imm g) (h : MorphAt (fun x => g (f x)) x) :
    MorphAt f x := by
  obtain ⟨s,hs,hx,h⟩ := h
  have : Fact (ZLC s) := ⟨hs.zlc⟩
  exact .mk hs hx (ig.morph_of_comp h)

lemma Imm.morphAt_comp_iff (ig : Imm g) :
    MorphAt (fun x => g (f x)) x ↔ MorphAt f x :=
  ⟨ig.morphAt_of_comp,(ig.morph.morphAt _).comp⟩

section
attribute [local instance high] zar

lemma OpenImm.map_znhds (hf : OpenImm f) : map f (znhds x) = znhds (f x) :=
  hf.zIsOpenEmbedding.map_nhds_eq _

lemma MorphAt.tendsto (h : MorphAt f x) : Tendsto f (znhds x) (znhds (f x)) := by
  obtain ⟨s,hs,hx,h⟩ := h
  have : Fact (ZLC s) := ⟨hs.zlc⟩
  have h := (show Morph _ from h).zcontinuous.tendsto ⟨x,hx⟩
  change map (f ∘ Subtype.val) (znhds _) ≤ znhds (f x) at h
  rwa [← map_map, hs.openImm_val.map_znhds] at h

end

@[fun_prop] lemma MorphAt.id : MorphAt (fun x => x) x := Morph.id.morphAt _

@[fun_prop] lemma MorphAt.const (y : Y) : MorphAt (fun _ => y) x :=
  (Morph.const _).morphAt _

@[fun_prop] lemma MorphAt.subtype_mk {t : Set Y} [Fact (ZLC t)] (hf : MorphAt f x)
    (h : ∀ x, f x ∈ t) : MorphAt (fun x => (⟨f x,h x⟩ : t)) x :=
  imm_val.morphAt_of_comp hf

lemma morph_isEmpty [IsEmpty X] : Morph f := .of_morphAt (fun x => isEmptyElim x)

end OAI.AlgebraicGeometry.ZilberPink.AG
