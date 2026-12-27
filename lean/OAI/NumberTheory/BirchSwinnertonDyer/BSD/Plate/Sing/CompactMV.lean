module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Bicart
public import Mathlib.Topology.Sets.Opens

@[expose] public noncomputable section

/-!
# Compact cochains and open covers (metrizable spaces)

* Strict Mayer-Vietoris s.e.s. for an open cover by two.
* Continuity of compact cohomology for directed unions of opens.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open Function Set Topology TopologicalSpace

variable {X : Type} [TopologicalSpace X] [MetrizableSpace X]
  {U V W : Opens X}
  {M : Type} [AddCommGroup M]

omit [MetrizableSpace X] in
theorem oeIncl (h : U ≤ V) : IsOpenEmbedding (Opens.inclusion h) :=
  Opens.isOpenEmbedding_of_le h

abbrev compactIncl (h : U ≤ V) (M : Type) [AddCommGroup M] :
    (CoCompact U M).Hom (CoCompact V M) :=
  compactPush (oeIncl h) M

abbrev bCompactIncl (h : U ≤ V) (M : Type) [AddCommGroup M] :
    (CompactBetti U M).Hom (CompactBetti V M) :=
  (compactIncl h M).H

theorem compactIncl_compactIncl (h : V ≤ W) (g : U ≤ V) (a : CoCompact U M) :
    compactIncl h M (compactIncl g M a) = compactIncl (g.trans h) M a :=
  compactPush_compactPush ..

theorem bCompactIncl_bCompactIncl (h : V ≤ W) (g : U ≤ V) (a : CompactBetti U M) :
    bCompactIncl h M (bCompactIncl g M a) = bCompactIncl (g.trans h) M a :=
  bCompactPush_bCompactPush ..

theorem compactIncl_injective (h : U ≤ V) (M : Type) [AddCommGroup M] :
    Injective (compactIncl h M) :=
  compactPush_injective ..

theorem range_compactIncl (h : U ≤ V) (a : CoCompact V M) :
    a ∈ range (compactIncl h M) ↔ ∀ x ∈ supp a.1, x.val ∈ U := by
  rw [range_compactPush, Set.range_inclusion]; rfl

theorem supp_compactIncl (h : U ≤ V) (a : CoCompact U M) :
    ∀ x ∈ supp (compactIncl h M a).1, x.val ∈ U :=
  (range_compactIncl h _).mp ⟨a,rfl⟩

/-- Split a compact cochain between two opens covering its support. -/
theorem compact_split {X : Type} [TopologicalSpace X] [NormalSpace X] (u v : Set X) (hu : IsOpen u) (hv : IsOpen v)
    (a : CoCompact X M) (h : supp a.1 ⊆ u ∪ v) :
    ∃ b c : CoCompact X M, supp b.1 ⊆ u ∧ supp c.1 ⊆ v ∧ b + c = a := by
  have h' : supp a.1 ∩ vᶜ ⊆ u := fun _ k => (h k.1).resolve_right k.2
  obtain ⟨w,o,i,j⟩ := normal_exists_closure_subset
    ((isClosed_supp _).inter hv.isClosed_compl) hu h'
  have hc t := mem_KSub_compact.mpr ((supp_compact a).of_isClosed_subset
    (isClosed_supp _) ((supp_cut t _).trans inter_subset_right))
  refine ⟨⟨_,hc w⟩,⟨_,hc wᶜ⟩,(supp_cut ..).trans (inter_subset_left.trans j),
    (supp_cut ..).trans ?_,Subtype.ext (cut_add_compl ..)⟩
  rw [o.isClosed_compl.closure_eq]
  exact fun _ k => by_contradiction fun n => k.1 (i ⟨k.2,n⟩)

variable (U V M)

/-- Strict compact Mayer-Vietoris. -/
theorem compactIncl_ses :
    DG.SES
      ((compactIncl (inf_le_left (a := U) (b := V)) M).prod (compactIncl inf_le_right M))
      ((compactIncl (le_sup_left (a := U) (b := V)) M).coprod (-compactIncl le_sup_right M)) := by
  have l : U ≤ U ⊔ V := le_sup_left
  have r : V ≤ U ⊔ V := le_sup_right
  rw [DG.ses_square_iff]
  refine ⟨fun _ e _ => compactIncl_injective inf_le_left M (e.trans (map_zero _).symm),
    fun b c => ?_, fun a => ?_⟩
  · constructor
    · intro e
      have hl := supp_compactIncl l b
      have hr := supp_compactIncl r c
      rw [← e] at hr
      obtain ⟨a,ea⟩ := (range_compactIncl (show U ⊓ V ≤ U ⊔ V from inf_le_left.trans l)
        _).mpr fun x h => ⟨hl x h, hr x h⟩
      refine ⟨a,compactIncl_injective l M ?_,compactIncl_injective r M ?_⟩
      · rwa [compactIncl_compactIncl]
      · rwa [compactIncl_compactIncl,← e]
    · rintro ⟨_,rfl,rfl⟩; rw [compactIncl_compactIncl,compactIncl_compactIncl]
  · obtain ⟨b,c,hb,hc,rfl⟩ := compact_split (X := ↥(U ⊔ V)) _ _
      (U.isOpen.preimage continuous_subtype_val) (V.isOpen.preimage continuous_subtype_val)
      a (fun x _ => x.2)
    obtain ⟨b,rfl⟩ := (range_compactIncl l b).mpr fun _ h => hb h
    obtain ⟨c,rfl⟩ := (range_compactIncl r c).mpr fun _ h => hc h
    exact ⟨b,-c,by rw [map_neg,sub_neg_eq_add]⟩

theorem compactIncl_bicart :
    DG.Bicart (compactIncl (inf_le_left (a := U) (b := V)) M)
      (compactIncl inf_le_right M)
      (compactIncl (le_sup_left (a := U) (b := V)) M)
      (compactIncl le_sup_right M) :=
  DG.Bicart.of_ses (compactIncl_ses ..)

variable {U V M}

/-- Directed family of opens. -/
structure DirCover (s : Set (Opens X)) : Prop where
  ne : s.Nonempty
  dir : DirectedOn (· ≤ ·) s

namespace DirCover

variable {s : Set (Opens X)} (d : DirCover s)

omit [MetrizableSpace X] in
theorem small (x : ↥(sSup s)) :
    ∃ (U : Opens X) (w : U ∈ s) (y : U), Opens.inclusion (le_sSup w) y = x := by
  obtain ⟨U,w,h⟩ := Opens.mem_sSup.mp x.2
  exact ⟨U,w,⟨_,h⟩,rfl⟩

include d

/-- Lift a compact cochain to some stage. -/
theorem compact_lift (a : CoCompact ↥(sSup s) M) :
    ∃ (U : Opens X) (w : U ∈ s) (b : CoCompact U M),
      compactIncl (le_sSup w) M b = a := by
  have : Nonempty s := d.ne.to_subtype
  obtain ⟨i,h⟩ := (supp_compact a).elim_directed_cover
    (fun i : s => Subtype.val ⁻¹' (i.1 : Set X))
    (fun i => i.1.isOpen.preimage continuous_subtype_val)
    (by
      intro x _
      obtain ⟨U,w,h⟩ := Opens.mem_sSup.mp x.2
      exact mem_iUnion.mpr ⟨⟨U,w⟩,h⟩)
    (by
      intro i j
      obtain ⟨k,h,h'⟩ := d.dir.directed_val i j
      exact ⟨k,preimage_mono h,preimage_mono h'⟩)
  exact ⟨i.1,i.2,(range_compactIncl _ a).mpr fun _ hm => h hm⟩

theorem lift (a : CompactBetti ↥(sSup s) M) :
    ∃ (U : Opens X) (w : U ∈ s) (b : CompactBetti U M),
      bCompactIncl (le_sSup w) M b = a := by
  obtain ⟨a,ha,rfl⟩ := DG.exists_cl _ a
  obtain ⟨U,w,b,rfl⟩ := d.compact_lift a
  have hb := DG.Hom.cycle_of _ (compactIncl_injective _ _) ha
  exact ⟨U,w,(CoCompact U M).cl b hb,DG.Hom.H_cl _ _ _⟩

theorem lift_deg {a : CompactBetti ↥(sSup s) M} {i}
    (ha : (CompactBetti ↥(sSup s) M).Deg i a) :
    ∃ (U : Opens X) (w : U ∈ s) (b : CompactBetti U M),
      (CompactBetti U M).Deg i b ∧ bCompactIncl (le_sSup w) M b = a := by
  obtain ⟨U,w,b,rfl⟩ := d.lift a
  exact ⟨U,w,_,DG.deg_part _ i b,by rw [← DG.Hom.part_apply₀,ha.eq]⟩

/-- If a compact class dies, it dies in some stage. -/
theorem dies (w : U ∈ s) (a : CompactBetti U M)
    (ha : bCompactIncl (le_sSup w) M a = 0) :
    ∃ V ∈ s, ∃ h : U ≤ V, bCompactIncl h M a = 0 := by
  obtain ⟨a,_,rfl⟩ := DG.exists_cl _ a
  rw [DG.Hom.H_cl,DG.cl_eq_zero] at ha
  obtain ⟨b,hb⟩ := ha
  obtain ⟨T,t,b,rfl⟩ := d.compact_lift b
  obtain ⟨V,v,h,h'⟩ := d.dir U w T t
  refine ⟨V,v,h,?_⟩
  rw [DG.Hom.H_cl,DG.cl_eq_zero]
  exact ⟨compactIncl h' M b, compactIncl_injective (le_sSup v) M (by
    rw [← DG.Hom.d_apply₀, compactIncl_compactIncl,compactIncl_compactIncl]; exact hb)⟩

theorem eq (w : U ∈ s) (w' : V ∈ s) (a : CompactBetti U M) (b : CompactBetti V M)
    (he : bCompactIncl (le_sSup w) M a = bCompactIncl (le_sSup w') M b) :
    ∃ W ∈ s, ∃ h : U ≤ W, ∃ k : V ≤ W,
      bCompactIncl h M a = bCompactIncl k M b := by
  obtain ⟨T,t,h,k⟩ := d.dir U w V w'
  obtain ⟨W,v,r,e⟩ := d.dies t (bCompactIncl h M a - bCompactIncl k M b) (by
    rw [map_sub,bCompactIncl_bCompactIncl,bCompactIncl_bCompactIncl,he,sub_self])
  rw [map_sub,bCompactIncl_bCompactIncl,bCompactIncl_bCompactIncl,sub_eq_zero] at e
  exact ⟨W,v,h.trans r,k.trans r,e⟩

end DirCover

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
