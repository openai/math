module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Local
public import OAI.AlgebraicGeometry.ZilberPink.AG.QDescent

/-!
# Regularity over qbar at a point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter

variable {X Y Z : Type} [Var X] [Var Y] [Var Z] [QForm X] [QForm Y] [QForm Z]
  {f : X → Y} {g : Y → Z} {x : X} {s : Set X}

attribute [local instance high] qzar

lemma qopen_iff : IsOpen s ↔ ZO s ∧ Defined s := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨zo_preimage_qsupp.mpr hu,defined_preimage_qsupp u⟩
  · rintro ⟨h,d⟩
    exact ⟨_,qsupp_isOpenMap s h,d.preimage_qsch⟩

lemma mem_qnhds : s ∈ qnhds x ↔ ∃ u ⊆ s, ZO u ∧ Defined u ∧ x ∈ u := by
  simp only [qnhds,mem_nhds_iff,qopen_iff,and_assoc]

lemma ZO.mem_qnhds (h : ZO s) (d : Defined s) (hx : x ∈ s) : s ∈ qnhds x :=
  (qopen_iff.mpr ⟨h,d⟩).mem_nhds hx

lemma znhds_le_qnhds : znhds x ≤ qnhds x := by
  intro s h
  obtain ⟨_,k,ho,_,hx⟩ := mem_qnhds.mp h
  exact mem_of_superset (ho.mem_znhds hx) k

lemma QMorph.qcontinuous (hf : QMorph f) : Continuous f := by
  refine continuous_def.mpr (fun t ht => ?_)
  obtain ⟨ho,d⟩ := qopen_iff.mp ht
  exact qopen_iff.mpr ⟨ho.preimage hf.morph,d.preimage hf⟩

lemma QMorph.map_qnhds (hf : QMorph f) (ig : OpenImm f) :
    map f (qnhds x) = qnhds (f x) := by
  have h : IsOpenMap f := by
    intro s hs
    obtain ⟨ho,d⟩ := qopen_iff.mp hs
    exact qopen_iff.mpr ⟨ho.image ig,d.image hf⟩
  exact h.map_nhds_eq hf.qcontinuous.continuousAt

lemma QMorphAt.eventually (h : QMorphAt f x) : ∀ᶠ y in qnhds x, QMorphAt f y :=
  eventually_eventually_nhds.mpr h

lemma qopen_qmorphAt : IsOpen {x | QMorphAt f x} :=
  isOpen_iff_mem_nhds.mpr (fun _ => QMorphAt.eventually)

lemma zo_qmorphAt : ZO {x | QMorphAt f x} := (qopen_iff.mp qopen_qmorphAt).1

lemma defined_qmorphAt : Defined {x | QMorphAt f x} := (qopen_iff.mp qopen_qmorphAt).2

lemma QMorphAt.morphAt (h : QMorphAt f x) : MorphAt f x :=
  (Filter.Eventually.self_of_nhds h).1

lemma QMorphAt.qconj_apply (h : QMorphAt f x) (σ : QGal) :
    qconj σ (f x) = f (qconj σ x) :=
  (Filter.Eventually.self_of_nhds h).2 σ

lemma QMorphAt.qconj (h : QMorphAt f x) (σ : QGal) : QMorphAt f (qconj σ x) :=
  defined_qmorphAt σ h

lemma QMorphAt.map_qpt (h : QMorphAt f x) (hx : QPt x) : QPt (f x) :=
  fun σ => by rw [h.qconj_apply,hx]

@[fun_prop] lemma QMorph.qmorphAt (hf : QMorph f) (x : X) : QMorphAt f x :=
  Eventually.of_forall (fun _ => ⟨hf.morph.morphAt _,fun σ => hf.qconj_apply σ _⟩)

lemma QMorph.of_qmorphAt (h : ∀ x, QMorphAt f x) : QMorph f :=
  .mk (.of_morphAt (fun x => (h x).morphAt)) (fun σ x => (h x).qconj_apply σ)

lemma QMorphAt.comp_qmorph (hg : QMorphAt g (f x)) (hf : QMorph f) :
    QMorphAt (fun x => g (f x)) x :=
  (hf.qcontinuous.continuousAt.eventually hg.eventually).mono
    (fun x hx => ⟨hx.morphAt.comp_morph hf.morph, fun σ => (hx.qconj_apply σ).trans
      (congrArg g (hf.qconj_apply σ x))⟩)

lemma qmorph_restrict [Fact (ZLC s)] [Fact (Defined s)]
    (h : ∀ x ∈ s, QMorphAt f x) : QMorph (s.domRestrict f) :=
  .of_qmorphAt (fun x => (h _ x.2).comp_qmorph qmorph_val)

lemma QMorphAt.tendsto (h : QMorphAt f x) : Tendsto f (qnhds x) (qnhds (f x)) := by
  let s := {x | QMorphAt f x}
  have : Fact (ZLC s) := ⟨zo_qmorphAt.zlc⟩
  have : Fact (Defined s) := ⟨defined_qmorphAt⟩
  have t := (qmorph_restrict (s := s) (fun _ hx => hx)).qcontinuous.tendsto ⟨x,h⟩
  change map (f ∘ Subtype.val) (qnhds _) ≤ qnhds (f x) at t
  rwa [← map_map,qmorph_val.map_qnhds zo_qmorphAt.openImm_val] at t

@[fun_prop] lemma QMorphAt.comp (hg : QMorphAt g (f x)) (hf : QMorphAt f x) :
    QMorphAt (fun x => g (f x)) x :=
  (hf.eventually.and (hf.tendsto.eventually hg.eventually)).mono
    (fun _ hx => ⟨hx.2.morphAt.comp hx.1.morphAt, fun σ => (hx.2.qconj_apply σ).trans
      (congrArg g (hx.1.qconj_apply σ))⟩)

lemma OpenImm.qmorphAt_of_comp (i : OpenImm f) (hf : QMorph f)
    (h : QMorphAt (fun x => g (f x)) x) : QMorphAt g (f x) := by
  rw [QMorphAt, ← hf.map_qnhds i]
  refine eventually_map.mpr (h.eventually.mono (fun y hy => ⟨?_,?_⟩))
  · exact i.morphAt_of_comp hy.morphAt
  · intro σ
    rw [hf.qconj_apply]
    exact hy.qconj_apply σ

lemma QMorphAt.mk [Fact (ZLC s)] [Fact (Defined s)] (hs : ZO s) (hx : x ∈ s)
    (hf : QMorph (s.domRestrict f)) : QMorphAt f x :=
  hs.openImm_val.qmorphAt_of_comp qmorph_val (x := ⟨x,hx⟩) (hf.qmorphAt _)

lemma qmorph_restrict_iff [Fact (ZLC s)] [Fact (Defined s)] (hs : ZO s) :
    QMorph (s.domRestrict f) ↔ ∀ x ∈ s, QMorphAt f x :=
  ⟨fun h _ hx => .mk hs hx h,qmorph_restrict⟩

lemma QMorphAt.congr (h : QMorphAt f x) {f' : X → Y} (he : f =ᶠ[qnhds x] f') : QMorphAt f' x := by
  obtain ⟨s,hs,ho,d,hx⟩ := mem_qnhds.mp (h.eventually.and he)
  have : Fact (ZLC s) := ⟨ho.zlc⟩
  have : Fact (Defined s) := ⟨d⟩
  exact .mk ho hx ((qmorph_restrict (s := s) (fun _ hy => (hs hy).1)).congr
    (fun y => (hs y.2).2))

lemma Imm.qmorphAt_of_comp (ig : Imm g) (hg : QMorph g) (h : QMorphAt (fun x => g (f x)) x) :
    QMorphAt f x :=
  h.eventually.mono (fun _ hy => ⟨ig.morphAt_of_comp hy.morphAt, fun σ =>
    ig.injective (by rw [← hg.qconj_apply]; exact hy.qconj_apply σ)⟩)

@[fun_prop] lemma QMorphAt.id : QMorphAt (fun x => x) x := QMorph.id.qmorphAt _

lemma QMorphAt.const {y : Y} (hy : QPt y) : QMorphAt (fun _ => y) x :=
  (qmorph_const hy).qmorphAt _

@[fun_prop] lemma QMorphAt.subtype_mk {t : Set Y} [Fact (ZLC t)] [Fact (Defined t)]
    (hf : QMorphAt f x) (h : ∀ x, f x ∈ t) :
    QMorphAt (fun x => (⟨f x,h x⟩ : t)) x :=
  imm_val.qmorphAt_of_comp qmorph_val hf

lemma qmorph_isEmpty [IsEmpty X] : QMorph f := .of_qmorphAt (fun x => isEmptyElim x)

lemma qmorphAt_of_qpt_dense (hs : ZO s) (d : Defined s) (hx : x ∈ s)
    (hf : ∀ y ∈ s, MorphAt f y)
    (h : s ⊆ zcl {y ∈ s | QPt y ∧ QPt (f y)}) : QMorphAt f x := by
  have : Fact (ZLC s) := ⟨hs.zlc⟩
  have : Fact (Defined s) := ⟨d⟩
  refine .mk hs hx (qmorph_of_qpt_dense (s := {y : s | QPt y ∧ QPt (f y)})
    (morph_restrict hf) ?_ (fun _ hy => hy))
  rw [← imm_val.preimage_zcl_image]
  apply eq_univ_of_forall
  intro y
  rw [mem_preimage]
  refine zcl_mono ?_ (h y.2)
  rintro _ ⟨hz,hq,hq'⟩
  exact ⟨⟨_,hz⟩, ⟨(qpt_subtype _).mpr hq,hq'⟩, rfl⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
