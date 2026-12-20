module
public import OAI.NumberTheory.BSD.C09.Chart.SubquotPi
public import OAI.NumberTheory.BSD.Cat.Sq

@[expose] public noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
open Function

variable {C : Stage} {X Y Z A X' Y' Z' : C.Obj}

/-- An arbitrary presentation with injective first leg. -/
structure Span (q : X.Subquot Y) (i : Z ⟶ₒ X) (p : Z ⟶ₒ Y) : Prop where
  injective : Injective i
  iff (x y) : q.r x y ↔ ∃ z, i z = x ∧ p z = y

theorem canonical (q : X.Subquot Y) : q.Span q.incl q.proj :=
  ⟨q.incl_injective, fun _ _ => q.r_iff⟩

theorem span_ofSpan (i : Z ⟶ₒ X) (p : Z ⟶ₒ Y) (hi hp) :
    (ofSpan i p hi hp).Span i p :=
  ⟨hi, fun _ _ => ofSpan_r ..⟩

section
variable {q : X.Subquot Y} {i : Z ⟶ₒ X} {p : Z ⟶ₒ Y}
variable (h : q.Span i p)

namespace Span
include h

theorem rel (z : Z) : q.r (i z) (p z) :=
  (h.iff ..).mpr ⟨z, rfl, rfl⟩

theorem surjective : Surjective p := by
  intro y
  obtain ⟨_, hr⟩ := q.cover.hit y
  obtain ⟨z, _, e⟩ := (h.iff ..).mp hr
  exact ⟨z, e⟩

theorem unique {q' : X.Subquot Y} (k : q'.Span i p) : q = q' :=
  ext fun _ _ => (h.iff ..).trans (k.iff ..).symm

theorem ofSpan_eq : ofSpan i p h.injective h.surjective = q :=
  (span_ofSpan ..).unique h

theorem pull (U) : q.pull U = i.map (p.comap U) := by
  rw [← h.ofSpan_eq, ofSpan_pull]

theorem pull_top : q.pull ⊤ = i.range := by
  rw [h.pull, Hom.comap_top, Hom.map_top]

theorem pull_bot : q.pull ⊥ = i.map p.ker := by
  rw [h.pull, Hom.comap_bot]

theorem part (U) : q.part U = p.map (i.comap U) := by
  ext y
  simp only [mem_part_iff, h.iff, Hom.mem_map, Hom.mem_comap]
  constructor
  · rintro ⟨_, ⟨z, rfl, rfl⟩, hmem⟩; exact ⟨z, hmem, rfl⟩
  · rintro ⟨z,hmem,rfl⟩; exact ⟨_,⟨z,rfl,rfl⟩,hmem⟩

variable {q' : X'.Subquot Y'} {i' : Z' ⟶ₒ X'} {p' : Z' ⟶ₒ Y'}
section Sq
variable (k : q'.Span i' p')
include k
variable {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {e : X ≅ₒ X'} {d : Y ≅ₒ Y'}

/-- Commuting squares are scissors diagrams between any two presentations. -/
theorem exists_sq (hs : q.Sq q' f g) :
    ∃ m : Z ⟶ₒ Z', Stage.Sq i i' m f ∧ Stage.Sq p p' m g := by
  choose m hf hg using fun z => (k.iff ..).mp (hs (h.rel z))
  have hm : IsHom Z Z' m := IsHom.of_comp_injective i' k.injective (by
    simp_rw [hf]
    exact (f ∘ₒ i).isHom)
  exact ⟨⟨m,hm⟩, .of_apply hf, .of_apply hg⟩

theorem sq (m : Z ⟶ₒ Z') (hf : Stage.Sq i i' m f) (hg : Stage.Sq p p' m g) :
    q.Sq q' f g := by
  intro x y hr
  obtain ⟨z,rfl,rfl⟩ := (h.iff ..).mp hr
  exact (k.iff ..).mpr ⟨m z, hf.w_apply z, hg.w_apply z⟩

theorem exists_sqIso (hs : q.SqIso q' e d) :
    ∃ m : Z ≅ₒ Z', Stage.Sq i i' m.hom e.hom ∧ Stage.Sq p p' m.hom d.hom := by
  obtain ⟨m,hm,hmp⟩ := h.exists_sq k hs.hom
  obtain ⟨n,hn,-⟩ := k.exists_sq h hs.symm.hom
  have hbij : Bijective m := by
    refine ⟨hm.flip.injective_of_right e.injective h.injective, fun z => ⟨n z,k.injective ?_⟩⟩
    rw [hm.w_apply, hn.w_apply, Iso.hom_apply, Iso.hom_apply, Iso.apply_symm_apply]
  exact ⟨⟨m,hbij⟩,hm,hmp⟩

theorem sqIso (m : Z ≅ₒ Z') (he : Stage.Sq i i' m.hom e.hom)
    (hd : Stage.Sq p p' m.hom d.hom) :
    q.SqIso q' e d := by
  intro x y
  refine ⟨fun hr => h.sq k m.hom he hd hr, fun hr => ?_⟩
  simpa only [Iso.hom_apply, Iso.symm_apply_apply] using
    k.sq h m.symm.hom he.hinv hd.hinv hr
end Sq

section Same
variable {j : A ⟶ₒ X} {r : A ⟶ₒ Y} (k : q.Span j r)
include k

theorem exists_iso : ∃ m : Z ≅ₒ A, j ∘ₒ m.hom = i ∧ r ∘ₒ m.hom = p := by
  obtain ⟨m,hm,hm'⟩ := h.exists_sqIso k (e := .refl _) (d := .refl _) (fun _ _ => .rfl)
  exact ⟨m,hm.w,hm'.w⟩

/-- Isomorphism between two presentations. -/
def iso (h : q.Span i p) (k : q.Span j r) : Z ≅ₒ A := (h.exists_iso k).choose

theorem iso_incl : j ∘ₒ (h.iso k).hom = i := (h.exists_iso k).choose_spec.1
theorem iso_proj : r ∘ₒ (h.iso k).hom = p := (h.exists_iso k).choose_spec.2

theorem iso_incl_apply (z : Z) : j (h.iso k z) = i z :=
  DFunLike.congr_fun (h.iso_incl k) z
theorem iso_proj_apply (z : Z) : r (h.iso k z) = p z :=
  DFunLike.congr_fun (h.iso_proj k) z
end Same

/-- Change the apex by an isomorphism. -/
theorem pre (m : A ≅ₒ Z) : q.Span (i ∘ₒ m.hom) (p ∘ₒ m.hom) := by
  refine ⟨h.injective.comp m.injective, fun x y => ?_⟩
  rw [h.iff, m.surjective.exists]
  rfl

theorem of_iso {j : A ⟶ₒ X} {r : A ⟶ₒ Y}
    (m : A ≅ₒ Z) (hj : i ∘ₒ m.hom = j) (hr : p ∘ₒ m.hom = r) :
    q.Span j r :=
  hj ▸ hr ▸ h.pre m

theorem along (e : X' ≅ₒ X) (d : Y' ≅ₒ Y) :
    (q.along e d).Span (e.symm.hom ∘ₒ i) (d.symm.hom ∘ₒ p) := by
  refine ⟨e.symm.injective.comp h.injective, fun x y => ?_⟩
  rw [r_along, h.iff]
  simp only [Hom.comp_apply, Iso.hom_apply]
  refine exists_congr fun z => ?_
  rw [← e.injective.eq_iff (a := e.symm _), ← d.injective.eq_iff (a := d.symm _)]
  rw [Iso.apply_symm_apply, Iso.apply_symm_apply]

theorem prod (k : q'.Span i' p') :
    (q.prod q').Span (i.prodMap i') (p.prodMap p') := by
  refine ⟨h.injective.prodMap k.injective, fun x y => ?_⟩
  rw [prod_r, h.iff, k.iff]
  constructor
  · rintro ⟨⟨z,hi,hp⟩,⟨z',hi',hp'⟩⟩
    exact ⟨(z,z'), Prod.ext hi hi', Prod.ext hp hp'⟩
  · rintro ⟨z, rfl, rfl⟩; exact ⟨⟨z.1,rfl,rfl⟩,⟨z.2,rfl,rfl⟩⟩

end Span
end

theorem span_refl (X : C.Obj) : (refl X).Span X.id X.id :=
  ⟨injective_id, by simp⟩

theorem span_epi (f : X ⟶ₒ Y) (hf) : (epi f hf).Span X.id f :=
  ⟨injective_id, by simp⟩

theorem span_mono (f : Y ⟶ₒ X) (hf) : (mono f hf).Span f Y.id :=
  ⟨hf, by simp⟩

theorem Span.pi {ι : Type} [Finite ι] {X Y Z : ι → C.Obj}
    {q : ∀ a, (X a).Subquot (Y a)}
    {i : ∀ a, Z a ⟶ₒ X a} {p : ∀ a, Z a ⟶ₒ Y a} (h : ∀ a, (q a).Span (i a) (p a)) :
    (pi q).Span (Hom.piMap i) (Hom.piMap p) := by
  refine ⟨?_, fun x y => ?_⟩
  · intro z z' e; exact funext fun a => (h a).injective (congrFun e a)
  · rw [r_pi]
    constructor
    · intro hr
      choose z hi hp using fun a => ((h a).iff ..).mp (hr a)
      exact ⟨z, funext hi, funext hp⟩
    · rintro ⟨z, rfl, rfl⟩ a
      exact (h a).rel (z a)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
