module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Topology
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Probe loci and topology
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Filter Topology NumberTheory.Langlands.AG Space

namespace Site

open NumberTheory.Langlands

variable {S : Site} [S.Spatial] {X : Spc}

variable (S X)

lemma loc_isInducing : IsInducing (Pt.loc : S.Pt X → X.Pt) :=
  isInducing_iff_nhds.mpr fun p => Filter.ext fun u =>
    Pt.eventually_iff.trans (Pt.near_iff_loc p u)

lemma loc_quotient : IsQuotientMap (Pt.loc : S.Pt X → X.Pt) :=
  let h := S.loc_isInducing X
  (h.isOpenMap (by rw [Set.range_eq_univ.mpr (S.loc_surjective X)]; exact isOpen_univ))
    |>.isQuotientMap h.continuous (S.loc_surjective X)

variable {S X}

lemma Pt.insep {p q : S.Pt X} (h : p.loc = q.loc) : Inseparable p q :=
  (S.loc_isInducing X).inseparable_iff.mp (h ▸ .refl _)

lemma Pt.open_affine {s : Set (S.Pt X)}
    (h : ∀ {A : CommAlgCat.{0} ℤ} (u : Spec A ⟶ X),
      IsOpen {p : S.Pt (Spec A) | p.map u ∈ s}) :
    IsOpen s := by
  have eq (p : S.Pt X) (q : S.Pt (S.space p.probe)) :
      q.map p.x ∈ s ↔ p ∈ s := by
    have hi : IsOpen {q : S.Pt _ | q.map p.x ∈ s} := by
      obtain ⟨p,x⟩ := p
      obtain ⟨K,e⟩ := Geo.field p
      change IsOpen {q : S.Pt _ | q.map x ∈ s}
      clear q
      revert x
      rw [e]
      exact h
    have := (probe_point p.probe).2
    exact (insep (q := ⟨p.probe,𝟙 _⟩) (p := q) (Subsingleton.elim ..)).mem_open_iff hi

  let t := Pt.loc '' s
  have e (p : S.Pt X) : p.loc ∈ t ↔ p ∈ s := by
    refine ⟨?_,fun hp => ⟨_,hp,rfl⟩⟩
    rintro ⟨q,hq,g⟩
    obtain ⟨i⟩ := (probe_point p.probe).1
    obtain ⟨j⟩ := (probe_point q.probe).1
    rw [p.loc_eq i, q.loc_eq j] at g
    obtain ⟨z,-⟩ := (pb.isPullback q.x p.x).exists_pt _ _ g
    obtain ⟨r,_⟩ := S.loc_surjective _ z
    have h' : r.map (pb.fst q.x p.x ≫ q.x) ∈ s :=
      (eq q (r.map (pb.fst q.x p.x))).mpr hq
    rw [pb.condition] at h'
    exact (eq p (r.map (pb.snd q.x p.x))).mp h'
  refine (S.loc_isInducing X).isOpen_iff.mpr ⟨t,(pt_isOpen t).mpr ?_, Set.ext e⟩
  intro A x
  have k : IsOpen (ptMap (ofPoint x) ⁻¹' t) := by
    refine (S.loc_quotient _).isOpen_preimage.mp ?_
    simpa only [Set.preimage, Set.mem_ofPred_eq, ← Pt.loc_map, e] using h (ofPoint x)
  simpa only [Set.preimage, Set.mem_ofPred_eq, ptMap_ofPoint,
    Homeomorph.apply_symm_apply] using k.preimage (ptSpec A).symm.continuous

section Desc

variable {Y : Spc} {f : X ⟶ Y} {I : Type*}

lemma descend_constant (hf : IsQuotientMap (ptMap f)) (inj : Function.Injective (ptMap f))
    {u : S.Pt X → I} (h : ∀ p, ∀ᶠ q in 𝓝 p, u q = u p) :
    ∃ v : S.Pt Y → I, (∀ p, ∀ᶠ q in 𝓝 p, v q = v p) ∧ ∀ p, v (p.map f) = u p := by
  have sq := hf.comp (S.loc_quotient X)
  choose r hr using sq.surjective
  have e (p : S.Pt X) : u (r (ptMap f p.loc)) = u p := by
    have eq : (r (ptMap f p.loc)).loc = p.loc := inj (hr _)
    have k := h p
    rw [← (Pt.insep eq).nhds_eq] at k
    exact k.self_of_nhds
  refine ⟨fun p => u (r p.loc), fun p => ?_, fun p => by simp only [Pt.loc_map,e]⟩
  have o : IsOpen {z | u (r z) = u (r p.loc)} :=
    sq.isOpen_preimage.mp (by
      simpa only [Set.preimage, Function.comp_apply,e,Set.mem_ofPred_eq] using
        (show IsOpen {x | u x = u (r p.loc)} from isOpen_iff_mem_nhds.mpr
          (fun x hx => (h x).mono fun _ g => g.trans hx)))
  exact (o.preimage (S.loc_isInducing Y).continuous).mem_nhds rfl

end Desc

end Site
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
