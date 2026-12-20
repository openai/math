module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.MilnorLocal
/-!
# Milnor square: gluing in a common affine neighborhood
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Milnor

open RingHom Ideal.Quotient
open Ideal.Quotient renaming mk → qmk

variable {R A B T T' : Type u} [CommRing R] [CommRing A] [CommRing B]
  [CommRing T] [CommRing T'] {X : Scheme.{u}}
  {f : R →+* A} {g : R →+* B} {x : X.pt A} {y : X.pt B}

private lemma patchRing {I J : Ideal T} (h : I ⊓ J = ⊥)
    {a : R →+* T ⧸ I} {b : R →+* T ⧸ J}
    (e : (factor (le_sup_left (b := J))).comp a = (factor le_sup_right).comp b) :
    ∃ c : R →+* T, (qmk I).comp c = a ∧ (qmk J).comp c = b := by
  have step (r : R) : ∃ t, qmk I t = a r ∧ qmk J t = b r := by
    obtain ⟨u,hu⟩ := mk_surjective (a r)
    obtain ⟨v,hv⟩ := mk_surjective (b r)
    have ee := DFunLike.congr_fun e r
    rw [comp_apply,comp_apply, ← hu, ← hv, factor_mk, factor_mk] at ee
    obtain ⟨i,hi,j,hj,he⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq.mp ee)
    refine ⟨u - i, ?_, ?_⟩
    · rw [map_sub,hu,eq_zero_iff_mem.mpr hi, sub_zero]
    · have : u-i = j+v := by rw [← sub_eq_iff_eq_add, sub_right_comm,← he]; abel
      rw [this,map_add, hv, eq_zero_iff_mem.mpr hj, zero_add]
  choose c hc hc' using step
  have ext {x y} (e : qmk I x = qmk I y) (e' : qmk J x = qmk J y) : x = y :=
    sub_eq_zero.mp (h.le ⟨Ideal.Quotient.eq.mp e, Ideal.Quotient.eq.mp e'⟩)
  refine ⟨⟨⟨⟨c,?_⟩,?_⟩,?_,?_⟩, RingHom.ext hc, RingHom.ext hc'⟩
  all_goals intros; apply ext <;> simp [hc,hc']

private lemma patchAffine {I J : Ideal T} (h : I ⊓ J = ⊥)
    {a : (Sp R).pt (T ⧸ I)} {b : (Sp R).pt (T ⧸ J)}
    (e : a.map (factor (le_sup_left (b := J))) = b.map (factor le_sup_right)) :
    ∃ c : (Sp R).pt T, c.map (qmk I) = a ∧ c.map (qmk J) = b := by
  obtain ⟨i,rfl⟩ : ∃ i, Sp.pt i = a := ⟨_,Sp.pt_toRingHom a⟩
  obtain ⟨j,rfl⟩ : ∃ j, Sp.pt j = b := ⟨_,Sp.pt_toRingHom b⟩
  apply_fun pt.toRingHom at e
  rw [Sp.pt_map,Sp.pt_map,Sp.toRingHom_pt,Sp.toRingHom_pt] at e
  obtain ⟨k,ki,kj⟩ := patchRing h e
  exact ⟨Sp.pt k, by rw [Sp.pt_map,ki], by rw [Sp.pt_map,kj]⟩

private lemma factorsChart (U : X.Opens) (aff : IsAffineOpen U)
    (a : X.pt T) (ha : ∀ p, a.hom p ∈ U) :
    ∃ a' : (Sp Γ(X,U)).pt T, aff.fromSpec.pt a' = a := by
  have sub : Set.range a.hom ⊆ Set.range aff.fromSpec := by
    rw [aff.range_fromSpec]; rintro _ ⟨p,rfl⟩; exact ha p
  exact ⟨⟨IsOpenImmersion.lift _ _ sub⟩, pt.ext (IsOpenImmersion.lift_fac ..)⟩

lemma glue_in (hf : Function.Surjective f) (hg : Function.Surjective g)
    (r : R →+* T) (h : (ker f).map r ⊓ (ker g).map r = ⊥) (e : Agree f x g y)
    (U : X.Opens) (aff : IsAffineOpen U)
    (hx : ∀ p, Sp.map f p ∈ Set.range (Sp.map r) → x.hom p ∈ U)
    (hy : ∀ p, Sp.map g p ∈ Set.range (Sp.map r) → y.hom p ∈ U) :
    ∃ z, Glue f x g y r z := by
  obtain ⟨i,hi⟩ := factors_left hf r
  obtain ⟨j,hj⟩ := factors_left hg r
  obtain ⟨a,ha⟩ := factorsChart U aff (x.map i) fun p =>
    hx (Sp.map i p) ⟨Sp.map (qmk _) p, by
      rw [← Hom.comp_apply, ← Hom.comp_apply, ← Sp.map_comp, ← Sp.map_comp, hi]⟩
  obtain ⟨b,hb⟩ := factorsChart U aff (y.map j) fun p =>
    hy (Sp.map j p) ⟨Sp.map (qmk _) p, by
      rw [← Hom.comp_apply, ← Hom.comp_apply, ← Sp.map_comp, ← Sp.map_comp, hj]⟩
  obtain ⟨c,hc,hc'⟩ := patchAffine h (a := a) (b := b) (by
    apply aff.fromSpec.pt_injective
    rw [pt.pt_map,pt.pt_map,ha,hb,pt.map_map,pt.map_map]
    apply e
    rw [comp_assoc,comp_assoc,hi,hj]
    apply RingHom.ext; intro; simp)
  refine ⟨aff.fromSpec.pt c,(agree_quot hf hi).mpr ?_,(agree_quot hg hj).mpr ?_⟩
  · rw [← pt.pt_map,hc,ha]
  · rw [← pt.pt_map,hc',hb]

end AlgebraicGeometry.Scheme.Milnor
