module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.Equiv
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.Diagonal

/-!
# Frobenius and étale morphisms

Perfect equivalences are orthogonal on the left of étale morphisms.
Hence relative Frobenius squares are Cartesian.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y S T Z : Space k}
  {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {f : X ⟶ Y} {i : S ⟶ T}

namespace PerfectEquiv

lemma etale_ext (hi : PerfectEquiv p i) (hf : Etale f)
    {a b : T ⟶ X} (h : a ≫ f = b ≫ f) (he : i ≫ a = i ≫ b) : a = b := by
  refine hom_ext (fun A t => ?_)
  obtain ⟨B, _, φ, hφ⟩ := exists_perfect_homeomorph p A
  obtain ⟨s, hs⟩ := (hi B).surjective (T.map φ t)
  apply hf.etale_diag.diag_eq (congrArg (fun g => g.app t) h) hφ.surjective
  rw [← a.naturality, ← b.naturality, ← hs]
  exact congrArg (fun g => g.app s) he

lemma isIso_etale (h : PerfectEquiv p f) (hf : Etale f) : IsIso f := by
  have : Mono f := (Space.mono_iff_injective f).mpr fun A x y e => by
    obtain ⟨B, _, φ, hφ⟩ := exists_perfect_homeomorph p A
    exact hf.etale_diag.diag_eq e hφ.surjective ((h B).injective
      (by rw [f.naturality, f.naturality, e]))
  exact hf.etale_openImm.isIso h.isHomeomorph.surjective

lemma swap_openImm {a : X ⟶ S} (hi : PerfectEquiv p i) (ha : OpenImm a) :
    ∃ (U : Space k) (b : X ⟶ U) (j : U ⟶ T),
      PerfectEquiv p b ∧ OpenImm j ∧ b ≫ j = a ≫ i := by
  let j := (T.onSet (Set.range (ptMap (a ≫ i)))).ι
  have hj : OpenImm j := openImm_onSet (by
    rw [ptMap_comp', Set.range_comp]
    exact hi.isHomeomorph.isOpenMap _ ha.isOpen)
  obtain ⟨b, hb⟩ := hj.exists_lift (a ≫ i) (by rw [range_ptMap_onSet])
  have := ha.mono
  refine ⟨_, b, j, fun A _ => ⟨fun x y e => ?_, fun t => ?_⟩, hj, hb⟩
  · apply app_injective a
    apply (hi A).injective
    rw [← comp_app, ← comp_app, ← hb, comp_app, comp_app, e]
  · obtain ⟨s, hs⟩ := (hi A).surjective (j.app t)
    have hp (q : PrimeSpectrum A) : point s q ∈ Set.range (ptMap a) := by
      obtain ⟨z, hz⟩ := t.property q
      exact ⟨z, hi.isHomeomorph.injective
        (by rw [ptMap_point, hs, ← ptMap_comp]; exact hz)⟩
    obtain ⟨x, rfl⟩ := ha.exists_lift_point s hp
    exact ⟨x, app_injective j (by rw [← comp_app, hb]; exact hs)⟩

private lemma section_etale {f : X ⟶ T} (hi : PerfectEquiv p i) (hf : Etale f)
    {a : S ⟶ X} (ha : a ≫ f = i) : ∃ t, i ≫ t = a ∧ t ≫ f = 𝟙 _ := by
  obtain ⟨U, b, j, hb, hj, e⟩ := (hi.base (pb.isPullback i f)).swap_openImm
    (Diag.graph OpenImm hf.etale_diag ha.symm)
  rw [pb.lift_snd] at e
  have : IsIso (j ≫ f) := isIso_etale (.of_comp_left
    (by rw [← Category.assoc, e, ha]; exact hi) hb) (hj.etale.comp hf)
  have he : i ≫ inv (j ≫ f) = b := by rw [IsIso.comp_inv_eq, ← Category.assoc, e, ha]
  exact ⟨inv (j ≫ f) ≫ j, by rw [← Category.assoc, he, e],
    by rw [Category.assoc, IsIso.inv_hom_id]⟩

lemma lift_etale (hi : PerfectEquiv p i) (hf : Etale f)
    {a : S ⟶ X} {b : T ⟶ Y} (e : a ≫ f = i ≫ b) :
    ∃! t, i ≫ t = a ∧ t ≫ f = b := by
  obtain ⟨t, h, h'⟩ := hi.section_etale (hf.pb_snd b) (pb.lift_snd a i e)
  refine existsUnique_of_exists_of_unique ⟨t ≫ pb.fst f b, ?_, ?_⟩ (fun _ _ h₁ h₂ =>
    hi.etale_ext hf (h₁.2.trans h₂.2.symm) (h₁.1.trans h₂.1.symm))
  · rw [← Category.assoc, h, pb.lift_fst]
  · rw [Category.assoc, (pb.isPullback f b).w, ← Category.assoc, h', Category.id_comp]

end PerfectEquiv

variable (p) [PerfectRing k p]

lemma PerfectEquiv.spec_rootProj (A : CommAlgCat.{0} k) :
    PerfectEquiv p (Spec.map (rootProj p A)) := by
  intro B _
  change Function.Bijective (fun g : A ⟶ B => rootProj p A ≫ g)
  constructor
  · intro g h e
    ext a
    apply (pfrobEquiv B p).injective
    change g.hom a ^ p = h.hom a ^ p
    rw [← map_pow, ← map_pow]
    exact congrArg (fun t => t.hom a) e
  · intro g
    let h : A →+* B := (rootTwist p).comp g.hom.toRingHom
    have he (a) : h ((rootProj p A).hom a) = g.hom a := by
      change (pfrobEquiv B p).symm (g.hom (a ^ p)) = _
      rw [map_pow]
      exact pfrobEquiv_symm_pfrob B p _
    have hk (x) : h (algebraMap k A x) = algebraMap k B x := by
      rw [← (rootProj p A).hom.commutes, he, g.hom.commutes]
    exact ⟨CommAlgCat.ofHom ⟨h, hk⟩, by ext; exact he _⟩

lemma Etale.rootProj (hf : Etale f) :
    IsPullback (f.baseChange (rootTwist p)) (X.rootProjHom p) (Y.rootProjHom p) f := by
  apply isPullback_of_app
  · exact hom_ext (fun _ x => (f.naturality _ _).symm)
  · intro A x y e he
    exact hf.etale_diag.diag_eq (φ := AG.rootProj p A) e
      (fun q => ⟨q, primeMap_rootProj p A q⟩) he
  · intro A y x he
    change Y (rootAlg p A) at y
    have e : ofPoint x ≫ f = Spec.map (AG.rootProj p A) ≫ ofPoint y := by
      rw [ofPoint_comp, ← ofPoint_map]
      exact congrArg ofPoint he.symm
    obtain ⟨t, hx, hy⟩ := ((PerfectEquiv.spec_rootProj p A).lift_etale hf e).exists
    obtain ⟨z, rfl⟩ := (pointEquiv _ _).surjective t
    rw [pointEquiv_apply, ← ofPoint_map] at hx
    rw [pointEquiv_apply, ofPoint_comp] at hy
    exact ⟨z, (pointEquiv Y _).injective hy, (pointEquiv X _).injective hx⟩

lemma Etale.cartesian (hf : Etale f) :
    IsPullback (f.perfection p) (perfection.proj p X) (perfection.proj p Y) f :=
  Space.perfection.cartesian (hf.rootProj p)

lemma Etale.perfection (hf : Etale f) : Etale (f.perfection p) :=
  hf.base (hf.cartesian p).flip

end OAI.NumberTheory.Langlands.AG
