module

public import OAI.NumberTheory.Langlands.AG.FrobG
public import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.AG.Space.Lift

/-!
# Comparing equivariant absolute Frobenius with a step in the root tower
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    {s : Set X.Pt} {t : Set Y.Pt}

section Iso
variable {f f' : X ⟶ Y} {a : G.Map H f} {a' : G.Map H f'}

lemma GD.Map.iso_cart (a : G.Map H f) [IsIso f] [IsIso a.arr] : a.Cart :=
  IsPullback.of_horiz_isIso ⟨a.square_src⟩

namespace WK

lemma pullG_ext_eq {h : ptMap f ⁻¹' t ⊆ s} {h' : ptMap f' ⁻¹' t ⊆ s}
    (e : f = f') (e' : a.arr = a'.arr) :
    pullG a h = pullG a' h' := by subst f'; cases a; cases a'; cases e'; rfl

lemma pullG_comp_eq {Z : Space k} {I : GD Z}
    {g : Y ⟶ Z} {b : H.Map I g} {h : X ⟶ Z} {c : G.Map I h}
    {u} {ha : ptMap f ⁻¹' t ⊆ s} {hb : ptMap g ⁻¹' u ⊆ t} {hc : ptMap h ⁻¹' u ⊆ s}
    (e : f ≫ g = h) (e' : a.arr ≫ b.arr = c.arr)
    (x : WK u I.steps) : pullG a ha (pullG b hb x) = pullG c hc x := by
  subst h; rw [← pullG_trans a b ha hb hc, pullG_ext_eq (a' := c) (h' := hc) rfl e']

lemma bijective_pullG_iso (a : G.Map H f) [IsIso f] [IsIso a.arr] (h : ptMap f ⁻¹' t = s) :
    Function.Bijective (pullG a h.subset) := by
  obtain ⟨b,e⟩ := a.iso_cart.factor H.refl (inv f) (IsIso.inv_hom_id _)
  have e' : a.arr ≫ b.arr = 𝟙 _ := by
    rw [← cancel_mono a.arr, Category.assoc, e]
    change _ ≫ 𝟙 _ = _
    simp
  have h' : ptMap (inv f) ⁻¹' s ⊆ t := by
    rw [← h]
    rintro x (hx : ptMap f (ptMap (inv f) x) ∈ t)
    rwa [← ptMap_comp, IsIso.inv_hom_id, ptMap_id] at hx
  refine Function.bijective_iff_has_inverse.mpr ⟨pullG b h', fun x => ?_, fun x => ?_⟩
  · exact (pullG_comp_eq (IsIso.inv_hom_id _) e x).trans (pullG_refl over_id x)
  · exact (pullG_comp_eq (IsIso.hom_inv_id _) e' x).trans (pullG_refl over_id x)

end WK
end Iso

namespace WK

section Scalar
variable (σ τ : k →+* k)

def Twist (s : Set X.Pt) (u : Set (X.baseChange σ).Pt) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ (_ : IsField A) (x : (X.baseChange σ) A) (a : PrimeSpectrum A),
    point x a ∈ u ↔ point (show X (restrictAlg σ A) from x) a ∈ s

def scalar {u} (e : Twist σ s u) : WK s G.steps →ₗ[ℚ] WK u (G.scalarChange σ).steps :=
  lift (fun P h => of (P.scalar σ) fun _ i x a hn => h (A := restrictAlg _ _) i x a (hn ∘ (e i x a).mpr))
    (fun _ _ _ _ _ _ t => of_triangle _ _ _ (t.scalar σ))

@[simp] lemma scalar_of {u} (e : Twist σ s u) (P : WPerf X G.steps) (h : P.Supp s) :
    scalar σ e (of P h) = of (P.scalar σ)
      (fun _ i x a hn => h (A := restrictAlg _ _) i x a (hn ∘ (e i x a).mpr)) :=
  lift_of ..

set_option backward.isDefEq.respectTransparency.types false in
private lemma scalar_split (inv : τ.comp σ = .id k) {u} (e : Twist σ s u) :
    ∃ v, ∃ d : Twist τ u v,
      Function.Bijective ((scalar τ d) ∘ (scalar (G := G) σ e)) := by
  obtain ⟨v,h,b⟩ : ∃ v, ∃ h : Twist (τ.comp σ) s v,
      Function.Bijective (scalar (G := G) _ h) := by
    rw [inv]
    have e₀ : Twist (.id k) s s := fun _ _ _ _ => Iff.rfl
    have E : scalar (G := G) _ e₀ = LinearMap.id := by
      apply WK.ext; intro P h; rw [scalar_of]; rfl
    exact ⟨s,e₀,E.symm ▸ Function.bijective_id⟩
  have d : Twist τ u v :=
    fun _ i x a => (h i x a).trans (e (A := restrictAlg τ _) i x a).symm
  refine ⟨v,d,?_⟩
  have E : (scalar τ d).comp (scalar σ e) = scalar (G := G) _ h := by
    apply WK.ext; intro P hp
    rw [LinearMap.comp_apply, scalar_of, scalar_of]
    exact (scalar_of _ h P hp).symm
  change Function.Bijective ((scalar τ d).comp (scalar σ e))
  rw [E]; exact b

lemma scalar_bijective (inv : τ.comp σ = .id k) (inv' : σ.comp τ = .id k)
    {u} (e : Twist σ s u) : Function.Bijective (scalar (G := G) σ e) := by
  obtain ⟨v,d,i,o⟩ := scalar_split (G := G) σ τ inv e
  obtain ⟨_,_,j,_⟩ := scalar_split (G := G.scalarChange σ) τ σ inv' d
  refine ⟨i.of_comp, fun y => ?_⟩
  obtain ⟨x,h⟩ := o (scalar _ d y)
  exact ⟨x,j.of_comp h⟩

end Scalar
end WK

namespace GD

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

def twistStep (G : GD X) (σ : k →+* k) (h : ∀ a, rootTwist p a ^ p = σ a) :
    (G.scalarChange (rootTwist p)).Map (G.scalarChange σ)
      (X.twistedFrob p (rootTwist p) σ h) where
  arr := G.arr.twistedFrob p _ _ h
  src := G.src.naturality _
  tgt := G.tgt.naturality _
  comp := G.map_comp _

def rootProj (G : GD X) :
    (G.scalarChange (rootTwist p)).Map G (X.rootProjHom p) :=
  G.twistStep p (.id k) ((pfrobEquiv k p).apply_symm_apply)

end GD

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

namespace WK

lemma twist_root {u} (h : ptMap (X.rootProjHom p) ⁻¹' s = u) :
    Twist (rootTwist p) s u := by
  subst u
  intro A i x a
  let := i.toField
  change point (X.map (rootProj p A) x) a ∈ s ↔ _
  have e : primeMap (rootProj p A) a = a := Subsingleton.elim (α := PrimeSpectrum A) _ _
  erw [point_map,e]

private lemma twist_step_id (σ : k →+* k) (h : ∀ a, rootTwist p a ^ p = σ a)
    (e : σ = .id k) (P : WPerf X G.steps) :
    (P.scalar σ).pullF (G.twistStep p σ h).steps = P.pullF (G.rootProj p).steps := by
  subst σ; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma root_square {u} (h : ptMap (X.rootProjHom p) ⁻¹' s = u) :
    ∃ r : WK s G.steps →ₗ[ℚ] WK u (G.scalarChange (rootTwist p)).steps,
    Function.Bijective r ∧
    r.comp (frobG p) = pullG (G.rootProj p) h.subset ∧
    (frobG p).comp r = pullG (G.rootProj p) h.subset := by
  have e : (pfrob k p).comp (rootTwist p) = .id k :=
    RingHom.ext (pfrobEquiv k p).apply_symm_apply
  have e' : (rootTwist p).comp (pfrob k p) = .id k :=
    RingHom.ext (pfrobEquiv k p).symm_apply_apply
  refine ⟨scalar _ (twist_root p h), scalar_bijective _ _ e e' _, ?_, ?_⟩
  · apply WK.ext; intro P hp
    rw [LinearMap.comp_apply, frobG_of, scalar_of, pullG_of]
    exact equal_of_eq (twist_step_id p _ (fun _ => (map_pow _ _ _).symm) e' P)
  · apply WK.ext; intro P hp
    rw [LinearMap.comp_apply, scalar_of, frobG_of, pullG_of]
    exact equal_of_eq (twist_step_id p _ (fun _ => rfl) e P)

lemma bijective_frobG [IsPerfect p X] [IsPerfect p G.arr] :
    Function.Bijective (frobG (G := G) (s := s) p) := by
  obtain ⟨r,hr,e,_⟩ := root_square (G := G) (s := s) p rfl
  have : IsIso (G.rootProj p).arr :=
    inferInstanceAs (IsIso (G.arr.rootProjHom p))
  have hh : Function.Bijective (r ∘ frobG p) := by
    change Function.Bijective (r.comp (frobG p))
    rw [e]; exact bijective_pullG_iso _ rfl
  refine ⟨hh.1.of_comp, fun y => ?_⟩
  obtain ⟨x,h⟩ := hh.2 (r y)
  exact ⟨x,hr.1 h⟩

end WK
end OAI.NumberTheory.Langlands.AG
