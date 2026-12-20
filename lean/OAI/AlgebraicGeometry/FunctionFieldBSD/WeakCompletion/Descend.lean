module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Tester
public import Mathlib.RingTheory.RingHom.Smooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Interpolation
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Noetherian
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Taylor
import Mathlib.RingTheory.Smooth.Flat

/-!
# Approximation of testers by dagger-finite base

Two properties we need:
* Individual functions come from a dagger-finite subring of the base.
* After extending the base by an injective ring map, equality is reflected
  (for affine probes satisfying the hypotheses of Taylor injectivity).
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open Function TensorProduct DaggerRing

variable {p : ℕ} {K A R S : Type} [CommRing K] [CommRing A]
    [CommRing R] [CommRing S]
    {a : K →+* A} {s : K →+* R}

structure TaylorGood (a : K →+* A) : Prop where
  smooth : a.Smooth
  section_ : ∃ f : A →+* K, f.comp a = .id _
  domain {k B : Type} [Field k] [CommRing B] {l : K →+* k} {r : A →+* B} {b : k →+* B} :
    RingPushout a l r b → IsDomain B

namespace Tester


lemma extend_test (F : Tester p s a) (ha : TaylorGood a)
    (hR : DagFinite p R) (hS : WTest p S) (ρ : R →+* S) (hρ : Injective ρ) :
    ∃ (T : Type) (_ : CommRing T), WTest p T ∧
      ∃ (φ : F.W →+* T) (i : S →+* T), Injective φ ∧ φ.comp F.i = i.comp ρ := by
  let := ρ.toAlgebra
  let := F.base.toAlgebra
  have := hR.noetherian
  have : Algebra.Smooth R F.Alg := RingPushout.stable F.push RingHom.Smooth.isStableUnderBaseChange ha.smooth
  obtain ⟨f,hf⟩ := ha.section_
  obtain ⟨g,_,hg⟩ := RingPushout.liftExists F.push (s.comp f) (.id _)
    (by rw [RingHom.comp_assoc,hf]; rfl)
  let ε : F.Alg →ₐ[R] R := { g with commutes' := RingHom.congr_fun hg }
  let j : F.Alg →+* S ⊗[R] F.Alg := Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨_,_,DaggerRing.test (hS.regularFlat (S ⊗[R] F.Alg)),
    map p j,(unit p _).comp (algebraMap S _),
    injective_map_includeRight ε ?_ hR.wc hS.wc hρ, ?_⟩
  · intro k _ _
    exact ha.domain (RingPushout.stack F.push (RingPushout.swap (RingPushout.tensor R k F.Alg)))
  · ext r
    simp only [i, RingHom.comp_apply, map_unit]
    exact congrArg _ (RingPushout.apply (RingPushout.swap (RingPushout.tensor R S F.Alg)) r)

variable (F : Tester p s a)

private lemma finite_rep (z : F.Alg) :
    ∃ s : Set R, s.Finite ∧ ∀ D : Subring F.Alg,
      (∀ x, F.point x ∈ D) → (∀ y ∈ s, F.base y ∈ D) → z ∈ D := by
  induction z using RingPushout.induction F.push with
  | pure x y =>
    exact ⟨{y},Set.finite_singleton _,fun D p h => D.mul_mem (p _) (h y rfl)⟩
  | add _ _ hi hj =>
    obtain ⟨s,hs,h⟩ := hi
    obtain ⟨t,ht,k⟩ := hj
    exact ⟨s ∪ t,hs.union ht,fun D p m => D.add_mem
      (h D p (fun _ ha => m _ (.inl ha))) (k D p (fun _ ha => m _ (.inr ha)))⟩

lemma descend (hK : DagFinite p K) (hR : WC p R) (w : F.W) :
    ∃ (B : Type) (_ : CommRing B) (s' : K →+* B) (ρ : B →+* R),
      DagFinite p B ∧ Injective ρ ∧ ρ.comp s' = s ∧
      ∃ (G : Tester p s' a) (w' : G.W) (g : G.W →+* F.W),
        g.comp G.i = F.i.comp ρ ∧ g.comp G.x = F.x ∧ g w' = w := by
  obtain ⟨x,hx,rfl⟩ := Weak.exists_series w
  obtain ⟨u,hu,h⟩ := id hx
  have := hu.fintype
  choose t ht ht' using F.finite_rep
  obtain ⟨D,df,sub,hD⟩ := hR.exists_dagFinite_over (hu.biUnion (fun z _ => ht z)) s hK
  let s' := s.codRestrict D hD
  refine ⟨D,_,s',D.subtype,df,D.subtype_injective,rfl,?_⟩
  obtain ⟨G⟩ : Nonempty (Tester p s' a) := inferInstance
  obtain ⟨f,hp,hb⟩ := G.push.liftExists F.point (F.base.comp D.subtype) F.push.eq
  have lifts (z : u) : ∃ y, f y = z := by
    apply ht' _ f.range (fun x => ⟨_,RingHom.congr_fun hp x⟩)
    intro y hy
    exact ⟨_,RingHom.congr_fun hb ⟨y,sub (Set.subset_biUnion_of_mem z.2 hy)⟩⟩
  choose l hl using lifts
  have le : u ⊆ f '' Set.range l :=
    fun _ m => ⟨_,⟨_,rfl⟩,hl ⟨_,m⟩⟩
  choose y hy e using fun n => (h n).lift (T := ⊥) f bot_le le
  have gr : Growth ⊥ y := ⟨_,Set.finite_range _,hy⟩
  refine ⟨G, Weak.series p gr,map p f,?_,?_,?_⟩
  · ext d
    simp only [i,RingHom.comp_apply,map_unit]
    exact congrArg _ (RingHom.congr_fun hb d)
  · ext d
    simp only [Tester.x,RingHom.comp_apply,map_unit]
    exact congrArg _ (RingHom.congr_fun hp d)
  · have : x = fun n => f (y n) := (funext e).symm
    subst x
    exact Weak.map_series p _ _ _

end Tester
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
