module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# A rational point on a connected scheme implies geometric connectedness

Proof via a clopen-image lemma: under projection after base change by a
free algebra, the image of a clopen is clopen. Affine locally, the coefficients of an
idempotent generate a finitely generated idempotent ideal.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeomConn

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
open PrimeSpectrum

lemma content [Module.Free R S] (x : S) :
    ∃ I : Ideal R, I.FG ∧ ∀ J : Ideal R, x ∈ J.map (algebraMap R S) ↔ I ≤ J := by
  let b := Module.Free.chooseBasis R S
  let c := b.repr x
  refine ⟨Ideal.span (c '' c.support), Submodule.fg_span (c.support.finite_toSet.image _), ?_⟩
  intro J
  rw [Ideal.span_le]
  change x ∈ Submodule.restrictScalars R (J.map (algebraMap R S)) ↔ _
  rw [← Ideal.smul_top_eq_map]
  constructor
  · rintro h _ ⟨i,-,rfl⟩
    change b.coord i x ∈ J
    refine Submodule.smul_induction_on (p := fun y => b.coord i y ∈ J) h
      (fun a ha z _ => ?_) (fun _ _ h₁ h₂ => ?_)
    · rw [map_smul]
      exact J.mul_mem_right _ ha
    · rw [map_add]
      exact J.add_mem h₁ h₂
  · intro h
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ (fun i hi =>
      Submodule.smul_mem_smul (show c i ∈ J from h ⟨i,hi,rfl⟩) trivial)

lemma clopen_comap [Module.Free R S] {U : Set (PrimeSpectrum S)} (h : IsClopen U) :
    IsClopen (comap (algebraMap R S) '' U) := by
  obtain ⟨e,he,rfl⟩ := PrimeSpectrum.isClopen_iff.mp h
  obtain ⟨I,hfg,hI⟩ := content (R := R) e
  have hI' : IsIdempotentElem I := by
    refine le_antisymm _root_.Ideal.mul_le_right ((hI _).mp ?_)
    rw [Ideal.map_mul, ← he.eq]
    exact Ideal.mul_mem_mul ((hI I).mpr le_rfl) ((hI I).mpr le_rfl)
  obtain ⟨a,ha,rfl⟩ := (Ideal.isIdempotentElem_iff_of_fg I hfg).mp hI'
  refine PrimeSpectrum.isClopen_iff.mpr ⟨a,ha,?_⟩
  ext p
  change _ ↔ a ∉ p.asIdeal
  rw [← Ideal.span_singleton_le_iff_mem, ← hI]
  constructor
  · rintro ⟨q,hq,rfl⟩ heq
    exact hq (Ideal.map_comap_le heq)
  · intro hp
    obtain ⟨q,hq,le,heq⟩ := Ideal.exists_le_prime_notMem_of_isIdempotentElem _ e he hp
    obtain ⟨q',le',hq',eq⟩ := Ideal.exists_ideal_le_liesOver_of_le q (q := q.under R)
      (Ideal.map_le_iff_le_comap.mp le)
    exact ⟨⟨q',hq'⟩, fun h => heq (le' h), PrimeSpectrum.ext eq.1.symm⟩

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

variable {X X' : Scheme.{0}} {f : X ⟶ Spec (.of R)} {f' : X' ⟶ Spec (.of S)} {g : X' ⟶ X}

lemma bc_image {X X' Y Y' T T' : Scheme.{0}} {f : X ⟶ T} {f' : X' ⟶ T'}
    {g : X' ⟶ X} {p : T' ⟶ T}
    (hx : IsPullback g f' f p) (i : Y ⟶ X) {a : Y' ⟶ Y} {b : Y' ⟶ T'}
    (hy : IsPullback a b (i ≫ f) p) :
    ∃ j : Y' ⟶ X', ∀ U : Set X', i ⁻¹' (g '' U) = a '' (j ⁻¹' U) := by
  let j := hx.lift (a ≫ i) b (by rw [Category.assoc, hy.w])
  have h : IsPullback j a g i := by
    refine IsPullback.of_right ?_ (hx.lift_fst ..) hx.flip
    dsimp [j]; rw [hx.lift_snd]
    exact hy.flip
  refine ⟨j, fun U => ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨z, rfl, rfl⟩ := Scheme.exists_preimage_of_isPullback h x y hxy
    exact ⟨z,hx,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨j z,hz,congr($(h.w) z)⟩

lemma clopen_probe [Module.Free R S]
    (h : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {U : Set X'} (hU : IsClopen U) {A : Type} [CommRing A] (i : Spec (.of A) ⟶ X) :
    IsClopen (i ⁻¹' (g '' U)) := by
  let := (Spec.preimage (i ≫ f)).hom.toAlgebra
  have hy := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A S)
  rw [show Spec.map (CommRingCat.ofHom (algebraMap R A)) = i ≫ f from Spec.map_preimage _] at hy
  obtain ⟨j,hj⟩ := bc_image h i hy
  rw [hj]
  exact clopen_comap (R := A) (S := A ⊗[R] S) (hU.preimage j.continuous)

lemma clopen_of_probe {U : Set X}
    (h : ∀ (A : CommRingCat.{0}) (i : Spec A ⟶ X), IsClopen (i ⁻¹' U)) : IsClopen U := by
  have aux (V : Set X) (hV : ∀ (A : CommRingCat.{0}) (i : Spec A ⟶ X), IsOpen (i ⁻¹' V)) :
      IsOpen V := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨i,y,rfl⟩ := X.affineCover.exists_eq x
    exact ⟨_, Set.image_preimage_subset _ _, (X.affineCover.f i).isOpenMap _ (hV _ _), y,hx,rfl⟩
  exact ⟨isOpen_compl_iff.mp (aux _ (fun A i => (h A i).isClosed.isOpen_compl)),
    aux U (fun A i => (h A i).isOpen)⟩

public lemma clopen_image [Module.Free R S]
    (h : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {U : Set X'} (hU : IsClopen U) : IsClopen (g '' U) :=
  clopen_of_probe (fun _ i => clopen_probe h hU i)

lemma connected_aux {X X' Y Y' : Scheme.{0}} {g : X' ⟶ X}
    [PreconnectedSpace X] [ConnectedSpace Y'] [Nonempty Y]
    (i : Y ⟶ X) (j : Y' ⟶ X') (a : Y' ⟶ Y)
    (eqn : ∀ U : Set X', i ⁻¹' (g '' U) = a '' (j ⁻¹' U))
    (h : ∀ {U : Set X'}, IsClopen U → IsClopen (g '' U)) :
    ConnectedSpace X' := by
  have aux {U : Set X'} (hU : IsClopen U) (hne : U.Nonempty) :
      j ⁻¹' U = Set.univ := by
    apply (hU.preimage j.continuous).eq_univ
    rw [← Set.image_nonempty (f := a), ← eqn, (h hU).eq_univ (hne.image _), Set.preimage_univ]
    exact Set.univ_nonempty
  have : PreconnectedSpace X' := by
    rw [preconnectedSpace_iff_clopen]
    intro U hU
    by_contra! h
    have := aux hU.compl (Set.nonempty_compl.mpr h.2)
    rw [Set.preimage_compl, aux hU h.1, Set.compl_univ] at this
    exact Set.empty_ne_univ this
  exact { toNonempty := Nonempty.map j inferInstance }

variable {K : Type} [Field K]

/-- A connected scheme over a field admitting a morphism in from a
geometrically connected scheme is geometrically connected. -/
public theorem of_map {Y : Scheme.{0}} (f : X ⟶ Spec (.of K)) [PreconnectedSpace X]
    (i : Y ⟶ X) (hi : GeometricallyConnected (i ≫ f)) : GeometricallyConnected f := by
  constructor
  intro L _ p X' g f' h
  have : ConnectedSpace Y :=
    GeometricallyConnected.connectedSpace_of_subsingleton (i ≫ f)
  have : ConnectedSpace (Limits.pullback (i ≫ f) p : Scheme) :=
    hi.geometrically_connectedSpace _ _ _ (.of_hasPullback ..)
  obtain ⟨j,eqn⟩ := bc_image h i (.of_hasPullback ..)
  let : Algebra K L := (Spec.preimage p).hom.toAlgebra
  have h' : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    simpa only [show Spec.map (CommRingCat.ofHom (algebraMap K L)) = p from Spec.map_preimage _]
  exact connected_aux i j _ eqn (clopen_image h')

/-- A connected scheme over a field with a rational point is geometrically connected. -/
public theorem of_section (f : X ⟶ Spec (.of K)) [PreconnectedSpace X]
    (i : Spec (.of K) ⟶ X) (hi : i ≫ f = 𝟙 _) : GeometricallyConnected f := by
  refine of_map f i ?_
  rw [hi]
  constructor
  intro L _ p Y g f' h
  let e := (h.isoIsPullback _ _ .of_id_snd).inv.homeomorph
  exact e.surjective.connectedSpace e.continuous

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeomConn
