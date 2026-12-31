module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Absolute
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Functions are constant on connected reduced proper schemes -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.A1

open Polynomial PrimeSpectrum

variable {K : Type} [Field K]

lemma ev (a : K) : Function.Surjective (evalRingHom a) :=
  fun x => ⟨C x,eval_C⟩

lemma unique (x : PrimeSpectrum K[X]) {a : K} (hx : X - C a ∈ x.asIdeal) :
    comap (evalRingHom a) ⟨⊥,inferInstance⟩ = x := by
  ext1
  change RingHom.ker (evalRingHom a) = _
  refine (RingHom.ker_isMaximal_of_surjective _ (ev a)).eq_of_le x.isPrime.ne_top ?_
  intro p hp
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from hp)
  exact Ideal.mul_mem_right _ _ hx

variable [IsAlgClosed K]

lemma point (s : Set (PrimeSpectrum K[X])) (hs : IsConnected s) (hc : IsClosed s)
    (hn : s ≠ Set.univ) :
    ∃ a : K, ∀ x ∈ s, X - C a ∈ x.asIdeal := by
  have v : vanishingIdeal s ≠ ⊥ := by
    intro e
    apply hn
    rw [← hc.closure_eq,← zeroLocus_vanishingIdeal_eq_closure,e,zeroLocus_bot]
  obtain ⟨p,⟨hp,n⟩,m⟩ := (measure (@natDegree K _)).wf.has_min _
    (show Set.Nonempty {p | p ∈ vanishingIdeal s ∧ p ≠ 0} from
      Submodule.exists_mem_ne_zero_of_ne_bot v)
  rw [mem_vanishingIdeal] at hp
  have d : p.degree ≠ 0 := by
    intro e
    have u : IsUnit p := isUnit_iff_degree_eq_zero.mpr e
    obtain ⟨x,hx⟩ := hs.nonempty
    exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem (hp x hx) u)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p d
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr ha
  have cover (x) (hx : x ∈ s) := x.isPrime.mem_or_mem (hp x hx)
  have fail : ¬ ∀ x ∈ s, q ∈ x.asIdeal := by
    intro g
    obtain ⟨r,h⟩ := mul_ne_zero_iff.mp n
    apply m q ⟨(mem_vanishingIdeal ..).mpr g, h⟩
    change q.natDegree < (_ * q).natDegree
    rw [natDegree_mul r h,natDegree_X_sub_C]; omega
  push Not at fail
  obtain ⟨x,hxs,hx⟩ := fail
  have hx' := (cover x hxs).resolve_right hx
  refine ⟨a, fun y hys => (cover y hys).resolve_right fun hy => ?_⟩
  have h := isPreconnected_closed_iff.mp hs.isPreconnected _ _
    (isClosed_zeroLocus {X - C a}) (isClosed_zeroLocus {q})
  obtain ⟨z,_,hz,hz'⟩ := h (fun z hzs => by simpa using cover z hzs)
    ⟨x,hxs,by simpa⟩ ⟨y,hys,by simpa⟩
  rw [← unique z (a:=a) (by simpa using hz),unique x hx'] at hz'
  exact hx (by simpa using hz')

open CategoryTheory NumberTheory.Langlands.AG Space

omit [IsAlgClosed K] in
lemma unc : ¬ UniversallyClosed (sp (C (R:=K))) := by
  intro h
  have i := (integralMap_spec (ofRingMap (A:=aff K) (B:=aff K[X]) C)).mp
    (h.integralMap (affine_spec _))
  have q : IsIntegral K (X (R:=K)) := i X
  exact transcendental_X K q.isAlgebraic

public lemma constant {U : Space ℤ} [ConnectedSpace U.Pt] (hr : Reduced U)
    (f : U ⟶ spec K[X]) (hu : UniversallyClosed (f ≫ sp C)) :
    ∃ a : K, f = f ≫ sp C ≫ sp (evalRingHom a) := by
  have hf := hu.of_comp (affine_spec _).separated
  let e : (spec K[X]).Pt ≃ₜ PrimeSpectrum K[X] := ptSpec (aff K[X])
  have s := isConnected_range (continuous_ptMap f)
  obtain ⟨a,h⟩ := point _ (s.image e e.continuous.continuousOn)
    (e.isClosedMap _ hf.isClosed_range)
    (fun H => unc (hu.of_surjective (Set.range_eq_univ.mp (by
      apply Set.image_injective.mpr e.injective
      rw [H,Set.image_univ,Set.range_eq_univ.mpr e.surjective]))))
  refine ⟨a,?_⟩
  let i := ofRingMap (A:=aff K[X]) (B:=aff K) (evalRingHom a)
  have sub : Set.range (ptMap f) ⊆ Set.range (ptMap (Spec.map i)) := by
    rw [range_ptMap_Spec_map]
    exact fun x hx => ⟨⟨⊥,inferInstance⟩, unique (e x) (h _ ⟨_,hx,rfl⟩)⟩
  obtain ⟨g,w⟩ := ((closedImm_spec i).mpr (ev a)).exists_lift hr f sub
  change g ≫ sp (evalRingHom a) = f at w
  have r : (evalRingHom a).comp C = RingHom.id _ := RingHom.ext fun _ => eval_C
  rw [← w,Category.assoc,← Category.assoc (sp _),← sp_comp,r,sp_id,Category.id_comp]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.A1
