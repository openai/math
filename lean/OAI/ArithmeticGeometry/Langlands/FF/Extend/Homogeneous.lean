module

public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Algebra.Algebra.Hom.Rat
import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
import OAI.NumberTheory.Langlands.LocalFieldBase
public import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Topology.Algebra.IntermediateField
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Homogeneity of a rich valued field

Auxiliary for the period-pair extension argument. We construct many
endomorphisms under hypotheses met by the norm-ultrapower.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Extend

open NumberTheory.Langlands

open Filter Topology
open Cardinal IntermediateField


open Polynomial IntermediateField.algebraAdjoinAdjoin in
private lemma simple_aux {K F G : Type} [Field K] [IsAlgClosed K]
    [NormedField F] [Algebra K F] [NormedField G] [Algebra K G]
    (h : ∀ a, ‖algebraMap K G a‖ = ‖algebraMap K F a‖) (x : F) (y : G)
    (e : ∀ a, dist y (algebraMap K G a) = dist x (algebraMap K F a)) :
    ∃ f : K⟮x⟯ →ₐ[K] G, (∀ z, ‖f z‖ = ‖(z : F)‖) ∧ f (AdjoinSimple.gen K x) = y := by
  have poly (p : K[X]) : ‖aeval y p‖ = ‖aeval x p‖ := by
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, map_mul, norm_mul, norm_mul,
      aeval_C, aeval_C, h]
    congr 1
    generalize p.roots = l
    induction l using Multiset.induction with
    | empty => simp
    | cons a l ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, norm_mul, norm_mul, ih,
        map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C, ← dist_eq_norm, e, dist_eq_norm]
  let A := Algebra.adjoin K ({x} : Set F)
  let g := (aeval (R := K) x).codRestrict A (fun p => by
    rw [show A = _ from Algebra.adjoin_singleton_eq_range_aeval K x]
    exact ⟨p,rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨z,hz⟩

    rw [show A = _ from Algebra.adjoin_singleton_eq_range_aeval K x] at hz
    obtain ⟨p,rfl⟩ := hz
    exact ⟨p,rfl⟩
  let u := g.liftOfSurjective hg (aeval y) (by
    intro p hp
    have hp' : aeval x p = 0 := congrArg Subtype.val (show g p = 0 from hp)
    change aeval y p = 0
    rw [← norm_eq_zero, poly, hp', norm_zero])
  have eq p : u (g p) = aeval y p := AlgHom.liftOfSurjective_apply ..
  have hu (a) : ‖u a‖ = ‖a.val‖ := by
    obtain ⟨p,rfl⟩ := hg a
    rw [eq, poly]
    rfl
  have inj : Function.Injective u := by
    refine (injective_iff_map_eq_zero u).mpr (fun a ha => Subtype.ext ?_)
    change a.val = 0
    rw [← norm_eq_zero, ← hu, ha, norm_zero]
  let f : K⟮x⟯ →ₐ[K] G := IsFractionRing.liftAlgHom inj
  have hf a : f (algebraMap A _ a) = u a :=
    IsFractionRing.lift_algebraMap (g := u.toRingHom) inj _
  refine ⟨f, fun z => ?_, ?_⟩
  · obtain ⟨a,b,-,rfl⟩ := IsFractionRing.div_surjective A z
    rw [map_div₀, hf, hf, norm_div, hu, hu]
    exact (norm_div _ _).symm
  · rw [show AdjoinSimple.gen K x = algebraMap A _ (g X) from Subtype.ext (aeval_X _).symm,
      hf, eq, aeval_X]


variable {F G : Type} [NormedField F] [CharZero F] [NormedField G]

lemma simple (K : IntermediateField ℚ F) [IsAlgClosed K]
    (f : K →+* G) (hf : ∀ a, ‖f a‖ = ‖(a : F)‖) (x : F) (y : G)
    (e : ∀ a, dist y (f a) = dist x (a : F)) :
    ∃ g : K⟮x⟯ →+* G, (∀ z, ‖g z‖ = ‖(z : F)‖) ∧
      (∀ a, g (algebraMap K _ a) = f a) ∧ g (AdjoinSimple.gen K x) = y := by
  let := f.toAlgebra
  obtain ⟨g,hg,h⟩ := simple_aux (K := K) (F := F) (G := G) hf x y e
  exact ⟨g.toRingHom, hg, g.commutes, h⟩

def close {k E : Type} [Field k] [NormedField E] [Algebra k E]
    (K : IntermediateField k E) : IntermediateField k E where
  __ := K.toSubfield.topologicalClosure
  algebraMap_mem' a := K.toSubfield.le_topologicalClosure (K.algebraMap_mem a)


private lemma extend_alg [CompleteSpace F] [CompleteSpace G] [IsAlgClosed G]
    (h0 : ∃ q : ℚ, 1 < ‖(q : F)‖) (K : IntermediateField ℚ F)
    (f : K →+* G) (hf : ∀ a, ‖f a‖ = ‖(a : F)‖) :
    ∃ g : algebraicClosure K F →+* G,
      (∀ a, ‖g a‖ = ‖(a : F)‖) ∧ ∀ a, g (algebraMap K _ a) = f a := by
  let L := close K
  have h : K ≤ L := K.toSubfield.le_topologicalClosure
  let : NontriviallyNormedField L :=
    { (inferInstance : NormedField L) with
      non_trivial := by
        obtain ⟨q,hq⟩ := h0
        exact ⟨algebraMap ℚ L q, hq⟩ }
  have : CompleteSpace L := (show IsClosed (L : Set F) from isClosed_closure).completeSpace_coe
  obtain ⟨i, hi, hi'⟩ := exists_extend_isometry (inclusion h).toRingHom f
    ((denseRange_inclusion_iff (show (K : Set F) ⊆ ↑L from h)).mpr (by exact fun _ hx => hx))
    hf
  let := i.toAlgebra
  have : NormSMulClass L G :=
    normSMulClass_of_norm_algebraMap (hi.norm_map_of_map_zero (map_zero i))
  let g : algebraicClosure L F →ₐ[L] G := IsAlgClosed.lift
  have : NormSMulClass L (algebraicClosure L F) :=
    normSMulClass_of_norm_algebraMap (fun _ => rfl)

  have h' : (algebraicClosure K F).restrictScalars ℚ ≤
      (algebraicClosure L F).restrictScalars ℚ := by
    let := (inclusion h).toRingHom.toAlgebra
    have : IsScalarTower K L F := .of_algebraMap_eq (fun _ => rfl)
    intro x hx
    exact mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp
      (show x ∈ algebraicClosure K F from hx)).isIntegral.tower_top).isAlgebraic
  refine ⟨g.toRingHom.comp (inclusion h').toRingHom, fun a => ?_, fun a => ?_⟩
  · exact (isometry_of_isAlgebraic g).norm_map_of_map_zero (map_zero g) _
  · exact (g.commutes (inclusion h a)).trans (hi' a)

/-- A normed field with many metric realizations. -/
class Rich (F : Type) [NormedField F] [CharZero F] : Prop where
  size : #F ≤ 𝔠
  nontriv : ∃ q : ℚ, 1 < ‖(q : F)‖
  values : ∀ r : ℝ, 0 < r → ∃ x : F, ‖x‖ = r
  extend {I : Type} [Nonempty I] (small : #I < 𝔠) (a b : I → F)
    (e : ∀ i j, dist (b i) (b j) = dist (a i) (a j)) (x : F) :
    ∃ y, ∀ i, dist y (b i) = dist x (a i)

abbrev Part (F : Type) [NormedField F] [CharZero F] := Lifts ℚ F F

def Good (f : Part F) : Prop := ∀ a, ‖f.emb a‖ = ‖(a : F)‖

lemma good_union (c : Set (Part F)) (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) (h : ∀ f ∈ c, Good f) : Good (Lifts.union c hc) := by
  have : Nonempty c := hne.to_subtype
  rintro ⟨x,hx⟩
  have hx' := hx
  rw [Lifts.carrier_union, ← SetLike.mem_coe, coe_iSup_of_directed, Set.mem_iUnion] at hx'
  · obtain ⟨⟨f,hf⟩, hx'⟩ := hx'
    exact (congrArg norm ((Lifts.le_union c hc hf).2 ⟨x,hx'⟩)).trans (h f hf _)
  · exact hc.directedOn.directed_val.mono_comp _ fun _ _ h => h.1

variable [CompleteSpace F] [IsAlgClosed F] [Rich F]


private lemma grow (f : Part F) (small : #f.carrier < 𝔠) (hf : Good f) (x : F) :
    ∃ g ≥ f, Good g ∧ g.carrier = adjoin ℚ ((f.carrier : Set F) ∪ {x}) := by
  let L := (algebraicClosure f.carrier F).restrictScalars ℚ
  have : IsAlgClosed L :=
    show IsAlgClosed (algebraicClosure f.carrier F) from IsAlgClosure.isAlgClosed f.carrier
  have hL : #L < 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max f.carrier (algebraicClosure f.carrier F)).trans_lt
      (max_lt small aleph0_lt_continuum)
  obtain ⟨i,hi,he⟩ := extend_alg Rich.nontriv f.carrier f.emb.toRingHom hf
  have e (a b : L) : dist (i a) (i b) = dist (a : F) (b : F) := by
    erw [dist_eq_norm, dist_eq_norm, ← map_sub, hi]
    rfl
  obtain ⟨y,hy⟩ := Rich.extend hL _ _ e x
  obtain ⟨g,hg,hg',-⟩ := simple L i hi x y hy
  have h : f.carrier ≤ L := fun z hz => (algebraicClosure f.carrier F).algebraMap_mem ⟨z,hz⟩
  let K := adjoin ℚ ((f.carrier : Set F) ∪ {x})
  have hK : f.carrier ≤ K := (Set.subset_union_left).trans (subset_adjoin ..)
  have hK' : K ≤ L⟮x⟯.restrictScalars ℚ := by
    refine adjoin_le_iff.mpr (Set.union_subset ?_ (subset_adjoin ..))
    exact fun z hz => L⟮x⟯.algebraMap_mem ⟨z,h hz⟩

  let k := (g.comp (inclusion hK').toRingHom).toRatAlgHom
  refine ⟨⟨K,k⟩, ⟨hK, fun a => ?_⟩, fun a => hg (inclusion hK' a), rfl⟩
  exact (hg' (inclusion h a)).trans (he a)

private lemma total (f : Part F) (small : #f.carrier < 𝔠) (hf : Good f) :
    ∃ g ≥ f, Good g ∧ g.carrier = ⊤ := by
  obtain ⟨o, wf, hord⟩ := exists_ord_eq_type_lt F
  let K (x : F) := ((adjoin f.carrier (Set.Iio x)).restrictScalars ℚ)
  have hK (x) : f.carrier ≤ K x :=
    fun y hy => (adjoin f.carrier _).algebraMap_mem ⟨y,hy⟩
  have hsmall (x) : #(K x) < 𝔠 :=
    (cardinalMk_adjoin_le f.carrier _).trans_lt (max_lt
      (max_lt small ((mk_Iio_lt x hord).trans_le Rich.size)) aleph0_lt_continuum)
  -- Keep the domain small until every element has been added.
  let s := {g : Part F | Good g ∧ ∀ x ∉ g.carrier, g.carrier ≤ K x}
  obtain ⟨g,hg,⟨hg',hg''⟩,max⟩ :=
    zorn_le_nonempty₀ s (by
      intro c sub hc a ha
      refine ⟨_, ⟨good_union c hc ⟨a,ha⟩ (fun _ hz => (sub hz).1), ?_⟩,
        fun _ hz => Lifts.le_union c hc hz⟩
      intro x hx
      rw [Lifts.carrier_union]
      refine iSup_le (fun ⟨p,hp⟩ => (sub hp).2 x ?_)
      exact fun e => hx ((Lifts.le_union c hc hp).1 e))
      f ⟨hf,fun x _ => hK x⟩

  refine ⟨g,hg,hg',top_unique (fun x _ => ?_)⟩
  suffices ∀ y, y ∈ g.carrier from this x
  intro y
  induction y using WellFounded.induction (show WellFounded ((· < ·) : F → F → Prop) from wellFounded_lt) with
  | h y ih =>
    by_contra hy
    obtain ⟨g',le,h1,h2⟩ := grow g
      ((mk_le_mk_of_subset (show (g.carrier : Set F) ⊆ K y from hg'' y hy)).trans_lt
        (hsmall y)) hg' y
    have hy' : y ∈ g'.carrier := h2.symm ▸ subset_adjoin _ _ (Or.inr rfl)
    suffices g' ∈ s from hy ((max this le).1 hy')
    refine ⟨h1, fun z hz => ?_⟩
    have lt : y < z := by
      rcases lt_trichotomy y z with h | rfl | h
      · exact h
      · contradiction
      · exact (hz (le.1 (ih z h))).elim
    rw [h2]
    exact adjoin_le_iff.mpr (Set.union_subset (hg'' z (fun e => hz (le.1 e)))
      (Set.singleton_subset_iff.mpr (subset_adjoin f.carrier (Set.Iio z) lt)))


def Pres (φ : F →+* F) : Prop := ∀ x, ‖φ x‖ = ‖x‖

/-- Extend an isometry on a countable set. -/
theorem homogeneous (K : IntermediateField ℚ F) (f : K →+* F)
    (hf : ∀ a, ‖f a‖ = ‖(a : F)‖)
    (S : Set F) (hs : S.Countable) (hK : S ⊆ K) :
    ∃ φ : F →+* F, Pres φ ∧ ∀ a (ha : a ∈ S), φ a = f ⟨a,hK ha⟩ := by
  let L := adjoin ℚ S
  have h : L ≤ K := adjoin_le_iff.mpr hK
  have hL : #L < 𝔠 :=
    (cardinalMk_adjoin_le ℚ S).trans_lt (lt_of_le_of_lt
      (max_le (max_le mk_le_aleph0 (mk_le_aleph0_iff.mpr hs)) le_rfl)
      aleph0_lt_continuum)
  let p : Part F := ⟨L, f.toRatAlgHom.comp (inclusion h)⟩
  obtain ⟨g,hg,hg',he⟩ := total p hL (fun a => hf (inclusion h a))
  let i := (RingHom.id F).codRestrict g.carrier (fun a => he.symm ▸ mem_top)
  exact ⟨g.emb.toRingHom.comp i, fun a => hg' (i a),
    fun a ha => hg.2 ⟨a,subset_adjoin _ _ ha⟩⟩

end OAI.ArithmeticGeometry.Langlands.FF.Extend
