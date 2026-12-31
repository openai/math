module

import Mathlib.RingTheory.Valuation.LocalSubring

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Division

/-! # Pure Čech divisibility in characteristic zero -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open Place IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  [IsAlgClosed K] [IsAlgClosed Ω] [CharZero Ω]
  {R : Subring K} {n m : ℕ} (P : Pool R)

section
omit [IsAlgClosed K] in
private lemma shrink {F T : Type} [Field F] [Field T] [Algebra F T] [Algebra K T]
    [Algebra.IsAlgebraic F T] (L : IntermediateField K T)
    (h : ∀ a, algebraMap F T a ∈ L) : Algebra.IsAlgebraic L T := by
  let : Algebra F L := ((algebraMap F T).codRestrict L h).toAlgebra
  have : IsScalarTower F L T := .of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.extendScalars (algebraMap F L).injective

variable {x : Ω} (T : IntermediateField K⟮x⟯ Ω)

omit [IsAlgClosed K] [IsAlgClosed Ω] [CharZero Ω] in
private lemma join_alg [Algebra.IsAlgebraic K⟮x⟯ T] :
    ∃ y : T, y.val = x ∧ Algebra.IsAlgebraic K⟮y⟯ T := by
  let y := algebraMap K⟮x⟯ T ⟨x,mem_adjoin_simple_self K x⟩
  refine ⟨y,rfl,?_⟩
  let f := IsScalarTower.toAlgHom K (↥K⟮x⟯) T
  have h (a : K⟮x⟯) : f a ∈ K⟮y⟯ := by
    obtain ⟨p,q,e⟩ := (mem_adjoin_simple_iff ..).mp a.property
    refine (mem_adjoin_simple_iff ..).mpr ⟨p,q,?_⟩
    let g := T.val.restrictScalars K
    apply g.injective
    change g _ = g _
    rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
    exact e
  exact shrink (F := ↥K⟮x⟯) _ h
end

omit [IsAlgClosed Ω] [CharZero Ω] in
private lemma bottom (r : Round R n m)
    {D : Subring Ω} (e : R.map (algebraMap K Ω) = D)
    {A : Deck Ω} (h : A.Covers D) (z : (A.cech D).H n)
    (b : ∀ i, A i ≤ (algebraMap K Ω).range) :
    (m • h.germ z = 0 → h.germ z = 0) ∧ (∃ β, m • β = h.germ z) := by
  subst D
  obtain ⟨p,t⟩ := exists_retract (K := K) (Ω := Ω)
  let f := algebraMap K Ω
  have i : R.map f ≤ (Place.id Ω).pre (R.map f) := by simp
  let q := p.thenDo (full f)
  have k : R.map f ≤ q.pre (R.map f) := by
    unfold q; rw [then_pre]; exact (retracts p t).trans (p.ahead (full_mem f R))
  have g : f.range ≤ q.equalizer (Place.id Ω) := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨(t y).1,trivial⟩,trivial,congrArg f (t y).2⟩
  have u := germ_congr k i h (by rintro _ ⟨y,_,rfl⟩; exact g ⟨_,rfl⟩)
    (fun j => (b j).trans g) z
  rw [then_act (retracts p t) (full_mem f R) k,id_act] at u
  constructor
  · intro w
    have l := r.inj (act (retracts p t) (h.germ z)) (by rw [← map_nsmul,w,map_zero])
    rw [← u,l,map_zero]
  · obtain ⟨β,w⟩ := r.surj (act (retracts p t) (h.germ z))
    exact ⟨act (full_mem f R) β,by rw [← map_nsmul,w,u]⟩

include P
private lemma induction_aux (r : Round R n m) (hm : m ≠ 0)
    {D : Subring Ω} (e : R.map (algebraMap K Ω) = D)
    {A : Deck Ω} (h : A.Covers D) (z : (A.cech D).H n)
    {I : Type} {v : I → Ω} (a : Based A D v)
    (s : Finset Ω) (b : ∀ i, v i ∈ s ∨ v i ∈ (algebraMap K Ω).range) :
    (m • h.germ z = 0 → h.germ z = 0) ∧ (∃ β, m • β = h.germ z) := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    exact bottom r e h z (a.patch (by rw [← e]; rintro _ ⟨y,_,rfl⟩; exact ⟨_,rfl⟩)
      (by simpa using b))
  | @insert x s _ ih =>
    by_cases g : IsAlgebraic K x
    · refine ih P r e (fun i => ?_)
      rcases b i with u|u
      · rcases Finset.mem_insert.mp u with p|p
        · exact .inr (p.symm ▸ alg g)
        · exact .inl p
      · exact .inr u
    let L := algebraicClosure (↥K⟮x⟯) Ω
    have : IsAlgClosed L := IsAlgClosure.isAlgClosed K⟮x⟯
    have : IsScalarTower K (↥L) Ω := .of_algebraMap_eq fun _ => rfl
    obtain ⟨y,p,t⟩ := join_alg L
    have ty : Transcendental K y := fun hy => g (p ▸ hy.algHom (L.val.restrictScalars K))
    refine ih (P.map (algebraMap K L)) (r.step P ty hm) ?_ (fun i => ?_)
    · rw [Subring.map_map, ← IsScalarTower.algebraMap_eq,e]
    rcases b i with u|⟨w,e⟩
    · rcases Finset.mem_insert.mp u with d|d
      · exact .inr ⟨y,p.trans d.symm⟩
      · exact .inl d
    · exact .inr ⟨algebraMap K L w,(IsScalarTower.algebraMap_apply K (↥L) Ω w).symm.trans e⟩

theorem Round.extend (r : Round R n m) (hm : m ≠ 0) :
    Round (R.map (algebraMap K Ω)) n m := by
  suffices ∀ α : H (R.map (algebraMap K Ω)) n,
      (m • α = 0 → α = 0) ∧ (∃ β, m • β = α) from ⟨fun a => (this a).1,fun a => (this a).2⟩
  intro α
  obtain ⟨A,h,z,rfl⟩ := H.represent α
  obtain ⟨I,_,v,a⟩ := basis h
  exact induction_aux P r hm rfl h z a (Set.finite_range v).toFinset (fun i =>
    .inl ((Set.finite_range v).mem_toFinset.mpr ⟨_,rfl⟩))

omit P
open IsLocalRing Polynomial

private lemma many (R : ValuationSubring K) : Infinite (ResidueField R) := by
  classical
  by_contra! nf
  let := Fintype.ofFinite (ResidueField R)
  choose r h using (@residue_surjective (↥R) _ _)
  let p : (↥R)[X] := ∏ i, (X - C (r i))
  have mon : p.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have d : 0 < p.degree := by
    rw [← natDegree_pos_iff_degree_pos]
    simp [p,Fintype.card_pos]
  have mon' : (p-1).Monic := mon.sub_of_left (by simpa)
  have d' : (p-1).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt (by simpa)]
    exact d.ne'
  obtain ⟨x,e⟩ := IsAlgClosed.exists_aeval_eq_zero K _ d'
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (show IsIntegral (↥R) x from ⟨_,mon',e⟩)
  have : ∏ i, (y-r i) = 1 := by
    apply IsFractionRing.injective R K
    simpa [p,sub_eq_zero] using e
  apply_fun IsLocalRing.residue R at this
  rw [map_prod,map_one,Finset.prod_eq_zero (Finset.mem_univ (IsLocalRing.residue R y))
    (by rw [map_sub,h,sub_self])] at this
  exact zero_ne_one this

theorem acyclic (R : ValuationSubring K) (hm : m ≠ 0) :
    Round (R.toSubring.map (algebraMap K Ω)) n m := by
  have := valuation_zero R n
  have := many R
  suffices Nonempty (Pool R.toSubring) from
    Round.extend this.some ⟨fun _ _ => Subsingleton.elim ..,
      fun _ => ⟨0, Subsingleton.elim ..⟩⟩ hm
  let f := Infinite.natEmbedding (ResidueField R)
  choose r h using fun i => residue_surjective (f i)
  refine ⟨(fun i => (r i).val), fun _ => (r _).property, ?_⟩
  intro i j ne
  have u : IsUnit (r i - r j) := (residue_ne_zero_iff_isUnit _).mp (by
    rw [map_sub,h,h]
    exact sub_ne_zero.mpr (fun e => ne (f.injective e)))
  let y : R := ↑u.unit⁻¹
  exact ⟨y,y.property,congrArg Subtype.val (Units.mul_inv u.unit)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

