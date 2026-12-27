module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite

/-!
# Simple abelian varieties, multiplicities, Hom norm

Poincaré decomposition and its uniqueness in the isogeny category (no
rationalization of morphisms required).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

open CategoryTheory AlgebraicGeometry
open Module (finrank)

variable {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι]
variable {A B C D : AV K}

/-- Endomorphism characterization of simplicity; see `simple_iff` below. -/
def Simple (A : AV K) : Prop :=
  0 < A.dim ∧ ∀ u : A.Hom A, u ≠ 0 → u.IsIsogeny

namespace Simple

lemma dim_pos (h : A.Simple) : 0 < A.dim := h.1

private lemma both {u : A.Hom B} (hu : u ≠ 0) :
    ∃ v : B.Hom A, u ≫ v ≠ 0 ∧ v ≫ u ≠ 0 := by
  obtain ⟨n,hn,v,h⟩ := exists_quasinverse u
  have ne : u ≫ v ≫ u ≠ 0 := by
    rw [h, ← smul_zero n, Ne, nsmul_right_inj hn.ne']
    exact hu
  exact ⟨v, fun e => ne (by rw [← Category.assoc, e]; simp),
    fun e => ne (by rw [e]; simp)⟩

lemma surjective (h : B.Simple) {u : A.Hom B} (hu : u ≠ 0) :
    Surjective u.scheme.left := by
  obtain ⟨v,-,hv⟩ := both hu
  have := (h.2 _ hv).isFiniteIsogeny.surjective
  rw [GS.scheme_comp, Over.comp_left] at this
  exact .of_comp v.scheme.left _

lemma dim_le (h : B.Simple) {u : A.Hom B} (hu : u ≠ 0) : B.dim ≤ A.dim := by
  have := h.surjective hu
  exact (u.surjective_iff_dim.mp this).trans' (Nat.le_add_left _ _)

lemma isIsogeny (hA : A.Simple) (hB : B.Simple)
    {u : A.Hom B} (hu : u ≠ 0) : u.IsIsogeny := by
  obtain ⟨v,-,hv⟩ := both hu
  have hv' : v ≠ 0 := fun he => hv (by rw [he]; simp)
  exact (u.finiteIsogeny_iff_surj.mpr ⟨hB.surjective hu, hA.dim_le hv'⟩).isIsogeny

end Simple

open Limits

private lemma dim_zero : A.dim = 0 ↔ IsZero A.toGS :=
  A.dim_zero_iff.trans GS.finiteFree_iff_isZero

private lemma n_id_ne (hd : 0 < A.dim) (n : ℕ) (hn : 0 < n) :
    n • 𝟙 A.toGS ≠ 0 := by
  rw [← smul_zero n, Ne, nsmul_right_inj hn.ne', ← IsZero.iff_id_eq_zero, ← dim_zero]
  exact hd.ne'

private lemma finite_ne {u : A.Hom B} (h : IsFinite u.scheme.left)
    (hd : 0 < A.dim) : u ≠ 0 := by
  obtain ⟨n, hn, v, e⟩ := retraction u h
  exact fun z => n_id_ne hd n hn (by rw [← e, z]; simp)

/-- Simple iff positive dimension and no abelian subvariety of intermediate dimension. -/
lemma simple_iff (A : AV K) :
    A.Simple ↔ 0 < A.dim ∧ ∀ (B : AV K) (u : B.Hom A),
      IsClosedImmersion u.scheme.left → 0 < B.dim → A.dim ≤ B.dim := by
  refine ⟨fun h => ⟨h.1, fun B u _ d =>
    h.dim_le (u := u) (finite_ne (by infer_instance) d)⟩, ?_⟩
  rintro ⟨hd, h⟩
  refine ⟨hd, fun u hu =>
    (u.finiteIsogeny_iff_surj.mpr ⟨u.surjective_iff_dim.mpr ?_, le_rfl⟩).isIsogeny⟩
  obtain ⟨X,q,i,g⟩ := GS.exists_image u
  nth_rw 2 [g.dim]
  refine Nat.add_le_add_left (h ⟨X,g.isAV⟩ i g.closed (Nat.pos_of_ne_zero fun hz => hu ?_)) _
  rw [← g.fac, (dim_zero.mp hz).eq_of_src i 0]
  simp

lemma Simple.of_isogenous (h : A.Simple) (e : B.Isogenous A.toGS) :
    B.Simple := by
  rw [simple_iff, e.dim_eq]
  obtain ⟨u,hu⟩ := e
  have := hu.isFiniteIsogeny.finite
  refine ⟨h.1, fun C v _ hd => h.dim_le (u := v ≫ u) (finite_ne ?_ hd)⟩
  rw [GS.scheme_comp, Over.comp_left]
  infer_instance

lemma simple_of_dim (h : A.dim = 1) : A.Simple := by
  rw [simple_iff,h]
  exact ⟨by decide, fun _ _ _ d => d⟩

lemma simple_of_bc {a : K →+* L} (h : (A.bc a).Simple) : A.Simple := by
  rw [simple_iff] at h ⊢
  have e (B : AV K) : (B.bc a).dim = B.dim := B.bc_dim a
  rw [e] at h
  refine ⟨h.1, fun B u hu => ?_⟩
  rw [← e B]
  exact h.2 (B.bc a) (u.bc a) (GS.prop_bc (@IsClosedImmersion) u hu a)

lemma Simple.bc (h : A.Simple) (a : K ≃+* L) : (A.bc a.toRingHom).Simple := by
  apply simple_of_bc (a := a.symm.toRingHom)
  change (A.bc (a.symm.toRingHom.comp a.toRingHom)).Simple
  rw [show a.symm.toRingHom.comp a.toRingHom = RingHom.id K by ext; simp]
  exact h

/-- Every positive-dimensional AV has a simple subvariety. -/
lemma exists_simple_sub (A : AV K) (h : 0 < A.dim) :
    ∃ B : AV K, B.Simple ∧ ∃ u : B.Hom A, IsClosedImmersion u.scheme.left := by
  induction A using (measure (fun B : AV K => B.dim)).wf.induction with
  | h A ih =>
    by_cases hs : A.Simple
    · refine ⟨A, hs, 𝟙 _, ?_⟩
      rw [GS.scheme_id, Over.id_left]
      infer_instance
    rw [simple_iff, and_iff_right h] at hs
    push Not at hs
    obtain ⟨B,u,hu,d,lt⟩ := hs
    obtain ⟨C,hC,v,hv⟩ := ih B lt d
    refine ⟨C,hC,v ≫ u, ?_⟩
    rw [GS.scheme_comp, Over.comp_left]
    infer_instance

/-- Poincaré decomposition, over the given field. -/
lemma exists_pi_simple (A : AV K) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → AV K), (∀ i, (B i).Simple) ∧
      A.Isogenous (pi B).toGS := by
  induction A using (measure (fun B : AV K => B.dim)).wf.induction with
  | h A ih =>
    rcases (Nat.zero_le A.dim).eq_or_lt with h|h
    · refine ⟨Empty, inferInstance, Empty.elim, fun i => i.elim,
        .of_iso ((dim_zero.mp h.symm).iso (dim_zero.mp (by simp)))⟩
    obtain ⟨S,hS,u,hu⟩ := A.exists_simple_sub h
    obtain ⟨C,p,q,-,e⟩ := complement u (by infer_instance)
    have e : A.Isogenous (S.prod C).toGS := e.isogenous
    have lt : C.dim < A.dim := by rw [e.dim_eq, dim_prod]; exact Nat.lt_add_of_pos_left hS.1
    obtain ⟨ι,_,B,hB,f⟩ := ih C lt
    let D : Option ι → AV K := fun i => Option.casesOn i S B
    exact ⟨Option ι, inferInstance, D, fun i => Option.casesOn i hS hB,
      e.trans (((GS.Isogenous.refl S.toGS).prod f).trans
        (.of_iso (GS.piOption (fun i => (D i).toGS)).symm))⟩

/-! ## Hom rank -/

lemma finrank_hom_left (h : A.Isogenous B.toGS) (C : AV K) :
    finrank ℤ (A.Hom C) = finrank ℤ (B.Hom C) := by
  have half {A B : AV K} (e : B.Isogenous A.toGS) :
      finrank ℤ (A.Hom C) ≤ finrank ℤ (B.Hom C) := by
    obtain ⟨u,hu⟩ := e
    have := hu.isFiniteIsogeny.surjective
    have := (GS.fpqcExact_of_dom u).epi
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (Preadditive.leftComp C.toGS u).toIntLinearMap) fun _ _ => (cancel_epi u).mp
  exact le_antisymm (half h.symm) (half h)

private lemma finrank_hom_dual (A B : AV K) :
    finrank ℤ (A.Hom B) = finrank ℤ (B.dual.Hom A.dual) :=
  (A.dualEquiv B).toIntLinearEquiv.finrank_eq

lemma finrank_hom_right (A : AV K) (h : B.Isogenous C.toGS) :
    finrank ℤ (A.Hom B) = finrank ℤ (A.Hom C) := by
  rw [finrank_hom_dual A B, finrank_hom_dual A C]
  exact finrank_hom_left (B.isogenous_dual.symm.trans (h.trans C.isogenous_dual)) _

lemma finrank_hom_comm (A B : AV K) : finrank ℤ (A.Hom B) = finrank ℤ (B.Hom A) := by
  rw [finrank_hom_dual, ← finrank_hom_left B.isogenous_dual,
    ← finrank_hom_right _ A.isogenous_dual]

lemma finrank_hom_pi (A : AV K) (B : ι → AV K) :
    finrank ℤ (A.Hom (pi B)) = ∑ i, finrank ℤ (A.Hom (B i)) := by
  let e : A.Hom (pi B) ≃+ ∀ i, A.Hom (B i) :=
    { toFun := fun u i => u ≫ GS.piπ _ i
      invFun := GS.piLift
      left_inv := fun _ => GS.pi_ext fun i => GS.piLift_π _ i
      right_inv := fun _ => funext fun i => GS.piLift_π _ i
      map_add' := fun _ _ => funext fun _ => Preadditive.add_comp .. }
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_pi_fintype]

lemma finrank_pi_hom (A : ι → AV K) (B : AV K) :
    finrank ℤ ((pi A).Hom B) = ∑ i, finrank ℤ ((A i).Hom B) := by
  rw [finrank_hom_comm, finrank_hom_pi]
  exact Finset.sum_congr rfl fun _ _ => finrank_hom_comm ..

lemma finrank_hom_prod (A B C : AV K) :
    finrank ℤ (A.Hom (B.prod C)) = finrank ℤ (A.Hom B) + finrank ℤ (A.Hom C) := by
  let e : A.Hom (B.prod C) ≃+ (A.Hom B) × A.Hom C :=
    { toFun := fun u => (u ≫ GS.prodFst _ _, u ≫ GS.prodSnd _ _)
      invFun := fun p => GS.prodLift p.1 p.2
      left_inv := fun _ => GS.prod_ext (GS.prodLift_fst ..) (GS.prodLift_snd ..)
      right_inv := fun _ => by simp
      map_add' := fun _ _ => Prod.ext (Preadditive.add_comp ..) (Preadditive.add_comp ..) }
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_prod]

lemma finrank_prod_hom (A B C : AV K) :
    finrank ℤ ((A.prod B).Hom C) = finrank ℤ (A.Hom C) + finrank ℤ (B.Hom C) := by
  rw [finrank_hom_comm, finrank_hom_prod, finrank_hom_comm C A, finrank_hom_comm C B]

lemma finrank_end_pos (h : 0 < A.dim) : 0 < finrank ℤ (A.Hom A) :=
  Module.finrank_pos_iff.mpr ⟨_, _, n_id_ne h 1 (by decide)⟩

lemma Simple.hom_zero (hA : A.Simple) (hB : B.Simple)
    (h : ¬ A.Isogenous B.toGS) (u : A.Hom B) : u = 0 := by
  by_contra hu
  exact h (hA.isIsogeny hB hu).isogenous

lemma Simple.finrank_zero (hA : A.Simple) (hB : B.Simple)
    (h : ¬ A.Isogenous B.toGS) : finrank ℤ (A.Hom B) = 0 := by
  have : Subsingleton (A.Hom B) :=
    ⟨fun u v => (hA.hom_zero hB h u).trans (hA.hom_zero hB h v).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-! ## Simple factors -/

def simpleSetoid (K : Type) [Field K] : Setoid {A : AV K // A.Simple} where
  r S T := S.1.Isogenous T.1.toGS
  iseqv := ⟨fun _ => .refl _, fun e => e.symm, fun e f => e.trans f⟩

/-- Simple isogeny classes. -/
def Atom (K : Type) [Field K] := Quotient (simpleSetoid K)

def Simple.atom (h : A.Simple) : Atom K := Quotient.mk _ ⟨A,h⟩

lemma atom_eq (a : A.Simple) (b : B.Simple) :
    a.atom = b.atom ↔ A.Isogenous B.toGS :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

namespace Atom

variable (s : Atom K)

def rep : AV K := (Quotient.out s).1

lemma simple : s.rep.Simple := (Quotient.out s).2

@[simp] lemma atom : s.simple.atom = s := Quotient.out_eq s

def weight : ℕ := finrank ℤ (s.rep.Hom s.rep)

lemma weight_pos : 0 < s.weight := finrank_end_pos s.simple.1

end Atom

lemma Simple.isogenous_rep (a : A.Simple) :
    A.Isogenous a.atom.rep.toGS :=
  (atom_eq a a.atom.simple).mp (by simp)

open scoped Classical

private lemma single (a : A.Simple) (s : Atom K) :
    finrank ℤ (s.rep.Hom A) = Finsupp.single a.atom 1 s * s.weight := by
  rw [Finsupp.single_apply]
  split
  · subst s
    rw [one_mul, finrank_hom_right _ a.isogenous_rep]
    rfl
  · rename_i h
    rw [zero_mul]
    refine s.simple.finrank_zero a fun e => h ?_
    exact ((atom_eq a s.simple).mpr e.symm).trans s.atom

lemma exists_factors (A : AV K) : ∃ f : Atom K →₀ ℕ,
    ∀ s : Atom K, finrank ℤ (s.rep.Hom A) = f s * s.weight := by
  obtain ⟨ι,_,B,h,e⟩ := A.exists_pi_simple
  refine ⟨∑ i, Finsupp.single (h i).atom 1, fun s => ?_⟩
  rw [finrank_hom_right _ e, finrank_hom_pi, Finsupp.finsetSum_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => single (h i) s

/-- Simple isogeny factors with multiplicities. -/
def factors (A : AV K) : Atom K →₀ ℕ := A.exists_factors.choose

lemma finrank_rep (s : Atom K) (A : AV K) :
    finrank ℤ (s.rep.Hom A) = A.factors s * s.weight :=
  A.exists_factors.choose_spec s

private lemma factors_unique {f : Atom K →₀ ℕ}
    (h : ∀ s : Atom K, finrank ℤ (s.rep.Hom A) = f s * s.weight) :
    A.factors = f := Finsupp.ext fun s =>
  mul_right_cancel₀ s.weight_pos.ne' ((finrank_rep s A).symm.trans (h s))

lemma Simple.factors (a : A.Simple) :
    A.factors = Finsupp.single a.atom 1 :=
  factors_unique (single a)

lemma factors_eq (h : A.Isogenous B.toGS) : A.factors = B.factors :=
  factors_unique fun s => by rw [finrank_hom_right _ h, finrank_rep]

lemma factors_pi (A : ι → AV K) :
    (pi A).factors = ∑ i, (A i).factors :=
  factors_unique fun s => by
    simp [finrank_hom_pi, finrank_rep, Finsupp.finsetSum_apply, Finset.sum_mul]

lemma factors_prod (A B : AV K) :
    (A.prod B).factors = A.factors + B.factors :=
  factors_unique fun s => by simp [finrank_hom_prod, finrank_rep, add_mul]

lemma factors_pi_apply {A : ι → AV K} (h : ∀ i, (A i).Simple) (s : Atom K) :
    (pi A).factors s = Nat.card {i // (h i).atom = s} := by
  rw [factors_pi, Finsupp.finsetSum_apply]
  simp_rw [fun i => (h i).factors, Finsupp.single_apply]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Uniqueness of decomposition into simples. -/
lemma matching {κ : Type} [Fintype κ]
    {A : ι → AV K} {B : κ → AV K} (a : ∀ i, (A i).Simple)
    (b : ∀ j, (B j).Simple) (h : (pi A).factors = (pi B).factors) :
    ∃ e : ι ≃ κ, ∀ i, (A i).Isogenous (B (e i)).toGS := by
  let g (s : Atom K) : {i // (a i).atom = s} ≃ {j // (b j).atom = s} :=
    Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← factors_pi_apply a, ← factors_pi_apply b, h])
  exact ⟨Equiv.ofFiberEquiv g, fun i =>
    (atom_eq (a i) (b _)).mp (Equiv.ofFiberEquiv_map g i).symm⟩

lemma isogenous_iff_factors :
    A.Isogenous B.toGS ↔ A.factors = B.factors := by
  refine ⟨factors_eq, fun h => ?_⟩
  obtain ⟨ι, _, S, s, e⟩ := A.exists_pi_simple
  obtain ⟨κ, _, T, t, f⟩ := B.exists_pi_simple
  rw [factors_eq e, factors_eq f] at h
  obtain ⟨g,hg⟩ := matching s t h
  exact e.trans <| (GS.Isogenous.pi hg).trans <|
    (GS.Isogenous.of_iso (GS.piReindex (fun j => (T j).toGS) g).symm).trans f.symm

lemma sum_factors {M : Type*} [AddCommMonoid M] (f : AV K → M)
    (fe : ∀ A B : AV K, A.Isogenous B.toGS → f A = f B)
    (fpi : ∀ {ι : Type} [Fintype ι] (S : ι → AV K), f (pi S) = ∑ i, f (S i))
    (A : AV K) :
    f A = A.factors.sum (fun s n => n • f s.rep) := by
  obtain ⟨ι,_,S,h,e⟩ := A.exists_pi_simple
  rw [fe _ _ e, factors_eq e, fpi, factors_pi,
    ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_smul])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i).factors, Finsupp.sum_single_index (by simp), one_smul]
  exact fe _ _ (h i).isogenous_rep

lemma dim_factors (A : AV K) : A.dim = A.factors.sum (fun s n => n * s.rep.dim) :=
  sum_factors (fun A => A.dim) (fun _ _ e => e.dim_eq) dim_pi A

/-! ## Hom norm formula -/

variable {t : Finset (Atom K)}

/-- Hom rank is diagonal, weight = endomorphism rank. -/
lemma finrank_factors (B : AV K) (a : A.factors.support ⊆ t) :
    finrank ℤ (A.Hom B) = ∑ s ∈ t, A.factors s * B.factors s * s.weight := by
  rw [sum_factors (fun C => finrank ℤ (C.Hom B)) (fun _ _ e => finrank_hom_left e _)
      (fun _ => finrank_pi_hom ..) A,
    Finsupp.sum_of_support_subset _ a _ (by simp)]
  simp [finrank_rep, mul_assoc]

/-- Squared distance in terms of simple factors. -/
lemma simpleDistance (a : A.factors.support ⊆ t) (b : B.factors.support ⊆ t) :
    (finrank ℤ (A.Hom A) : ℤ) + finrank ℤ (B.Hom B) - 2 * finrank ℤ (A.Hom B) =
      ∑ s ∈ t, ((A.factors s : ℤ) - B.factors s)^2 * s.weight := by
  rw [finrank_factors A a, finrank_factors B b, finrank_factors B a]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma finrank_hom_le (A B : AV K) :
    2 * finrank ℤ (A.Hom B) ≤ finrank ℤ (A.Hom A) + finrank ℤ (B.Hom B) := by
  suffices 0 ≤ (finrank ℤ (A.Hom A) : ℤ) + finrank ℤ (B.Hom B) - 2 * finrank ℤ (A.Hom B) by omega
  rw [simpleDistance Finset.subset_union_left Finset.subset_union_right]
  positivity

lemma isogenous_iff_finrank_hom (A B : AV K) :
    A.Isogenous B.toGS ↔
      2 * finrank ℤ (A.Hom B) = finrank ℤ (A.Hom A) + finrank ℤ (B.Hom B) := by
  constructor
  · intro h
    rw [finrank_hom_right A h, finrank_hom_left h B, two_mul]
  · intro h
    refine isogenous_iff_factors.mpr (Finsupp.ext fun s => ?_)
    let t := insert s (A.factors.support ∪ B.factors.support)
    have z : (finrank ℤ (A.Hom A) : ℤ) + finrank ℤ (B.Hom B) - 2 * finrank ℤ (A.Hom B) = 0 := by omega
    rw [simpleDistance (t := t)
      (Finset.subset_union_left.trans (Finset.subset_insert ..))
      (Finset.subset_union_right.trans (Finset.subset_insert ..)),
      Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)] at z
    have v := z s (Finset.mem_insert_self ..)
    have := s.weight_pos
    rw [mul_eq_zero, or_iff_left (by positivity), sq_eq_zero_iff, sub_eq_zero] at v
    exact_mod_cast v

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
