module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cartier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1GalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTBoundsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard

/-!
# Relative counting by global duality
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.PT

open Nat (Primes)

open Common _root_.CategoryTheory CategoryTheory Function


variable {p : Primes} {S T Q : Finset Primes} {M : CRep ℤ Gℚ}

/-- Unramified outside T, zero on S. -/
@[expose] def silent (M : CRep ℤ Gℚ) (T S : Finset Primes) : Set M.H1 :=
  {c | (∀ q ∉ T, (ratPlace q).inertia ≤ c.ker) ∧
    (∀ q ∈ S, M.restH1 (loc q) c = 0)}

@[expose] def Detect (M : CRep ℤ Gℚ) (T Q : Finset Primes) : Prop :=
  ∀ c ∈ silent M T Q, c = 0

lemma narrower (hu : M.UnramOutside S) :
    silent M (S ∪ Q) Q ⊆ silent M S Q := by
  rintro c ⟨u,z⟩
  refine ⟨fun q hq => ?_,z⟩
  by_cases h : q ∈ Q
  · rintro _ ⟨i,hi,rfl⟩
    suffices i ∈ (M.restH1 (loc q) c).ker by
      rwa [M.ker_restH1] at this
    rw [z q h, CRep.H1.mem_ker]
    exact ⟨hu (ratPlace q) hq ⟨i,hi,rfl⟩,map_zero _⟩
  · exact u q (by simp [hq,h])


private lemma orthogonal {X A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite B]
    (u : A →+ B) (hu : Injective u)
    (v : X → QModZ.Dual B) (hv : Injective v)
    (h : ∀ x a, v x (u a) = 0) :
    Nat.card X * Nat.card A ≤ Nat.card B := by
  have _ := Finite.of_injective u hu
  have e := size_onto _ (QModZ.dual_surjective u hu)
  rw [QModZ.card_dual,QModZ.card_dual,mul_comm] at e
  rw [e]
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
    (fun x => ⟨v x,DFunLike.ext _ _ (h x)⟩) (fun _ _ e => hv (congrArg Subtype.val e)))


abbrev arch := (Ref.canon ℚ).loc (.infinite ratInf)

section
open CRep

private abbrev R : Ref ℚ := Ref.canon ℚ
private abbrev fq (q : Primes) : Place ℚ := .finite (ratPlace q)

variable (A : CRep ℤ (GalS ℚ T))

private lemma pullback [T2Space M] (e : A.absGal ≅ M) (x : silent M T S) :
    ∃ y : A.H 1, A.inflateH1 e (A.h1Equiv y) = x.val ∧
      ∀ q ∈ S, A.locH1 R (fq q) (A.h1Equiv y) = 0 := by
  obtain ⟨z,hz⟩ := (A.mem_range_inflateH1 e x.val).mpr (fun v => x.property.1 v.p)
  obtain ⟨y,rfl⟩ := A.h1Equiv.surjective z
  refine ⟨y,hz,fun q hq => ?_⟩
  apply (h1Congr (A.inflateLocIso e R (fq q))).injective
  rw [map_zero, ← A.inflateH1_loc, hz]
  exact x.property.2 q hq

lemma finite [T2Space M] [DiscreteTopology M] (hu : M.UnramOutside T)
    (ha : Admissible T M) : Finite (silent M T S) := by
  let A := M.descend hu
  have _ := A.finite_H_global ha 1
  choose f h using fun x : silent M T S => pullback A (Iso.refl M) x
  exact Finite.of_injective f (fun x y e => Subtype.ext (by rw [← (h x).1,← (h y).1,e]))


variable (det : Detect A.absGal T Q) (qt : Q ⊆ T)

include det

private lemma zero_if (x : A.H 1) (hx : ∀ q ∈ Q, A.locAtH R (fq q) 1 x = 0) : x = 0 := by
  apply A.h1Equiv.injective
  let e := Iso.refl A.absGal
  apply A.inflateH1_injective e
  rw [map_zero,map_zero]
  refine det _ ⟨fun q hq => A.inertia_le_inflateH1_ker e _ (ratPlace q) hq, fun q hq => ?_⟩
  change A.absGal.restH1 (R.loc (fq q)) _ = 0
  have hz : A.locH1 R (fq q) (A.h1Equiv x) = 0 :=
    (h1Equiv_rest (GalS.loc T R (fq q)) x).symm.trans
      ((congrArg _ (hx q hq)).trans (map_zero _))
  rw [A.inflateH1_loc, hz, map_zero]

include qt in
private lemma onto_compact : Surjective (A.toCompact R 0) := by
  intro x
  apply ((A.loc_exact₁ R 0).ex x).mp
  apply zero_if A det
  have h : A.locH R 1 (A.fromCompact R 1 x) = 0 :=
    ((A.loc_exact₂ R 1).ex _).mpr ⟨x,rfl⟩
  intro q hq
  have hp := A.localHEquiv_locH R 1 (A.fromCompact R 1 x) (SPlace.rat q (qt hq))
  rw [h,map_zero] at hp
  exact hp.symm

omit det

variable (st : S ⊆ T)

private abbrev tuple := ∀ q : S, (A.loc R (fq q)).H 1


include st

private def ins : tuple (S:=S) A →+ A.localH R 1 where
  toFun x := ∑ q : S, A.localIncl R (SPlace.rat q (st q.prop)) 1 (x q)
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

omit st in
private lemma rat_ne {q q' : Primes} {hq : q ∈ T} {hq' : q' ∈ T} (h : q ≠ q') :
    SPlace.rat q hq ≠ SPlace.rat q' hq' := by
  intro e
  have ee : (some (⟨q,hq⟩ : T)) = some ⟨q',hq'⟩ :=
    congrArg (SPlace.ratEquiv T).symm e
  exact h (congrArg Subtype.val (Option.some.inj ee))

private lemma other (x : tuple A) (q : Primes) (hq : q ∈ T) (h : q ∉ S) :
    A.localProj R (SPlace.rat q hq) 1 (ins A st x) = 0 := by
  simp only [ins,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum]
  exact Finset.sum_eq_zero fun i _ => ConcreteCategory.congr_hom
    (A.localIncl_proj_ne R (rat_ne (ne_of_mem_of_not_mem i.prop h)) 1) _

private lemma here (x : tuple A) (q : S) :
    A.localProj R (SPlace.rat q (st q.prop)) 1 (ins A st x) = x q := by
  simp only [ins,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · exact ConcreteCategory.congr_hom (A.localIncl_proj ..) _
  · exact fun i _ h => ConcreteCategory.congr_hom
      (A.localIncl_proj_ne R (rat_ne (mt Subtype.ext h)) 1) _


private abbrev push : tuple (S:=S) A →+ A.Hc R 2 :=
  (A.toCompact R 1).hom.toAddMonoidHom.comp (ins A st)

include det qt in
private lemma inj (ds : Disjoint S Q) : Injective (push A st) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,hy⟩ := ((A.loc_exact₃ R 1).ex _).mp hx
  have hz : y = 0 := by
    apply zero_if A det
    intro q hq
    have e := A.localHEquiv_locH R 1 y (SPlace.rat q (qt hq))
    rw [hy] at e
    exact e.symm.trans (other A st x q _ (Finset.disjoint_right.mp ds hq))
  rw [hz,map_zero] at hy
  ext q
  rw [← here A st x q, ← hy, map_zero]
  rfl

omit st

open SecondDuality
variable [Finite A] [DiscreteTopology A] {n : ℕ} (hn : SupportedOn T n)

private abbrev CAD : CRep ℤ (GalS ℚ T) := A.cartier (muS ℚ n hn)

include st in
private lemma pair_zero (c : (CAD A hn).H 1)
    (h : ∀ q ∈ S, (CAD A hn).locH1 R (fq q) ((CAD A hn).h1Equiv c) = 0)
    (x : tuple A) :
    test A R hn c (push A st x) = 0 := by
  obtain ⟨z,rfl⟩ := cls1_surj A hn c
  simp only [h1Equiv_cls1] at h
  rw [test_cls1]
  have : CocycleExt.δ R z (push A st x) = 0 := by
    change (A.toCompact R 1 ≫ CocycleExt.δ R z)
      (∑ q : S, A.localIncl R (SPlace.rat q (st q.prop)) 1 (x q)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun q _ => ConcreteCategory.congr_hom
      (CocycleExt.δ_local R z (SPlace.rat q (st q.prop)) (h q q.prop)) _
  rw [this,map_zero]


variable (k : KilledBy n A) {N : CRep ℤ Gℚ}

include k det qt st in
private lemma bound [T2Space N] (e : (CAD A hn).absGal ≅ N) (ds : Disjoint S Q) :
    Nat.card (silent N T S) * Nat.card (tuple (S:=S) A) ≤
      Nat.card (A.localH R 0) * Nat.card N.invariants := by
  have _ := A.finite_Hc R (k.admissible hn) 2
  trans Nat.card (A.Hc R 2)
  · choose f hf using fun x : silent N T S => pullback (CAD A hn) e x
    have hi : Injective f := fun x y h => Subtype.ext (by rw [← (hf x).1, ← (hf y).1,h])
    exact orthogonal _ (inj A det qt st ds) _
      ((injective_test A R hn k).comp hi)
      (fun x => pair_zero A st hn _ (hf x).2)
  rw [← A.euler_compact R (k.admissible hn), PTBoundsImpl.global_three A R hn k,
    Nat.card_congr (CAD A hn).h0Equiv.toEquiv,
    Nat.card_congr ((CAD A hn).inflateInv e).toEquiv]
  have _ := A.finite_localH R 0
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective _ (onto_compact A det qt))

omit [Finite A] [DiscreteTopology A]

private lemma tuple_card :
    Nat.card (tuple (S:=S) A) =
      ∏ q ∈ S, Nat.card (A.absGal.res (loc q)).H1 := by
  rw [tuple,Nat.card_pi, ← Finset.prod_attach S]
  exact Finset.prod_congr rfl (fun (q : S) _ => Nat.card_congr (A.loc R (fq q)).h1Equiv.toEquiv)


private lemma arch_card :
    Nat.card (A.localH R 0) = Nat.card (A.absGal.res arch).invariants *
      ∏ q ∈ T, Nat.card (A.absGal.res (loc q)).invariants := by
  let := Fintype.ofFinite (SPlace ℚ T)
  rw [Nat.card_congr (A.localHEquiv R 0).toEquiv, Nat.card_pi,
    ← Equiv.prod_comp (SPlace.ratEquiv T), Fintype.prod_option, ← Finset.prod_attach T]
  exact congrArg₂ (· * ·) (Nat.card_congr (A.loc R (SPlace.arch T)).h0Equiv.toEquiv)
    (Finset.prod_congr rfl (fun (q : T) _ => Nat.card_congr (A.loc R (fq q)).h0Equiv.toEquiv))

end

/-- A global bound from detection on the dual, in complementary conditions. -/
theorem global [Finite M] [DiscreteTopology M] {n : ℕ} [NeZero n] (hn : SupportedOn T n)
    (hu : M.UnramOutside T) (k : KilledBy n M)
    (st : S ⊆ T) (qt : Q ⊆ T) (ds : Disjoint S Q) (det : Detect M T Q)
    {N : CRep ℤ Gℚ} [T2Space N] (e : M.cartier (muRep ℚ n) ≅ N) :
    Nat.card (silent N T S) * (∏ q ∈ S, Nat.card (M.res (loc q)).H1) ≤
      Nat.card (M.res arch).invariants * (∏ q ∈ T, Nat.card (M.res (loc q)).invariants) *
        Nat.card N.invariants := by
  have h := bound (M.descend hu) det qt st hn k e ds
  rw [tuple_card,arch_card] at h
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.PT
