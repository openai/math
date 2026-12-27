module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Cartier
public import Mathlib.RingTheory.Valuation.ValuationRing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Finite commutative group schemes in characteristic zero

A short proof by Cartier duality of reducedness, and the description over
an algebraically closed field: functions are all functions on points,
and morphisms detect and realize homomorphisms on points.

Reducedness follows by formal unramifiedness: the perfect Cartier pairing
takes values in a group of roots of unity which are unique over a nilpotent
thickening once given below it.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS
open CategoryTheory

section unramified

variable {k : Type} [Field k] [CharZero k]
    (G : GS k) [G.FiniteFree]

variable {A B : Type} [CommRing A] [CommRing B]

lemma root_unique {x : A} {n : ℕ} (hn : IsUnit (n : A))
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (hx : x ^ n = 1) (hm : Ideal.Quotient.mk I x = 1) : x = 1 := by
  have h : x - 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hm, map_one, sub_self])
  have hk : (n:A) - ∑ i ∈ Finset.range n, x ^ i ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by simp [hm])
  have e := Ideal.mul_mem_mul hk h
  rw [← pow_two, hI, Ideal.mem_bot, sub_mul, geom_sum_mul, hx, sub_self, sub_zero] at e
  exact sub_eq_zero.mp (hn.mul_right_eq_zero.mp e)

lemma pairing_zero (a : k →+* A) (I : Ideal A) (hI : I ^ 2 = ⊥) (x : G.pt a)
    (hx : G.map (Ideal.Quotient.mk I) rfl x = 0) (y : G.cartier.pt a) :
    G.evalPair.app a y x = 0 := by
  have hn : IsUnit (G.finOrder : A) := by
    rw [← map_natCast a]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr G.finOrder_pos.ne')).map _
  apply Additive.toMul.injective
  apply Units.ext
  apply root_unique hn I hI
  · have : G.finOrder • G.evalPair.app a y x = 0 := by
      rw [← map_nsmul, G.point_order, map_zero]
    exact congrArg (fun z => (Additive.toMul z).val) this
  · have e := G.evalPair.naturality (Ideal.Quotient.mk I) rfl y x
    rw [hx,map_zero] at e
    exact congrArg (fun z => (Additive.toMul z).val) e.symm

lemma sq_injective (a : k →+* A) (I : Ideal A) (hI : I ^ 2 = ⊥) :
    Function.Injective (G.map (f := a) (Ideal.Quotient.mk I) rfl) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply (G.perfect_evalPair.flip.represents a).1
  rw [map_zero]
  apply hom_ext
  intro B _ b y
  apply pairing_zero G (b.comp a) (I.map b) (by rw [← Ideal.map_pow,hI, Ideal.map_bot])
    (G.map b rfl x) _ y
  let q := Ideal.Quotient.mk (I.map b)
  let j := Ideal.Quotient.lift I (q.comp b) (fun _ h =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ h))
  have : G.map j rfl (G.map (Ideal.Quotient.mk I) rfl x) = 0 := by rw [hx,map_zero]
  rw [map_map] at this ⊢
  exact this

public theorem formallyUnramified_charZero :
    Algebra.FormallyUnramified k G.Func := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI x y
  obtain ⟨x,rfl⟩ := (G.ptsEquiv B).surjective x
  obtain ⟨y,rfl⟩ := (G.ptsEquiv B).surjective y
  intro e
  apply congrArg
  apply G.sq_injective _ I hI
  apply eval_injective
  rw [eval_map,eval_map]
  exact congrArg AlgHom.toRingHom e

end unramified

variable {k : Type} [Field k] [IsAlgClosed k]

lemma detect_zero {A : Type} [CommRing A] [Algebra k A] [Module.Finite k A] [IsReduced A]
    (x : A) (h : ∀ f : A →ₐ[k] k, f x = 0) : x = 0 := by
  suffices hx : x ∈ nilradical A by exact (mem_nilradical.mp hx).eq_zero
  have := IsArtinianRing.of_finite k A
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  intro I hI
  change I.IsPrime at hI
  have := IsArtinianRing.isMaximal_of_isPrime I
  let := Ideal.Quotient.field I
  let f : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact f.injective ((h (f.comp (Ideal.Quotient.mkₐ k I))).trans (map_zero f).symm)

variable [CharZero k] (G : GS k) [G.FiniteFree]

noncomputable def asPi : G.Func →ₐ[k] (G.pts k → k) :=
  AlgHom.pi (G.ptsEquiv k)

lemma asPi_injective : Function.Injective G.asPi := by
  have := G.formallyUnramified_charZero
  have := Algebra.FormallyUnramified.isReduced_of_field k G.Func
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact detect_zero (k := k) x <| (G.ptsEquiv k).surjective.forall.mpr (congrFun hx)

omit [IsAlgClosed k] [CharZero k] in
lemma rank_pi : Module.finrank k (G.pts k → k) = Nat.card (G.pts k) := by
  have : Finite (G.pts k) := G.pt_finite _
  let := Fintype.ofFinite (G.pts k)
  rw [Module.finrank_pi, Nat.card_eq_fintype_card]

public theorem card_pts_charZero : Nat.card (G.pts k) = G.finOrder := by
  have : Finite (G.pts k) := G.pt_finite _
  apply le_antisymm
  · rw [Nat.card_congr (G.ptsEquiv k)]
    exact card_algHom_le_finrank _ _ _
  · rw [← G.rank_pi]
    exact LinearMap.finrank_le_finrank_of_injective (f := G.asPi.toLinearMap) G.asPi_injective

noncomputable def piEquiv : G.Func ≃ₐ[k] (G.pts k → k) :=
  have : Finite (G.pts k) := G.pt_finite _
  AlgEquiv.ofBijective G.asPi ⟨G.asPi_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := G.asPi.toLinearMap) (G.rank_pi.trans G.card_pts_charZero).symm).mp
        G.asPi_injective⟩

lemma affine_points (X : Sch k) [X.Aff] :
    Function.Bijective (fun u : G.space ⟶ X => u.onPts k) := by
  constructor
  · intro u v e
    apply Sch.pullFun_injective
    ext1 z
    apply G.piEquiv.injective
    funext x
    change G.space.eval x _ = G.space.eval x _
    rw [Sch.eval_pullFun, Sch.eval_pullFun]
    exact congrArg (fun y => X.eval y z) (congrFun e x)
  · intro f
    let a : X.Func →ₐ[k] G.Func :=
      G.piEquiv.symm.toAlgHom.comp (AlgHom.pi (fun x => X.ptsEquiv k (f x)))
    obtain ⟨u,hu⟩ := Sch.pullFun_surjective (X := G.space) a
    refine ⟨u, funext fun x => Sch.eval_injective (RingHom.ext fun z => ?_)⟩
    change X.eval (u.app _ x) z = _
    beta_reduce at hu
    rw [← Sch.eval_pullFun,hu]
    exact congrFun (G.piEquiv.apply_symm_apply (fun y => X.eval (f y) z)) x

/-- Homomorphisms on points lift uniquely. -/
public theorem hom_points_charZero (H : GS k) [H.Aff] :
    Function.Bijective (fun u : G ⟶ H => u.onPts k) := by
  constructor
  · intro u v e
    apply (forgetSpace k).map_injective
    apply (G.affine_points H.space).1
    exact funext fun x => DFunLike.congr_fun e x
  · intro f
    obtain ⟨v,hv⟩ := (G.affine_points H.space).2 f
    let a := (prodFst G G + prodSnd G G).space
    let b := (prodFst H H + prodSnd H H).space
    have e : a ≫ v = Sch.cross v v ≫ b := by
      apply ((G.prod G).affine_points H.space).1
      funext p
      exact (congrFun hv (p.1+p.2)).trans ((f.map_add _ _).trans
        (congrArg₂ (fun x y : H.pts k => x+y) (congrFun hv _).symm (congrFun hv _).symm))
    exact ⟨homOfAdd v (fun c x y => congrArg (fun u => u.app c (x,y)) e),
      AddMonoidHom.ext (congrFun hv)⟩

end BSD.Common.GS

namespace BSD.Common.GS
open CategoryTheory

variable {R : Type} [CommRing R] (G : GS R) [G.FiniteFree]
  {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
  (K : Type) [Field K] [CharZero K] [IsAlgClosed K]

/-- Cartier duality on points. -/
public theorem pairing_charZero (f : R →+* K) :
    Function.Bijective (G.evalPair.app f) := by
  have e : ⇑(G.evalPair.app f) = (fun u : G.bc f ⟶ (Gm R).bc f => u.onPts K) ∘
      G.evalPair.char f := by
    funext x
    exact congrArg (G.evalPair.app f) (G.cartier.map_id x).symm
  exact e ▸ ((G.bc f).hom_points_charZero ((Gm R).bc f)).comp (G.represents_evalPair f)

variable [Algebra V K] [IsFractionRing V K]

omit [CharZero K] [IsAlgClosed K] in
lemma val_points (a : R →+* V) :
    Function.Bijective (G.map (f := a) (algebraMap V K) rfl) :=
  have : AlgebraicGeometry.IsFinite G.scheme.hom := Sch.FiniteFree.isFinite _
  G.map_bijective_valuation _

include K

public theorem cardinal_valuation (a : R →+* V) :
    Nat.card (G.pt a) = G.finOrder := by
  let f := (algebraMap V K).comp a
  exact (Nat.card_congr (Equiv.ofBijective _ (G.val_points K a))).trans
    ((G.bc f).card_pts_charZero.trans (G.finOrder_bc f))

/-- Integral characters, by valuative extension for the Cartier dual. -/
public theorem pairing_valuation (a : R →+* V) :
    Function.Bijective (G.evalPair.app a) := by
  let i := algebraMap V K
  have hx := G.val_points K a
  have hy := G.cartier.val_points K a
  constructor
  · intro y z h
    apply hy.1
    apply (G.pairing_charZero K _).1
    ext1 x
    obtain ⟨x,rfl⟩ := hx.2 x
    rw [Bichar.naturality,Bichar.naturality,h]
  · intro c
    let e := AddEquiv.ofBijective _ hx
    let j := (Gm R).map (f := a) i rfl
    let d := j.comp (c.comp e.symm.toAddMonoidHom)
    obtain ⟨y,hd⟩ := (G.pairing_charZero K _).2 d
    obtain ⟨y,rfl⟩ := hy.2 y
    refine ⟨y, AddMonoidHom.ext fun x => ?_⟩
    apply (Gm R).map_injective_sep (IsFractionRing.injective V K) rfl
    rw [← Bichar.naturality,hd]
    exact congrArg (fun x => j (c x)) (e.symm_apply_apply x)

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
