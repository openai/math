module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFactor
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Monodromy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Determinant on monodromy invariants

Let T be a unipotent operator, q nonzero, F T = T^q F.
Suppose the representation is self-dual, with pairing multiplier 1 on T
and q on F. Then D = F on K = ker(T−1) satisfies

  det D ^ 2 = q ^ dim V.

Proof: Euler characteristic of
  0 → K → V → V → K⋆ → 0,
where the maps are inclusion, T−1 and pairing. Use commuting operators
q D, H F, F and q D^(-⋆), where H = 1 + T + ⋯ + T^(q−1).

-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

noncomputable section

set_option autoImplicit false

open Module LinearMap Function

namespace BSD.Common.MonodromyDet

variable {K V U : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup U] [Module K U] [Module.Finite K U]

def geom (T : End K V) (q : ℕ) : End K V :=
  ∑ i ∈ Finset.range q, T^i

lemma det_geom (T : End K V) (h : IsNilpotent (T - 1)) (q : ℕ) :
    LinearMap.det (geom T q) = (q : K) ^ finrank K V := by
  let s := ∑ i ∈ Finset.range q, geom T i
  have c : Commute (T - 1) s :=
    Commute.sum_right _ _ _ (fun _ _ =>
      Commute.sum_right _ _ _ (fun _ _ =>
        ((Commute.refl T).sub_left (Commute.one_left T)).pow_right _))
  have nil : IsNilpotent ((T - 1) * s) := by
    obtain ⟨n,hn⟩ := h
    exact ⟨n, by rw [c.mul_pow,hn,zero_mul]⟩
  have eq : (T - 1) * s = geom T q - q := by
    unfold s
    rw [Finset.mul_sum]
    simp [geom,mul_geom_sum,Finset.sum_sub_distrib]
  rw [eq] at nil
  have e := LinearMap.eval_charpoly (- (geom T q - (q : End K V))) (q : K)
  rw [nil.neg.charpoly_eq_X_pow_finrank,Polynomial.eval_pow, Polynomial.eval_X, map_natCast,
    sub_neg_eq_add, add_sub_cancel] at e
  exact e.symm

omit [Module.Finite K V] in
lemma geom_apply (T : End K V) (q : ℕ) (x : V) (hx : T x = x) :
    geom T q x = (q : K) • x := by
  have pow (n : ℕ) : (T^n) x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,End.mul_apply,hx,ih]
  simp [geom,pow,Nat.cast_smul_eq_nsmul]


private lemma det_four
    {X Y : Type*}
    [AddCommGroup X] [Module K X] [Module.Finite K X]
    [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    {i : U →ₗ[K] V} {n : V →ₗ[K] X} {p : X →ₗ[K] Y}
    {a : End K U} {b : End K V} {c : End K X}
    (hi : Injective i) (hin : Function.Exact i n) (hnp : Function.Exact n p)
    (hp : Surjective p)
    (hab : ∀ x, i (a x) = b (i x)) (hbc : ∀ x, n (b x) = c (n x)) :
    ∃ d : End K Y, (∀ x, p (c x) = d (p x)) ∧
      LinearMap.det a * LinearMap.det c = LinearMap.det b * LinearMap.det d := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let d := p ∘ₗ c ∘ₗ s
  have hd (x) : p (c x) = d (p x) := by
    obtain ⟨y,hy⟩ := (hnp (x - s (p x))).mp (by rw [map_sub, ← LinearMap.comp_apply,hs,id_apply,sub_self])
    change p (c x) = p (c (s (p x)))
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hy, ← hbc, hnp.apply_apply_eq_zero]
  let W := LinearMap.range n
  let f : End K W := c.restrict (fun _ ⟨x,hx⟩ => hx ▸ (show c (n x) ∈ W from ⟨_,hbc x⟩))

  have left : ExactFactor a b f :=
    exactFactor hi (g := n.rangeRestrict)
      (fun x => Subtype.ext_iff.trans (hin x))
      (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩) hab
      (fun x => Subtype.ext (hbc x))
  have right : ExactFactor f c d :=
    exactFactor W.subtype_injective (fun x => (hnp x).trans
      ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩)
      hp (fun _ => rfl) hd
  exact ⟨d,hd, by rw [left.det_eq,right.det_eq,mul_assoc]⟩

variable (T F : End K V) (q : ℕ)

lemma invariant_det
    (hq : (q : K) ≠ 0)
    (hT : IsNilpotent (T - 1)) (hF : LinearMap.det F ≠ 0)
    (comm : F * T = T^q * F)
    (b : V ≃ₗ[K] Dual K V)
    (bT : ∀ x y, b (T x) (T y) = b x y)
    (bF : ∀ x y, b (F x) (F y) = q * b x y)
    (i : U →ₗ[K] V) (inj : Injective i)
    (exactTN : Function.Exact i ((T - 1) : End K V))
    (D : End K U) (square : ∀ x, i (D x) = F (i x)) :
    LinearMap.det D ^ 2 = (q : K) ^ finrank K V := by
  let p : V →ₗ[K] Dual K U := i.dualMap ∘ₗ b.toLinearMap
  have surj : Surjective p := (dualMap_surjective_of_injective inj).comp b.surjective
  let n := T - 1
  have fixed (x) : T (i x) = i x := sub_eq_zero.mp (exactTN.apply_apply_eq_zero x)
  have ker : LinearMap.range n = LinearMap.ker p := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x,rfl⟩
      rw [mem_ker]
      refine LinearMap.ext fun y => ?_
      change b (T x - x) (i y) = 0
      have h := bT x (i y)
      rw [fixed] at h
      rw [map_sub, LinearMap.sub_apply,h,sub_self]
    · have h₁ := n.finrank_range_add_finrank_ker
      have h₂ := p.finrank_range_add_finrank_ker
      rw [show LinearMap.ker n = _ from exactTN.linearMap_ker_eq,
        finrank_range_of_inj inj] at h₁
      rw [LinearMap.range_eq_top.mpr surj, finrank_top, Subspace.dual_finrank_eq] at h₂
      omega
  have enp : Function.Exact n p := fun x => show _ ↔ x ∈ LinearMap.range n from by rw [ker,mem_ker]
  have l (x) : i (((q:K) • D) x) = (geom T q * F) (i x) := by
    rw [LinearMap.smul_apply,map_smul,End.mul_apply, ← square,
      geom_apply _ _ _ (fixed _)]
  have r : n * (geom T q * F) = F * n := by
    rw [← mul_assoc, geom, mul_geom_sum]
    rw [sub_mul, one_mul, ← comm]
    rw [show n = _ from rfl, mul_sub,mul_one]
  obtain ⟨d,hd,det⟩ := det_four inj exactTN enp surj l (DFunLike.congr_fun r)
  have mul : D.dualMap * d = (q:K) • (1 : End K (Dual K U)) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := surj y
    rw [End.mul_apply, ← hd]
    refine LinearMap.ext fun z => ?_
    change b (F x) (i (D z)) = q * b x (i z)
    rw [square,bF]
  have detDual := congrArg LinearMap.det mul
  rw [map_mul,det_dualMap,det_smul,map_one,mul_one, Subspace.dual_finrank_eq] at detDual
  rw [det_smul,map_mul,det_geom _ hT q] at det
  apply mul_right_cancel₀ hF
  apply mul_left_cancel₀ (pow_ne_zero (finrank K U) hq)
  calc
    _ = LinearMap.det D * ((q:K)^finrank K U * LinearMap.det D * LinearMap.det F) := by ring
    _ = _ := by rw [det, ← detDual]; ring

end BSD.Common.MonodromyDet

end
end

/-!
# Potential semistable reduction

After monodromy becomes unipotent, compute the determinant on inertia
invariants. The Weil pairing forces the maximal absolute value for this
determinant, which by our finite-field calculation means absence of
unipotent part in the neutral special fiber.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped RepNotation

namespace BSD.Common.AV.SemistableImpl

open GS LocalAVImpl

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

variable (A : AV F) (ℓ : Nat.Primes)

private lemma norm_one (h : (ℓ.val : LocalRes F) ≠ 0) :
    ‖(ℓ.val : F)‖ = 1 := by
  rw [← map_natCast (IsLocalRing.residue (LocalInt F)), Ne,
    LocalInt.residue_eq_zero] at h
  have e := le_antisymm (LocalInt.norm_le_one (ℓ.val : LocalInt F)) (not_lt.mp h)
  rw [← map_natCast (algebraMap (LocalInt F) F)]
  exact e

private structure InertiaData {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (GalAbs F) V) (τ : GalAbs F) : Prop where
  inertia : τ ∈ localInertia F
  nilpotent : IsNilpotent (ρ τ - 1)
  kernel : LinearMap.ker (ρ τ - 1) = inertiaSpace ρ (localInertia F)
  power : ρ (localFrob F) * ρ τ = (ρ τ)^Nat.card (LocalRes F) * ρ (localFrob F)


private lemma transfer {V W : Type}
    [AddCommGroup V] [Module ℚ_[ℓ] V] [AddCommGroup W] [Module ℚ_[ℓ] W]
    {ρ : Representation ℚ_[ℓ] (GalAbs F) V}
    {σ : Representation ℚ_[ℓ] (GalAbs F) W}
    {τ : GalAbs F} (e : ρ ≃ᵣ σ) (h : InertiaData ℓ ρ τ) : InertiaData ℓ σ τ := by
  let c := e.toLinearEquiv.conjAlgEquiv ℚ_[ℓ]
  have hc (g) : c (ρ g) = σ g := by
    ext y
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
    change e (ρ g (e.toLinearEquiv.symm (e.toLinearEquiv x))) = _
    rw [e.toLinearEquiv.symm_apply_apply]
    exact e.comm g x
  refine ⟨h.inertia,?_,?_,?_⟩
  · simpa only [map_sub,map_one,hc] using h.nilpotent.map c
  · ext y
    obtain ⟨x,rfl : e x = y⟩ := e.toLinearEquiv.surjective y
    rw [← mem_inertia_equiv, ← h.kernel]
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ← e.comm]
    exact e.toLinearEquiv.injective.eq_iff
  · simpa only [map_mul,map_pow,hc] using congrArg c h.power


private lemma criterion [NeZero (ℓ.val : LocalRes F)] (τ : GalAbs F)
    (h : InertiaData ℓ (A.ρV ℓ) τ) : A.special.neutral.IsSemiAV := by
  obtain ⟨b,-,sim⟩ := A.exists_symplectic ℓ
  let r := A.neutralRealization ℓ
  apply isSemiAV_of_det _ ℓ
  rw [← ffArith_ρV,A.dim_special_neutral, ← A.finrank_Vp ℓ]
  refine MonodromyDet.invariant_det _ _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    h.nilpotent ?_ h.power b ?_ ?_ r.map r.injective ?_ _ r.arith
  · exact ((Group.isUnit _).map (LinearMap.det.comp (A.ρV ℓ))).ne_zero
  · intro x y
    rw [sim,cyc_localInertia (norm_one ℓ (NeZero.ne _)) h.inertia,
      Units.val_one,map_one,one_mul]
  · intro x y
    rw [sim,cyc_localFrob (norm_one ℓ (NeZero.ne _)),map_natCast]
  · intro x
    change _ ↔ x ∈ LinearMap.range r.map
    rw [r.range_eq, ← h.kernel,LinearMap.mem_ker]

open scoped LocalNorm BSD.ModuleTop

theorem acquire
    (Ω : Type) [NontriviallyNormedField Ω] [NormedAlgebra F Ω] [IsAlgClosure F Ω] :
    ∃ (E : IntermediateField F Ω) (_ : FiniteDimensional F E) (_ : LocalFld E),
      (A.bc (algebraMap F E)).special.neutral.IsSemiAV := by
  obtain ⟨ℓ,_⟩ := exists_aux_prime (LocalRes F)
  obtain ⟨S,hS,-,h⟩ := potential_monodromy (ℓ := ℓ) (A.VpRep ℓ) (NeZero.ne _)
  obtain ⟨E,_,_,i,hi⟩ := realize_open Ω S hS
  have := residue_ne ℓ (NeZero.ne (ℓ.val : LocalRes F)) E
  obtain ⟨nil,τ,hτ,k,p⟩ := h E i hi.le
  have data := transfer ℓ (A.resVp ℓ i) (τ := τ) ⟨hτ,nil τ hτ,k,p⟩
  exact ⟨E,inferInstance,inferInstance,criterion (A.bc (algebraMap F E)) ℓ τ data⟩

end BSD.Common.AV.SemistableImpl

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
