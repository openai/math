module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Data
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CompletionLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Surjectivity of the Tate parametrization
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan

open Module Filter Topology
open scoped LocalNorm

variable {p : Nat.Primes}

local notation "k" => ℚ_[p]

open scoped Analytic in
-- An abstract injection of bounded point groups (same dimension)
-- has torsion cokernel, by rationalizing the completed groups.
lemma isogeny {F : Type} [NontriviallyNormedField F] [LocalFld F] [NormedAlgebra k F]
    {G H : GS F} [G.IsSemiAV] [H.IsSemiAV] (he : G.dim = H.dim)
    (f : G.bounded →+ H.bounded) (hf : Function.Injective f) (x : H.bounded) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ y, f y = n • x := by
  let L := (G.completionLog_invertsP p).lift
    ((H.completionLog p).comp (PadicCompletion.map p f))
  have e (y) : L (G.padicLog y) = H.padicLog (f y) := by
    rw [← G.completionLog_of p]
    unfold L
    rw [InvertsP.lift_eq,LinearMap.comp_apply,PadicCompletion.map_of,GS.completionLog_of]
  have hp : ‖(p.val : F)‖ < 1 := by
    rw [← map_natCast (algebraMap k F),norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n,y,hy⟩ := (G.eventually_exists_padicLog p hp z).exists
    have h : H.padicLog (f y) = 0 := by rw [← e,hy,map_nsmul,hz,smul_zero]
    rw [H.padicLog_eq_zero, isOfFinAddOrder_iff_nsmul_eq_zero] at h
    obtain ⟨m,hm,e⟩ := h
    have h : G.padicLog y = 0 := (G.padicLog_eq_zero _).mpr <|
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,hf (by rw [map_nsmul,e,map_zero])⟩
    rw [hy] at h
    rw [← Nat.cast_smul_eq_nsmul k] at h
    exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast NeZero.ne (p.val^n))
  have hr : finrank k G.Lie = finrank k H.Lie := by
    rw [← finrank_mul_finrank k F, ← finrank_mul_finrank k F H.Lie]
    rw [G.finrank_lie,H.finrank_lie,he]
  have := LocalFld.finiteDimensional k F
  have : FiniteDimensional k G.Lie := .trans k F _
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi (H.padicLog x)
  obtain ⟨n,y,hy⟩ := (G.eventually_exists_padicLog p hp z).exists
  have h : H.padicLog (f y - p.val ^ n • x) = 0 := by
    rw [map_sub,← e,hy,map_nsmul,hz,map_nsmul,sub_self]
  rw [H.padicLog_eq_zero, isOfFinAddOrder_iff_nsmul_eq_zero] at h
  obtain ⟨m,hm,hm'⟩ := h
  rw [smul_sub,sub_eq_zero] at hm'
  exact ⟨_,mul_ne_zero hm.ne' (NeZero.ne _),m • y, by rw [map_nsmul,hm',← mul_smul]⟩

variable {E : EC ℚ} (C : E.Capstan p)

local notation "Ω" => AlgebraicClosure ℚ_[p]

open GS
lemma aux (x : E.pts Ω) (F : Type) [NontriviallyNormedField F] [LocalFld F]
    [NormedAlgebra k F] [Algebra F Ω] [IsScalarTower k F Ω] [IsGalois F Ω]
    (normF : ∀ x, ‖algebraMap F Ω x‖ = ‖x‖)
    (hm : ∀ g : Gal(Ω/F), C.χ (g.restrictScalars k) = 1 ∧
      E.map g.toRingHom (Subsingleton.elim ..) x = x) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ u ≠ 0, C.t u = n • x := by
  obtain ⟨y,hy⟩ := E.gal_descend_of_tower x (fun g : Gal(Ω/F) => (hm g).2)
  let G := Gm F
  let H := E.toGS.bc (algebraMap ℚ F)
  have top (a : H.pts F) : a ∈ H.bounded := by rw [H.bounded_eq_top_of_isAV (F := F)]; trivial
  let z : H.bounded := ⟨y,top _⟩
  let i : G.bounded → Ω := fun u => algebraMap F Ω (Additive.toMul u.val).val
  have iz (u) : i u ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero _)
  have ex (u) : ∃ v : H.bounded, E.extend F Ω v.val = C.t (i u) := by
    have q (g : Gal(Ω/F)) :
        E.map (g.restrictScalars k).toRingHom (Subsingleton.elim ..) (C.t (i u)) = C.t (i u) := by
      rw [C.gal _ (iz u),(hm g).1,one_smul]
      exact congrArg _ (g.commutes _)
    obtain ⟨v,hv⟩ := E.gal_descend_of_tower (K := F) (C.t (i u)) q
    exact ⟨⟨v,top _⟩,hv⟩
  choose w hw using ex
  let f : G.bounded →+ H.bounded := AddMonoidHom.mk' w fun u v => by
    ext : 1
    apply E.extend_injective F Ω
    rw [AddSubgroup.coe_add,map_add,hw,hw,hw,← C.mul (iz u) (iz v)]
    exact congrArg _ (map_mul _ _ _)
  have ni (u) : ‖i u‖ = 1 := (normF _).trans ((Gm.mem_bounded_iff _).mp u.prop)
  have hf : Function.Injective f := by
    intro u v hv
    have : i u = i v := C.inj (iz u) (by rw [ni,ni]) (by rw [← hw,← hw,show w u = w v from hv])
    exact Subtype.ext (Units.ext ((algebraMap F Ω).injective this))
  have he : G.dim = H.dim := by
    rw [dim_Gm,dim_bc,E.dim_eq_one]
  obtain ⟨n,hn,u,hu⟩ := isogeny (p := p) he f hf z
  refine ⟨n,hn,i u,iz u,?_⟩
  change w u = _ at hu
  rw [← hw,hu,← hy,← map_nsmul]
  rfl

-- Apply this fact with G = multiplicative group, on the units,
-- over a finite extension splitting χ.
lemma multiple (x : E.pts Ω) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ u ≠ 0, C.t u = n • x := by
  have hχ : ∀ᶠ g : GalAbs k in 𝓝 1, C.χ g = 1 := by
    rw [← map_one C.χ]; exact (C.χ.continuous.tendsto 1).eventually (show ∀ᶠ a in 𝓝 (C.χ 1), a = _ by simp)
  have h : ∀ᶠ g : GalAbs k in 𝓝 1,
      C.χ g = 1 ∧ E.map g.toRingHom (Subsingleton.elim ..) x = x :=
    hχ.and ((E.toGS.bc (algebraMap ℚ k)).gal_eventually_smul x)
  obtain ⟨F,hF,h⟩ := (krullTopology_mem_nhds_one_iff ..).mp h
  have hm (g : Gal(Ω/F)) := h (show g.restrictScalars k ∈ F.fixingSubgroup from
    fun v => g.commutes v)
  exact aux C x F (fun _ => rfl) hm

-- All torsion is in the image, by counting.
lemma tors (n : ℕ) [NeZero n] (x : E.pts Ω) (hx : n • x = 0) :
    ∃ u ≠ 0, C.t u = x := by
  have c : Nat.card (ntors (E.pts Ω) n) = n^2 :=
    (E.card_ntors (algebraMap ℚ Ω) n).trans (by rw [E.dim_eq_one,mul_one])
  have := Nat.finite_of_card_ne_zero (c.trans_ne (NeZero.ne _))
  obtain ⟨_,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  let S := Fin n × rootsOfUnity n Ω
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card S = Nat.card (ntors (E.pts Ω) n) from by
    rw [c,Nat.card_prod,Nat.card_fin,hζ.card_rootsOfUnity,sq])
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq C.q (NeZero.pos n)
  have zne : z ≠ 0 := by rintro rfl; rw [zero_pow (NeZero.ne n)] at hz; exact C.q_ne hz.symm
  let f (a : S) := z ^ a.1.val * a.2.val.val
  have fn (a) : f a ≠ 0 := mul_ne_zero (pow_ne_zero _ zne) (Units.ne_zero _)
  have fq (a) : f a ^ n = C.q ^ (a.1.val : ℤ) := by
    rw [mul_pow,pow_right_comm,hz,show a.2.val.val ^ n = 1 from congrArg Units.val a.2.prop,
      mul_one,zpow_natCast]
  let g (a : S) : ntors (E.pts Ω) n := ⟨C.t (f a), ntors.mem_iff.mpr <| by
    rw [← C.pow (fn a), C.ker (pow_ne_zero _ (fn a))]
    exact ⟨_,fq a⟩⟩
  have hi : Function.Injective g := by
    intro b a h
    obtain ⟨m,hm⟩ := (C.div_iff (fn b) (fn a)).mp (congrArg Subtype.val h)
    have e : (b.1.val : ℤ) - a.1.val = (n:ℤ) * m := by
      apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr C.q_ne) C.small).injective
      beta_reduce
      rw [← norm_zpow,← norm_zpow,zpow_sub₀ C.q_ne, ← fq, ← fq, ← div_pow,hm,
        mul_comm (n:ℤ),zpow_mul,zpow_natCast]
    have hba : b.1 = a.1 := Fin.ext <|
      ((Nat.modEq_iff_dvd.mpr ⟨_,e⟩).eq_of_lt_of_lt a.1.isLt b.1.isLt).symm
    rw [hba,sub_self] at e
    have : m = 0 := (mul_eq_zero.mp e.symm).resolve_left (NeZero.ne _)
    rw [this,zpow_zero,div_eq_one_iff_eq (fn a)] at hm
    unfold f at hm
    rw [hba] at hm
    exact Prod.ext hba (Subtype.ext (Units.ext (mul_left_cancel₀ (pow_ne_zero _ zne) hm)))
  obtain ⟨a,ha⟩ := (Finite.injective_iff_surjective_of_equiv e).mp hi ⟨x,ntors.mem_iff.mpr hx⟩
  exact ⟨_,fn a,congrArg Subtype.val ha⟩

public lemma onto (x : E.pts Ω) : ∃ u ≠ 0, C.t u = x := by
  obtain ⟨n,hn,u,hu,h⟩ := C.multiple x
  have : NeZero n := ⟨hn⟩
  obtain ⟨v,rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (NeZero.pos n)
  have hv : v ≠ 0 := by rintro rfl; exact hu (zero_pow hn)
  obtain ⟨w,hw,e⟩ := C.tors n (x-C.t v) (by rw [smul_sub,← C.pow hv,h,sub_self])
  exact ⟨_,mul_ne_zero hw hv, by rw [C.mul hw hv,e,sub_add_cancel]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan
