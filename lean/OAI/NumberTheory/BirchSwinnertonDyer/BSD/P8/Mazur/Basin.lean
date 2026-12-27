module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Smooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Levels

/-!
A logarithmic lattice in the cyclotomic sky. Character/lattice duality,
even in the infinite-dimensional sky.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
open Common QModZ

section Scalar
variable {p : ℕ} [Fact p.Prime]

private theorem scalar_exists (h : ℚ_[p] →+ QModZ) (r : ℚ_[p]) (hr : r ≠ 0)
    (hz : ∀ x : ℤ_[p], h (x*r) = 0) :
    ∃ y, ∀ c, ofPadic (c*y) = h c := by
  have hp : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  obtain ⟨z,hz'⟩ := exists_padicStep (p := p) (fun n => h (r / p^n))
    (by simpa using hz 1)
    (fun n => by rw [← map_nsmul, nsmul_eq_mul, pow_succ]; congr 1; field_simp)
  refine ⟨(z : ℚ_[p]) / r, fun c => ?_⟩
  -- c = i/p^n *r mod Zr
  have tends := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p]))
    Padic.norm_p_lt_one).const_mul ‖c/r‖
  rw [mul_zero] at tends
  obtain ⟨n,hn⟩ := (tends.eventually (ge_mem_nhds one_pos)).exists
  let a : ℤ_[p] := ⟨c/r * p^n, by rw [norm_mul, norm_pow]; exact hn⟩
  let i := a.appr n
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  have hx' : c = x*r + i • (r/p^n) := by
    have H := congrArg (fun b : ℤ_[p] => (b : ℚ_[p])) hx
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at H
    change c / r * p^n - i = _ at H
    rw [nsmul_eq_mul]
    field_simp at H ⊢
    linear_combination H
  rw [hx', add_mul, smul_mul_assoc, map_add, map_nsmul, map_add, map_nsmul, hz,
    show x*r*((z : ℚ_[p])/r) = ((x*z : ℤ_[p]) : ℚ_[p]) by rw [PadicInt.coe_mul]; field_simp,
    (ofPadic_eq_zero _).mpr (PadicInt.norm_le_one _),
    show r/p^n*((z : ℚ_[p])/r) = z/p^n by field_simp, ofPadic_step, hz']

theorem eq_ofPadic {x y : ℚ_[p]} (h : ∀ c, ofPadic (c*x) = ofPadic (c*y)) : x = y := by
  by_contra e
  have h' := (ofPadic_eq_iff ..).mp (h ((p : ℚ_[p])⁻¹ / (x-y)))
  rw [← mul_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr e), norm_inv] at h'
  exact not_le.mpr ((one_lt_inv₀ (norm_pos_iff.mpr (NeZero.ne _))).mpr Padic.norm_p_lt_one) h'

private theorem vector_exists {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (h : V →+ QModZ)
    (hz : ∀ v, ∃ r : ℚ_[p], r ≠ 0 ∧ ∀ c : ℤ_[p], h ((c*r) • v) = 0) :
    ∃ f : V →ₗ[ℚ_[p]] ℚ_[p], ∀ v, ofPadic (f v) = h v := by
  have (v : V) : ∃ x : ℚ_[p], ∀ c : ℚ_[p], ofPadic (c*x) = h (c • v) :=
    let ⟨r,hr,hv⟩ := hz v
    scalar_exists (h.comp (smulAddHom ℚ_[p] V |>.flip v)) r hr hv
  choose x hx using this
  exact ⟨{ toFun := x
           map_add' := fun u v => eq_ofPadic fun c => by simp [mul_add,hx,smul_add]
           map_smul' := fun d v => eq_ofPadic fun c => by simp [← mul_assoc,hx,mul_smul] },
    fun v => by simpa using hx v 1⟩

end Scalar

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)

variable {p : Primes} (L : Submodule (Z p) (Sky p))
  (full : ∀ x, ∃ r : ℕ, p.val^r • x ∈ L)
  (stable : ∀ a x, x ∈ L → spin p a x ∈ L)

include full in
private theorem scalar_lc (x : Sky p ⧸ L) :
    IsLocallyConstant fun r : Z p => r • x := by
  obtain ⟨y,rfl⟩ := L.mkQ_surjective x
  obtain ⟨r,h⟩ := full y
  have he : (p.val : Z p)^r • L.mkQ y = 0 := by
    rw [← map_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact (Submodule.Quotient.mk_eq_zero L).mpr h
  rw [IsLocallyConstant.iff_exists_open]
  intro t
  refine ⟨{a | PadicInt.toZModPow r a = PadicInt.toZModPow r t}, ?_, rfl, ?_⟩
  · simp_rw [← padicStep_eq_iff r]
    exact (padicStep_lc r) {_}
  · intro a ha
    have h' : a-t ∈ RingHom.ker (PadicInt.toZModPow r) :=
      RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr ha)
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h'
    obtain ⟨b,hb⟩ := h'
    rw [← sub_eq_zero, ← sub_smul,hb,mul_comm,mul_smul,he,smul_zero]

include full stable in
private theorem path_exists :
    ∃ (_m : Module (Λ p) (Sky p ⧸ L)) (s : Winds p (Sky p ⧸ L)), Fine s ∧
      ∀ a x, L.mkQ (spin p a x) = s a (L.mkQ x) := by
  let f (a) : Module.End (Z p) (Sky p ⧸ L) :=
    L.mapQ L ((spin p a).toLinearMap.restrictScalars (Z p)) (fun _ hx => stable _ _ hx)
  have hf (a x) : f a (L.mkQ x) = L.mkQ (spin p a x) := rfl
  let s : A p →* Module.End (Z p) (Sky p ⧸ L) := {
    toFun := f
    map_one' := LinearMap.ext fun y => by
      obtain ⟨x,rfl⟩ := L.mkQ_surjective y
      rw [hf,map_one]
      rfl
    map_mul' := fun a b => LinearMap.ext fun y => by
      obtain ⟨x,rfl⟩ := L.mkQ_surjective y
      rw [hf,map_mul]
      rfl }
  have calm : Calm s := by
    refine ⟨scalar_lc L full, ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := L.mkQ_surjective y
    obtain ⟨n,hn⟩ := level_exists x
    exact ⟨n,fun _ _ h => congrArg L.mkQ (spin_eq h hn)⟩
  obtain ⟨m,t,ht,he,_⟩ := calm.build
  exact ⟨m,t,ht,fun a x => (he a (L.mkQ x)).symm⟩

theorem form_ext {f g : Forms p} (h : ∀ x, ofPadic (f x) = ofPadic (g x)) : f = g :=
  LinearMap.ext fun x => eq_ofPadic fun c => by simpa using h (c • x)

include full in
private theorem read_exists :
    ∃ r : CharacterModule (Sky p ⧸ L) →+ Forms p, ∀ ℓ x,
      ofPadic (r ℓ x) = ℓ (L.mkQ x) := by
  have (ℓ : CharacterModule (Sky p ⧸ L)) :
      ∃ f : Forms p, ∀ x, ofPadic (f x) = ℓ (L.mkQ x) := by
    refine vector_exists ((show _ →+ QModZ from ℓ).comp L.mkQ.toAddMonoidHom) ?_
    intro x
    obtain ⟨n,h⟩ := full x
    refine ⟨(p.val^n : ℕ), Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero), fun c => ?_⟩
    rw [mul_smul, Nat.cast_smul_eq_nsmul,
      show (c : K p) = algebraMap (Z p) (K p) c from rfl, algebraMap_smul]
    change ℓ (L.mkQ _) = _
    rw [map_smul, show L.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero L).mpr h, smul_zero,map_zero]
  choose f hf using this
  exact ⟨{ toFun := f
           map_zero' := form_ext fun x => by simp [hf,char_zero]
           map_add' := fun _ _ => form_ext fun _ => by simp [hf,char_add] }, hf⟩

include full stable in
theorem basin_exists : ∃ t : Basin p, t.floor = L := by
  obtain ⟨m,s,hs,sp⟩ := path_exists L full stable
  obtain ⟨r,hr⟩ := read_exists L full
  refine ⟨{ floor := L
            full := full
            Xi := Sky p ⧸ L
            ask := L.mkQ.toAddMonoidHom
            surj := L.mkQ_surjective
            ask_zero := fun _ => Submodule.Quotient.mk_eq_zero L
            path := s
            fine := hs
            ask_spin := sp
            read := r
            read_val := hr
            read_onto := ?_
            read_dual := ?_ }, rfl⟩
  · intro f hf
    let ℓ : CharacterModule (Sky p ⧸ L) := QuotientAddGroup.lift L.toAddSubgroup
      (ofPadic.comp f.toAddMonoidHom) (fun x hx => (ofPadic_zero _).mpr (hf x hx))
    exact ⟨ℓ,form_ext (fun x => hr ℓ x)⟩
  · intro a ℓ
    have h : r (dualWinds s a ℓ) = (r ℓ).comp (spin p a).toLinearMap :=
      form_ext (fun x => by rw [hr, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        hr, sp, dualWinds_apply])
    intro x; rw [h]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
