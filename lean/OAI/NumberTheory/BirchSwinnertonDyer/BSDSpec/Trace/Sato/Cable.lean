module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Component
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Common

/-!
# Wrapping endomorphisms as even tensors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD _root_.Matrix Matrix Filter Module Common Abelian
open scoped Kronecker Topology

abbrev qq := (Rat.castHom ℂ).fieldRange

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]
  {V : Stack (Galois K) n} {ok : (standard K).V → Prop}
  {P : Matrix n n ℤ} {r : Rotor n} (s : Stow V ok P r)

def Ra (r : Rotor n) {d : ℕ} (y : Ix n (2*d) → ℂ) : Prop :=
  ∀ z, (mpow _ (r z))ᵀ *ᵥ y = y

def Adrift (V : Stack (Galois K) n) {d : ℕ} (c : View) (y : Ix n (2*d) → ℂ) : Prop :=
  ∀ᶠ g in 𝓝 1, (mpow _ (V c g).val)ᵀ *ᵥ y = cyclo K c.ℓ g ^ d • y

abbrev net (P : Matrix n n ℤ) (k : ℕ) := (mpow k P).castInt ℂ

omit [Fintype n] [DecidableEq n] in
theorem net_eq (k : ℕ) : net P k = mpow k (P.castInt ℂ) :=
  (mpow_map k P (Int.castRingHom ℂ)).symm

omit [DecidableEq n] in
theorem net_scale {R : Matrix n n ℂ} {z : ℂ}
    (h : Rᵀ * P.castInt ℂ * R = z • P.castInt ℂ) (k : ℕ) :
    (mpow k R)ᵀ * net P k * mpow k R = z ^ k • net P k := by
  rw [net_eq, ← mpow_smul, ← h, mpow_mul, mpow_mul]; rfl

namespace Stow

open P6.Higher
include s

theorem formUnit : IsUnit (P.castInt ℂ) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr s.fan.det_ne)

theorem netUnit (k : ℕ) : IsUnit (net P k) := by
  rw [net_eq]
  exact (mpowGL k s.formUnit.unit).isUnit

theorem ej : Filter.map s.j (𝓝 1) = 𝓝 1 := by
  simpa using s.openMap.map_nhds_eq (s.cont.continuousAt (x := 1))

theorem pairing (z : Circle) :
    (r z)ᵀ * P.castInt ℂ * r z = (1 : ℂ) • P.castInt ℂ := by
  have t : TateLocal s.j (kron (V little) (V little)) 1 (roll (P.castInt ℂ)) :=
    .of_forall fun g => by rw [val_kron, roll_mul, s.fan.scale, ← s.cyc, zpow_one]; rfl
  have h := (s.cloak.tensor s.cloak).turn s.ej rfl t z
  rw [roll_mul] at h
  rw [one_smul]
  exact Matrix.ext fun i j => congrFun h (i, j)

theorem rotatesUnit (z : Circle) : IsUnit (r z) :=
  isUnit_of_mul_isUnit_right (show IsUnit ((r z)ᵀ * P.castInt ℂ * r z) by
    rw [s.pairing, one_smul]; exact s.formUnit)

structure Wrapping (V : Stack (Galois K) n) (r : Rotor n) (d : ℕ) where
  wire : Loom n d ≃ₗ[ℂ] (Ix n (2*d) → ℂ)
  ra (t) : Ra r (wire t) ↔ Rotates r t
  adrift (c t) : Adrift V c (wire t) ↔ ∀ᶠ g in 𝓝 1, sends (V c g) t t
  rat (t) (ht : Whole t) (i) : wire t i ∈ qq
  map (t) (f : ℂ →ₗ[ℚ] ℂ) : wire (t.map f) = f ∘ wire t

theorem wrapping (d : ℕ) : Nonempty (Wrapping V r d) := by
  let a : Fin d ⊕ Fin d ≃ Fin (2*d) :=
    finSumFinEquiv.trans (finCongr (two_mul d).symm)
  let e := (a.symm.arrowCongr (Equiv.refl n)).trans (Equiv.sumArrowEquivProdArrow ..)
  let u := (s.netUnit d).unit
  let wire : Loom n d ≃ₗ[ℂ] (Ix n (2*d) → ℂ) := {
    toFun t i := roll (u.val * t) (e i)
    map_add' _ _ := by rw [mul_add]; rfl
    map_smul' _ _ := by rw [Matrix.mul_smul]; rfl
    invFun y := u⁻¹.val * of (fun i k => y (e.symm (i, k)))
    right_inv y := by ext; simp [roll]
    left_inv t := by
      simp only [Equiv.apply_symm_apply]
      change u⁻¹.val * (u.val * t) = _
      simp }
  have val t i : wire t i = roll (net P d * t) (e i) := rfl
  have test t R z (h : Rᵀ * P.castInt ℂ * R = z • P.castInt ℂ) (ur : IsUnit R) :
      (mpow _ R)ᵀ *ᵥ wire t = (z : ℂ)^d • wire t ↔ mpow d R * t = t * mpow d R := by
    have entry i k :
        mpow (2 * d) R i k = (mpow d R ⊗ₖ mpow d R) (e i) (e k) := by
      rw [mpow_apply, ← a.prod_comp, Fintype.prod_sum_type]
      rfl
    rw [← roll_simil (mpow d R) _ (s.netUnit d) (mpowGL d ur.unit).isUnit (net_scale h d)]
    conv_rhs =>
      rw [funext_iff, ← e.forall_congr_right]
      ext i
      lhs; rw [mulVec, dotProduct, ← e.sum_comp]
    simp only [transpose_apply, ← entry, Pi.smul_apply, ← val]
    exact funext_iff
  refine ⟨⟨wire, fun t => forall_congr' fun z => ?_, fun c t => ?_, ?_, ?_⟩⟩
  · simpa using test t _ _ (s.pairing z) (s.rotatesUnit z)
  · exact eventually_congr (.of_forall fun g => test t _ _ (s.fan.scale c g) (V c g).isUnit)
  · rintro _ ⟨t, rfl⟩ i
    rw [val, net, ← castInt_mul]
    exact qq.intCast_mem _
  · intro t f
    ext
    simp [val, roll, net, mul_apply, ← zsmul_eq_mul]

variable {d : ℕ}

private theorem cross {R : Matrix n n ℂ} {z : ℂ}
    (h : Rᵀ * P.castInt ℂ * R = z • P.castInt ℂ) (ur : IsUnit R) (hz : z ≠ 0) (x) :
    (mpow _ R)ᵀ *ᵥ (net P (2*d) *ᵥ x) = z ^ d • (net P (2*d) *ᵥ x) ↔
      mpow (2*d) R *ᵥ x = z ^ d • x := by
  have u : IsUnit ((mpow (2*d) R)ᵀ * net P (2*d)) :=
    ((isUnit_transpose _).mpr (mpowGL (2*d) ur.unit).isUnit).mul (s.netUnit (2*d))
  rw [← (mulVec_injective_of_isUnit u).eq_iff (a := mpow (2*d) R *ᵥ x)]
  rw [mulVec_mulVec, mulVec_mulVec, net_scale h, mulVec_smul, smul_mulVec,
    show z ^ (2*d) = z ^ d * z ^ d by rw [two_mul, pow_add], ← smul_smul]
  exact eq_comm.trans (smul_right_injective _ (pow_ne_zero d hz)).eq_iff.symm

theorem ra_net (x) :
    Ra r (net P (2*d) *ᵥ x) ↔ ∀ z, mpow _ (r z) *ᵥ x = x := by
  refine forall_congr' fun z => ?_
  simpa using s.cross (s.pairing z) (s.rotatesUnit z) one_ne_zero x

theorem adrift_net (c x) :
    Adrift V c (net P (2*d) *ᵥ x) ↔
      ∀ᶠ g in 𝓝 1, mpow _ (V c g).val *ᵥ x = cyclo K c.ℓ g ^ d • x :=
  eventually_congr (.of_forall fun g => s.cross (s.fan.scale c g) (V c g).isUnit
    ((Group.isUnit g).map (cyclo K c.ℓ)).ne_zero x)

end Stow

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
