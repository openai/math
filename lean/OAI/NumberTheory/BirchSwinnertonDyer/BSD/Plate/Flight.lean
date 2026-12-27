module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops

/-! # ℓ-adic transports encoded on a geometric mesh -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct
open ExtQ Mesh Function

namespace ExtQ

variable {k K : Type} [Field k] [Field K] [CharZero k] [CharZero K] (σ : k →+* K)
  {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
  (f : k ⊗[ℚ] V →ₗ[k] k ⊗[ℚ] W)

theorem changeS_injective : Injective (changeS (V := V) σ) := by
  intro p q e
  rw [le_antisymm_iff, ← changeS_le_changeS σ, ← changeS_le_changeS σ q p, e]
  exact ⟨le_rfl,le_rfl⟩

theorem bijective_changeL : Bijective (changeL σ f) ↔ Bijective f := by
  unfold Bijective
  rw [← LinearMap.ker_eq_bot, ← LinearMap.range_eq_top,
    ← changeS_ker, ← changeS_range, ← changeS_bot σ, ← changeS_top σ,
    (changeS_injective σ).eq_iff, (changeS_injective σ).eq_iff,
    LinearMap.ker_eq_bot, LinearMap.range_eq_top]

end ExtQ

namespace Cord

section
variable {R V : Type} [CommRing R] {b : V → R →+* Qbar}
  {X Y Z : Cord (geo b)} {v w : V} {ℓ : Nat.Primes} {g : GalAbs ℚ}

theorem Flight.gal_apply {a} (hx : X.Flight v w ℓ g a) (x) :
    X.fly (.gal ℓ g hx.joins) x = changeL (padArch ℓ) a x :=
  DFunLike.congr_fun hx.gal x

theorem Flight.change {a} (hx : X.Flight v w ℓ g a) (x) :
    X.fly (.gal ℓ g hx.joins) (changeV (padArch ℓ) x) = changeV (padArch ℓ) (a x) := by
  rw [hx.gal_apply, changeL_changeV]

theorem Flight.unique {a a'} (hx : X.Flight v w ℓ g a) (hx' : X.Flight v w ℓ g a') :
    a = a' :=
  changeL_injective _ (hx.gal.symm.trans hx'.gal)

theorem Flight.bijective {a} (hx : X.Flight v w ℓ g a) : Bijective a := by
  rw [← bijective_changeL (padArch ℓ), ← hx.gal, LinearEquiv.coe_coe]
  exact LinearEquiv.bijective _

theorem Flight.comm_iff {a d} (hx : X.Flight v w ℓ g a) (hy : Y.Flight v w ℓ g d)
    {f : X v →ₗ[ℚ] Y v} {j : X w →ₗ[ℚ] Y w} :
    (∀ x, j.baseChange ℂ (X.fly (.gal ℓ g hx.joins) x) =
      Y.fly (.gal ℓ g hx.joins) (f.baseChange ℂ x)) ↔
    ∀ x, j.baseChange _ (a x) = d (f.baseChange _ x) := by
  constructor
  · intro h x
    apply changeV_injective (padArch ℓ)
    rw [changeV_baseChange, ← hx.change, h, ← hy.change, changeV_baseChange]
  · intro h x
    induction x using induction_changeV (padArch ℓ) with
    | changeV => rw [hx.change, ← changeV_baseChange, h, ← hy.change, changeV_baseChange]
    | _ => simp [*]

theorem Hom.flight {f} (hf : X.Hom Y f)
    {a d} (hx : X.Flight v w ℓ g a) (hy : Y.Flight v w ℓ g d) :
    ∀ x, (f w).baseChange _ (a x) = d ((f v).baseChange _ x) :=
  (hx.comm_iff hy).mp (hf.comm _)

theorem Flight.pair_iff {a d c} (hx : X.Flight v w ℓ g a) (hy : Y.Flight v w ℓ g d)
    (hz : Z.Flight v w ℓ g c) {f : X v →ₗ[ℚ] Y v →ₗ[ℚ] Z v}
    {j : X w →ₗ[ℚ] Y w →ₗ[ℚ] Z w} :
    (∀ x y, ext₂ ℂ j (X.fly (.gal ℓ g hx.joins) x) (Y.fly (.gal ℓ g hx.joins) y) =
      Z.fly (.gal ℓ g hx.joins) (ext₂ ℂ f x y)) ↔
    ∀ x y, ext₂ _ j (a x) (d y) = c (ext₂ _ f x y) := by
  constructor
  · intro h x y
    apply changeV_injective (padArch ℓ)
    rw [changeV_ext₂, ← hx.change, ← hy.change, h, ← hz.change, changeV_ext₂]
  · intro h x y
    induction x using induction_changeV (padArch ℓ) with
    | changeV =>
      induction y using induction_changeV (padArch ℓ) with
      | changeV =>
        rw [hx.change, hy.change, ← changeV_ext₂, h, ← hz.change, changeV_ext₂]
      | _ => simp [*]
    | _ => simp [*]

theorem Pair.flight {f} (hf : X.Pair Y Z f)
    {a d c} (hx : X.Flight v w ℓ g a) (hy : Y.Flight v w ℓ g d)
    (hz : Z.Flight v w ℓ g c) :
    ∀ x y, ext₂ _ (f w) (a x) (d y) = c (ext₂ _ (f v) x y) :=
  (hx.pair_iff hy hz).mp (hf.comm _)

theorem Flight.mem_iff {a} (hx : X.Flight v w ℓ g a)
    {p : Submodule ℚ (X v)} {q : Submodule ℚ (X w)} :
    (∀ x, X.fly (.gal ℓ g hx.joins) x ∈ q.baseChange ℂ ↔ x ∈ p.baseChange ℂ) ↔
    ∀ x, a x ∈ q.baseChange ℚ_[ℓ.val] ↔ x ∈ p.baseChange ℚ_[ℓ.val] := by
  rw [show (∀ x, a x ∈ q.baseChange _ ↔ x ∈ p.baseChange _) ↔
    (q.baseChange _).comap a = p.baseChange _ by rw [Submodule.ext_iff]; rfl,
    ← (changeS_injective (padArch ℓ)).eq_iff,
    changeS_comap, changeS_baseChange, changeS_baseChange, ← hx.gal]
  rw [Submodule.ext_iff]
  rfl

theorem Stable.flight {p} (hp : X.Stable p) {a} (hx : X.Flight v w ℓ g a) :
    ∀ x, a x ∈ (p w).baseChange ℚ_[ℓ.val] ↔ x ∈ (p v).baseChange ℚ_[ℓ.val] :=
  hx.mem_iff.mp (hp.mem _)

theorem Flight.retract {d} (hy : Y.Flight v w ℓ g d)
    {f} (hf : X.Hom Y f) (r : Y w →ₗ[ℚ] X w) (hr : r ∘ₗ f w = .id) :
    X.Flight v w ℓ g (r.baseChange _ ∘ₗ d ∘ₗ (f v).baseChange _) where
  joins := hy.joins
  gal := by
    rw [changeL_comp, changeL_comp, ← hy.gal, changeL_baseChange, changeL_baseChange]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, ← hf.comm, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      hr, LinearMap.baseChange_id, LinearMap.id_apply]

theorem Flight.section {a} (hx : X.Flight v w ℓ g a)
    {f} (hf : X.Hom Y f) (s : Y v →ₗ[ℚ] X v) (hs : f v ∘ₗ s = .id) :
    Y.Flight v w ℓ g ((f w).baseChange _ ∘ₗ a ∘ₗ s.baseChange _) where
  joins := hx.joins
  gal := by
    rw [changeL_comp, changeL_comp, ← hx.gal, changeL_baseChange, changeL_baseChange]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, hf.comm, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      hs, LinearMap.baseChange_id, LinearMap.id_apply]

theorem Flight.twist {a} (hx : X.Flight v w ℓ g a) (n : ℤ) :
    (X.twist n).Flight v w ℓ g (Mesh.cycl ℓ g ^ n • a) where
  joins := hx.joins
  gal := by
    rw [changeL_smul, map_zpow₀, ← hx.gal]
    refine LinearMap.ext fun x => ?_
    rw [LinearEquiv.coe_coe, twist_fly, geo_wave_gal]
    rfl

variable (b ℓ g) in
theorem flight_const (A : Type) [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A]
    (hj : Joins b v w g) :
    (Cord.const (geo b) A).Flight v w ℓ g LinearMap.id where
  joins := hj
  gal := (changeL_id _).symm

end

section
variable {X Y Z : Cord meshQ}

theorem Flight.eq {ℓ g a} (hx : X.Flight () () ℓ g a) : X.gal ℓ g = a :=
  hx.chosen.unique hx

theorem Hom.gal {f} (hf : X.HomQ Y f) (hx : X.Honest) (hy : Y.Honest) (ℓ g x) :
    f.baseChange _ (X.gal ℓ g x) = Y.gal ℓ g (f.baseChange _ x) :=
  hf.flight (hx.flight _ _) (hy.flight _ _) x

theorem Pair.gal {f} (hf : X.PairQ Y Z f) (hx : X.Honest) (hy : Y.Honest)
    (hz : Z.Honest) (ℓ g x y) :
    ext₂ _ f (X.gal ℓ g x) (Y.gal ℓ g y) = Z.gal ℓ g (ext₂ _ f x y) :=
  hf.flight (hx.flight _ _) (hy.flight _ _) (hz.flight _ _) x y

end
end Cord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
