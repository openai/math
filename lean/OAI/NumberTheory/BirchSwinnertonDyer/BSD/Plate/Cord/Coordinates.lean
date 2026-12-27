module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Notes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Pathed

/-!
# Expressing chip columns in symbol coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open ExtQ
open scoped TensorProduct ComplexConjugate

open scoped _root_.Matrix

variable (V : Cord meshQ) (A : P4.Coeff)

/-- Identification in cycle coordinates. -/
structure Coordinates where
  coord : V.space ≃ₗ[ℚ] (A.ι → ℚ)
  equivariant (ℓ : Nat.Primes) (g : GalAbs ℚ) (x : ℚ_[ℓ.val] ⊗[ℚ] V.space) :
    BC.col ℚ _ _ (coord.toLinearMap.baseChange _ (V.gal ℓ g x)) =
      A.actQ ℓ g *ᵥ BC.col ℚ _ _ (coord.toLinearMap.baseChange _ x)

variable {V A}

namespace Coordinates
variable (f : Coordinates V A)
variable (K : Type) [Field K] [CharZero K]

@[no_expose] def send : K ⊗[ℚ] V.space ≃ₗ[K] (A.ι → K) :=
  f.coord.baseChange ℚ K _ _ ≪≫ₗ BC.col _ _ _

variable {K}

theorem send_def (x : K ⊗[ℚ] V.space) :
    f.send K x = BC.col ℚ K _ (f.coord.toLinearMap.baseChange _ x) := by rfl

theorem send_apply (x : K ⊗[ℚ] V.space) (i : A.ι) :
    f.send K x i = BC.row (LinearMap.proj i ∘ₗ f.coord.toLinearMap) x := by
  rw [send_def, BC.col_apply, BC.row_comp]

@[simp] theorem send_emb (x : V.space) (i : A.ι) :
    f.send K (emb _ x) i = (f.coord x i : K) := by rw [send_apply, row_emb]; rfl

theorem send_gal (ℓ : Nat.Primes) (g : GalAbs ℚ) (x) :
    f.send _ (V.gal ℓ g x) = A.actQ ℓ g *ᵥ f.send _ x := f.equivariant ℓ g x

theorem send_imag (x) (i : A.ι) :
    f.send ℂ (imag x) i = ((f.send ℂ x i).im : ℂ) := by simp [send_apply, row_imag]

theorem send_change {K' : Type} [Field K'] [CharZero K'] (σ : K →+* K') (x) :
    f.send _ (changeV σ x) = σ ∘ f.send _ x := by
  ext i; simp only [Function.comp_apply, send_apply, row_changeV]

theorem send_bar (x) : f.send ℂ (changeV conj x) = star (f.send ℂ x) := f.send_change _ _

theorem send_real (hv : V.Honest) (x) :
    f.send ℂ (V.real.baseChange ℂ x) = A.conj.castInt ℂ *ᵥ f.send ℂ x := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  induction x using induction_changeV (padArch ℓ) with
  | changeV x =>
    rw [← changeV_baseChange, hv.real.gal, send_change, send_change, send_gal, A.actQ_conj]
    have h : (A.conj.castInt _).map (padArch ℓ) = A.conj.castInt ℂ := by ext; simp
    funext i; rw [Function.comp_apply, RingHom.map_mulVec, h]
  | add x y hx hy => simp [Matrix.mulVec_add, hx, hy]
  | smul a x hx => simp [Matrix.mulVec_smul, hx]

def mark : V.Letter →ₗ[ℚ] P4.Symbol A where
  toFun c := ⟨f.send _ c.arch, fun ℓ g => f.send _ (c.z ℓ g)⟩
  map_add' x y := by
    apply P4.Symbol.ext
    · exact map_add _ _ _
    · funext ℓ g; exact map_add _ _ _
  map_smul' q x := by
    apply P4.Symbol.ext
    · exact map_rat_smul _ _ _
    · funext ℓ g; exact map_rat_smul _ _ _

theorem mark_arch (x) : (f.mark x).arch = f.send _ x.arch := rfl
theorem mark_z (x ℓ g) : (f.mark x).z ℓ g = f.send _ (x.z ℓ g) := rfl

theorem mark_injective : Function.Injective f.mark := by
  intro x y h
  refine Letter.ext ?_ ?_
  · apply (f.send ℂ).injective
    rw [← mark_arch, ← mark_arch, h]
  · funext ℓ g
    apply (f.send _).injective
    rw [← mark_z, ← mark_z, h]

theorem mark_loop (x : V.space) : f.mark (Letter.loop _ x) = P4.Symbol.loop A (f.coord x) := by
  apply P4.Symbol.ext
  · rw [mark_arch, Letter.arch_loop]
    exact funext fun i => send_emb ..
  · funext ℓ g
    rw [mark_z, Letter.z_loop, map_sub, send_gal, P4.Symbol.z_loop]
    have h : f.send ℚ_[ℓ.val] (emb _ x) = fun i => (f.coord x i : ℚ_[ℓ.val]) :=
      funext fun i => send_emb ..
    rw [h]

theorem arch_real (hv : V.Honest) (x) (hx : V.real.baseChange ℂ x = changeV conj x) :
    A.conj.castInt ℂ *ᵥ f.send ℂ x = star (f.send ℂ x) := by
  rw [← send_real f hv, hx, send_bar]

theorem backed (C : V.Chip) (hp : P6.PathMark.Pathed C.U C.p) :
    (f.mark C.col).Backed := by
  let r := f.coord.toLinearMap ∘ₗ C.clip
  have hr {K : Type} [Field K] [CharZero K] (x) :
      BC.col ℚ K _ (r.baseChange _ x) = f.send K (C.clip.baseChange K x) := by
    rw [send_def]
    simp [r, LinearMap.baseChange_comp]
  apply hp.backed _ r (f.arch_real C.neg.toHonest _ C.good.real)
  · intro ℓ; rw [mark_z, C.z_conj, map_zero]
  · intro x hx
    rw [hr, mark_arch, ← map_smul, ← map_add, C.clip_fil x hx, map_zero]
  · intro ℓ g x
    rw [hr, hr, mark_z, C.clip_gal, map_add, map_smul, send_gal]

end Coordinates
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
