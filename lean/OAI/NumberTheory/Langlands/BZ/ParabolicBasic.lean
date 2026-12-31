module

public import OAI.NumberTheory.Langlands.BZ.Parabolic

/-!
# Evaluation on parabolic induction; projection to Jacquet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open Filter _root_.Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {a b n : ℕ}

section

variable (a b) (h : a + b = n) (π : SmRep (MGL n K))

lemma jacquetProj_surjective : Function.Surjective (jacquetProj a b h π) :=
  π.coinvProj_surjective _ 1 (blockHom _ _ h)

lemma jacquetProj_unipotent {u : MGL n K} (hu : u ∈ (Blocks.bin a b h).unipotent K) (v : π) :
    jacquetProj a b h π (π.ρ u v) = jacquetProj a b h π v := by
  have hv := π.coinvProj_ρ ((Blocks.bin a b h).unipotent K).subtypeₜ 1 (blockHom _ _ h) ⟨u, hu⟩ v
  exact hv.trans (one_smul ℂ _)

lemma jacquetProj_block (m : MGL a K × MGL b K) (v : π) :
    jacquetProj a b h π (π.ρ (MGL.block₂ a b h m) v) =
    (deltaHalf m : ℂ) • (jacquet a b h π).ρ m (jacquetProj a b h π v) := by
  unfold jacquet
  rw [SmRep.twist_ρ, smul_smul, show (deltaHalf m : ℂ) * (deltaHalf⁻¹ m : ℂ) = 1 from
    Units.mul_inv (deltaHalf m), one_smul]
  exact (π.coinvProj _ _ _).comm m v

lemma jacquetProj_parabolic (p : (Blocks.bin a b h).parabolic K) (v : π) :
    jacquetProj a b h π (π.ρ p v) =
    (deltaHalf (MGL.proj₂ a b h p) : ℂ) •
      (jacquet a b h π).ρ (MGL.proj₂ a b h p) (jacquetProj a b h π v) := by
  let m : (Blocks.bin a b h).parabolic K :=
    ⟨MGL.block₂ a b h (MGL.proj₂ a b h p), MGL.block₂_mem_parabolic h _⟩
  have hu : (p * m⁻¹).val ∈ (Blocks.bin a b h).unipotent K := by
    rw [MGL.mem_bin_unipotent_iff_proj₂]
    simp [m]
  have hv := jacquetProj_unipotent a b h π hu (π.ρ m v)
  rw [← π.ρ_mul, ← Subgroup.coe_mul, inv_mul_cancel_right] at hv
  exact hv.trans (jacquetProj_block a b h π _ _)

end

section

variable (h : a + b = n) (σ : SmRep (MGL a K × MGL b K))

lemma inflate_ρ (p : (Blocks.bin a b h).parabolic K) (v : σ) :
    (inflate h σ).ρ p v =
    (deltaHalf (MGL.proj₂ a b h p) : ℂ) • σ.ρ (MGL.proj₂ a b h p) v := rfl

lemma ind_ext {v w : ind a b h σ} (he : ∀ g, indEval h σ g v = indEval h σ g w) :
    v = w :=
  (inflate h σ).ext_ind _ he

lemma indEval_ρ (g k : MGL n K) (v : ind a b h σ) :
    indEval h σ g ((ind a b h σ).ρ k v) = indEval h σ (g * k) v := rfl

lemma indEval_mul (p : (Blocks.bin a b h).parabolic K) (g : MGL n K) (v : ind a b h σ) :
    indEval h σ (↑p * g) v =
    (deltaHalf (MGL.proj₂ a b h p) : ℂ) • σ.ρ (MGL.proj₂ a b h p) (indEval h σ g v) :=
  (inflate h σ).evalInd_mul _ p g v

lemma indEval_block (m : MGL a K × MGL b K) (g : MGL n K) (v : ind a b h σ) :
    indEval h σ (MGL.block₂ a b h m * g) v =
    (deltaHalf m : ℂ) • σ.ρ m (indEval h σ g v) := by
  simpa only [MGL.proj₂_block₂] using indEval_mul h σ
    ⟨MGL.block₂ a b h m, MGL.block₂_mem_parabolic h m⟩ g v

lemma indEval_unipotent {u : MGL n K} (hu : u ∈ (Blocks.bin a b h).unipotent K)
    (g : MGL n K) (v : ind a b h σ) :
    indEval h σ (u * g) v = indEval h σ g v := by
  let p : (Blocks.bin a b h).parabolic K := ⟨u, (Blocks.unipotent_le_parabolic _ hu)⟩
  have hv := indEval_mul h σ p g v
  rw [(MGL.mem_bin_unipotent_iff_proj₂ h p).mp hu, map_one, σ.ρ_one, Units.val_one,
    one_smul] at hv
  exact hv

lemma indEval_smooth (v : ind a b h σ) :
    ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, indEval h σ (g * k) v = indEval h σ g v :=
  (inflate h σ).smooth_ind _ v

/-- Construct a vector in normalized induction. -/
def mkInd (v : MGL n K → σ)
    (he : ∀ (p : (Blocks.bin a b h).parabolic K) (g : MGL n K),
      v (↑p * g) = (deltaHalf (MGL.proj₂ a b h p) : ℂ) • σ.ρ (MGL.proj₂ a b h p) (v g))
    (hs : ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, v (g * k) = v g) :
    ind a b h σ :=
  (inflate h σ).mkInd _ v he hs

@[simp] lemma indEval_mkInd (v : MGL n K → σ) (he hs) (g : MGL n K) :
    indEval h σ g (mkInd h σ v he hs) = v g := rfl

end

section

variable (h : a + b = n) (π : SmRep (MGL a K)) (τ : SmRep (MGL b K))

lemma prodEval_eq (g : MGL n K) (v : prodAt h π τ) :
    prodEval h π τ g v = indEval h (π.outer τ) g v := rfl

lemma prodAt_ext {v w : prodAt h π τ} (he : ∀ g, prodEval h π τ g v = prodEval h π τ g w) :
    v = w :=
  ind_ext h (π.outer τ) he

lemma prodEval_ρ (g k : MGL n K) (v : prodAt h π τ) :
    prodEval h π τ g ((prodAt h π τ).ρ k v) = prodEval h π τ (g * k) v := rfl

lemma prodEval_mul (p : (Blocks.bin a b h).parabolic K) (g : MGL n K) (v : prodAt h π τ) :
    prodEval h π τ (↑p * g) v =
    (deltaHalf (MGL.proj₂ a b h p) : ℂ) •
      (π.outer τ).ρ (MGL.proj₂ a b h p) (prodEval h π τ g v) :=
  indEval_mul h (π.outer τ) p g v

lemma prodEval_block (m : MGL a K × MGL b K) (g : MGL n K) (v : prodAt h π τ) :
    prodEval h π τ (MGL.block₂ a b h m * g) v =
    (deltaHalf m : ℂ) • (π.outer τ).ρ m (prodEval h π τ g v) :=
  indEval_block h (π.outer τ) m g v

lemma prodEval_unipotent {u : MGL n K} (hu : u ∈ (Blocks.bin a b h).unipotent K)
    (g : MGL n K) (v : prodAt h π τ) :
    prodEval h π τ (u * g) v = prodEval h π τ g v :=
  indEval_unipotent h (π.outer τ) hu g v

lemma prodEval_smooth (v : prodAt h π τ) :
    ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, prodEval h π τ (g * k) v = prodEval h π τ g v :=
  indEval_smooth h (π.outer τ) v

end

end OAI.NumberTheory.Langlands.BZ
