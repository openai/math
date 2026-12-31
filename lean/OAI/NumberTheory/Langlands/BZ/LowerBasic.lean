module

public import OAI.NumberTheory.Langlands.BZ.Lower
public import OAI.NumberTheory.Langlands.BinaryLower
public import OAI.NumberTheory.Langlands.BZ.LengthTheory
import OAI.NumberTheory.Langlands.BZ.ExponentBasic
import OAI.NumberTheory.Langlands.Decompose

/-!
# Lower parabolic transformation, sections, Jacquet exponents
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open scoped TensorProduct
open Filter _root_.Topology Langlands.MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {a b n : ℕ}

section Lower

variable (h : a + b = n) (π : SmRep (MGL a K)) (τ : SmRep (MGL b K))

lemma lowerEval_unipotent {u : MGL n K} (hu : u ∈ (Blocks.bin a b h).lowerUnipotent K)
    (g : MGL n K) (v : lowerProdAt h π τ) :
    lowerEval h π τ (u * g) v = lowerEval h π τ g v := by
  rw [lowerEval_eq, lowerEval_eq]
  congr 1
  let w : MGL n K := swap₂ a b h
  have e : w * (u * g) = w * u * w⁻¹ * (w * g) := by
    rw [← mul_assoc _ w g, inv_mul_cancel_right, mul_assoc]
  rw [e, prodEval_unipotent _ _ _ (swap₂_conj_mem_unipotent h hu)]

lemma lowerEval_mul (p : (Blocks.bin a b h).lower K) (g : MGL n K)
    (v : lowerProdAt h π τ) :
    lowerEval h π τ (p * g) v =
      (deltaHalf (lowerProj₂ a b h p) : ℂ)⁻¹ •
        TensorProduct.map (π.ρ (lowerProj₂ a b h p).1) (τ.ρ (lowerProj₂ a b h p).2)
          (lowerEval h π τ g v) := by
  rw [← lowerEval_block,
    ← lowerEval_unipotent h π τ (mul_block₂_inv_lowerProj₂_mem h p)
      (block₂ a b h (lowerProj₂ a b h p) * g),
    ← mul_assoc (_ * _), inv_mul_cancel_right]

section MkProd

variable (f : MGL n K → (π.V ⊗[ℂ] τ.V))
  (hu : ∀ u ∈ (Blocks.bin a b h).unipotent K, ∀ g, f (u * g) = f g)
  (hm : ∀ m g, f (block₂ a b h m * g) =
    (deltaHalf m : ℂ) • TensorProduct.map (π.ρ m.1) (τ.ρ m.2) (f g))
  (hs : ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, f (g * k) = f g)

include hu hm hs in
/-- Construct a vector of an upper induced product. -/
def mkProd : prodAt h π τ :=
  mkInd h (π.outer τ) f (by
    intro p g
    let m := proj₂ a b h p
    let d : (Blocks.bin a b h).parabolic K := ⟨_, block₂_mem_parabolic h m⟩
    have he : (p * d⁻¹).val ∈ (Blocks.bin a b h).unipotent K := by
      rw [mem_bin_unipotent_iff_proj₂]
      simp [d, m]
    have eq : f (p * g) = f ((d : MGL n K) * g) := by
      rw [← hu _ he (d.val * g), ← mul_assoc _ d.val, ← Subgroup.coe_mul,
        inv_mul_cancel_right]
    exact eq.trans (hm m g)) hs

@[simp] lemma prodEval_mkProd (g : MGL n K) :
    prodEval h π τ g (mkProd h π τ f hu hm hs) = f g := rfl

end MkProd

section MkLower

variable (f : MGL n K → (π.V ⊗[ℂ] τ.V))
  (hu : ∀ u ∈ (Blocks.bin a b h).lowerUnipotent K, ∀ g, f (u * g) = f g)
  (hm : ∀ m g, f (block₂ a b h m * g) =
    (deltaHalf m : ℂ)⁻¹ • TensorProduct.map (π.ρ m.1) (τ.ρ m.2) (f g))
  (hs : ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, f (g * k) = f g)

local notation "h'" => Eq.trans (Nat.add_comm b a) h

/-- Construct a vector of a lower induced product. -/
def mkLower : lowerProdAt h π τ :=
  mkProd h' τ π
    (fun g => TensorProduct.comm ℂ _ _ (f (swap₂ b a h' * g))) (by
      intro u hU g
      let w : MGL n K := swap₂ b a h'
      have e : w * (u * g) = w * u * w⁻¹ * (w * g) := by
        rw [← mul_assoc _ w g, inv_mul_cancel_right, mul_assoc]
      rw [e, hu _ (swap₂_conj_mem_lowerUnipotent h' hU)]) (by
      intro m g
      rw [← mul_assoc, swap₂_mul_block₂, mul_assoc, hm, deltaHalf_swap, Units.val_inv_eq_inv_val,
        inv_inv, map_smul, TensorProduct.map_comm]) (by
      filter_upwards [hs] with k hk g
      rw [← mul_assoc, hk])

@[simp] lemma lowerEval_mkLower (g : MGL n K) :
    lowerEval h π τ g (mkLower h π τ f hu hm hs) = f g := by
  rw [lowerEval_eq, mkLower, prodEval_mkProd, ← inv_swap₂ K h, inv_mul_cancel_left,
    TensorProduct.comm_comm]

end MkLower
end Lower

section Exponents

/-- Induction for vectors killed by the (upper) Jacquet projection:
check on differences by the unipotent radical. -/
lemma jacquetProj_zero_induction {h : a + b = n} {π : SmRep (MGL n K)}
    {P : π → Prop}
    (diff : ∀ u ∈ (Blocks.bin a b h).unipotent K, ∀ v, P (π.ρ u v - v))
    (zero : P 0) (add : ∀ {x y}, P x → P y → P (x + y))
    (smul : ∀ (z : ℂ) {x}, P x → P (z • x))
    {v : π} (hv : jacquetProj a b h π v = 0) : P v := by
  have mem := ((π.relationSub ((Blocks.bin a b h).unipotent K).subtypeₜ 1
    (blockHom a b h)).proj_eq_zero v).mp hv
  refine Submodule.span_induction (p := fun x _ => P x) ?_ zero (fun _ _ _ _ => add)
    (fun z _ _ => smul z) mem
  rintro _ ⟨m, u, x, rfl⟩
  let d := block₂ a b h m
  change P (π.ρ d (π.ρ u x - (1 : ℂ) • x))
  have hy := diff (d * u * d⁻¹)
    ((Blocks.bin a b h).conj_mem_unipotent (block₂_mem_parabolic h _) u.property)
    (π.ρ d x)
  rw [← π.ρ_mul, inv_mul_cancel_right] at hy
  rwa [one_smul, map_sub, ← π.ρ_mul]

open Polynomial

/-- Raw Jacquet exponent annihilator, lower parabolic and suffix ray.
Test against any linear functional invariant by the lower radical. -/
lemma exists_aeval_lower [LengthTheory K] (a b : ℕ) (h : a + b = n)
    {π : SmRep (MGL n K)} (hπ : π.FiniteLength) (u : Kˣ) :
    ∃ p : ℂ[X], p.Monic ∧ ∀ l : π →ₗ[ℂ] ℂ,
      (∀ g ∈ (Blocks.bin a b h).lowerUnipotent K, ∀ v, l (π.ρ g v) = l v) →
      ∀ v, l (aeval (π.ρ (block₂ a b h (1, MGL.scalar (Fin b) u))) p v) = 0 := by
  have t := (Nat.add_comm b a).trans h
  obtain ⟨p, hp, he⟩ := exists_aeval_jacquet_raw b a t hπ u
  refine ⟨p, hp, fun l hl v => ?_⟩
  let w : MGL n K := swap₂ b a t
  have ha (x : π) (hx : jacquetProj b a t π x = 0) : l (π.ρ w x) = 0 := by
    refine jacquetProj_zero_induction (P := fun x => l (π.ρ w x) = 0)
      ?_ (by simp) ?_ ?_ hx
    · intro g hg x
      have e := hl (w * g * w⁻¹) (swap₂_conj_mem_lowerUnipotent t hg) (π.ρ w x)
      rw [← π.ρ_mul, inv_mul_cancel_right] at e
      rw [map_sub, map_sub, ← π.ρ_mul, e, sub_self]
    · intro x y h₁ h₂; rw [map_add, map_add, h₁, h₂, add_zero]
    · intro z x h; rw [map_smul, map_smul, h, smul_zero]
  have hx := ha _ (he (π.ρ w⁻¹ v))
  rw [map_aeval_of_intertwine _ _ (π.ρ (block₂ a b h (1, MGL.scalar (Fin b) u))) ?_,
      ← π.ρ_mul, mul_inv_cancel, π.ρ_one] at hx
  · exact hx
  · intro x
    rw [← π.ρ_mul, ← π.ρ_mul, show w = swap₂ b a t from rfl, swap₂_mul_block₂]

end Exponents

end OAI.NumberTheory.Langlands.BZ
