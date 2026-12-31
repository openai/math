module

public import OAI.NumberTheory.Langlands.UCusp.Operations
public import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
public import OAI.NumberTheory.Langlands.AutEmbedding
public import OAI.NumberTheory.Langlands.HilbRep.SmoothTwist

/-!
# Realizations and twists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.MeasureTheory Filter Topology
open Langlands.MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

namespace HilbRep

variable (π : HilbRep (MGL n (Adele F))) (χ : MGL n (Adele F) →ₜ* ℂˣ)

structure LevelTrivial : Prop where
  eventually : ∀ᶠ k : FinGL n F in 𝓝 1, χ k = 1
  level : ∀ (m : ℕ), 0 < m → ∀ k ∈ levelK n F m, χ k = 1

def archChar : ArchGL n F →ₜ* ℂˣ :=
  χ.comp ⟨ofArch, continuous_ofArch⟩

/-- Twisting smooth vectors. Here we only need the case when positive levels don't change. -/
def aTwist (h : LevelTrivial χ) : π.ASmooth →L[ℂ] (π.twist χ).ASmooth :=
  (show π.arch.Smooth →L[ℂ] (π.twist χ).arch.Smooth from π.arch.sTwist (archChar χ)).restrict
    fun v hv => by
      rw [mem_aSub] at *
      filter_upwards [hv, h.eventually] with k hk hχ
      rw [twist_ρ, hχ, Units.val_one, one_smul]
      exact hk

variable (h : LevelTrivial χ)

lemma aVal_aTwist (v) :
    (π.twist χ).aVal (π.aTwist χ h v) = π.aVal v := rfl

lemma aTwist_mem {m : ℕ} (hm : 0 < m) {v} (hv : v ∈ π.aLevel m) :
    π.aTwist χ h v ∈ (π.twist χ).aLevel m := by
  rw [mem_aLevel] at *
  intro k hk
  rw [twist_ρ, h.level _ hm k hk, Units.val_one, one_smul]
  exact hv k hk

lemma aSemi_aTwist_le (d : ℕ) (v) :
    (π.twist χ).aSemi d (π.aTwist χ h v) ≤
      (1 + ‖dChar (archChar χ)‖) ^ d * π.aSemi d v :=
  π.arch.semi_sTwist_le (archChar χ) d v.val

lemma aρ_aTwist (g v) :
    (π.twist χ).aρ g (π.aTwist χ h v) = (χ g : ℂ) • π.aTwist χ h (π.aρ g v) := by
  apply (π.twist χ).aVal_injective
  rw [aVal_aρ, twist_ρ, map_smul, aVal_aTwist, aVal_aTwist, aVal_aρ]

lemma aTwist_aρ (g v) :
    π.aTwist χ h (π.aρ g v) = (χ g : ℂ)⁻¹ • (π.twist χ).aρ g (π.aTwist χ h v) := by
  rw [aρ_aTwist, inv_smul_smul₀ (χ g).ne_zero]

end HilbRep

open Langlands.HilbRep

variable {π : HilbRep (MGL n (Adele F))} {χ : HeckeChar F}
  (h : LevelTrivial (χ.comp (classDet n F)))

namespace AutoRealization

def untwist (r : AutoRealization (π.twist (χ.comp (classDet n F)))) :
    AutoRealization π where
  eval := r.eval.comp (π.aTwist _ h).toLinearMap
  rational_eval γ v := by
    change r.eval (π.aTwist _ h _) = _
    rw [aTwist_aρ, map_smul, r.rational_eval]
    change (χ (classDet n F (rat γ)) : ℂ)⁻¹ • _ = _
    rw [classDet_rat,
        map_one, Units.val_one, inv_one, one_smul]
    rfl
  bound := by
    let ω := χ.comp (classDet n F)
    obtain ⟨d, C, hC, hb⟩ := r.bound
    let D := (1 + ‖dChar (archChar ω)‖) ^ d
    have hD : 0 < D := by unfold D; positivity
    refine ⟨d, C * D, by positivity, fun m hm v hv => ?_⟩
    calc
      _ ≤ C * m ^ d * (π.twist ω).aSemi d (π.aTwist ω h v) :=
        hb m hm _ (π.aTwist_mem ω h hm hv)
      _ ≤ C * m ^ d * (D * π.aSemi d v) :=
        mul_le_mul_of_nonneg_left (π.aSemi_aTwist_le ω h _ _) (by positivity)
      _ = _ := by ring

lemma form_untwist (r : AutoRealization (π.twist (χ.comp (classDet n F)))) (v) :
    (r.untwist h).form v =
    fun g => (χ⁻¹ (classDet n F g) : ℂ) * r.form (π.aTwist _ h v) g := by
  funext g
  change r.eval (π.aTwist _ h _) = ((χ (classDet n F g))⁻¹ : ℂˣ) * (_ : ℂ)
  rw [aTwist_aρ, map_smul, Units.val_inv_eq_inv_val]
  rfl

end AutoRealization

namespace CuspRealization

open scoped ComplexConjugate InnerProductSpace

def untwist (hχ : χ.IsUnitary) (r : CuspRealization (π.twist (χ.comp (classDet n F)))) :
    CuspRealization π where
  toAutoRealization := r.toAutoRealization.untwist h
  cusp v := by
    rw [AutoRealization.form_untwist]
    exact (r.cusp _).twist _
  memLp v := by
    rw [AutoRealization.form_untwist]
    have hc : Continuous (fun g => (χ⁻¹ (classDet n F g) : ℂ)) :=
      Units.continuous_val.comp ((χ⁻¹).continuous.comp (classDet n F).continuous)
    have hm := r.memLp (π.aTwist _ h v)
    refine hm.mono (hc.aestronglyMeasurable.mul hm.aestronglyMeasurable) (Eventually.of_forall fun g => ?_)
    rw [norm_mul, hχ.inv, one_mul]
  inner v w := by
    rw [AutoRealization.form_untwist, AutoRealization.form_untwist]
    refine (r.inner (π.aTwist _ h v) (π.aTwist _ h w)).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    rw [map_mul]
    symm
    rw [mul_mul_mul_comm, Complex.conj_mul', hχ.inv, Complex.ofReal_one, one_pow, one_mul]

end CuspRealization

namespace RegularData

open scoped InnerProductSpace

variable {D : RegularData n F} {C : Subrep D.rep}
  (right : ∀ {f : MGL n (Adele F) → ℂ}, IsAutoL2 f →
    ∀ g, IsAutoL2 (fun x => f (x * g)))

include right

lemma embeds_coeff (hC : D.IsCuspSpace C) (τ : UCusp F n)
    {f} (hm : IsAutoL2 f) (hc : IsCuspidal f)
    (x : τ.rep) (hx0 : x ≠ 0)
    (he : ∀ g, l2Corr f g = ⟪x, τ.rep.ρ g x⟫_ℂ) :
    ∃ L : τ.rep →ₗᵢ[ℂ] C.rep, τ.rep.Intertwines C.rep L ∧ C.emb (L x) = D.ofFn f := by
  obtain ⟨y, hy⟩ := C.exists_emb (hC.mem hm hc)
  have hi (g) : ⟪x, τ.rep.ρ g x⟫_ℂ = ⟪y, C.rep.ρ g y⟫_ℂ := by
    rw [← he, ← C.emb.inner_map_map, C.intertwines_emb, hy,
        ← D.ofFn_right hm, D.inner hm (right hm _)]
    rfl
  obtain ⟨L, hL, hx⟩ := embedding_of_coeff τ.unitary (C.unitary D.unitary) x y
    (τ.irred.dense_cyclic hx0) hi
  exact ⟨L, hL, by rw [hx, hy]⟩

lemma realize_coeff (hC : D.IsCuspSpace C)
    (hinj : ∀ f g, IsAutoL2 f → IsAutoL2 g → D.ofFn f = D.ofFn g → f = g)
    (τ : UCusp F n) {f} (hf : IsAutoL2 f) (hc : IsCuspidal f) (v : τ.rep.ASmooth)
    (hne : v ≠ 0) (he : ∀ g, l2Corr f g = ⟪τ.rep.aVal v, τ.rep.ρ g (τ.rep.aVal v)⟫_ℂ) :
    ∃ r : CuspRealization τ.rep, r.form v = f := by
  have hne' : τ.rep.aVal v ≠ 0 := by
    rw [← map_zero τ.rep.aVal]
    exact τ.rep.aVal_injective.ne hne
  obtain ⟨L, hL, hv⟩ := embeds_coeff right hC τ hf hc _ hne' he
  let i := C.emb.comp L
  have hi : τ.rep.Intertwines D.rep i := C.intertwines_emb.comp hL
  have hm (x) : i x ∈ C.S := C.emb_mem _
  obtain ⟨ha, he'⟩ := D.ofFn_realize i hi hC hm v
  exact ⟨_, hinj _ _ ha hf (he'.trans hv)⟩

variable [NeZero n]

lemma embeds_of_centered (hC : D.IsCuspSpace C) (τ : UCusp F n) (hc : τ.Centered) :
    ∃ L : τ.rep →ₗᵢ[ℂ] C.rep, τ.rep.Intertwines C.rep L := by
  obtain ⟨f, hf⟩ := τ.occurs
  have hm := τ.witness_isAutoL2 hc hf
  have hx := hf.coeff
  rw [← τ.base.diagonal_rep] at hx
  obtain ⟨x, hx⟩ := hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hf.nonzero
    rw [← hx]
    exact inner_zero_left _
  obtain ⟨L, hL, -⟩ := embeds_coeff right hC τ hm hf.cusp x hx0 (fun g => (congrFun hx g).symm)
  exact ⟨L, hL⟩

include h

lemma realize_of_twist_centered (hC : D.IsCuspSpace C)
    (τ : UCusp F n) (hχ : χ.IsUnitary) (hc : (τ.twist χ hχ).Centered) :
    Nonempty (CuspRealization τ.rep) := by
  obtain ⟨L, hL⟩ := embeds_of_centered right hC (τ.twist χ hχ) hc
  obtain ⟨e, he⟩ := (τ.rep_twist χ hχ).symm
  let i := C.emb.comp (L.comp e.toLinearIsometry)
  let r := D.realize i (C.intertwines_emb.comp (hL.comp he)) hC (fun _ => C.emb_mem _)
  exact ⟨r.untwist h hχ⟩

end RegularData

end OAI.NumberTheory.Langlands
