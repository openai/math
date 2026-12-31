module

public import OAI.NumberTheory.Langlands.FundamentalCurve.StencilScene

/-!
# From flat scenes to fine scenes

Absorb the constants and scale down the residual coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global.Room.Scene

open Forms Stencil Via

variable {k : Type} [Field k] {R : CommAlgCat.{0} k}
variable {ε : ℝ}

lemma decompose {a : Complexes R} (h : Stencil.Flat a ε) (he : 0 < ε) :
    ∃ z : ℂ, ∃ b, ‖b‖ ≤ 1 ∧ a = algebraMap ℂ _ z + (ε:ℂ) • b := by
  obtain ⟨z,hz⟩ := h
  have he' : (ε:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  refine ⟨z,(ε:ℂ)⁻¹ • (a - algebraMap ℂ _ z), ?_,?_⟩
  · rwa [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg he.le,
      inv_mul_le_iff₀ he,mul_one]
  · rw [smul_inv_smul₀ he',add_sub_cancel]

variable [Points k] {d : Deco R} {X : Room d}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {z : Col ι d.O}

lemma entry_le (p : X.Scene z n) (e) : ‖p.entry e‖ ^ 2 ≤ p.price := by
  rw [price,p.cost_entry]
  exact Finset.single_le_sum (f := fun e => ‖p.entry e‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ e)

lemma focus {p : X.Scene z n} (h : p.Flat ε) (he : 0 < ε) {C} (hc : p.price ≤ C) :
    ∃ q : X.Scene z n, q.Fine (ε * √C) := by
  choose a b hb e using fun t i j => decompose (h t i j) he
  let q : X.Scene z n := {
    u := p.u
    pieces := p.pieces
    pos := p.pos
    le := p.le
    cell t := {
      f := (p.cell t).f
      full := (p.cell t).full
      x i := (p.cell t).x i + ∑ j, a t i j • (p.cell t).y i j
      y i j := (ε:ℂ) • (p.cell t).y i j
      b := b t
      bound := hb t }
    cover := p.cover
    shows := by
      intro t i
      apply (p.shows t i).trans
      rw [map_add,map_sum,add_assoc,← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [e,map_add,map_smul, AlgHom.commutes,LinearMap.add_apply,
        LinearMap.smul_apply,map_smul,map_smul,map_smul]
      rfl }
  refine ⟨q,fun t i j => ?_⟩
  change ‖(ε:ℂ) • ((p.cell t).y i j).val‖ ≤ _
  rw [norm_smul, Complex.norm_real,Real.norm_of_nonneg he.le]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ((p.entry_le (t,i,some j)).trans hc)) he.le

lemma fine_of_flat (C : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ p : X.Scene z n, p.Flat δ ∧ p.price ≤ C)
    (ε : ℝ) (he : 0 < ε) : ∃ p : X.Scene z n, p.Fine ε := by
  have hd : 0 < ε / (√C+1) := by positivity
  obtain ⟨p,hp,hc⟩ := h _ hd
  obtain ⟨q,hq⟩ := focus hp hd hc
  exact ⟨q, fun t i j => (hq t i j).trans
    (calc _ ≤ _ * (√C+1) := mul_le_mul_of_nonneg_left (lt_add_one _).le hd.le
          _ = ε := div_mul_cancel₀ _ (by positivity))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Global.Room.Scene
