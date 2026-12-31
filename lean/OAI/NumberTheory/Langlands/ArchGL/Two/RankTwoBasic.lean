module

public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.ArchGL.Two

/-!
# Rank two principal series: setup

Frobenius reciprocity and covariance, in coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Two

open LieTheory.Langlands

open Arch

variable {K : Type} [NontriviallyNormedField K]

/-- lower triangular of diagonal a,d -/
structure Tri (p : MGL 2 K) (a d : Kˣ) : Prop where
  top : p 0 0 = a
  zero : p 0 1 = 0
  bot : p 1 1 = d

lemma Tri.det {p : MGL 2 K} {a d : Kˣ} (h : Tri p a d) : MGL.det p = a*d := by
  apply Units.ext
  change p.val.det = (a : K) * d
  rw [Matrix.det_fin_two, h.zero, h.top, h.bot, zero_mul, sub_zero]

private abbrev s := Blocks.ones 2

private lemma mem_lower {p : MGL 2 K} : p ∈ s.lower K ↔ p 0 1 = 0 := by
  rw [Blocks.mem_lower_iff_transpose, Blocks.mem_parabolic]
  simp [s, Fin.forall_fin_two]

variable [LocalFld K] (χ : Fin 2 → LocalChar K)

/-- Normalized multiplier. -/
def mult (a d : Kˣ) : ℂ :=
  (Real.sqrt (modulus K d / modulus K a) : ℂ) * ((χ 0 a : ℂ) * χ 1 d)

private lemma mult_spec (p : s.lower K) : ∃ a d, Tri p.val a d ∧
    ((s.lowerSpec K).half p : ℂ) * (s.leviChar χ (s.lowerProj p) : ℂ) = mult χ a d := by
  let t := fun i => MGL.det (s.lowerProj p i)
  have ht (i) : p.val i i = t i := by
    change p.val i i = Matrix.det (s.lowerProj p i).val
    rw [Matrix.det_fin_one, Blocks.lowerProj_apply, Blocks.coord_ones]
  refine ⟨_, _, ⟨ht 0, mem_lower.mp p.property, ht 1⟩, ?_⟩
  rw [Blocks.lowerSpec_half, Blocks.leviChar_apply, Fin.prod_univ_two, mult]
  have he : s.delta (s.lowerProj p) = modulus K (t 0) / (modulus K (t 1) : ℝ) := by
    rw [Blocks.delta_apply, Fin.prod_univ_two]
    simp only [Finset.prod_filter, Fin.prod_univ_two]
    simp [s]
    rfl
  rw [he, ← Real.sqrt_inv, inv_div]
  rfl

variable [IsArch K]

/-- Evaluation. -/
abbrev ev (g : MGL 2 K) : (principal χ).Smooth →L[ℂ] ℂ :=
  ((Blocks.ones 2).lowerSpec K).sectAt _ g

lemma ev_sρ (g x) (v : (principal χ).Smooth) :
    ev χ x ((principal χ).sρ g v) = ev χ (x*g) v :=
  principalSect_sρ ..

variable [HasArchInd]

lemma ev_lower {p : MGL 2 K} {a d : Kˣ} (h : Tri p a d) (g) (v : (principal χ).Smooth) :
    ev χ (p*g) v = mult χ a d * ev χ g v := by
  let b : s.lower K := ⟨p, mem_lower.mpr h.zero⟩
  obtain ⟨a', d', ht, he⟩ := mult_spec χ b
  rw [show a = a' from Units.ext (h.top.symm.trans ht.top),
    show d = d' from Units.ext (h.bot.symm.trans ht.bot), ← he]
  exact principalSect_lower χ b v g

lemma ev_ext {v w} (h : ∀ g, ev χ g v = ev χ g w) : v = w :=
  principalSect_injective χ (funext h)

lemma smooth_ev (v) : Smooth (fun g => ev χ g v) := IndSpec.smooth_sect _ _

/-- Construct smooth sections. -/
lemma exists_ev (f : MGL 2 K → ℂ) (hf : Smooth f)
    (h : ∀ p a d, Tri p a d → ∀ g, f (p*g) = mult χ a d * f g) :
    ∃ v, ∀ g, ev χ g v = f g := by
  have ht : (s.lowerSpec K).Transforms (s.leviLine χ) f := by
    intro p g
    obtain ⟨_,_,hp,he⟩ := mult_spec χ p
    exact (h _ _ _ hp g).trans ((congrArg (· * f g) he.symm).trans (mul_assoc ..))
  obtain ⟨v,hv⟩ := IndSpec.exists_sect (s := s.lowerSpec K) (s.leviLine χ) f hf ht
  exact ⟨v, congrFun hv⟩

lemma frobenius (π : HilbRep (MGL 2 K)) (L : π.Smooth →L[ℂ] ℂ)
    (h : ∀ p a d, Tri p a d → ∀ v, L (π.sρ p v) = mult χ a d * L v) :
    ∃ T : π.Smooth →L[ℂ] (principal χ).Smooth,
      (∀ g v, T (π.sρ g v) = (principal χ).sρ g (T v)) ∧ (∀ v, ev χ 1 (T v) = L v) := by
  obtain ⟨T, ht, he⟩ := IndSpec.frobenius (s := s.lowerSpec K) (s.leviLine χ) π L (by
    intro p v
    obtain ⟨_,_,hp,he⟩ := mult_spec χ p
    exact (h _ _ _ hp v).trans ((congrArg (· * L v) he.symm).trans (mul_assoc ..)))
  refine ⟨T, ht, fun v => ?_⟩
  exact ((s.lowerSpec K).sect_one _ (T v)).trans (he v)

end OAI.NumberTheory.Langlands.ArchGL.Two
