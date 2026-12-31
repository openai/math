module

public import OAI.ArithmeticGeometry.Langlands.RectangleRegularity

/-!
# Short gaps force a bracket inclusion
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open scoped ENNReal
open Submodule Function

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]
  {N : Type*} [AddCommGroup N] [Module (AinfC p) N]
  {P : Type*} [AddCommGroup P] [Module (AinfC p) P]
  {X Y Z : Submodule (AinfC p) M}

variable {r : ℚ} {x : M}

theorem boxBracket_smul_mem_of_p (hx : x ∈ X) (hp : (p : A) • x ∈ Y)
    (h : boxOut p X Y < ENNReal.ofReal (r * Real.log p)) :
    boxBracket p r • x ∈ Y := by
  let f := LinearMap.toSpanSingleton A M x
  let I : Ideal A := Y.comap f
  have hmap : map f ⊤ ≤ X := by
    rintro _ ⟨a, -, rfl⟩
    exact X.smul_mem a hx
  have hlen : boxOut p ⊤ I < boxVal p (boxBracket p r) := by
    unfold I
    rw [boxVal_boxBracket, ← boxOut_map]
    exact lt_of_le_of_lt (boxOut_mono hmap le_rfl) h
  rw [boxOut_residue p I hp] at hlen
  obtain ⟨a,ha⟩ := iInf_lt_iff.mp hlen
  obtain ⟨ha,hl⟩ := iInf_lt_iff.mp ha
  exact (boxPair_le (x := (p : A)) (y := a) I).mpr ⟨hp, ha⟩
    ((mem_boxPair_p p _ _).mpr hl.le)

private theorem split_aux {a b : ℝ≥0∞} {L : ℝ} (hL : 0 < L)
    (h : a + b < ENNReal.ofReal (r * L)) :
    ∃ s : ℚ, 0 ≤ s ∧ 0 ≤ r - s ∧ a < ENNReal.ofReal (s * L) ∧
      b < ENNReal.ofReal (((r-s : ℚ) : ℝ) * L) := by
  have hf := (lt_of_lt_of_le h le_top).ne
  obtain ⟨ha,hb⟩ := ENNReal.add_ne_top.mp hf
  rw [ENNReal.lt_ofReal_iff_toReal_lt hf, ENNReal.toReal_add ha hb] at h
  obtain ⟨s, hsa, hsb⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hL).mpr
    (lt_sub_iff_add_lt.mpr h))
  rw [div_lt_iff₀ hL] at hsa
  rw [lt_div_iff₀ hL, lt_sub_comm, ← sub_mul] at hsb
  refine ⟨s, ?_, ?_, (ENNReal.lt_ofReal_iff_toReal_lt ha).mpr hsa, ?_⟩
  · exact Rat.cast_nonneg (K := ℝ) |>.mp <|
      nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans hsa.le) hL
  · rw [← Rat.cast_nonneg (K := ℝ), Rat.cast_sub]
    exact nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans hsb.le) hL
  · rwa [ENNReal.lt_ofReal_iff_toReal_lt hb, Rat.cast_sub]

/-- If a gap has length strictly smaller than the mod-`p` cost of a bracket,
the bracket closes it (elementwise on the `p`-power torsion). -/
theorem boxBracket_smul_mem (n : ℕ) (hx : x ∈ X) (hp : (p : A)^n • x ∈ Y)
    (h : boxOut p X Y < ENNReal.ofReal (r * Real.log p)) :
    boxBracket p r • x ∈ Y := by
  induction n generalizing X x r with
  | zero =>
    rw [pow_zero, one_smul] at hp
    exact Y.smul_mem _ hp
  | succ n ih =>
    let K := A ∙ ((p : A) • x)
    have hK : K ≤ X := (span_singleton_le_iff_mem ..).mpr (X.smul_mem _ hx)
    have hpK : (p : A) • x ∈ K := mem_span_singleton_self _
    rw [boxOut_split hK] at h
    obtain ⟨s, hs, hs', ha, hb⟩ := split_aux (boxLog_pos p) h
    obtain ⟨y,hy,z,hz,e⟩ := mem_sup.mp (boxBracket_smul_mem_of_p hx (mem_sup_left hpK) ha)
    rw [← sub_add_cancel r s, boxBracket_add _ hs' hs, mul_smul, ← e, smul_add]
    rw [pow_succ, mul_smul] at hp
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
    rw [smul_comm _ a]
    exact Y.add_mem (Y.smul_mem _ (ih hpK hp hb)) (Y.smul_mem _ hz)

end OAI.ArithmeticGeometry.Langlands
