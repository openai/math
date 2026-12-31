module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Make
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Watch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Average

/-! The scalar physical reading. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open LatticeModifications Period Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField}
  {L : Lines ι E} {i : ι}

open ArithmeticIntersections Meters Real
variable {Λ : Period ι} {A : Lab finiteKit} {z : Watch Λ A}

lemma active (s : Scale Λ.rat L i) (hz : z.Bits) :
    PairActive (s.y ∘ z.read) := by
  intro v
  obtain ⟨g, hb, hg⟩ : ∃ g, z.Bit g ∧ s.y g ∉ v.asIdeal := by
    by_contra! h
    apply v.isPrime.ne_top
    apply top_unique
    rw [← s.prim]
    apply Ideal.span_le.mpr
    have hy : ⊤ ≤ v.asIdeal.toAddSubgroup.comap s.y := by
      rw [← hz]
      exact (AddSubgroup.closure_le _).mpr (fun _ hx => h _ hx)
    rintro _ ⟨x, rfl⟩
    exact hy (show x ∈ (⊤ : AddSubgroup Λ.rat) from trivial)
  obtain ⟨f, hf, h⟩ := hb
  refine ⟨f, hf, fun a => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← map_sub]
  rcases h a with ha | ha
  · rwa [ha]
  · rwa [ha, map_neg, neg_mem_iff]

structure Band where
  l : ℝ
  h : ℝ
  pos : l < h
  small : h ≤ l + log 2

namespace Scale

variable (s : Scale Λ.rat L i) (hz : z.Bits) (W : Band)

@[instance_reducible] def read : Reading where
  lab := A
  F := s.F
  y := s.y ∘ z.read
  active := active s hz
  a := exp (-W.h)
  b := exp (-W.l)
  a_pos := exp_pos _
  lt := exp_lt_exp.mpr (neg_lt_neg W.pos)
  le := by
    have := exp_le_exp.mpr (show -W.l ≤ log 2 + -W.h by linarith [W.small])
    rwa [exp_add, exp_log (by norm_num : (0:ℝ)<2)] at this

lemma width : (s.read hz W).width = W.h - W.l := by
  change log (exp (-W.l) / exp (-W.h)) = _
  rw [← exp_sub, log_exp]
  ring

lemma nu : (s.read hz W).nu = exp W.h - exp W.l := by
  simp [read, Reading.nu, exp_neg]

private lemma gal (g : Gal(E/ℚ)) (x : ι → ℚ) :
    g (L.coord x i) = L.coord x (L.perm g i) := by
  simp [Lines.coord, mulVec, dotProduct, L.law]

lemma budget [Narrow] {C : ℝ} (hc : ∀ σ : s.F →+* ℂ, ‖σ s.c‖ ≤ exp C)
    (hc0 : 0 ≤ C) {h} (hh : z.Peak L h) :
    ∃ d ∈ (s.read hz W).budget,
      d ≤ (exp W.h - exp W.l) * max 0 (L.avg h i) + (C + 100) * exp W.h := by
  obtain ⟨e, he⟩ := hh
  obtain ⟨r, hr, avg⟩ := avg_emb (GField.incl s.incl) e
  let f (g : Gal(E/ℚ)) := h (L.perm g i)
  let D σ := C + f (r σ)
  have av : favg D = C + L.avg h i := by
    unfold D
    rw [favg_add, favg_const, avg, favg_eq]
    rfl
  have Y (σ : s.F →+* ℂ) (x : A) : (s.read hz W).Y D σ x = 0 := by
    have b : ‖σ (s.y (z.read x))‖ ≤ exp (D σ) := by
      rw [s.eval, map_mul, ← hr, gal, norm_mul]
      unfold D
      rw [exp_add]
      exact mul_le_mul (hc σ) (he x _) (norm_nonneg _) (exp_pos _).le
    rw [Reading.Y, posLog_eq_zero_iff, abs_of_nonneg (by positivity),
      exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (exp_pos _)).mpr b
  have hm : (s.read hz W).Moment D := by
    intro σ
    apply favg_le
    intro x
    rw [Y]
    norm_num
  obtain ⟨d, hd, b⟩ := Narrow.coarse _ _ hm
  rw [nu, av] at b
  refine ⟨d, hd, b.trans ?_⟩
  rw [show (s.read hz W).a = exp (-W.h) from rfl, exp_neg, div_inv_eq_mul]
  linarith only [
    mul_le_mul_of_nonneg_left (le_max_right 0 (L.avg h i))
      (sub_nonneg.mpr (exp_le_exp.mpr W.pos.le)),
    mul_nonneg hc0 (exp_pos W.l).le]

end Scale

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair
