module

public import OAI.NumberTheory.Langlands.EN.HeatGrade
public import OAI.NumberTheory.Langlands.EN.EmitterHeat
import OAI.NumberTheory.Langlands.FlagGrade
import OAI.NumberTheory.Langlands.EN.EntropyHeat

/-!
Emitter-grade closure for JAction.
-/

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {G : Geo K} {Ω : Type} {H : Submodule ℝ (Ω → ℝ)}
  {A : Lab K} (j : JAction G H) {x : Ω → State G A}

lemma warm_fixed (hx : j.good x) (hl : (fun s => lon (x s)) ∈ H) (r : ℝ) :
    j.good (fun s => warm (x s) r) := by
  apply j.congr (j.ray (thermalDir G A r) hx ?_ 1 zero_le_one)
  · intro s; rw [thermalDir_ray _ _ _ zero_le_one, one_mul]
  · simp only [busemann_thermalDir]
    exact H.neg_mem (H.smul_mem r hl)

include j in
lemma warm_lon (hl : (fun s => lon (x s)) ∈ H) (r : ℝ) :
    (fun s => lon (warm (x s) r)) ∈ H := by
  simp only [lon_warm]
  exact H.add_mem hl (j.const_mem _)

lemma warm_var (hx : j.good x) (hl : (fun s => lon (x s)) ∈ H)
    {t} (ht : t ∈ H) : j.good (fun s => warm (x s) (t s)) := by
  obtain ⟨r,hr⟩ := (j.bounded_mem ht).lower
  have h : (fun s => t s - r) ∈ H := H.sub_mem ht (j.const_mem _)
  have hn (s) : 0 ≤ t s - r := sub_nonneg.mpr (hr s)
  refine j.congr (j.ray_var (thermalDir G A 1) (warm_fixed j hx hl r) ?_ h hn) ?_
  · simp only [busemann_thermalDir, one_mul]
    exact H.neg_mem (warm_lon j hl r)
  · intro s; rw [thermalDir_ray _ _ _ (hn s), mul_one, warm_warm, add_sub_cancel]

lemma grade_good [EmHeatTheorem] [Control G] [Split G]
    {A L Q} (p : ALab.Flag (K := K) A L Q) {x : Ω → Em G L}
    (hx : j.EmGood x) {t : ℝ} (ht : 0 ≤ t)
    (bx : ∀ s, x s ∈ Set.Icc 0 (Em.c G L t))
    (hq : (fun s => rk ((x s).quot p)) ∈ H) :
    j.EmGood (fun s => (x s).quot p) ∧ j.EmGood (fun s => (x s).ker p) := by
  have e (s) : entropy p.piece (x s).state = -rk ((x s).quot p) := by
    rw [Em.rk_eq, Em.state_quot, p.lon_quot, neg_neg]
  have he : (fun s => entropy p.piece (x s).state) ∈ H := by
    simp only [e]; exact H.neg_mem hq
  have h : j.good (fun s => heat p.piece (x s).state t) :=
    j.ray (readDir G p.piece) hx he t ht
  have g : j.good
      (fun s => warm ((x s).quot p).state t ⊗ₑ ((x s).ker p).state) := by
    refine j.congr (j.push p.coord h) (fun s => ?_)
    apply Em.heat_split p (a := 0) (b := t)
    · rw [Em.caps_iff, Em.c_zero]; exact ⟨ht,bx s⟩
    · rw [sub_zero]
  refine ⟨?_, j.right g⟩
  exact j.congr (warm_fixed j (j.left g) (warm_lon j hq t) (-t)) (fun s => warm_neg ..)

public theorem heatGradeProof [EmHeatTheorem] : HeatGrade where
  warm j := warm_var j
  grade_diff j := grade_good j (.diff _)

end OAI.NumberTheory.Langlands.EN
