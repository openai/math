module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarCharges -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum

-- internal

/-! # Subpower-length words do not worsen bounds -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo

set_option autoImplicit false

open Far

variable {b : ℝ} {x : ℋ (X 4)} {w : ℋ Word}

/-- Sum of absolute multiplicities bounded at power zero (`K`). -/
abbrev Short (w : ℋ Word) := Fifth.Small (mass w)

lemma Short.supp (h : Short w) : Fifth.Small w.support.card := /-impl-/
  h.mono (by evt []; exact mass_card _)

lemma Short.coeff (h : Short w) (k : ℋ Addr) : K.Bd 0 (Int.cast (R := ℝ) (w k)) := /-impl-/ by
  refine Scale.Bd.mono_left h ?_
  evt []
  simpa using (Nat.cast_le (α := ℝ)).mpr (natAbs_le w k)

section Eval
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (Addr → F)}

lemma eval_bd (hw : Short w)
    (h : ∀ k : ℋ Addr, Ev (k ∈ w.support) → K.Bd b (f k)) :
    K.Bd b (eval f w) := /-impl-/ by
  apply Scale.Bd.hsum_zero hw.supp
  intro k hk
  simp only [← Int.cast_smul_eq_zsmul ℝ]
  simpa only [zero_add] using (hw.coeff k).smul (h k hk)

lemma eval_fine (hw : Short w)
    (h : ∀ k : ℋ Addr, Ev (k ∈ w.support) → ¬ K.Lo b (f k)) :
    ¬ K.Lo b (eval f w) := /-impl-/ by
  intro lo
  have ex : Ev (∃ k, k ∈ w.support ∧ ∀ j ∈ w.support, ‖f j‖ ≤ ‖f k‖) := by
    evt [lo.ne_zero] with e
    have ne : w ≠ 0 := fun hz => e (hz ▸ eval_zero _)
    exact w.support.exists_max_image _ (by simpa using ne)
  simp only [Ev.exists_iff, Ev.and_iff, Ev.forall_iff, Ev.imp_iff] at ex
  obtain ⟨k, hk, ge⟩ := ex
  obtain ⟨_, lt, z⟩ := Scale.not_lo_iff.mp (h k hk)
  exact lt.not_ge (lo.le (eval_bd hw fun j hj => z.mono_left (ge j hj)))

lemma eval_gsym {f : ℋ (Addr → X 4 → F)} {u : ℋ (Fin 4 → ℝ)} {t : ℋ ℝ} (hw : Short w)
    (h : ∀ k : ℋ Addr, Ev (k ∈ w.support) → K.g.Sym ⊤ (f k) x u t) :
    K.g.Sym ⊤ (fun y => eval (fun k => f k y) w) x u t := /-impl-/ by
  apply Gauge.Sym.hsum_one (f := fun k y => w k • f k y) (Scale.Bd.zero_iff.mp hw.supp)
  intro k hk
  simp only [← Int.cast_smul_eq_zsmul ℝ]
  simpa only [one_mul] using (Gauge.Sym.const (Scale.Bd.zero_iff.mp (hw.coeff k))).smul (h k hk)

end Eval

variable [Epoch] {q : ℋ Charge}

lemma word_le (h : Ev (q ∈ carrier.charges)) (v : ℋ Vertex) :
    Ev (mass (q.word board v) ≤ Nword) := /-impl-/ by
  evt [h]; simpa only [Charge.mass_word] using (mem_charges.mp h).2

lemma word_short (h : Ev (q ∈ carrier.charges)) (v : ℋ Vertex) :
    Short (q.word board v) := /-impl-/
  Fifth.Small.mono Nword_bd (word_le h v)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo
