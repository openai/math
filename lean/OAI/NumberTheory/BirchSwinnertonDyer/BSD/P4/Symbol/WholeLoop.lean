module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Whole

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
open Common TruncPath
open scoped Analytic

variable {V : Coeff}

def IntegralLoop (s : Symbol V) : Prop := ∃ w : V.ι → ℤ, s = loop V (fun i => w i)

/-- Integral-loop columns already have integral backing, so require
no denominator clearing (no pushout by D > 1). -/
lemma Backed.whole_loop {s : Symbol V} (hs : s.Backed) (h : IntegralLoop s) :
    Nonempty s.Whole := by
  obtain ⟨w,rfl⟩ := h
  obtain ⟨_,_,h⟩ := (backed_zero V).clear
  rw [smul_zero] at h
  obtain ⟨W⟩ := h
  rw [← zero_add (loop ..)] at hs ⊢
  have H : (Label.mk (W.label.z - aug.smulRight w)).read ℚ =
      W.t - aug.smulRight (fun i => (w i : ℚ)) := by
    rw [← W.label_rat]
    ext x i
    simp [Label.read_cls]
  exact ⟨W.toBacking.addLoop _, hs, ⟨W.label.z - aug.smulRight w⟩, H⟩

lemma Backed.prepare {s : Symbol V} (hb : s.Backed) :
    ∃ d : ℕ, 0 < d ∧ Nonempty ((d : ℚ) • s).Whole ∧
      ((s.IntegralLoop ∨ Nonempty s.Whole) → d = 1) := by
  by_cases h : s.IntegralLoop ∨ Nonempty s.Whole
  · exact ⟨1, by decide, by simpa using h.elim hb.whole_loop id, fun _ => rfl⟩
  · obtain ⟨_, hd, hw⟩ := hb.clear
    exact ⟨_,hd,hw, fun p => (h p).elim⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
