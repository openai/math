module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation

/-!
# Safe trace estimate API

Algebra for `Safe`: harmonic profiles rapid; vanishing off tones (in powers).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Fifth

variable [Epoch]

namespace Tone

variable {i j : ℋ ℤ}

theorem const {n : ℤ} (hn : n ≠ 0) : Tone n := ⟨Ev.all hn, tightWord_const _⟩

theorem one : Tone 1 := const one_ne_zero

theorem congr (hi : Tone i) (h : Ev (i = j)) : Tone j := by
  constructor
  · evt [hi.nonzero, h] with hn he
    rwa [← he]
  · intro C
    evt [hi.tight C, h] with hn he
    rwa [← he]

theorem neg (hi : Tone i) : Tone (-i) :=
  ⟨hi.nonzero.mono fun h => neg_ne_zero.mpr h, by simpa only [Int.natAbs_neg] using hi.tight⟩

theorem neg_iff : Tone (-i) ↔ Tone i :=
  ⟨fun h => h.neg.congr (Ev.all (neg_neg _)), neg⟩

theorem add (hi : Tone i) (hj : Tone j) (h : Ev (i + j ≠ 0)) : Tone (i + j) :=
  ⟨h, (hi.tight.add hj.tight).smaller (Ev.all (Int.natAbs_add_le ..))⟩

theorem mag (hi : Tone i) : K.Mag 0 (i : ℋ ℝ) := ⟨tone_bd hi.tight.le, tone_lo hi.nonzero⟩

end Tone

theorem sat_tone : Sat Tone := by
  have h : Sat fun i : ℋ ℤ => tightWord i.natAbs := by
    unfold tightWord
    exact Sat.all fun C => .ev (fun i : ℤ => C * i.natAbs ≤ Nword)
  exact ((Sat.ev (fun i : ℤ => i ≠ 0)).and h).iff fun _ =>
    ⟨fun hn => .mk hn.1 hn.2, fun hn => ⟨hn.nonzero, hn.tight⟩⟩

variable {f g : ℋ HTrace} {c c' d d' b : ℝ}

namespace Safe

theorem pays (hf : Safe d c f) : K.TrPays c f := fun n => (hf.rapid n).pays

theorem mono (hf : Safe d c f) (hd : d ≤ d') (hc : c' ≤ c) : Safe d' c' f :=
  ⟨fun n => (hf.rapid n).mono hd hc, hf.tight⟩

theorem renew (hf : Safe d c f) (h : K.TrPays c' f) : Safe d c' f :=
  ⟨fun n => (hf.rapid n).renew (h n), hf.tight⟩

theorem renew_cap (hf : Safe d c f)
    (h : ∀ n : ℋ ℤ, (View.all K _).Cap d' (f n)) : Safe d' c f :=
  ⟨fun n => (hf.rapid n).renew_cap (h n), hf.tight⟩

theorem congr (hf : Safe d c f) (h : Ev (f = g)) : Safe d c g :=
  ⟨fun n => (hf.rapid n).congr (h.mono fun e => congrFun e _),
   fun n hn => (hf.tight n hn).congr (h.mono fun e => congrFun e _)⟩

theorem of_similar (hf : Safe d c f) (hg : Safe d' c' g) (h : K.TrSimilar f g) :
    Safe d c g :=
  ⟨fun n => (hf.rapid n).of_similar (hg.rapid n) (h n), hg.tight⟩

theorem zero : Safe d c 0 := ⟨fun _ => .zero, fun _ _ => .zero⟩

theorem add (hf : Safe d c f) (hg : Safe d c g) : Safe d c (f + g) :=
  ⟨fun n => (hf.rapid n).add (hg.rapid n), fun n hn => (hf.tight n hn).add (hg.tight n hn)⟩

theorem sub (hf : Safe d c f) (hg : Safe d c g) : Safe d c (f - g) :=
  ⟨fun n => (hf.rapid n).sub (hg.rapid n), fun n hn => (hf.tight n hn).sub (hg.tight n hn)⟩

theorem neg (hf : Safe d c f) : Safe d c (-f) :=
  ⟨fun n => (hf.rapid n).neg, fun n hn => (hf.tight n hn).neg⟩

theorem star (hf : Safe d c f) : Safe d c (star f) :=
  ⟨fun n => (hf.rapid n).star, fun n hn => (hf.tight n hn).star⟩

theorem flip (hf : Safe d c f) : Safe d c f.flip :=
  ⟨fun n => (hf.rapid (-n)).star,
   fun n hn => (hf.tight (-n) (Tone.neg_iff.not.mpr hn)).star⟩

variable {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] {r : ℋ 𝕜}

theorem smul (hf : Safe d c f) (hr : K.Bd b r) : Safe d (c - b) (r • f) := by
  constructor <;> simp only [Pi.smul_apply]
  · exact fun n => (hf.rapid n).smul hr
  · exact fun n hn => (hf.tight n hn).smul hr.modt

theorem smul_zero (hf : Safe d c f) (hr : K.Bd 0 r) : Safe d c (r • f) :=
  (hf.smul hr).mono le_rfl (sub_zero _).ge

variable {I : Type*} {s : ℋ (Finset I)} {u : ℋ (I → HTrace)}

theorem sum (s : Finset I) (h : ∀ i ∈ s, Safe d c (u i)) : Safe d c (∑ i ∈ s, u i) := by
  constructor <;> simp only [Finset.sum_apply]
  · exact fun n => .sum _ fun i hi => (h i hi).rapid n
  · exact fun n hn => .sum _ fun i hi => (h i hi).tight n hn

theorem hsum (hs : K.Bd b (s.card : ℋ ℝ)) (h : ∀ i : ℋ I, Ev (i ∈ s) → Safe d c (u i)) :
    Safe d (c - b) (∑ i ∈ s, u i) := by
  constructor <;> simp only [Finset.sum_apply]
  · exact fun n => .hsum hs fun i hi => (h i hi).rapid n
  · exact fun n hn => .hsum hs.modt fun i hi => (h i hi).tight n hn

theorem hsum_zero (hs : K.Bd 0 (s.card : ℋ ℝ)) (h : ∀ i : ℋ I, Ev (i ∈ s) → Safe d c (u i)) :
    Safe d c (∑ i ∈ s, u i) :=
  (hsum hs h).mono le_rfl (sub_zero _).ge

theorem pcoeff {m : PlotKind} {v : ℋ (ℝ → HTrace)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → Safe d c (v t)) (j : ℋ ℤ) :
    Safe d c (K.pcoeff m v j) := by
  constructor <;> simp only [Scale.pcoeff, Finset.sum_apply, Pi.smul_apply]
  · intro n
    exact Scale.Rapid.pcoeff (u := fun t => v t n) (fun t ht => (h t ht).rapid n) j
  · intro n hn
    exact Scale.Vanish.pcoeff (u := fun t => v t n) (fun t ht => (h t ht).tight n hn) j

end Safe

theorem safe_pulse {n : ℋ ℤ} {u : ℋ Profile} (hn : Tone n) (hu : K.Rapid d c u) :
    Safe d c (pulse n u) := by
  constructor
  · intro i
    rcases Scale.pulse_cases n i with ⟨_, e⟩ | e
    · exact hu.congr (e.mono fun e => (e _).symm)
    · exact Scale.Rapid.zero.congr (e.mono fun e => (e _).symm)
  · intro i hi
    rcases Scale.pulse_cases n i with ⟨e, _⟩ | e
    · exact (hi (hn.congr (e.mono fun e => e.symm))).elim
    · exact Scale.Vanish.zero.congr (e.mono fun e => (e _).symm)

theorem sat_safe (d c : ℝ) : Sat (Safe d c) := by
  let R (f : ℋ HTrace) (n : ℋ ℤ) := K.Rapid d c (f n)
  let T (f : ℋ HTrace) (n : ℋ ℤ) := ¬ Tone n → K.Vanish (f n)
  have hR : Sat fun f : ℋ HTrace => ∀ n : ℋ ℤ, R f n :=
    Sat.all_seq (R := R) ((K.sat_rapid d c).comp fun x : HTrace × ℤ => x.1 x.2)
  have hT : Sat fun f : ℋ HTrace => ∀ n : ℋ ℤ, T f n := by
    apply Sat.all_seq (R := T)
    exact ((sat_tone.comp fun x : HTrace × ℤ => x.2).or
      (K.sat_vanish.comp fun x : HTrace × ℤ => x.1 x.2)).iff fun _ => or_iff_not_imp_left
  exact (hR.and hT).iff fun _ =>
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.rapid, h.tight⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
