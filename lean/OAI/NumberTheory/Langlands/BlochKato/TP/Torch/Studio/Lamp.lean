module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Watts
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Move

/-!
# Scalar lamps in the literal model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First
open Filter _root_.NumberField

variable {F : GField} {q : Pin}

lemma beam_exists [InkAPI] (hq : 0 ≤ q) (hp : q.Through F) :
    ∃ α : ℕ → 𝓞 F, Given q α := by
  let d := Pin.width q
  obtain ⟨z,hz⟩ := exists_stamp ((sky_through d F).sub hp)
    (by rw [map_sub,sky_width,sub_self])
  obtain ⟨C,hC⟩ := hz.ink
  have hint (n) : ∃ b : 𝓞 F, F.emb b = z n := by
    obtain ⟨y,hy⟩ := LField.mem_subfield.mp (hz.desc n)
    have hu : ∃ b : 𝓞 F, (b : F) = y := by
      apply can_seal
      intro x hx
      rw [hy]
      apply (hC n).small x hx
      rw [Voice.smul_apply,Voice.sub_apply,sky_finite hx]
      exact mul_nonpos_of_nonneg_of_nonpos (fac_pos n).le (sub_nonpos.mpr (hq x))
    obtain ⟨b,rfl⟩ := hu
    exact ⟨b,hy⟩
  choose α hα using hint
  refine ⟨α, fun ε he => ?_⟩
  filter_upwards [(hz.move (u := U.ultra) uLate).plays ε he] with n hn x
  rw [hα]
  exact hn x

variable {α : ℕ → 𝓞 F}

lemma givenMove (h : Given q α) :
    Move U.ultra F (sky (Pin.width q) - q) (fun n => F.emb (α n)) :=
  ⟨.of_forall fun _ => F.emb_mem_subfield _, h⟩

lemma lampBound (hq : 0 ≤ q) (h : Given q α) {g} (m : (frame g).Axes) :
    Bound (lamp m α) (Pin.width q) := by
  classical
  refine watts.mpr fun e he => ?_
  filter_upwards [h _ (sub_pos.mpr he)] with n hn i j x hx
  rcases eq_or_ne i j with rfl|hne
  · rw [lamp,Matrix.diagonal_apply_eq]
    refine (hn x).2.trans ?_
    rw [cap, Voice.sub_apply, sky_arch hx, speck_arch hx, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ q x from hq x]) (fac_pos _).le
  · rw [lamp, Matrix.diagonal_apply_ne _ hne, show ((0 : 𝓞 F) : F) = 0 from rfl, map_zero, map_zero]
    exact (Real.exp_pos _).le

lemma times_sky_pin {μ : Type} [Finite μ] (a : μ → ℝ) (hq : 0 < q) {s v w : ℝ}
    (hs : 0 ≤ s) (hd : w - v = Pin.width (s • q)) (h : Given (s • q) α) :
    times (wick U.ultra (fun n => F.emb (α n))) (deck U.ultra F (sky v) a) =
      (Dial.pin q).lit U.ultra F (sky w) a s := by
  rw [Dial.lit_pin hq, deck, (givenMove h).times_book, deck, tuck, max_eq_left hs, ← hd]
  congr 1
  unfold sky
  rw [sub_smul]
  abel

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
