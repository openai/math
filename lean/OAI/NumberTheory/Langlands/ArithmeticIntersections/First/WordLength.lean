module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.SlitLimit
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.ArithmeticGeometry.Langlands.PairIntersectionFormula
import OAI.NumberTheory.Langlands.FirstInk
import OAI.ArithmeticGeometry.Langlands.WordMap
import OAI.NumberTheory.Langlands.Digit.OrdinaryModel

/-!
# Size of a slit word; exact ordinary slot cost
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands


open Digit OrdFrame Filter Topology

variable {F : GField} {p : ℕ} [Fact p.Prime] (σ : F →+* Cp p)

theorem vertical_boxWord (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] :
    BoxWord p (p : AinfOrder p K) (Module.finrank ℚ K) := by
  simpa only [map_natCast,mul_one] using (BoxLetter.p_letter p).word.order K

variable [BoxBranchAPI]

theorem seed_letter (z : ℤ × F.G) : BoxLetter p (seed σ z) :=
  (BoxBranchAPI.branch ..).letter

theorem word_boxWord (m : ℤ × F.G →₀ ℕ) :
    BoxWord p (word σ m) (m.sum fun _ x => x) :=
  BoxWord.prod _ (fun z _ => by
    simpa using (seed_letter σ z).word.pow (m z))

theorem wordV_boxWord (k : ℕ) (m : ℤ × F.G →₀ ℕ) :
    BoxWord p ((p:AinfOrder p F) ^ k * word σ m) (Module.finrank ℚ F * k + m.sum fun _ x => x) :=
  ((vertical_boxWord ..).pow _).mul (word_boxWord ..)

theorem slot_boxWord (X : Profile F.G) (v : ℕ → ℕ) (n : ℕ) (u : ℝ) :
    BoxWord p ((p:AinfOrder p F) ^ v n * word σ (rollN X p u n.factorial)) (slotDegree X p v n u) :=
  wordV_boxWord ..

variable {o : OrdFrame} (m : Axes o) {W : Width o}
  {X : Profile F.G} {v : ℕ → ℕ} {H s : ℝ}


theorem slot_boxGap_top (pure : W.Pure p)
    {n : ℕ} {u : ℝ} (hr : 0 ≤ roundDepth p n.factorial H u)
    (h : ((W.L n : ℕ) : AinfOrder p F) ∈ slotIdeal σ X v H n u) :
    boxGap p (std p _) (slotV σ m W X v H n u) =
      Fintype.card (m.ι n) *
        (slotDegree X p v n u * ((roundDepth p n.factorial H u : ℝ) * logP p)) := by
  have := pure.vec F m n
  exact (ink_gap_std _ _ h).trans (congrArg _ ((slot_boxWord ..).length hr))

theorem slotV_gap_std (pure : W.Pure p) (hX : X.Step) (hH : 0 ≤ H)
    (hv : Tendsto (fun n => (v n : ℝ) / n.factorial) o.U.f (𝓝 (s / logP p)))
    (h : Precise W (slotIdeal σ X v H)) :
    (o.digitScale.geom p (vec F m W)).gap (o.digitScale.geom p _).std (slotV σ m W X v H) =
      m.ρ * Module.finrank ℚ F * H * (X.mass + s) := by
  apply gap_of_slotDegree m hX _ (fun n => stepOn_roundDepth ..) hv
  have hr : ∀ᶠ n in o.U.f, ∀ u, 0 ≤ roundDepth p n.factorial H u := by
    rcases hH.eq_or_lt with rfl|hh
    · simp [roundDepth]
    filter_upwards [o.digitScale.tends.eventually
      (eventually_roundDepth p hh (lt_add_one _))] with n hn u
    apply (Rat.cast_nonneg (K := ℝ)).mp
    apply nonneg_of_mul_nonneg_left _ (logP_pos p)
    simpa only [mul_zero,zero_mul] using (hn u).1
  filter_upwards [hr,h] with n hn hn' u hu
  exact slot_boxGap_top σ m pure (hn u) (hn' u hu)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
