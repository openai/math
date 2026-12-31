module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tickets
import OAI.Analysis.Langlands.Age.Score.Kernel

/-! # The single-ticket case of the budget rule -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {D : Deck} {L : Layer R D} {w : D.X → R.M.Space}

lemma Spectrum.fare_smul (R : Spectrum ι) (w : D.X → R.M.Space)
    (c : ℝ) (f : Age R.G) (x : D.X) :
    R.fare w (c • f) x = c * R.fare w f x := by
  unfold fare
  rw [map_smul, map_smul, map_smul, real_inner_smul_left]
  simp only [smul_eq_mul]
  ring

lemma Spectrum.r_zero (R : Spectrum ι) : R.M.r 0 = 0 := by
  simpa using (Age.Score.Test.zero (M := R.M)).r_smul R.valid.toSound 0

lemma Spectrum.Tile.H {f : Age R.G} (hf : R.Tile f) : 0 ≤ Age.H f :=
  Age.H_nonneg hf.nonneg

lemma Spectrum.Tile.V {f : Age R.G} (hf : R.Tile f) : 0 ≤ Age.V f :=
  Age.V_nonneg hf.nonneg

lemma Stamp.γ_nonneg (g : Stamp D) (x) : 0 ≤ g.γ x :=
  le_trans (by positivity) (g.discrepancy x)

lemma Slot.Place.pos {s : Slot L} (i : s.Place) : 0 < s.f i.z := i.1.pos

lemma Exchange.single (E : Exchange L w) (j : Station D) {c B C : ℝ}
    {s : Slot L} {t : Ticket s} (hc : 0 < c) (ht : E.valid c t)
    (h₁ : ∀ i, t.fee j j false (c • s.f) c i ≤ B + C * Age.u i.z) :
    j.a * j.b * (t.prize - c * R.fare w s.f j.z) ≤
      j.a * j.b * j.S + B * (c * Age.H s.f) + C * (c * Age.V s.f) := by
  have := E.budget j j false (fun _ : Unit => s) (fun _ => t) (c • s.f) B C hc
    (by simp) (by simp) (fun _ => ht) (fun _ => h₁)
  simpa [Spectrum.fare_smul] using this

lemma Ticket.one_fee {s : Slot L} (t : Ticket s) (j : Station D) (c : ℝ) (i : s.Place) :
    t.fee j j false (c • s.f) c i =
      test j false t i +
      (j.a * Age.H s.f + j.b * Age.V s.f) * (j.a + j.b * Age.u i.z) * c *
        ((t.st i).η j.z ^ 2 / 2) +
      j.a * j.b * (t.toll i - c * R.M.r s.f i.z * (t.st i).γ j.z) := by
  simp only [fee, sub_self, R.r_zero, Pi.zero_apply, map_smul,
    s.tile.test.r_smul R.valid.toSound, Pi.smul_apply, smul_eq_mul]
  ring


lemma Stamp.excess (g : Stamp D) (y z : D.X) :
    g.γ y - g.γ z - halfDist y z ≤ g.η z * dist y z :=
  (sub_le_iff_le_add'.mpr (g.change z y z))

lemma Stamp.cost (g : Stamp D) (y z : D.X) :
    g.γ y - g.γ z ≤ g.η y * dist y z := by
  simpa using g.change y y z

end OAI.NumberTheory.Langlands.BlochKato.SR
