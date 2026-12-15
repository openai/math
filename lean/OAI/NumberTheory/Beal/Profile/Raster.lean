module
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Profile.Radial

public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Profile Cone ProbeCalculus MeasureTheory Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

/-- Weighted Bose measure, the sum over coordinates with individual frequency
scalings. -/
@[expose] def μShape (I : Sector) (S : Shape) (b : ℝ) : Measure ℝ :=
  Measure.sum (fun d => L.μ I (b / S.w d))

@[simp] lemma μShape_id (I : Sector) (b : ℝ) :
    L.μShape I .id b = L.μ I b := by
  simp [μShape, Shape.id]

abbrev Screen (I : Sector) (S : Shape) : Type 1 :=
  Probe L.series I (fun i => S.X (L.R i))

abbrev Raster : Type 1 :=
  ∀ (I : Sector) (S : Shape), ℝ → (ℝ → ℝ) → L.Screen I S

/-- Defining relations for interpreting profiles, before zoom.
Here frequency is physical (vertical); no rescaling yet. -/
structure RasterLaws (W : L.Raster) : Prop where
  const {I S a} : W I S a (fun _ => a) = Probe.tap (up a)
  hinge {I S a b} {s : ℝ} (hs : 0 < s) :
    W I S a (fun r => max a (b - s / r)) = L.query I S (up a) (up b) s
  defect {I S a f g} (hf : Radial a f) (hg : Radial a g) :
    (W I S a f).defect (W I S a g) =
      Asymptotic.const (U B) (∫ r, max (f r - g r) 0 ∂L.μShape I S 1)
  tilt {I S a b f} (hf : Radial a f) (hab : a ≤ b)
    {c : B} {k : ℝ} (hc : c ∈ L.O) (hk : L.av c = Real.exp (-k)) :
      (W I S a f).pull (up b) (fun i => S.scale (L.red i c)) =
        W I S b (fun r => max b (f r - k / r))
  res {I J : Sector} {S a f} (hf : Radial a f) (h : J ≤ I) :
    (W I S a f).res J = W J S a f
  shift {I S a f} (hf : Radial a f) (t : ℝ) :
    (W I S a f).shift (up t) = W I S (a + t) (fun r => f r + t)

private theorem raster_nonempty : Nonempty L.Raster :=
  ⟨fun _ _ a _ => Probe.tap (up a)⟩

/-- Radial profile probes, chosen to satisfy the laws if possible. -/
def raster : L.Raster :=
  haveI := L.raster_nonempty
  Classical.epsilon L.RasterLaws

theorem raster_choice (h : ∃ W, L.RasterLaws W) : L.RasterLaws L.raster :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Beal.LocalModel
