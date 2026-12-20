module

public import OAI.NumberTheory.HeckeWeil.Prism.Bell
public import OAI.NumberTheory.HeckeWeil.Prism.Therm
public import OAI.NumberTheory.HeckeWeil.Prism.Sensor
public import OAI.NumberTheory.HeckeWeil.Prism.PL.FinSup
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

/-- Affine mask (unnormalized data). -/
structure Mask (S : Type) where
  /-- Number of side branches. -/
  n : ℕ
  /-- Head pair. -/
  main : Pair S
  /-- Side pairs. -/
  branch : Fin n → Pair S

variable {S A K : Type} [Field K] {T : Tariff K}

namespace Mask

/-- Main clause strictly lowest at zero. -/
def Good (m : Mask S) : Prop := ∀ i, m.main.b < (m.branch i).b

/-- One-clause mask. -/
def tap (a : Pair S) : Mask S := ⟨0, a, Fin.elim0⟩

/-- Indices of coefficients: none records the carried (payload)
degree; other slots record the degrees read out from auxiliary roots. -/
abbrev Data (m : Mask S) := Option (Fin m.n) → ℕ

/-- Degree seen by main leg. -/
def total (m : Mask S) (d : m.Data) : ℕ := ∑ i, d i

/-- Cell observations. -/
def raster (m : Mask S) : View S m.Data :=
  View.copy m.main.site m.total ⊔ View.join fun i =>
    View.copy (m.branch i).site (· (some i))

/-- Score before normalization. -/
def cellScore (m : Mask S) (d : m.Data) : ℝ :=
  m.total d * m.main.b + ∑ i, d (some i) * (-(m.branch i).b)

/-- Raw packet. -/
def raw [CommRing A] (m : Mask S) (y : A) : Feature S A where
  X := m.Data
  v := m.raster
  sep := by
    intro x z h
    have ht : m.total x = m.total z := (h m.main.site).1 rfl
    have hi (i) : x (some i) = z (some i) := (h (m.branch i).site).2 i rfl
    funext i
    cases i with
    | some i => exact hi i
    | none => simpa [total, Fintype.sum_option, hi] using ht
  s := m.cellScore
  hs := by
    apply View.Score.add
    · refine .site m.main.site fun x y h => ?_
      rw [show m.total x = m.total y from h.1 rfl]
    · refine scoreWeightSum
        (fun (i : Fin m.n) (d : m.Data) => (d (some i) : ℝ) * _) _ ?_
      intro i _
      refine .site (m.branch i).site fun x y h => ?_
      rw [show x (some i) = y (some i) from h.2 i rfl]
  val d := Nat.multinomial Finset.univ d * y ^ d none

/-- Clause endpoint. -/
def pair (m : Mask S) (i : Option (Fin m.n)) : Pair S := i.elim m.main m.branch

/-- Mask exposure. -/
def profile [NormedAddCommGroup S] [InnerProductSpace ℝ S] (m : Mask S) : PL S :=
  finInf fun i => (m.pair i).pl

/-- Normalizer. -/
def normer (m : Mask Site) : ℝ := ∫ x, m.main x - m.profile x ∂bose 0

/-- Play packet. -/
def play [CommRing A] (m : Mask Site) (y : A) : Feat A :=
  (m.raw y).shift (-m.normer)

/-- Play as bell. -/
def packet [CommRing A] [Algebra K A] (m : Mask Site) (P : Price Site T) (y : A) :
    Bell P A := bell P (m.play y)

end Mask

/-- Numbered family of readings on one signal. -/
structure Bank (S : Type) where
  /-- Number of masks. -/
  n : ℕ
  /-- Clauses. -/
  mask : Fin n → Mask S

namespace Bank

/-- All good masks. -/
def Good (b : Bank S) := ∀ i, (b.mask i).Good

/-- Play packet. -/
def play [CommRing A] (b : Bank Site) (y : A) : Feat A :=
  Feature.prod fun i => (b.mask i).play y

/-- Play as bell. -/
def packet [CommRing A] [Algebra K A] (b : Bank Site) (P : Price Site T) (y : A) :
    Bell P A := bell P (b.play y)

/-- Total exposure including any pre-paid level. -/
def raise [NormedAddCommGroup S] [InnerProductSpace ℝ S] (b : Bank S) (f : PL S) : PL S :=
  finSup fun i : Option (Fin b.n) => i.elim f fun j => (b.mask j).profile

/-- All main intercepts strictly lower than given level. -/
def Below (b : Bank S) (r : ℝ) : Prop := ∀ i, (b.mask i).main.b < r

end Bank

/-- Tap packet. -/
def tapFeat [CommRing A] (y : A) (a : Pair S) : Feature S A :=
  .atom a.site (fun n : ℕ => n * a.b) (fun n => y ^ n)

variable [CommRing A] [Algebra K A] {P : Price Site T}

/-- Bell of a tap. -/
def tap (P : Price Site T) (y : A) (a : Pair Site) : Bell P A := bell P (tapFeat y a)

namespace Bell

/-- Single-mask suppression. -/
def Mute (x : Bell P A) (y : A) (f : PL Site) : Prop :=
  ∃ m : Mask Site, m.Good ∧ f = m.profile ∧ x * m.packet P y = x

/-- Possible exposures. -/
abbrev Read (x : Bell P A) : A → PL Site → Prop := Infers (shade T) x.Mute

end Bell

end OAI.NumberTheory.HeckeWeil.Prism
