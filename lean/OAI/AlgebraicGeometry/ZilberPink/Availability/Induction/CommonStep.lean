module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.CenterProgram
public import OAI.AlgebraicGeometry.ZilberPink.Availability.RealizationBounds

/-!
# A common mixer for sample and center inductions

Insert spin when indicated. Active flag here is supplied
in de Rham coordinates. Using Sample or Center synchronization,
listen to measurements on all bands.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Grid Transport
open Function

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

structure InductionData (S : Scale) (v : ℕ) (N : ℕ → ℕ) (T : Type*) extends MeasurementSystem S.k v N T where
  good : S.Good
  window (t) : β t ∈ Set.Icc S.b₀ S.b₁
  origin : S.Pick
  pick : T → S.Pick
  turn : T → ★ℤ
  smoke : T → Option (★ℂ)
  light (t z) : smoke t = some z → Holds (Poly S.k) z

namespace InductionData

variable {S : Scale} {v : ℕ} {N : ℕ → ℕ} {T : Type*} (m : InductionData S v N T)
variable {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j}
variable {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
variable {A : T → ModuleFlag (★ℂ) i} {B : T → ModuleFlag (★ℂ) j}

def pipe (X : ComparisonFamily S.diagram i) (t : T) : GL i (★ℂ) :=
  (m.smoke t).elim 1 (X.spin (m.pick t))

def mix (X : ComparisonFamily S.diagram i) (D : S.Pick → GL i (★ℝ))
    (A : T → ModuleFlag (★ℂ) i) (t : T) : Case i :=
  ⟨push (m.pipe X t).val (push (X.P (m.pick t)).val (A t)),
   push (m.pipe X t).val (quiescent (X.H (m.pick t))),
   D (m.pick t)⟩

abbrev path (X : ComparisonFamily S.diagram i) (t) :=
  X.across (m.pick t) (m.turn t) m.origin (0 : ★ℤ)

/-- Our invariant, used jointly with the Solid property. -/
abbrev Heard (X : ComparisonFamily S.diagram i) (D) (A) :=
  m.toMeasurementSystem.Audible (m.mix X D A) (m.path X)

lemma pipe_both (a : S.Solid X D) (t) : Both (Poly S.k) (m.pipe X t) := by
  have := m.good.giant
  unfold pipe
  cases h : m.smoke t with
  | none => exact Both.one
  | some z => exact a.sound.spin _ _ (m.light t z h)

lemma pipe_sum (X : ComparisonFamily S.diagram i) (Y : ComparisonFamily S.diagram j) (t) :
    m.pipe (X.sum Y) t = glSum (m.pipe X t,m.pipe Y t) := by
  unfold pipe
  cases m.smoke t
  · exact (_root_.map_one glSum).symm
  · rfl

lemma steady (a : S.Solid X D) (w : ∃ n, ∀ t, Fits n (A t)) :
    Steady S.k (m.mix X D A) (m.path X) := by
  obtain ⟨n,w⟩ := w
  obtain ⟨l,h⟩ := a.sound.casts
  obtain ⟨d,c⟩ := a.admissible
  have := m.good.giant
  refine ⟨⟨n ⊔ l ⊔ d,fun t => ⟨(((w t).mono (by omega)).push
    (Units.isUnit _)).push (Units.isUnit _),
    ((h _).fits.mono (by omega)).push (Units.isUnit _),
    (c _).relax (.cost (by exact_mod_cast le_sup_right))⟩⟩, fun _ => a.sound.across ..⟩

abbrev frameIx (i : Type) [Fintype i] : FrameIx i :=
  .mk _ ((Fintype.equivFin i).trans (toIx _))

lemma add (a : S.Solid X D) (b : S.Solid Y E) (x : m.Heard X D A) (y : m.Heard Y E B) :
    m.Heard (X.sum Y) (fun p => glSum (D p,E p)) (fun t => (A t).plus (B t)) := by
  let := frameIx i
  let := frameIx j
  have h := MeasurementSystem.Heard.sum x y
  unfold Heard
  unfold path
  simp_rw [ComparisonFamily.across_sum]
  apply MeasurementSystem.Heard.audible
  convert h using 1
  funext t
  rw [mix,m.pipe_sum]
  obtain ⟨_,s⟩ := a.sound.casts
  obtain ⟨_,r⟩ := b.sound.casts
  simp only [ComparisonFamily.sum,glSum_val,(s _).read_sum (r _)]
  have eq : @ModuleFlag.plus (★ℂ) _ i j = pairTape := rfl
  erw [eq]
  rw [push_pair,push_pair,push_pair]
  rfl

end InductionData
end OAI.AlgebraicGeometry.ZilberPink.Availability
