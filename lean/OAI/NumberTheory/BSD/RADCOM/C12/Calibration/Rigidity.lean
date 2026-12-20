module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Condition
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Gauges

/-!
# Calibration tasks: Gauges, rigidity, score identification
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}
  {L : c.FineLabel} {d : c.Condition} {g : Gauges c.S Z}

/-- Gauge accounting. -/
structure Accounts (L : c.FineLabel) (d : c.Condition) (g : Gauges c.S Z) : Prop where
  weight (J) : g.weight J = len (L.cut J)
  mass (E) : g.mass E = len ((L.tensor L).cut E)
  unary (ρ J x) : D.d ((d.unary ρ J).obj (c.unaryLine x)) =
    g.weight J * g.unary ρ J (fun i => x i) ^ 2
  pair (ρ τ E x y) : D.d ((d.pair ρ τ E).obj (c.pairLine x y)) =
    g.deg ρ τ E (fun i => x i) (fun i => y i)

class GaugesThm : Prop where
  exists_gauges {D : Coh} [D.Core] [D.C.Linear KB]
    {a : ℕ} {I : Type} [Fintype I] {Z : Type*} {s : Z → ℍ} (hs : ∀ z, s z ≠ 0)
    {c : CalBase D a I Z} {L : c.FineLabel} {d : c.Condition} :
    c.Good s → c.FineAction L → d.Good L →
    ∃ g : Gauges c.S Z, g.Sound s ∧ Accounts L d g

def reading (c : CalBase D a I Z) (s : Z → ℍ) (ρ : Setting Z)
    (x : I → ℤ) (l : c.S.Fine) : QCol (Fin a) :=
  c.S.read (ρ.val s) l (fun i => x i)

/-- Slopes match the score on unary signed theta lines. -/
structure Rigid (d : c.Condition) (s : Z → ℍ) (σ : QCol (Fin a) → ℝ) : Prop where
  call (ρ x) {k : ℤ} (hk : k = 1 ∨ k = -1) {J} (hJ : MeasurableSet J) (t : ℝ)
      (h : ∀ l ∈ J, k * σ (c.reading s ρ x l) ^ 2 ≤ t) :
    (D.slope ((d.unary ρ J).obj (k • c.unaryLine x))).call t = 0
  put (ρ x) {k : ℤ} (hk : k = 1 ∨ k = -1) {J} (hJ : MeasurableSet J) (t : ℝ)
      (h : ∀ l ∈ J, t ≤ k * σ (c.reading s ρ x l) ^ 2) :
    (D.slope ((d.unary ρ J).obj (k • c.unaryLine x))).put t = 0

class RigidityThm : Prop where
  rigid {D : Coh} [D.Core] [D.C.Linear KB]
    {a : ℕ} {I : Type} [Fintype I] {Z : Type*} {s : Z → ℍ}
    {c : CalBase D a I Z} {L : c.FineLabel} {d : c.Condition}
    {g : Gauges c.S Z} {R σ} :
    d.Good L → g.Sound s → Accounts L d g →
    g.FineBound s R → g.Score s R σ → Rigid d s σ

structure Calibrated (L : c.FineLabel) (d : c.Condition) (g : Gauges c.S Z)
    (s : Z → ℍ) (R : ℝ) (l : c.S.Fine) : Prop where
  sound : g.Sound s
  accounts : Accounts L d g
  fine : g.FineBound s R
  score : g.Score s R (‖·‖)
  rigid : Rigid d s (‖·‖)
  ball {r : ℝ} : 0 < r → g.Thick (Metric.ball l r)

class CalibrateThm : Prop where
  calibrate {D : Coh} [D.Core] [D.C.Linear KB]
    {a : ℕ} {I : Type} [Fintype I] {Z : Type*} [One Z] {s : Z → ℍ}
    (hs : ∀ z, s z ≠ 0) (hs' : s 1 = 1)
    {c : CalBase D a I Z} {L : c.FineLabel} {d : c.Condition} {Out : D.G.Cut → Prop} :
    c.Good s → c.FineAction L → d.Good L → c.Prefix Out → (∀ J, Out (L.cut J)) →
    ∃ g R l, Calibrated L d g s R l

namespace Accounts

variable [D.C.Linear KB] (ha : Accounts L d g) (hd : d.Good L)
include ha hd

lemma rank (ρ J l) : D.r ((d.unary ρ J).obj l) = g.weight J :=
  ((hd.unary ..).rank _).trans (ha.weight _).symm

variable (ρ τ : Setting Z) {J K : Set c.S.Fine}

lemma rect_rank (hJ : MeasurableSet J) (hK : MeasurableSet K) (l) :
    D.r ((d.rect ρ τ J K).obj l) = g.mass (J ×ˢ K) :=
  ((hd.rect ρ τ hJ hK).rank _).trans (ha.mass _).symm

lemma rect (hJ : MeasurableSet J) (hK : MeasurableSet K) (x y) :
    D.d ((d.rect ρ τ J K).obj (c.pairLine x y)) =
      g.deg ρ τ (J ×ˢ K) (fun i => x i) (fun i => y i) := by
  rw [← ha.pair, (hd.rect ρ τ hJ hK).d, (hd.pair ..).d]

end Accounts
end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
