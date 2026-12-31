module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Incidence
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Seed.Steer

/-!
# Unary strokes

A stroke is the ambient action underlying an individual feedback.
It acts compatibly on both the raw and migrated fabric.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio
open Filter Scale DC
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

variable (K) in
/-- A controlled unary fee. -/
structure Toll (x : ℕ) where
  fee : ℕ → Pole K
  nn : ∀ n, 0 ≤ fee n
  qp : QP' (fun n => Pole.width (fee n))

variable {x : ℕ}

namespace Toll
variable (t : Toll K x)

/-- Fee as an ordinary paint. -/
def stamp (n : ℕ) : Paint K := mark x (t.fee n)

variable (I : ℕ → Type)

theorem poleFit : PoleFit (fun n (_ : I n) => t.fee n) := by
  refine .of_nonneg (.of_forall fun n _ => t.nn n) ⟨_, t.qp, .of_forall fun n _ => ?_⟩
  exact le_of_eq (abs_of_nonneg (Pole.width_nonneg (t.nn n)))

def cost : HP I K := HP.mk _ (t.poleFit I)

/-- Fee lifted to a batch of rows. -/
def charge : HD I K := mark x (t.cost I)

theorem drawCost : Draw (t.cost I) (fun n _ => t.fee n) := HP.draw_mk ..

theorem draw : Draw (t.charge I) (fun n _ => t.stamp n) := (t.drawCost I).mark x

theorem cost_nonneg : 0 ≤ t.cost I :=
  (draw_zero.le (t.drawCost I)).mpr (.of_forall fun n _ => t.nn n)

theorem charge_nonneg : 0 ≤ t.charge I := mark_nonneg.mpr (t.cost_nonneg I)

theorem laid {J : Batch} (f : J.Mix) : Laid f (t.charge J) :=
  ((t.draw J).laid f).mpr (.of_forall fun _ _ _ _ => rfl)

end Toll

namespace Raw
variable (U : Raw P b T)

/-- A candidate ambient action, before checking costs. -/
abbrev Pen := ∀ n, Module.End (E n).R (U.M n)

/-- Respects ordinary sections at the specified fee. -/
def Stroke (t : Toll K x) (m : U.Pen) : Prop :=
  ∀ n d, P.Null d → U.X n d ≤ (U.X n (d + t.stamp n)).comap (m n)

def strokeBase (m : U.Pen) (n) : (U.base n).A.End := Lens.map (m n)

variable (I : ℕ → Type)

def strokeLane (m : U.Pen) : Module.End T.target.R (U.ambient I) :=
  T.flock fun n _ => m n

def strokeRaw (m : U.Pen) : (U.F I).A.End :=
  Lens.map (U.strokeLane I m)

def strokePool (m : U.Pen) : (U.pool I).A.End :=
  T.dcMap (fun n _ => U.strokeBase m n)

theorem stroke_migrate (m : U.Pen) (v) :
    (U.migrate I).f ((U.strokeRaw I m).f v) =
      (U.strokePool I m).f ((U.migrate I).f v) :=
  migrate_map ..

namespace Stroke
variable {U} {t : Toll K x} {m : U.Pen} (h : U.Stroke t m)
include h

theorem carriesBase (ok : U.OK) (n) :
    (U.base n).Carries (U.base n) (U.strokeBase m n) (t.stamp n) :=
  (ok.source n).toSeed.carries_mark (baseScore K) x (t.nn n) (m n)
    (fun d hd => h n d hd.1)

theorem carriesPool (ok : U.OK) :
    (U.pool I).Carries (U.pool I) (U.strokePool I m) (t.charge I) :=
  T.fleet_carries _ _ _ (t.draw I) (.of_forall fun n _ => h.carriesBase ok n)

theorem carriesRaw (ok : U.OK) :
    (U.F I).Carries (U.F I) (U.strokeRaw I m) (t.charge I) := by
  intro d v hv
  apply (ok.migrate_w _ _).mp
  rw [U.stroke_migrate]
  exact h.carriesPool I ok d ((ok.migrate_w d v).mpr hv)

end Stroke
end Raw
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

