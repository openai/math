module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.Subquotients
import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaledSplitting

/-! Center induction reduces to specialization. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Grid Transport
open Function

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

namespace Broadcast
variable {S : Scale} {v : ℕ} {N : ℕ → ℕ} (b : Broadcast S v N)
variable {X : ComparisonFamily S.diagram i} {D : S.Pick → GL i (★ℝ)} {F : ModuleFlag S.K i}

abbrev mixer : InductionData S v N b.U.Spot where
  toMeasurementSystem := b.station
  good := b.good
  window t := b.window t.1
  origin := b.refpt
  pick := b.visit
  turn _ := 0
  smoke _ := none
  light _ _ := nofun

abbrev see (F : ModuleFlag S.K i) (t) := F.vecScale (S.twist (b.visit t))

lemma mix (X : ComparisonFamily S.diagram i) (D) (F) :
    b.mixer.mix X D (b.see F) = fun t => scene X F D (b.visit t) := by
  funext t
  simp [InductionData.mix,InductionData.pipe,see,scene,push_one]

omit [DecidableEq i] in
lemma width (h : F.Good) : ∃ n, ∀ t, Fits n (b.see F t) :=
  (fits_of_good h).imp fun _ f _ => (fits_scale _).mpr f

lemma steady (a : S.Solid X D) (h : F.Good) :
    Steady S.k (fun t => scene X F D (b.visit t)) (b.travel X) := by
  rw [← b.mix]
  exact b.mixer.steady a (b.width h)

lemma read :
    b.Read X F D ↔ S.Solid X D ∧ F.Good ∧ b.mixer.Heard X D (b.see F) := by
  rw [InductionData.Heard,mix]
  exact ⟨fun h => ⟨h.toSolid,h.good,h.audible⟩,fun ⟨a,g,h⟩ => ⟨a,g,h⟩⟩

lemma salt (t : b.U.Spot) (x) :
    Holds (b.mixer.topCost t) (S.twist (b.visit t) x) :=
  (b.good.salt _ _).relax (b.good.puff_gap (b.window t.1)).poly

lemma whole [Tangent.Current]
    (sp : ∀ {i : Type} [Fintype i] [DecidableEq i] {X : ComparisonFamily S.diagram i} {F D},
      (mill S).LReal X F D → X.Still → b.Read X F.sp D) : b.Whole := by
  have := b.good.giant
  have := b.good.breeze_giant
  intro i _ _ X F D c
  rw [read]
  induction c with
  | sp h hs => exact b.read.mp (sp h hs)
  | plus _ _ ih ij =>
    obtain ⟨a,f,x⟩ := ih
    obtain ⟨d,g,y⟩ := ij
    refine ⟨a.sum d,f.plus g,?_⟩
    unfold see
    simp only [ModuleFlag.scale_plus]
    exact b.mixer.add a d x y
  | map _ hf hs dg ih =>
    obtain ⟨a,f,x⟩ := ih
    have d := a.map b.good hf hs dg
    have g := f.map hs
    exact ⟨d,g,b.mixer.onto a d (b.width g) hf hs dg
      (fun t => splitEpi_scale _ (b.salt t) f g rfl) x⟩
  | comap _ hf hi dg ih =>
    obtain ⟨d,g,y⟩ := ih
    have a := d.comap b.good hf hi dg
    have f := g.comap hi
    exact ⟨a,f,b.mixer.into a d (b.width f) hf hi dg
      (fun t => splitMono_scale _ (b.salt t) f g rfl) y⟩

end Broadcast
end OAI.AlgebraicGeometry.ZilberPink.Availability
