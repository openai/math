module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Enamel
import OAI.NumberTheory.Langlands.Reservoir.ReservoirFF
import OAI.NumberTheory.Langlands.Reservoir.River.Gauge

/-! Effective lift and its temperature/catch estimate. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

namespace Auric.Inertial

open DG UpperHalfPlane
variable {x : Auric K S A U} [U.CI]

abbrev Tap (x : Auric K S A U) :=
  ∀ w, (x.port w).C.Obj ⥤ (D U (line A) w).Obj

variable (X : x.Inertial)

abbrev road (w : Width) := X.ship.actor w

abbrev harborBay (w : Width) := (X.ship.flotilla w).bay

structure Tapped (T : Tap x) : Prop where
  ping (w) : River.Ping (x.port w) w (X.road w) (T w)
  bounded (w) : ∃ c : ℝ, 0 ≤ c ∧ ∀ v,
    (dPrice U (line A) w).mass ((T w).obj v) ≤ c * ((x.dial w).price I).mass v
  tack {d w : Width} (h : d ≤ w) (v) :
    Nonempty ((dWide U (line A) h).obj ((T d).obj v) ≅ (T w).obj ((x.tack d w).obj v))

abbrev Screen (T : Tap x) (w : Width) :=
  River.Gauge (X.harborBay w) w (T w)

variable {X} {T : Tap x}

lemma Tapped.screen (t : X.Tapped T) (w) : Nonempty (X.Screen T w) := by
  obtain ⟨c, h, b⟩ := t.bounded w
  exact (t.ping w).gauge _ (X.pos.slice I) h b

lemma Tapped.matte (t : X.Tapped T) {w} (s : X.Screen T w) :
    Matte (X := X) (w := w) s.probe.h where
  layer k := by
    obtain ⟨c, h, b⟩ := t.bounded w
    exact ⟨k, c*k, fun d v =>
      River.Gauge.profile (d := d) (k := k) (X := v) (t.ping w) _ (X.pos.slice I) h b s⟩
  wide {d} h v u i := by
    obtain ⟨p⟩ := t.screen d
    have full := (cmp_ff U (line A) w).1
    have faith := (cmp_ff U (line A) w).2
    refine ⟨p.probe.obj u, ⟨(cmp U (line A) w).h.preimageIso ?_⟩⟩
    let turn := (DMap.hComp _ _).symm ≪≫
      eqToIso (congrArg DMap.h (cmp_wide U (line A) h.le).symm) ≪≫ DMap.hComp _ _
    exact turn.app _ ≪≫ (dWide U (line A) h.le).h.mapIso (p.compare.app u) ≪≫
      (t.tack h.le _).some ≪≫ (T w).mapIso i.symm ≪≫ s.compare.symm.app v
