module

public import OAI.NumberTheory.BSD.C03.Transport.Place
public import OAI.NumberTheory.BSD.C03.Transport.Form
import OAI.NumberTheory.BSD.C03.Transport.PlaceSpec
import OAI.NumberTheory.BSD.C03.Transport.UI
import OAI.NumberTheory.BSD.C03.Place.Line
import OAI.NumberTheory.BSD.C03.Place.ShiftSlope
import OAI.NumberTheory.BSD.Prob.Law.Limits

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

variable {v : ∀ i, (A i).BarePlace} {w : B.BarePlace}

theorem BarePlaceLink.rel_line {P : Transport u A B} (hv : P.BarePlaceLink v w) (t : ℝ) :
    P.relForm P.G.unitLink (fun i => (v i).line t) (w.line t) :=
  P.unit.form.shift hv t

theorem barePlaceLink_of_line [∀ i, (v i).IsMonoidal] [w.IsMonoidal]
    (h : ∀ t, P.relForm P.G.unitLink (fun i => (v i).line t) (w.line t)) :
    P.BarePlaceLink v w where
  tendsto_n := by simpa only [BarePlace.mass_line, mul_one] using (h 1).tendsto_mass
  twist t {X x} l := by
    refine ⟨P.ofForm _ _ l.fiber ?_, rfl⟩
    simp only [BarePlace.form_tw]
    rw [funext fun i => (v i).shift_eq t (X i).form, w.shift_eq]
    exact (h t).twist l.form

variable (v)

theorem exists_barePlace [∀ i, (v i).IsMonoidal] {n : ℝ} (hn : 0 < n)
    (h : Tendsto (fun i => (v i).n) u (𝓝 n)) :
    ∃ w : B.BarePlace, w.n = n ∧ w.IsMonoidal ∧ P.BarePlaceLink v w := by
  have hui (t : ℝ) : UI u (fun i => ((v i).line t).bundle) := by
    have a : UI u (fun i => (v i).tw t (A i).unit) :=
      .of_tendsto (((Law.continuous_shift.tendsto _).comp
        (P.unit.tendsto_law.prodMk_nhds (h.mul_const t))).congr fun i =>
          ((v i).law_tw t _).symm)
    simpa only [BarePlace.line, BarePlace.form_tw] using!
      P.stable.iso a fun i => ((v i).tw t (A i).unit).bundleIso
  choose L hl using fun t => P.has_form P.G.unitLink (hui t)
  have z := hl 0
  simp only [BarePlace.line_zero] at z
  let p : B.PlaceLine := {
    n
    n_pos := hn
    line := L
    zero := z.unique P.unit.form
    add s t := (hl (s + t)).unique (by
      simp only [BarePlace.line_add]
      exact (hl s).twist (hl t))
    mass t := tendsto_nhds_unique (hl t).tendsto_mass (by
      simp only [BarePlace.mass_line]
      exact h.mul_const t)
    mono _ _ e := (hl _).le (hl _) (fun i => (v i).line_mono e) }
  refine ⟨p.place, rfl, inferInstance, P.barePlaceLink_of_line fun t => ?_⟩
  rw [p.line_place]
  exact hl t

theorem exists_place [P.IsOnto] (v : ∀ i, (A i).Place) {n : ℝ} (hn : 0 < n)
    (h : Tendsto (fun i => (v i).n) u (𝓝 n)) :
    ∃ w : B.Place, w.n = n ∧ P.PlaceLink v w := by
  obtain ⟨w, e, _, hv⟩ := P.exists_barePlace (fun i => v i) hn h
  obtain ⟨s, hs⟩ := hv.exists_spec
  exact ⟨⟨w, s⟩, e, hs⟩

end Transport
end OAI.NumberTheory.BSD.AC
