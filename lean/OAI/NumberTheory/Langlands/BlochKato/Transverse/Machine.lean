module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Detector
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Detector machine

Finite-phase interrogation. At a yes answer, send the nilpotent part
of the sensor to that side; at a no, the surviving part. The user
maintains an invariant on the sensor in a cell.

`Machine.sample` takes a finite list of questions and constructs a
pointwise sensor field, piecewise constant and budgeted by the initial
sensor, by dividing leaf sensors by cell masses.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Filter MeasureTheory
open scoped ENNReal

variable {Ω D F : Type} [MeasurableSpace Ω] [AddCommMonoid D] [Lattice F]

/-- Split controller. -/
structure Machine (Ω : Type) [MeasurableSpace Ω] {A : Motion D F} (g : Sensor A) where
  Q : Type
  yes : Q → Set Ω
  meas (q) : MeasurableSet (yes q)
  test : Q → Test A
  carries : Set Ω → Sensor A → Prop
  root : carries Set.univ g
  live (q) {s x} : MeasurableSet s → carries s x → x ≤ g →
    carries (s ∩ (yes q)ᶜ) (x.live (test q))
  dead (q) {s x} : MeasurableSet s → carries s x → x ≤ g →
    carries (s ∩ yes q) (x.dead (test q))

variable {A : Motion D F}

namespace Sensor

def scale (g : Sensor A) (t : ℝ≥0∞) : Sensor A where
  gap := {
    run := fun x y => g.gap x y * t
    zero := fun h => by rw [g.gap.zero h, zero_mul]
    add := fun h k => by rw [← add_mul, g.gap.add h k]
    sup := fun _ _ => by rw [g.gap.sup]
    inf := fun _ _ => by rw [g.gap.inf]
  }
  cut _ _ _ := by simp [g.cut]

lemma scale_gap (g : Sensor A) (t : ℝ≥0∞) (x y) :
    (g.scale t).gap x y = g.gap x y * t := (rfl)

lemma Sym.scale {g : Sensor A} {f} (h : g.Sym f) (t : ℝ≥0∞) :
    (g.scale t).Sym f :=
  ⟨h.comm,fun x y => by rw [scale_gap, scale_gap, h.inv]⟩

end Sensor

namespace Machine

variable {g : Sensor A} (M : Machine Ω g) (μ : Measure Ω)

/-- A probe is a gap whose reading stays known throughout conditioning.
The level sets of its expected density must themselves be testable. -/
structure Probe (x y : F) (f : Ω → ℝ≥0∞) : Prop where
  meas : Measurable f
  level (b) : {z | b < f z} = ∅ ∨ {z | b < f z} = Set.univ ∨ ∃ q, M.yes q = {z | b < f z}
  reads {s h} (hs : MeasurableSet s) (hc : M.carries s h) (le : h ≤ g) :
    h.gap x y = ∫⁻ z in s, f z ∂μ

lemma probe_const {x y : F} {c : ℝ≥0∞}
    (h : ∀ {s j}, MeasurableSet s → M.carries s j → j ≤ g → j.gap x y = c * μ s) :
    M.Probe μ x y (fun _ => c) := by
  refine ⟨measurable_const, fun b => ?_, fun hs hc le => ?_⟩
  · by_cases e : b < c <;> simp [e]
  · rw [h hs hc le, setLIntegral_const]

structure Leaf (s : Set Ω) (h : Sensor A) (qs : List M.Q) (z : Ω)
    (t : Set Ω) (b : Sensor A) : Prop where
  sub : t ⊆ s
  mem : z ∈ t
  pos : 0 < μ t
  meas : MeasurableSet t
  le : b ≤ h
  carries : M.carries t b
  yes (q) (hq : q ∈ qs) (hz : z ∈ M.yes q) : t ⊆ M.yes q
  no (q) (hq : q ∈ qs) (hz : z ∉ M.yes q) : t ⊆ (M.yes q)ᶜ
  off (q) (hq : q ∈ qs) (hz : z ∉ M.yes q) (x) :
    b.gap x (A.cut (M.test q).val x) = 0

structure Sample (s : Set Ω) (h : Sensor A) (qs : List M.Q) (L : Ω → Sensor A) : Prop where
  meas (x y) : Measurable (fun z => (L z).gap x y)
  budget (x y) : ∫⁻ z in s, (L z).gap x y ∂μ ≤ h.gap x y
  sym {f} (hf : h.Sym f) (z) : (L z).Sym f
  leaf : ∀ᵐ z ∂μ, z ∈ s → ∃ t b, M.Leaf μ s h qs z t b ∧ L z = b.scale (μ t)⁻¹

private lemma sample_aux {s : Set Ω} (hs : MeasurableSet s) {h : Sensor A}
    (hh : M.carries s h) (hg : h ≤ g) (qs : List M.Q) :
    ∃ L, M.Sample μ s h qs L := by
  classical
  induction qs generalizing s h with
  | nil =>
    refine ⟨fun _ => h.scale (μ s)⁻¹, fun _ _ => measurable_const, fun x y => ?_,
      fun hf _ => hf.scale _, ?_⟩
    · rw [setLIntegral_const, Sensor.scale_gap, mul_assoc]
      exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _)
    · by_cases he : μ s = 0
      · have : ∀ᵐ z ∂μ, z ∉ s := by simpa [ae_iff]
        exact this.mono (fun _ hz hc => (hz hc).elim)
      exact .of_forall fun z hz => ⟨s,h,⟨le_rfl,hz,pos_of_ne_zero he,hs,le_rfl,hh,
        by simp,by simp,by simp⟩,rfl⟩
  | cons q qs ih =>
    have ld : h.dead (M.test q) ≤ h := h.dead_le _
    have ll : h.live (M.test q) ≤ h := h.live_le _
    obtain ⟨Y,p⟩ := ih (hs.inter (M.meas q)) (M.dead q hs hh hg) (ld.trans hg)
    obtain ⟨N,r⟩ := ih (hs.inter (M.meas q).compl) (M.live q hs hh hg) (ll.trans hg)
    let L := (M.yes q).piecewise Y N
    have ev (x y) : (fun z => (L z).gap x y) =
        (M.yes q).piecewise (fun z => (Y z).gap x y) (fun z => (N z).gap x y) := by
      funext z
      by_cases hz : z ∈ M.yes q <;> simp [L, hz]
    refine ⟨L, fun x y => ?_, fun x y => ?_, fun hf z => ?_, ?_⟩
    · rw [ev]
      exact .piecewise (M.meas q) (p.meas ..) (r.meas ..)
    · rw [ev, lintegral_piecewise (M.meas q), Measure.restrict_restrict (M.meas q),
        Measure.restrict_restrict (M.meas q).compl, Set.inter_comm _ s, Set.inter_comm _ s,
        add_comm]
      exact (add_le_add (r.budget ..) (p.budget ..)).trans_eq (h.live_add_dead ..)
    · unfold L
      by_cases hz : z ∈ M.yes q
      · simpa [hz] using p.sym (hf.dead _) z
      · simpa [hz] using r.sym (hf.live _) z
    · filter_upwards [p.leaf, r.leaf] with z hz₁ hz₂ hz
      by_cases hy : z ∈ M.yes q
      · obtain ⟨t,b,hb,e⟩ := hz₁ ⟨hz,hy⟩
        refine ⟨t,b,⟨hb.sub.trans Set.inter_subset_left,hb.mem,hb.pos,hb.meas,
          hb.le.trans ld, hb.carries, ?_, ?_, ?_⟩, by simpa [L,hy]⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl|ha
          · exact fun _ => hb.sub.trans Set.inter_subset_right
          · exact hb.yes _ ha
        · intro a ha hn
          rcases List.mem_cons.mp ha with rfl|ha
          · contradiction
          · exact hb.no _ ha hn
        · intro a ha hn
          rcases List.mem_cons.mp ha with rfl|ha
          · contradiction
          · exact hb.off _ ha hn
      · obtain ⟨t,b,hb,e⟩ := hz₂ ⟨hz,hy⟩
        refine ⟨t,b,⟨hb.sub.trans Set.inter_subset_left,hb.mem,hb.pos,hb.meas,
          hb.le.trans ll, hb.carries, ?_, ?_, ?_⟩, by simpa [L,hy]⟩
        · intro a ha he
          rcases List.mem_cons.mp ha with rfl|ha
          · contradiction
          · exact hb.yes _ ha he
        · intro a ha
          rcases List.mem_cons.mp ha with rfl|ha
          · exact fun _ => hb.sub.trans Set.inter_subset_right
          · exact hb.no _ ha
        · intro a ha
          rcases List.mem_cons.mp ha with rfl|ha
          · exact fun _ x => le_zero_iff.mp ((hb.le _ _).trans_eq (h.live_off ..))
          · exact hb.off _ ha

lemma sample (qs : List M.Q) : ∃ L, M.Sample μ Set.univ g qs L :=
  M.sample_aux μ MeasurableSet.univ M.root le_rfl qs

end Machine

end OAI.NumberTheory.Langlands.BlochKato.Transverse
