module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera
public import OAI.NumberTheory.Langlands.Jensen.TameCriteria
import OAI.NumberTheory.Langlands.Charts.Price.LightGentle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.CameraEye.FlashOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film.InkReflection
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-! # Tameness of camera atoms -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Topology OAI.NumberTheory.Langlands.Jensen OAI.NumberTheory.Langlands.BLine

namespace OAI.NumberTheory.Langlands



namespace Charts.Price

open Geometry.Langlands

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C} {P : H.Price}
variable (R : P.Recovery) {A : Row C}

lemma Recovery.expBound (x y : H A) {c : ℝ} (hc : 0 < c) :
    ExpBound (displacement (R.map x) (R.map y)) c (P.Q y x c⁻¹ + P.Q x y c⁻¹) := by
  have h := R.exp_bound y x (inv_pos.mpr hc)
  have k := R.exp_bound x y (inv_pos.mpr hc)
  simp_rw [div_inv_eq_mul, mul_comm _ c] at h k
  rw [← map_neg_displacement, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at k
  simp only [Function.comp_def, mul_neg, ← neg_mul] at k
  exact ExpBound.of_pair h.1 k.1 h.2 k.2

lemma Mild.expBound {x : H A} {M : ℝ → ℝ} (h : P.Mild M x) {c : ℝ} (hc : 0 < c) :
    ExpBound (displacement 0 (R.map x)) c (2 * M c⁻¹) := by
  obtain ⟨a,b⟩ := h _ (inv_pos.mpr hc)
  rw [← R.map_origin, two_mul]
  exact (R.expBound _ _ hc).mono (add_le_add a b)

end Charts.Price

namespace ArithmeticIntersections.Patchwork.Camera

open Measurements CameraEye Reel Charts.Price

variable {p : ℕ} [Fact p.Prime]
variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {S : Specs I}
variable {L : LabelCat C S.sensors} [L.Law]
variable {A : Row L.cat}
variable {c : Camera p L} {R : c.film.price.Recovery} {T : StudyOf p} {V : Region p}
variable {u : Ground p → R.S A}

theorem IsAtom.harm (hv : IsOpen V) (h : c.IsAtom R T V u) :
    HarmOn V (fun z ↦ rk (u z)) := by
  obtain ⟨g,k,l,b,-,e⟩ := h
  intro x hx
  refine (b.shines.light.harm x hx).congr ?_
  filter_upwards [(tendsto_pt_cn x).eventually (hv.mem_nhds hx)] with z hz
  exact congrArg rk (e z hz)

theorem IsAtom.tame (hc : c.Good) (hv : IsOpen V) (h : c.IsAtom R T V u) :
    TameOn V u := by
  obtain ⟨g,k,l,b,-,e⟩ := h
  have fiber (z) (hz : pt z ∈ V) : (l.over (fun _ ↦ z)).Nonempty := by
    have t : ∀ᶠ i in c.U.f, (c.ink k i z).Nonempty :=
      b.valid.mono fun _ w ↦ w.available hz
    change ∀ᶠ i in c.U.f, ∃ _, _ at t
    obtain ⟨a,ha⟩ := Film.evChoice t
    obtain ⟨x,hx,-⟩ := b.shines.realize (fun _ ↦ z) a (ha.mono fun _ w ↦ ⟨hz,w⟩)
    exact ⟨x,hx⟩
  apply TameOn.of_rdist
  · intro z hz δ d
    have t := b.shines.light.rdist hc.results.good hv fiber hz
    filter_upwards [t.eventually (gt_mem_nhds d), (continuous_pt.tendsto z) (hv.mem_nhds hz)]
      with y hy hy'
    rw [← e z hz, ← e y hy']
    exact hy
  · intro x hx c hc
    obtain ⟨M,s⟩ := b.shines.light.soft
    use 2 * M c⁻¹
    filter_upwards [(tendsto_pt_cn x).eventually (hv.mem_nhds hx)] with z hz
    rw [← e z hz]
    exact (s.mild_x hz).expBound R hc

end ArithmeticIntersections.Patchwork.Camera

end OAI.NumberTheory.Langlands
