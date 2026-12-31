module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.MidInverse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ZoomFacts

/-!
# Helpers for the solution sequel (`Sky` stage)

Shared by `Develop` and `Rays`: some box geometry and pullback algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter Topology
open Cyl (rad)

variable {B : RefBox} {I : Set ℝ}
  {b : ℝ} {p : X 4}
  {β : Ten} {δ : ℋ ℝ} {d : ℋ Data}

lemma grad_dot {n : ℕ} (f : X n → ℝ) (p v : X n) : gradCov f p ⬝ᵥ v = fderiv ℝ f p v := by
  rw [dotProduct_comm, fderiv_eq_sum]
  rfl

lemma times_zero {a : ℝ} (ha : 0 < a) : 0 ∈ times a :=
  ⟨neg_neg_of_pos ha, add_pos one_pos ha⟩

lemma times_one {a : ℝ} (ha : 0 < a) : 1 ∈ times a :=
  ⟨(neg_neg_of_pos ha).trans one_pos, lt_add_of_pos_right _ ha⟩

lemma unit_times {a : ℝ} (ha : 0 < a) : Icc (0 : ℝ) 1 ⊆ times a :=
  Icc_subset_Ioo (times_zero ha).1 (times_one ha).2

def span (a : ℝ) := Icc (-a) (1+a)

lemma times_span {a} : times a ⊆ span a := Ioo_subset_Icc_self

lemma span_times {a b} (h : a < b) : span a ⊆ times b :=
  fun _ hx => ⟨(neg_lt_neg h).trans_le hx.1, hx.2.trans_lt (by gcongr)⟩

lemma times_nhds {p : X 4} (hp : p 0 ∈ times b) : ∀ᶠ q in 𝓝 p, q 0 ∈ times b :=
  (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds hp)

lemma Timely.lightcov {m J : Mat 4} (hj : Timely J) (hm : Temporal m) {ξ : X 4} :
    Lightlike (m.pull J) dtCov ((m.pull J).inv.mv (J.tp.mv ξ)) ↔
      Lightlike m dtCov (m.inv.mv ξ) := by rw [hj.lightlike hm, Mat.mv_inv_pull_mv _ hj.det]

lemma jac_time {φ : X 4 → X 4} (ht : ∀ p, φ p 0 = p 0)
    (hf : DifferentiableAt ℝ φ p) (v : X 4) : (jac φ p).mv v 0 = v 0 := by
  rw [jac_mv]
  change ((ContinuousLinearMap.proj (R := ℝ) 0).comp (fderiv ℝ φ p)) v = _
  rw [← fderiv_apply hf, funext ht]
  have e : fderiv ℝ (fun x : X 4 => x 0) p = .proj 0 :=
    (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ).hasFDerivAt.fderiv
  rw [e]; rfl

lemma timely_of_time {φ : X 4 → X 4} (ht : ∀ p, φ p 0 = p 0)
    (hf : DifferentiableAt ℝ φ p) (hd : (jac φ p).det ≠ 0) : Timely (jac φ p) :=
  .of_eq hd (jac_time ht hf)

lemma cv_point_of_rad {p : ℋ (X 4)} {r : ℝ} (hi : IsCompact I) (ht : Ev (p 0 ∈ I))
    (hr : Cv (rad p) r) : ∃ p₀, Cv p p₀ ∧ p₀ 0 ∈ I ∧ rad p₀ = r := by
  obtain ⟨t, ht, hct⟩ := exists_cv_mem hi ht
  obtain ⟨x, hx⟩ := limit_space hr.dom
  have hc : Cv p (X.cons t x) := by simpa using cv_cons hct hx
  exact ⟨_, hc, ht, tendsto_nhds_unique (cv_rad hc) hr⟩

lemma Base.edge (h : Base B β) (hB : B.Valid)
    {p : X 4} (ht : p 0 ∈ B.time) (hr : rad p = 1) :
    Lightlike (β p) dtCov ((β p).inv.mv (gradCov rad p)) := by
  rw [(h.agree _ ht (hr.symm ▸ sub_lt_self _ (half_pos hB.small.1))).self_of_nhds]
  exact hB.edge p ⟨ht, hr.symm ▸ sub_lt_self _ hB.small.1⟩ hr

lemma strip_zoom {g g' : ℋ Ten} {p q : ℋ (X 4)} {ε : ℋ ℝ} {k : ℕ}
    (h : Twin k (err ε 1) (scaled 1 g) (scaled 1 g') p q) : Twin k ε g g' p q := by
  simpa only [err_one, scaled_one] using h

variable {k : ℕ} {s : ℝ} {g : ℋ Ten}

lemma Sky.local_close (h : Sky β δ d k s g)
    {p : ℋ (X 4)} {p₀} (hp : Cv p p₀) (ht : p₀ 0 ∈ times s) :
    Twin k (δ^3) g β p p :=
  strip_zoom (h.close .one hp ht)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid
