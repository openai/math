module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Platen
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Cost
import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit

/-!
# Platen: horizontal pressure

Extend continuity and scaling to penalties with arbitrary visible
targets by approximation: the whole finite list may simultaneously
be approximated using one stage (lift along portfolio). Pressure
converges uniformly as a function of width and probe.

Recover scaling invariance of regularity, and scaling law of degree,
via diagonal pin cost.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Filter

set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace Portfolio.Record.Presses
variable {s : Kit} {Ω : Samples} {I : Type 1} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  {p : Portfolio s Ω I}
  {G : Sheet} [G.Length] [G.Tensor] [G.Rectangle] [G.Ranked] [G.ProductLength]
  {Φ : s.N.Map G} [Φ.PP] [Φ.Sym]
  {r : p.Record Φ} {S : Slots Φ} (h : r.Presses S)
  {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J] [Nonempty C] [Nonempty C'] [Nonempty J]
  {y z : Φ.Link} {U V : G.Cut}
include h

open Topology OAI.NumberTheory.HeckeWeil.AR

variable {κ : Type} [Fintype κ]

/-- Simultaneous approximation of all targets at one stage. -/
theorem closure_tgt {v : κ → G.Cut} (hv : ∀ j, S.Vis C y (v j)) :
    v ∈ closure {W | ∃ i, ∃ T : κ → _, ∀ j, (r.eval i).atWord C y (T j) = W j} := by
  let A := {X | ∃ i T, (r.eval i).atWord C y T = X}
  rw [h.vis_eq] at hv
  have hv' : v ∈ closure (Set.univ.pi fun _ => A) := by
    rw [closure_pi_set]
    exact fun j _ => hv j
  refine closure_mono ?_ hv'
  intro W hW
  have hj (j) : ∃ i T, (r.eval i).atWord C y T = W j := hW j (Set.mem_univ _)
  choose i T hT using hj
  obtain ⟨i', hi⟩ := Finite.exists_le i
  exact ⟨i', fun j => (p.step (hi j)).lift (T j),
    fun j => (h.lift (hi j) y (T j)).trans (hT j)⟩

variable {a : Pens κ G.Cut}

theorem approx (ha : a.Nonneg) (hv : ∀ j, S.Vis C y (a.tgt j)) :
    ∃ b : ℕ → Pens κ G.Cut,
      (∀ n, (b n).w = a.w) ∧
      (∀ j, Tendsto (fun n => (b n).tgt j) atTop (𝓝 (a.tgt j))) ∧
      ∀ n, ∃ i, ∃ d : Pens κ _, d.Nonneg ∧ d.map ((r.eval i).atWord C y) = b n := by
  obtain ⟨v, hmem, hv⟩ := mem_closure_iff_seq_limit.mp (h.closure_tgt hv)
  refine ⟨fun n => ⟨a.w, v n⟩, fun n => rfl, tendsto_pi_nhds.mp hv, ?_⟩
  intro n
  obtain ⟨i, T, hT⟩ := hmem n
  exact ⟨i, ⟨a.w, T⟩, ha, Pens.ext rfl (funext hT)⟩

theorem uniform_P (C : Type) [Fintype C] [Nonempty C] (y : Φ.Link)
    {b : ℕ → Pens κ G.Cut} (hw : ∀ n, (b n).w = a.w)
    (ht : ∀ j, Tendsto (fun n => (b n).tgt j) atTop (𝓝 (a.tgt j))) :
    TendstoUniformly
      (fun n (z : QCol C × ℝ) => (S.h C y z.1).P (b n) z.2)
      (fun z => (S.h C y z.1).P a z.2) atTop := by
  have hj (j) : Tendsto (fun n => |a.w j| * dist (a.tgt j) ((b n).tgt j)) atTop (𝓝 0) := by

    simpa using ((tendsto_const_nhds (x := a.tgt j)).dist (ht j)).const_mul |a.w j|
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => hj j)
  rw [Finset.sum_const_zero] at hsum
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hsum.eventually (gt_mem_nhds hε)] with n hn z
  have full := h.full y z.1
  refine lt_of_le_of_lt ?_ hn
  rw [Real.dist_eq]
  simpa only [sub_self, abs_zero, zero_mul, zero_add, hw, add_zero, Cut.dist_eq] using
    full.toGood.feasible.abs_P_sub_P_le (fun _ hx => len_mono (full.le hx)) a (b n) z.2 z.2

theorem exact_refl (i : I) (x : QCol C) {d : Pens κ ((p.prog i).Tpl C y.src)}
    (hd : d.Nonneg) (t : ℝ) :
    (S.h C y x).P (d.map ((r.eval i).atWord C y)) t =
      ((p.prog i).stage (.refl C) y.src).W 0 x d t := by
  rw [← h.exact_P _ _ _ _ hd t]
  change _ = (S.h C y ((QMat.select id).adj * x)).P _ _
  rw [QMat.select_id, QMat.adj_one, QMat.one_mul]

variable [s.Law]

omit h in
theorem W_continuous {D' : Type} {a' : D' → C}
    (L : Stage s Ω a') {d : Pens κ L.Tpl} (hd : d.Nonneg) :
    Continuous (fun z : QCol D' × ℝ => L.W 0 z.1 d z.2) := by
  have hc := (L.locallyLipschitzOn_W hd).continuousOn.comp_continuous
    ((continuous_const (y := 0)).prodMk continuous_id) (fun _ => L.zero_mem_dom)
  simpa only [Function.comp_def, id_eq] using hc

public theorem continuous_P (ha : a.Nonneg) (hv : ∀ j, S.Vis C y (a.tgt j)) :
    Continuous (fun z : QCol C × ℝ => (S.h C y z.1).P a z.2) := by
  obtain ⟨b, hw, ht, hb⟩ := h.approx ha hv
  refine (h.uniform_P C y hw ht).continuous (Eventually.frequently (.of_forall ?_))

  intro n
  obtain ⟨i, d, hd, e⟩ := hb n
  simp_rw [← e, h.exact_refl i _ hd]
  exact W_continuous _ hd

public theorem scale_P (ha : a.Nonneg) (hv : ∀ j, S.Vis C y (a.tgt j))
    (x : QCol C) (t : ℝ) (c : ℝ) (hc : 0 < c) :
    (S.h C y (c • x)).P (a.scale (c^2)) (c^2 * t) = c^2 * (S.h C y x).P a t := by
  obtain ⟨b, hw, ht, hb⟩ := h.approx ha hv
  have hw' (n) : ((b n).scale (c^2)).w = (a.scale (c^2)).w := by
    simp [Pens.scale, hw n]
  refine tendsto_nhds_unique
    ((h.uniform_P C y hw' ht).tendsto_at (c • x, c^2 * t))
    ((((h.uniform_P C y hw ht).tendsto_at (x, t)).const_mul _).congr' (.of_forall ?_))
  intro n
  obtain ⟨i, d, hd, e⟩ := hb n
  have hd' : (d.scale (c^2)).Nonneg := fun j => mul_nonneg (sq_nonneg _) (hd j)
  change c^2 * (S.h C y x).P (b n) t =
    (S.h C y (c • x)).P ((b n).scale (c^2)) (c^2 * t)
  rw [← e, h.exact_refl i _ hd]
  symm
  let L := (p.prog i).stage (.refl C) y.src
  exact (h.exact_refl i _ hd' _).trans (L.W_scale L.zero_mem_dom x hd t hc)

public theorem smul_deg {x : QCol C} {c : ℝ} (hU : S.Vis C y U)
    (hx : (S.h C y x).Reg U) (hc : 0 < c) :
    (S.h C y (c • x)).Reg U ∧ (S.h C y (c • x)).deg U = c^2 * (S.h C y x).deg U := by
  have hp : Tendsto (fun t : ℝ => c^2 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (pow_pos hc _)
  have ht := ((h.full y x).toGood.tendsto_pinCost_diag hx).const_mul (c^2)
  have ht' : Tendsto (fun t => (S.h C y (c • x)).pinCost U (c^2 * t) (c^2 * t))
      atTop (𝓝 (c^2 * -(S.h C y x).deg U)) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t h0
    have hscale := h.scale_P ((Pens.single_nonneg _ U).mpr (add_nonneg h0 h0))
      (fun _ => hU) x t c hc
    rw [Pens.scale_single, mul_add] at hscale
    simp only [Deg.pinCost, hscale, mul_sub, mul_assoc]
  simpa using (((h.full y (c • x)).toGood.closedLaw.tendsto_pinCost_iff hp hp).mp ht')

public theorem smul_reg {x : QCol C} {c : ℝ} (hU : S.Vis C y U) (hc : 0 < c) :
    (S.h C y (c • x)).Reg U ↔ (S.h C y x).Reg U := by
  constructor
  · intro hx
    have hi := (h.smul_deg hU hx (inv_pos.mpr hc)).1
    rwa [inv_smul_smul₀ hc.ne'] at hi
  · exact fun hx => (h.smul_deg hU hx hc).1
