module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IntrinsicCertificate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Rigidity.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

-- internal

/-!
# Conformal rigidity

As in Paper V (“Conformal rigidity at finite regularity”), constant
scale for conformal embeddings between Einstein metrics given a
nonvanishing Weyl contraction somewhere. Need just C² metrics.

Here we apply the local results in charts; see `Intrinsic.Rigidity.Local`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {S T : ST} {f : S → T} {Λ μ : ℝ}

-- begin internal

namespace Rigidity

/-- Transfer `propagate` to spacetime. -/
lemma propagate_scale
    (hs : S.Regular 2) (hso : S.Open) (hvs : S.Vacuum Λ)
    (ht : T.Regular 2) (hto : T.Open) (hvt : T.Vacuum μ)
    (hf : S.Map T.toAtlas 2 f) {w : S → ℝ}
    (hw : ∀ p ∈ S.pts, 0 < w p ∧ S.pull T.toAtlas f T.g p = (w p)⁻¹ ^ 2 • S.g p)
    (p : S) (hp : p ∈ S.pts) (a : ℝ)
    (h : (S.kretsch p ≠ 8 * Λ ^ 2 / 3 ∧ w p = a) ∨
      (∃ᶠ q in 𝓝[S.pts] p, ∀ᶠ r in 𝓝[S.pts] q, w r = a)) :
    ∀ᶠ q in 𝓝[S.pts] p, w q = a := by
  obtain ⟨c, hc, hp⟩ := hs.good.exists_chart hp
  have hc2 : S.IsChart 2 c := hc.of_le (by decide)
  have hn {q} (hq : q ∈ c.dom) := (hc.open_box hs.good hso).nhdsWithin_eq (hc.maps hq)
  have hG {q} (hq : q ∈ c.dom) := (hs.rep_open hc hso).rep_coord hc.toValid hq
  -- Get the Hessian equation at each point in the chart.
  let B := coeff Λ μ (c.metric S.g) (w ∘ c.pt)
  have he {q} (hq : q ∈ c.dom) :
      Equation Λ (c.metric S.g) (w ∘ c.pt) B (c.coord q) := by
    obtain ⟨b, hb, hq'⟩ := ht.good.exists_chart (hf.maps (hc.mem hq))
    have hb2 : T.IsChart 2 b := hb.of_le (by decide)
    have hmap := hf.mapAt (hc.mem hq)
    obtain ⟨F, hF⟩ := hmap.exists_rep hs.good ht.good hc2 hb2 hq hq'
    have hval := hF.coord_map hc.toValid hq
    have hH := (ht.rep_open hb hto).rep_coord hb.toValid hq'
    refine equation_of_conformal (h := b.metric T.g) (by decide)
      (hG hq).metricAt ?_ ?_ ?_ hF.reg ?_ ?_
    · rw [hval]
      exact hH.metricAt
    · rw [hvs.chart hs hc2 (hc.maps hq) (hG hq)]
    · rw [hval, hvt.chart ht hb2 (hb.maps hq') hH]
    · rw [← hn hq]
      exact eventually_of_mem self_mem_nhdsWithin fun y hy => (hw _ (hc.pt_mem hy)).1
    · rw [← hn hq]
      refine ((hmap.of_le (by decide)).pull_rep_eventually hs.good ht.good hc hb hq hq'
        (hF.of_le (by decide)) hH).trans ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Chart.metric, (hw _ (hc.pt_mem hy)).2, Mat.smul_pull]
      rfl
  -- Local truth of the conclusion can also be expressed in chart coordinates.
  have local_iff {q} (hq : q ∈ c.dom) :
      (∀ᶠ r in 𝓝[S.pts] q, w r = a) ↔ w ∘ c.pt =ᶠ[𝓝 (c.coord q)] fun _ => a := by
    rw [hc.eventually_iff hq, hn hq]
    rfl
  rw [local_iff hp]
  apply propagate (g := c.metric S.g) (Λ := Λ) (b := B)
  · rw [← hn hp, hc.eventually_coord hp]
    exact eventually_of_mem (hc.dom_mem hp) fun _ => he
  · rcases h with h | h
    · left
      rwa [← hs.kretsch_chart hc2 hp (hG hp), Function.comp_apply, hc.left hp]
    · right
      apply ((hc.coord_tendsto hp).mono_right nhdsWithin_le_nhds).frequently
      exact (h.and_eventually (eventually_mem_set.mpr (hc.dom_mem hp))).mono fun _ h =>
        (local_iff h.2).mp h.1

/-- Clopen argument: a property holds everywhere if locally true at
one point, and local truth propagates by closure. -/
lemma propagate_closed {α : Type} [TopologicalSpace α] {s : Set α}
    {P : α → Prop} (hc : IsPreconnected s)
    {p : α} (hp : p ∈ s) (hseed : ∀ᶠ r in 𝓝[s] p, P r)
    (step : ∀ x ∈ s, (∃ᶠ y in 𝓝[s] x, ∀ᶠ r in 𝓝[s] y, P r) → ∀ᶠ r in 𝓝[s] x, P r)
    (q : α) (hq : q ∈ s) : P q := by
  let U x := ∀ᶠ r in 𝓝[s] x, P r
  suffices U p ↔ U q from (this.mp hseed).self_of_nhdsWithin hq
  refine hc.induction₂ (fun x y => U x ↔ U y) ?_ (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hp hq
  intro x hx
  by_cases h : U x
  · exact (eventually_eventually_nhdsWithin.mpr h).mono fun _ hy => iff_of_true h hy
  · exact (not_frequently.mp (mt (step x hx) h)).mono fun _ hy => iff_of_false h hy

end Rigidity

-- end internal

/-- Conformal rigidity from nonvanishing Weyl contraction. -/
public theorem ST.conformal_rigidity (hf : S.Map T.toAtlas 2 f)
    (conf : ∀ p ∈ S.pts, ∃ c > (0:ℝ), S.pull T.toAtlas f T.g p = c^2 • S.g p)
    (hs : S.Regular 2) (hso : S.Open) (hvs : S.Vacuum Λ)
    (ht : T.Regular 2) (hto : T.Open) (hvt : T.Vacuum μ)
    (hc : IsPreconnected S.pts)
    (hk : ∃ p ∈ S.pts, S.kretsch p ≠ 8 * Λ ^ 2 / 3) :
    ∃ c > 0, (S.scale c).PreservesMetric T f := by
  -- Choose the reciprocal scale globally.
  let P (p : S) (r : ℝ) := 0 < r ∧ S.pull T.toAtlas f T.g p = r⁻¹ ^ 2 • S.g p
  have ex (p : S) (hp : p ∈ S.pts) : ∃ r, P p r := by
    obtain ⟨c, hc, he⟩ := conf p hp
    exact ⟨c⁻¹, inv_pos.mpr hc, by rw [he, inv_inv]⟩
  choose! w hw using ex
  -- Start where Weyl contraction is nonzero and propagate.
  obtain ⟨p, hp, hk⟩ := hk
  have const : ∀ q ∈ S.pts, w q = w p := by
    have hl q hq := Rigidity.propagate_scale hs hso hvs ht hto hvt hf hw q hq (w p)
    exact Rigidity.propagate_closed hc hp (hl p hp (.inl ⟨hk, rfl⟩))
      (fun q hq he => hl q hq (.inr he))
  refine ⟨_, inv_pos.mpr (hw p hp).1, ?_⟩
  intro q hq
  exact (const q hq) ▸ (hw q hq).2

/-- Packaged for time-oriented conformal equivalences. -/
public theorem ST.Conformal.homothety (h : S.Conformal T f)
    (hs : S.Regular 2) (hso : S.Open) (hvs : S.Vacuum 0)
    (ht : T.Regular 2) (hto : T.Open) (hvt : T.Vacuum 0)
    (hc : IsPreconnected S.pts)
    (hk : ∃ p ∈ S.pts, S.kretsch p ≠ 0) :
    ∃ c, S.Homothety T c f := by
  obtain ⟨c,p,m⟩ := ST.conformal_rigidity h.emb.toMap h.conformal hs hso hvs ht hto hvt hc
    (by simpa using hk)
  refine ⟨c, p, ⟨h.emb, m, ?_⟩, h.onto⟩
  intro q hq v hv
  exact h.future q hq v ((future_smul (pow_pos p 2)).mp hv)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
