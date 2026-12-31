module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.Charts.Price.Recovery.PilotEstimate
public import OAI.NumberTheory.Langlands.LMS.GradingDefs
import OAI.NumberTheory.Langlands.LMS.Slope
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.BLine.Limits
import OAI.NumberTheory.Langlands.BLine.PSH

/-! # Upper relaxed envelopes and the squared-distance profile -/

@[expose] public section

noncomputable section
open Filter Topology Set

namespace OAI.NumberTheory.Langlands.Charts.Price


open scoped Ac
open BLine

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C}
variable {A B : Row C}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Set (BLine K)}
variable {ι : Type*}
variable [IsAlgClosed K] [CompleteSpace K]

private theorem envelope {G : Filter ι} [NeBot G] {f : ι → K → ℝ} {u : K → ℝ} {M D : ℝ}
    (ho : IsOpen U)
    (hw : ∀ᶠ i in G, WPSHOn U (f i))
    (hb : ∀ᶠ i in G, ∀ z, pt z ∈ U → |f i z| ≤ D)
    (he : ∀ z, pt z ∈ U → ∀ᶠ p in G ×ˢ 𝓝 z, |f p.1 p.2 - u z| ≤ M) :
    ∃ g, WPSHOn U g ∧ ∀ z, pt z ∈ U → |g z - u z| ≤ M := by
  let F (p : ι × K) := f p.1 p.2
  have b (z) (hz : pt z ∈ U) : ∀ᶠ p in G ×ˢ 𝓝 z, u z - M ≤ F p ∧ F p ≤ u z + M := by
    filter_upwards [he z hz] with p hp
    exact ⟨sub_le_comm.mp ((le_abs_self _).trans ((abs_sub_comm ..).trans_le hp)),
      sub_le_iff_le_add'.mp ((le_abs_self _).trans hp)⟩
  have bd z hz := isBoundedUnder_of_eventually_le (eventually_and.mp (b z hz)).2
  have cb z hz := (isBoundedUnder_of_eventually_ge (eventually_and.mp (b z hz)).1).isCoboundedUnder_le
  refine ⟨fun z => limsup F (G ×ˢ 𝓝 z), ?_, ?_⟩
  · intro x hx
    refine wpshAt_of_limsup (ho.mem_nhds hx) hw ⟨D, ?_⟩
      (fun z hz _ h => eventually_lt_of_limsup_lt h (bd z hz))
      (fun z hz _ => frequently_lt_of_lt_limsup (cb z hz))
    filter_upwards [tendsto_fst.eventually hb,
      tendsto_snd.eventually ((tendsto_pt_cn x).eventually (ho.mem_nhds hx))] with p hp hp'
    exact hp _ hp'
  · intro z hz
    rw [abs_sub_le_iff]
    refine ⟨sub_le_iff_le_add'.mpr (limsup_le_of_le (cb z hz) (eventually_and.mp (b z hz)).2),
      sub_le_comm.mpr (le_limsup_of_le (bd z hz) ?_)⟩
    intro r hr
    obtain ⟨_, ⟨lo, _⟩, hi⟩ := ((b z hz).and hr).exists
    exact lo.trans hi

variable {P : H.Price} {L : P.Recovery} {F : Ultrafilter ι}

theorem ultra_all {β : Type*} [Nonempty β] (a b : ι → β → Prop)
    (h : ∀ v : ι → β, (∀ᶠ i in F, a i (v i)) → ∀ᶠ i in F, b i (v i)) :
    ∀ᶠ i in F, ∀ z, a i z → b i z := by
  let bad i := ∃ z, a i z ∧ ¬b i z
  by_contra! e
  choose! v hv using fun i (hi : bad i) => hi
  have w : ∀ᶠ i in F, a i (v i) ∧ ¬b i (v i) :=
    e.mono hv
  obtain ⟨_, ⟨_, n⟩, y⟩ := (w.and (h v (eventually_and.mp w).1)).exists
  exact n y

private theorem reflect_rem {l : Fleck ι K H A}
    (hl : l.Light L F U) (hf : l.Reflects P F U) (y : H A) {J : ℝ} (hJ : 0 < J) :
    ∃ f : ι → K → ℝ, (∀ᶠ i in F, WPSHOn U (f i)) ∧
    ∀ v : ι → K, (∀ᶠ i in F, pt (v i) ∈ U) →
      ∃ x ∈ l.over v, Tendsto (fun i => f i (v i)) F (𝓝 (L.rem x y J)) := by
  obtain ⟨q, w, e⟩ := hf J hJ y
  refine ⟨fun i z => J^2 * (q i z - 1 - (L.r (l.x z) - L.r y) / J), ?_, ?_⟩
  · filter_upwards [w] with i hi
    simpa only [div_eq_inv_mul, sub_eq_add_neg] using
      (((hi.add (wpshOn_const (-1))).add
        ((hl.harm.sub (harmOn_const (L.r y))).const_mul J⁻¹).neg.wpshOn).const_mul
        (sq_nonneg J))
  · intro v hv
    obtain ⟨x, hx, r⟩ := e v hv
    exact ⟨x, hx, ((r.sub_const _).sub
      (((hl.rank hv x hx).sub_const _).div_const _)).const_mul _⟩

theorem Fleck.Light.pilotEnvelope {h : A.Same B} {l : Fleck ι K H h.sum}
    (p : P.Good) (ho : IsOpen U) (hl : l.Light L F U) (hf : l.Reflects P F U) :
    ∃ E : ℝ, ∀ t : ℝ, 0 ≤ t → ∃ g, WPSHOn U g ∧ ∀ z, pt z ∈ U →
      |g z - dist (L.map (l.x z)) (L.map (H.pilot h t)) ^ 2 / 2| ≤ E := by
  obtain ⟨M, s⟩ := hl.soft
  let N := 2 * (2 * Recovery.guardCost M + 1)
  refine ⟨N + 1, ?_⟩
  intro t ht
  let y := H.pilot h t
  choose! f hw hf using fun J => reflect_rem hl hf y (J := J)
  let G : Filter (ℝ × ι) := curry atTop F
  have : G.NeBot := by
    rw [← frequently_true_iff_neBot]
    intro k
    obtain ⟨_, h⟩ := (eventually_curry_iff.mp k).exists
    exact h.exists.choose_spec trivial
  obtain ⟨D, hD⟩ := L.rem_pilot p h M ht
  refine envelope (f := fun i => f i.1 i.2) (G := G) (D := D) ho ?_ ?_ ?_
  · exact eventually_curry_iff.mpr ((eventually_gt_atTop 0).mono hw)
  · apply eventually_curry_iff.mpr
    filter_upwards [eventually_ge_atTop 2] with J hJ
    apply ultra_all
    intro v hv
    obtain ⟨x, hx, r⟩ := hf J (by linarith) v hv
    exact (r.abs.eventually (gt_mem_nhds (hD J hJ _ (s.mild hv _ hx)))).mono fun _ h => h.le
  · intro z hz
    let d := dist (L.map (l.x z)) (L.map y) ^ 2 / 2
    obtain ⟨V, hV, j⟩ := s.joint hz ((2*t+1)⁻¹) (by positivity)
    have b : ∀ᶠ i in G, ∀ z', z' ∈ V ∧ pt z' ∈ U → |f i.1 i.2 z' - d| ≤ N + 1 := by
      apply eventually_curry_iff.mpr
      filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2*t),
        (L.expansion (l.x z) y).eventually (Metric.ball_mem_nhds d zero_lt_one)] with J hJ hJ' hd
      apply ultra_all
      intro v hv
      have hv' := (eventually_and.mp hv).2
      obtain ⟨x, hx, r⟩ := hf J (by linarith) v hv'
      have k := L.rem_joint p ht hJ hJ' (s.mild_x hz) (s.mild hv' x hx) (j v hv _ hx)
      rw [abs_sub_comm] at k
      have m : |L.rem x y J - d| < N + 1 :=
        (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt k hd)
      exact ((r.sub_const d).abs.eventually (gt_mem_nhds m)).mono fun _ h => h.le
    have c : ∀ᶠ z' in 𝓝 z, z' ∈ V ∧ pt z' ∈ U :=
      inter_mem hV (continuous_pt.continuousAt (ho.mem_nhds hz))
    filter_upwards [tendsto_fst.eventually b, tendsto_snd.eventually c] with p a i
    exact a _ i

/-- Projected rank via probes of diverging depth. Scaling the
envelope kills its bounded error; convergence to Busemann slopes
is uniform on bounded sets. -/
theorem Fleck.Light.projection {h : A.Same B} {l : Fleck ι K H h.sum}
    (p : P.Good) (ho : IsOpen U) (hl : l.Light L F U) (hf : l.Reflects P F U) :
    WPSHOn U (fun z => rk (L.S.proj h (L.map (l.x z)))) := by
  let ξ := titsEnd (L.S.probe h)
  suffices a : WPSHOn U (fun z => ξ.busemann 0 (L.map (l.x z))) by
    have d := div_pos A.dim_pos h.sum.dim_pos
    simpa only [ξ, L.S.probe_busemann, inv_mul_cancel_left₀ d.ne'] using
      a.const_mul (inv_nonneg.mpr d.le)
  intro q hq
  apply wpshAt_of_uniform (ho.mem_nhds hq)
  intro ε hε
  obtain ⟨E, hE⟩ := hl.pilotEnvelope p ho hf
  obtain ⟨M, s⟩ := hl.soft
  let C := Recovery.guardCost M + 1
  obtain ⟨t, ht, hte⟩ : ∃ t : ℝ, 0 < t ∧ E + C ^ 2 / 2 ≤ ε * t :=
    ⟨_, lt_of_lt_of_le zero_lt_one (le_max_left _ _), (div_le_iff₀' hε).mp (le_max_right _ _)⟩
  obtain ⟨g, w, e⟩ := hE t ht.le
  refine ⟨_, (w.add (wpshOn_const (-(t ^ 2 * dist ξ 0 ^ 2 / 2)))).const_mul
    (inv_nonneg.mpr ht.le), ?_⟩
  intro z hz
  have m : ξ.ray 0 t = L.map (H.pilot h t) := by
    have r := (L.S.probe_isGeoRay h).titsEnd_ray ht.le
    rw [L.S.probe_zero] at r
    simpa [pilot, L.map_sum, L.map_shift, L.map_origin, ξ, LMS.probe] using r
  let x := L.map (l.x z)
  apply (abs_sub_le _ (ξ.Q 0 x t) _).trans
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ξ.busemann_le_Q _ _ ht))]
  refine le_trans (add_le_add (sub_le_iff_le_add'.mpr (ξ.Q_le _ _ ht))
    (d := E / t) ?_) ?_
  · rw [Tits.Q, m, abs_sub_comm, show _ - _ =
        (g z - dist x (L.map (H.pilot h t)) ^ 2 / 2) / t from ?_,
      abs_div, abs_of_pos ht]
    · exact div_le_div_of_nonneg_right (e z hz) ht.le
    · ring
  · rw [← div_div, ← add_div, div_le_iff₀ ht, add_comm, dist_comm]
    refine le_trans ?_ hte
    gcongr
    exact L.mild_dist (s.mild_x hz)

end OAI.NumberTheory.Langlands.Charts.Price
