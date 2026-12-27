module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Opening
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.TapeApprox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.CellsGeo
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Filter Topology Set Film SharedCat H

set_option autoImplicit false
open scoped Profile.MassTopology
open Tape.K10.Far
open MeasureTheory


lemma Profile.track_continuous (p : Profile) : Continuous p.right := by
  have iso : Isometry (fun q : Profile => q.integrable.toL1 q) := by
    intro p q
    rw [Integrable.edist_toL1_toL1, edist_dist, dist_mass, mu,
      ofReal_integral_eq_lintegral_ofReal (Profile.integrable _) (.of_forall fun _ => abs_nonneg _)]
    simp [edist_dist, Real.dist_eq]
  let f : C(TimeAxis × TimeAxis, TimeAxis) := ⟨fun x => x.2 * x.1⁻¹, by fun_prop⟩
  have hc := f.curry.continuous
  have hm z : MeasurePreserving (f.curry z) volume volume := measurePreserving_mul_right volume z⁻¹
  rw [iso.isUniformInducing.isInducing.continuous_iff]
  apply ((continuous_const (y := p.integrable.toL1 p)).compMeasurePreservingLp
    hc hm (by simp)).congr
  intro z
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ (hm z)).trans
    ((p.integrable.coeFn_toL1.comp_tendsto (hm z).quasiMeasurePreserving.tendsto_ae).trans
      (p.right z).integrable.coeFn_toL1.symm)

variable {F : Level}

namespace Film.Stripe

lemma inf_packets (I J : Stripe F) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ (K : Stripe F) (c : ℝ), 0 ≤ c ∧ I.packet a ⊓ J.packet b = K.packet c := by
  have miss z (h : z ∉ I.set ∩ J.set) :
      (I.packet a ⊓ J.packet b) z = 0 := by
    rw [Profile.inf_apply]
    by_cases hz : z ∈ I.set
    · rw [J.packet_of_notMem (fun hj => h ⟨hz,hj⟩)]
      exact min_eq_right (I.packet_nonneg ha z)
    · rw [I.packet_of_notMem hz]
      exact min_eq_left (J.packet_nonneg hb z)
  by_cases h : (I.set ∩ J.set).Nonempty
  · obtain ⟨z, ⟨⟨xi,yi⟩,gi⟩, ⟨xj,yj⟩,gj⟩ := h
    let K : Stripe F := ⟨max I.x J.x, min I.y J.y, I.g, (max_le xi xj).trans_lt (lt_min yi yj),
      (sub_le_sub (min_le_left ..) (le_max_left ..)).trans I.len_le⟩
    have hK : K.set = I.set ∩ J.set := by
      ext x
      simp only [mem_set, K, mem_inter_iff, band, mem_Ico, max_le_iff, lt_min_iff,
        show I.g = J.g from gi.symm.trans gj]
      tauto
    refine ⟨K,min a b,le_min ha hb,?_⟩
    ext x
    by_cases hx : x ∈ K.set
    · rw [K.packet_of_mem hx]
      rw [hK] at hx
      rw [Profile.inf_apply, I.packet_of_mem hx.1, J.packet_of_mem hx.2]
    · rw [K.packet_of_notMem hx, miss x (hK ▸ hx)]
  · exact ⟨I,0,le_rfl, by rw [packet_zero]; exact Profile.ext (fun x => miss x (fun hx => h ⟨x,hx⟩))⟩

end Film.Stripe

namespace Tape

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]

lemma dist_muted_packets (I J : Stripe F) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (w) (d : Depth A) :
    dist (T.muted d w (I.packet a)) (T.muted d w (J.packet b)) ≤
      dist (I.packet a) (J.packet b) * d.cost := by
  have hi : T.Echo (I.packet a ⊓ J.packet b) := by
    obtain ⟨K,c,hc,h⟩ := I.inf_packets J ha hb
    rw [h]
    exact (T.spoken_packet _ hc).toEcho
  have h (p q : Profile) :
      |p-q| = (p - (p ⊓ q)) + (q - (p ⊓ q)) := by
    ext z
    change |p z - q z| = (p z - min (p z) (q z)) + (q z - min (p z) (q z))
    rcases le_total (p z) (q z) with h|h
    · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), sub_self, zero_add]
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h), sub_self, add_zero]
  rw [Profile.dist_mass, h, Profile.mu_add, Profile.mu_sub, Profile.mu_sub, add_mul]
  exact (dist_triangle_right ..).trans (add_le_add
    ((T.spoken_packet _ ha).dist_muted_le hi (.of_forall (fun _ => min_le_left ..)) ..)
    ((T.spoken_packet _ hb).dist_muted_le hi (.of_forall (fun _ => min_le_right ..)) ..))

namespace K10.Far

/-- Replacement error, scaled units. -/
def err (b w : ℝ) (s : Chair) (p : Profile) : ℝ :=
  dist (T.muted (s.slice A b) w p) ((s.slice A b).sp (T.kernel w p)) / s.σ


variable {b : ℝ} (w : ℝ)

lemma sp_change {p q : Profile} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) (s : Chair) :
    dist ((s.slice A b).sp (T.kernel w p)) ((s.slice A b).sp (T.kernel w q)) / s.σ ≤
      b * dist p q := by
  rw [div_le_iff₀ s.σ_pos, mul_comm b, mul_assoc, ← s.slice_cost A hb]
  exact (Depth.dist_sp_le _ (T.visible_kernel w hp) (T.visible_kernel w hq)).trans
    (mul_le_mul_of_nonneg_right (T.dist_kernel_le w hp hq) (Depth.cost_nonneg _))

lemma err_change (I J : Stripe F) {a} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Chair) :
    err T b w s (I.packet a) ≤
      err T b w s (J.packet a) + (2*b) * dist (I.packet a) (J.packet a) := by
  have h :=
    dist_triangle4_right (T.muted (s.slice A b) w (I.packet a))
      ((s.slice A b).sp (T.kernel w (I.packet a))) (T.muted (s.slice A b) w (J.packet a))
      ((s.slice A b).sp (T.kernel w (J.packet a)))
  have h1 := sp_change T w (I.packet_nonneg ha) (J.packet_nonneg ha) hb s
  have h2 :=
    div_le_div_of_nonneg_right (T.dist_muted_packets I J ha ha w (s.slice A b)) s.σ_pos.le
  rw [s.slice_cost A hb, ← mul_assoc, mul_div_cancel_right₀ _ s.σ_pos.ne'] at h2
  unfold err
  refine (div_le_div_of_nonneg_right h s.σ_pos.le).trans ?_
  rw [add_div, add_div]
  linarith only [h1,h2]


variable {w} (G : Germ)

private def rawError (b w) (s : Chair) (p : Profile) :=
  dist (T.muted (s.slice A b) w p) ((s.slice A b).sp (T.kernel w p))

private lemma raw_sum (b) {p} (hp : T.Echo p) (hw : p.mu ≤ w) (S : Finset Chair) :
    ∑ s ∈ S, rawError T b w s p ≤ deg (T.slot w p) := by
  simp only [rawError, Depth.sp_eq _ (hp.rational _)]
  exact hp.sum_dist_muted hw (fun _ _ _ _ h => Chair.slice_coprm A h _ _)

private lemma vanish_fixed (g : Chair → ℝ) (h0 : ∀ s, 0 ≤ g s) (hs : Summable g) :
    Tendsto (fun i : ℝ × Chair => g i.2 / i.2.σ) G.ultra.toFilter (𝓝 0) := by
  refine G.vanish (fun i => h0 _) (fun C => ?_)
  dsimp only
  exact C.sectors_sum_vanish hs

lemma replacement_high (b) {p} (hp : T.Echo p) (hw : p.mu ≤ w) :
    G.bar b (fun _ => T.kernel w p) =
      G.lift (fun i => T.muted (i.2.slice A b) w p) := by
  have hs : Summable (fun s => rawError T b w s p) :=
    summable_of_sum_le (fun _ => dist_nonneg) (raw_sum T b hp hw)
  unfold Germ.bar
  apply Eq.symm
  apply G.lift_eq
  exact vanish_fixed G (fun s => rawError T b w s p) (fun _ => dist_nonneg) hs

/-- Low match. -/
def after (p : Profile) (θ : TimeAxis) (n : ℝ) := (p.right θ⁻¹).right (low n)

lemma after_nonneg {p : Profile} (hp : 0 ≤ p) (θ n) : 0 ≤ after p θ n := by
  simp [after, hp]

lemma dist_after (p : Profile) (θ φ n) :
    dist (after p θ n) (after p φ n) = dist (p.right θ⁻¹) (p.right φ⁻¹) :=
  Profile.dist_right ..

variable (I : Stripe F) {a : ℝ}

private lemma raw_low (ha : 0 ≤ a) (hw : (I.packet a).mu ≤ w)
    (b) (C : TimeCell) (φ : TimeAxis) :
    Tendsto (fun n => ∑ s ∈ C.sectors n, rawError T b w s (after (I.packet a) φ n))
      atTop (𝓝 0) := by
  simp only [after, I.right_packet, Stripe.right_packet]
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun _ =>
    raw_sum T _ (T.spoken_packet _ ha).toEcho ?_ _) (T.low_degree _ ha ?_)
  all_goals simpa [Stripe.mu_packet] using hw

private lemma vanish_net {ι : Type*} (N : Finset ι) (f : ℝ → Chair → ι → ℝ)
    (hf : ∀ n s x, 0 ≤ f n s x)
    (ht : ∀ x, ∀ C : TimeCell,
      Tendsto (fun n => ∑ s ∈ C.sectors n, f n s x) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in G.ultra.toFilter, ∀ x ∈ N, f i.1 i.2 x / i.2.σ < δ := by
  have v := G.vanish (f := fun i => ∑ x ∈ N, f i.1 i.2 x)
    (fun _ => Finset.sum_nonneg fun _ _ => hf ..) (fun C => by
      have t := tendsto_finsetSum N (fun x _ => ht x C)
      rw [Finset.sum_const_zero] at t
      exact t.congr' (Eventually.of_forall fun n => Finset.sum_comm))
  filter_upwards [v.eventually (gt_mem_nhds hδ)] with i hi x hx
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun y _ => hf i.1 i.2 y) hx) i.2.σ_pos.le) hi

lemma err_low (ha : 0 ≤ a) (hw : (I.packet a).mu ≤ w) (hb : 0 ≤ b) :
    Tendsto (fun i : ℝ × Chair => err T b w i.2 (after (I.packet a) (i.2.θ i.1) i.1))
      G.ultra.toFilter (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun _ hl => Eventually.of_forall (fun i => hl.trans_le
    (div_nonneg dist_nonneg i.2.σ_pos.le)), ?_⟩
  intro ε he
  obtain ⟨C,hC⟩ := G.in_window
  -- mass net, radius in scaled length
  let f (θ : TimeAxis) := (I.packet a).right θ⁻¹
  have hc : Continuous f := Profile.track_continuous _ |>.comp continuous_inv
  obtain ⟨N,-,hN⟩ := C.isCompact_closure_set.elim_nhds_subcover
    (fun φ => {θ | (2*b) * dist (f θ) (f φ) < ε/2}) (fun φ _ =>
      (isOpen_lt (continuous_const.mul (hc.dist continuous_const)) continuous_const).mem_nhds
        (by simpa using half_pos he))
  filter_upwards [hC, vanish_net G N (fun n s φ => rawError T b w s (after (I.packet a) φ n))
    (fun _ _ _ => dist_nonneg) (fun φ C => raw_low T I ha hw b C φ) (half_pos he)]
    with i hi hv
  obtain ⟨φ,hφ,e⟩ := mem_iUnion₂.mp (hN (subset_closure ((C.mem_sectors _ _).mp hi)))
  refine lt_of_le_of_lt ?_ ((add_lt_add (hv φ hφ) e).trans_eq (add_halves ε))
  change _ ≤ _ + _ * dist ((I.packet a).right (i.2.θ i.1)⁻¹) ((I.packet a).right φ⁻¹)
  rw [← dist_after _ _ _ i.1]
  simp only [after, Stripe.right_packet]
  exact err_change T w _ _ ha hb _

lemma replacement_low (ha : 0 ≤ a) (hw : (I.packet a).mu ≤ w) (hb : 0 ≤ b) :
    G.bar b (fun n => T.kernel w (after (I.packet a) G.θ n)) =
      G.lift (fun i => T.muted (i.2.slice A b) w (after (I.packet a) (i.2.θ i.1) i.1)) := by
  symm
  calc
    _ = G.lift (fun i => (i.2.slice A b).sp
        (T.kernel w (after (I.packet a) (i.2.θ i.1) i.1))) := by
      apply G.lift_eq
      exact err_low T G I ha hw hb
    _ = _ := by
      unfold Germ.bar
      apply G.lift_eq
      have t := (((I.packet a).track_continuous.tendsto _).comp G.tendsto.inv).dist
        (tendsto_const_nhds (x := (I.packet a).right G.θ⁻¹)) |>.const_mul b
      rw [dist_self, mul_zero] at t
      refine squeeze_zero (fun i => div_nonneg dist_nonneg i.2.σ_pos.le)
        (fun i => ?_) t
      dsimp only [Function.comp_apply]
      rw [← dist_after _ _ _ i.1]
      exact sp_change T w (after_nonneg (I.packet_nonneg ha) _ _)
        (after_nonneg (I.packet_nonneg ha) _ _) hb _

end K10.Far
end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
