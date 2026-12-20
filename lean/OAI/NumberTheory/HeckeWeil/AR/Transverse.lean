module

public import OAI.NumberTheory.HeckeWeil.AR.TraSpot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology

namespace Tra

lemma slide_cont {X : Type*} [Cat X] {D : Tits X}
    {ι : Type*} [TopologicalSpace ι] {f : ι → Tra D} {g : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => slide (f i) (g i)) :=
  continuous_op slide continuous_slide hf hg

attribute [local instance] longitudeTheory

namespace Spot

private lemma closed_domain {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] {g : Set (X × Y)} (hg : IsClosed g)
    (hc : ∀ ⦃x y z w⦄, (x, y) ∈ g → (z, w) ∈ g → dist y w ≤ dist x z) :
    IsClosed {x | ∃ y, (x, y) ∈ g} := by
  rw [isClosed_iff_frequently]
  intro x hx
  obtain ⟨a, ha, h⟩ := exists_seq_forall_of_frequently hx
  choose b hb using (show ∀ n, ∃ y, (a n, y) ∈ g from h)
  have hby : CauchySeq b := Metric.cauchySeq_iff.mpr fun ε hε =>
    (Metric.cauchySeq_iff.mp ha.cauchySeq ε hε).imp fun _ k m hm n hn =>
      (hc (hb _) (hb _)).trans_lt (k m hm n hn)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hby
  exact ⟨y, hg.mem_of_tendsto (ha.prodMk_nhds hy) (.of_forall hb)⟩

variable {X Y : Type*}

section
variable [Cone X] [Cat Y] {R : X → Y} {hR : IsSolar R} {d x : X}
    {a : Tra (rad d)} {b : Tra (hR.dir d)}

@[elab_as_elim]
lemma extend {P : Tra (rad d) → Tra (hR.dir d) → Prop}
    (h : (a, b) ∈ sunGraph hR d)
    (hc : IsClosed {p : Tra (rad d) × Tra (hR.dir d) | P p.1 p.2})
    (base : ∀ x s, Lit R d x →
      P (slide (proj (rad d) x) s) (slide (spot hR d x) s)) : P a b := by
  refine closure_minimal ?_ hc h
  rintro ⟨a, b⟩ ⟨x, s, hx, e, f⟩
  change P a b
  change _ = a at e
  change _ = b at f
  rw [← e, ← f]
  exact base x s hx

lemma mem_slide_spot (hR : IsSolar R) (hx : Lit R d x) (s : ℝ) :
    (slide (proj (rad d) x) s, slide (spot hR d x) s) ∈ sunGraph hR d :=
  subset_closure ⟨_, _, hx, rfl, rfl⟩

lemma slide_graph (h : (a, b) ∈ sunGraph hR d) (s : ℝ) :
    (slide a s, slide b s) ∈ sunGraph hR d := by
  refine extend h ?_ ?_
  · exact isClosed_closure.preimage
      ((slide_cont continuous_fst continuous_const).prodMk
        (slide_cont continuous_snd continuous_const))
  intro x t hx
  rw [slide_slide, slide_slide]
  exact mem_slide_spot _ hx _

lemma longitude_graph (h : (a, b) ∈ sunGraph hR d) :
    longitude b = longitude a := by
  refine extend h ?_ ?_
  · exact isClosed_eq (continuous_snd.pair continuous_const)
      (continuous_fst.pair continuous_const)
  intro x s hx
  rw [longitude_slide, longitude_slide, longitude_spot hR hx, hR.speed,
    longitude_proj, rayPair_rad, rad_one, pair_comm]

lemma size_graph (h : (a, b) ∈ sunGraph hR d) : size b = size a := by
  refine extend h ?_ ?_
  · exact isClosed_eq continuous_snd.size continuous_fst.size
  intro x s hx
  rw [← sq_eq_sq₀ (size_nonneg _) (size_nonneg _), slide_size, slide_size,
    longitude_spot hR hx, size_spot hR hx, hR.speed, longitude_proj, rayPair_rad,
    size_proj, rad_one, pair_comm]

lemma dist_graph (h : (a, b) ∈ sunGraph hR d) {c e}
    (h' : (c, e) ∈ sunGraph hR d) : dist b e ≤ dist a c := by
  refine extend h ?_ ?_
  · exact isClosed_le (continuous_snd.dist continuous_const) (continuous_fst.dist continuous_const)
  intro x s hx
  refine extend h' ?_ ?_
  · exact isClosed_le (continuous_const.dist continuous_snd) (continuous_const.dist continuous_fst)
  intro y t hy
  rw [← dist_slide _ _ (-t), ← dist_slide (slide (proj ..) _) _ (-t)]
  simp only [slide_slide, add_neg_cancel, slide_zero]
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_slide, dist_sq_slide,
    longitude_spot hR hx, longitude_spot hR hy, longitude_proj, longitude_proj,
    rayPair_rad, rayPair_rad, hR.speed, rad_one, pair_comm d x, pair_comm d y]
  gcongr
  exact distance _ hx hy

lemma sun_eq (h : (a, b) ∈ sunGraph hR d) : sun hR d a = b := by
  have k : ∃ e, (a, e) ∈ sunGraph hR d := ⟨_, h⟩
  rw [sun, dite_eq_left k]
  exact dist_le_zero.mp ((dist_graph k.choose_spec h).trans_eq (dist_self _))

variable (hR)

lemma sun_proj (hx : Lit R d x) :
    sun hR d (proj (rad d) x) = spot hR d x := by
  simpa only [slide_zero] using sun_eq (mem_slide_spot hR hx 0)

lemma sun_dil (hx : Lit R d x) (s : ℝ) :
    sun hR d (dil s (proj (rad d) x)) = spot hR d (dil s x) := by
  rw [← sun_proj hR (lit_scale hR hx s)]
  rcases le_total s 0 with hs | hs
  · rw [dil_nonpos hs, dil_nonpos hs, proj_zero]
  rw [dil_proj hs]

lemma lim_dil (hx : Lit R d x) (s : ℝ) :
    Lim (fun t => flow (hR.dir x) (R (dil t d)) s)
      (sun hR d (dil s (proj (rad d) x))) := by
  rw [sun_dil hR hx]
  exact lim_spot_dil hR hx s

lemma charge_rebase (hx : Lit R d x) {z : ℝ → Y} {b : Tra (hR.dir d)} (hz : Lim z b) :
    Tendsto (fun t => charge R x (z t) - t * pair x d)
      atTop (𝓝 (charge (sun hR d) (proj (rad d) x) b + corr R d x)) := by
  nth_rw 2 [charge]
  rw [show (fun s => sun hR d (dil s (proj (rad d) x))) = (spotRay hR hx).path from
    funext (sun_dil hR hx)]
  have k := rebase (hR.dir x) (spotRay hR hx) (fun s _ => lim_spot_dil hR hx s) hz
  exact (k.add (limit_fee hR hx)).congr fun t => by
    rw [hR.rayPair_dir, fee_dir hR, sub_add_sub_cancel]

variable (hd : Dense {x | Lit R d x})
include hd

lemma sun_mem (a : Tra (rad d)) : (a, sun hR d a) ∈ sunGraph hR d := by
  suffices h : ∃ b, (a, b) ∈ sunGraph hR d by
    rw [sun, dite_eq_left h]
    exact h.choose_spec
  have hc : IsClosed {a | ∃ b, (a, b) ∈ sunGraph hR d} :=
    closed_domain isClosed_closure (fun _ _ _ _ h k => dist_graph h k)
  refine Tra.induction a hc (fun x s => ?_)
  refine closure_minimal ?_
    (hc.preimage (slide_cont continuous_proj (continuous_const (y := s)))) (hd x)
  exact fun _ hx => ⟨_, mem_slide_spot hR hx s⟩

lemma solar_sun : IsSolar (sun hR d) :=
  ⟨fun a => size_graph (sun_mem hR hd a),
    fun _ _ => dist_graph (sun_mem hR hd _) (sun_mem hR hd _)⟩

lemma slide_sun (a : Tra (rad d)) (s : ℝ) :
    sun hR d (slide a s) = slide (sun hR d a) s :=
  sun_eq (slide_graph (sun_mem hR hd _) _)

lemma lim_launch_dense (x : X) :
    Lim (fun t => hR.launch (hR.dir d t) x) (sun hR d (proj (rad d) x)) := by
  refine Lim.approx (fun ε he => ?_)
  obtain ⟨y, hy, hxy⟩ := hd.exists_dist_lt x he
  rw [dist_comm] at hxy
  refine ⟨_, _, lim_spot hR hy, ?_, .of_forall fun _ => (hR.dist_launch ..).trans_lt hxy⟩
  rw [← sun_proj hR hy]
  exact ((solar_sun hR hd).dist_le ..).trans_lt ((dist_proj_le ..).trans_lt hxy)

lemma lim_dense (x : X) {s : ℝ} (hs : 0 ≤ s) :
    Lim (fun t => flow (hR.dir x) (R (dil t d)) s)
      (sun hR d (dil s (proj (rad d) x))) := by
  simpa only [hR.launch_dil, hR.dir_apply, ← dil_proj hs] using lim_launch_dense hR hd (dil s x)

lemma longitude_of_sun (a : Tra (rad d)) : longitude (sun hR d a) = longitude a :=
  longitude_graph (sun_mem hR hd a)

lemma charge_left (a : Tra (rad d)) (s : ℝ) (b : Tra (hR.dir d)) :
    charge (sun hR d) (slide a s) b = charge (sun hR d) a b + s * longitude b := by
  have g := solar_sun hR hd
  apply tendsto_nhds_unique_of_eventuallyEq (g.tendsto_pair ..) ((g.tendsto_pair ..).add_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [dil_slide ht.le, slide_sun hR hd, pair_slide, add_div, mul_assoc,
    mul_div_cancel_left₀ _ ht.ne']

lemma charge_right (a : Tra (rad d)) (b : Tra (hR.dir d)) (s : ℝ) :
    charge (sun hR d) a (slide b s) = charge (sun hR d) a b + s * longitude a := by
  have g := solar_sun hR hd
  apply tendsto_nhds_unique_of_eventuallyEq (g.tendsto_pair ..) ((g.tendsto_pair ..).add_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [pair_comm, pair_slide, pair_comm, longitude_of_sun hR hd, add_div]
  unfold longitude
  rw [pair_dil_left ht.le, mul_left_comm s, mul_div_cancel_left₀ _ ht.ne']

end

lemma axial [AxialCone X] [Axial Y] {R : X → Y} (hR : AxialSolar R)
    {d : X} (hd : Dense {x | Lit R d x}) :
    AxialSolar (sun hR.toIsSolar d) := by
  have g := solar_sun hR.toIsSolar hd
  refine ⟨g, fun a t => Tra.induction a ?_ ?_⟩
  · exact isClosed_eq
      (g.continuous.comp (continuous_id.shift continuous_const))
      (g.continuous.shift continuous_const)
  intro x s
  rw [← slide_shift, ← proj_shift, slide_sun _ hd, slide_sun _ hd, ← slide_shift]
  exact congrArg (slide · s)
    ((lim_launch_dense _ hd _).eq ((lim_launch_dense _ hd x).shift t)
      fun _ => hR.launch_shift ..)

end Spot

open Spot

lemma sunTheory (X Y : Type*) [Cone X] [Cat Y] : SunTheory X Y where
  gain_le := fun hR => gain hR
  fee_nonneg := fun hR => fee_pos hR
  fee_mono := fun hR => fee_inc hR
  lit_dil := fun hR => fun hx => lit_scale hR hx
  lit_zero := fun hR => lit_origin hR
  lit_self := fun hR => lit_d hR
  tendsto_fee := fun hR => fun hx => limit_fee hR hx
  corr_nonneg := fun hR => fun hx => corr_pos hR hx
  lim_sun := fun hR => fun hx => fun _ => lim_dil hR hx _
  tendsto_charge := fun hR => fun hx => fun hz => charge_rebase hR hx hz
  isSolar_sun := fun hR => fun hd => solar_sun hR hd
  lim_sun_dense := fun hR => fun hd => lim_dense hR hd
  sun_slide := fun hR => fun hd => slide_sun hR hd
  longitude_sun := fun hR => fun hd => longitude_of_sun hR hd
  charge_sun_slide := fun hR => fun hd => charge_left hR hd
  charge_sun_slide_right := fun hR => fun hd => charge_right hR hd

end Tra

theorem transverseAPI : TransverseAPI where
  longitude := Tra.longitudeTheory
  solar := Tra.sunTheory
  axialSolar_sun := fun hR => fun hd => Tra.Spot.axial hR hd
  slide_eq_cadd := Tra.slide_cone
  tendsto_pair_tra := Tra.tendsto_pair_proj

end OAI.NumberTheory.HeckeWeil.AR
