module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity

/-!
Local smoothness with gauges. `p.SmoothNear q d f x` says (for valid source and target gauges,
`x` in the source space) that bounds on cubes locally imply bounds on cubes. Like local
`C^(d-1,1)`. Importantly the radii of the cubes need not be comparable, and the input vertices
need not be affine. Use `.boxes M`. Closure under composition (`1 ≤ d`) follows quickly.

* `hf.boxes M`, `hf.centered`; `SmoothNear.of_centered` (uses box dilation)
* `hf.lip`, `hf.lip_boxes`; `hf.around`, `hf.tendsto`
* Changing the gauges: `hf.change_src`, `hf.pre`, `hf.map`, `hf.lift`
* `Valid.smoothNear_space_iff` transport to seminormed `Space`
* `hf.contDiffAt` (order < d; complete target), using affine cubes
* `SmoothNear.of_ultra`, `EvValid.smoothNear` criterion; `hf.box_ultra`, `hf.lip_box_ultra`

Also defines `p.around x` neighborhood filter and some `Tendsto` utilities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll

section
namespace Gauge

open Ultra Filter Topology

variable {E F G : Type*} {p : Gauge E} {q : Gauge F} {r : Gauge G}
variable {ι : Type*} {l : Filter ι}

section Around

/-- Neighborhood filter at `x` (not necessarily in the gauge space). -/
def around [Sub E] (p : Gauge E) (x : E) : Filter E :=
  ⨅ δ, ⨅ (_ : 0 < δ), 𝓟 {y | p (y - x) δ}

theorem tendsto_around_iff [Sub E] {f : ι → E} {x : E} :
    Filter.Tendsto f l (p.around x) ↔ p.Tendsto f l x := by
  simp only [around, tendsto_iInf, tendsto_principal, Set.mem_ofPred_eq, Gauge.Tendsto]

namespace Valid

variable [AddCommGroup E] [Module ℝ E] (hp : p.Valid) {x : E}

include hp

theorem around_basis (x : E) :
    (p.around x).HasBasis (0 < ·) (fun δ => {y | p (y - x) δ}) := by
  refine hasBasis_biInf_principal ?_ ⟨1, (show (0 : ℝ) < 1 from zero_lt_one)⟩
  exact fun a ha b hb => ⟨_, (show 0 < min a b from lt_min ha hb),
    fun _ hy => hp.mono hy (min_le_left ..), fun _ hy => hp.mono hy (min_le_right ..)⟩

theorem around_iff {P : E → Prop} :
    (∀ᶠ y in p.around x, P y) ↔ ∃ δ > 0, ∀ y, p (y - x) δ → P y :=
  (hp.around_basis x).eventually_iff

theorem around_self {P : E → Prop} (h : ∀ᶠ y in p.around x, P y) : P x := by
  obtain ⟨_, hδ, hP⟩ := hp.around_iff.mp h
  exact hP _ (sub_self x ▸ hp.zero_of_nonneg hδ.le)

theorem around_neBot (x : E) : (p.around x).NeBot :=
  Filter.neBot_iff.mpr (fun h => hp.around_self (P := fun _ => False) (x := x) (by simp [h]))

theorem around_ball {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in p.around x, p (y - x) δ :=
  hp.around_iff.mpr ⟨_, hδ, fun _ h => h⟩

theorem around_mem (hx : p.mem x) :
    ∀ᶠ y in p.around x, p.mem y := by
  filter_upwards [hp.around_ball (x := x) zero_lt_one] with y hy
  exact sub_add_cancel y x ▸ hp.add_mem ⟨_, hy⟩ hx

theorem around_around {P : E → Prop} (h : ∀ᶠ y in p.around x, P y) :
    ∀ᶠ z in p.around x, ∀ᶠ y in p.around z, P y := by
  obtain ⟨δ, hδ, h'⟩ := hp.around_iff.mp h
  filter_upwards [hp.around_ball (x := x) (half_pos hδ)] with z hz
  filter_upwards [hp.around_ball (x := z) (half_pos hδ)] with y hy
  exact h' y (by simpa only [add_halves, sub_add_sub_cancel] using hp.add hy hz)

theorem map_nhds_space (x : hp.Space) :
    (𝓝 x).map Space.val = p.around x.val := by
  apply le_antisymm
  · exact tendsto_around_iff.mpr ((hp.tendsto_iff).mp tendsto_id)
  · intro s hs
    obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (show Space.val ⁻¹' s ∈ 𝓝 x from hs)
    apply hp.around_iff.mpr
    refine ⟨δ, hδ, fun y hy => ?_⟩
    let y' : hp.Space := ⟨y, sub_add_cancel y x.val ▸ hp.add_mem ⟨_, hy⟩ x.mem⟩
    refine @h y' ?_
    rw [Metric.mem_closedBall, dist_eq_norm, ← Space.ball_iff]
    exact hy

end Valid

theorem around_ofNorm [SeminormedAddCommGroup E] (x : E) :
    ofNorm.around x = 𝓝 x := by
  unfold around
  rw [Metric.nhds_basis_closedBall.eq_biInf]
  congr 1; funext δ
  congr 1; funext _
  congr 1
  ext y
  rw [Metric.mem_closedBall, dist_eq_norm]
  rfl

namespace Tendsto

variable {f g : ι → E} {x y : E}

theorem around [Sub E] (hf : p.Tendsto f l x) :
    Filter.Tendsto f l (p.around x) :=
  tendsto_around_iff.mpr hf

theorem add [AddCommGroup E] [Module ℝ E]
    (hf : p.Tendsto f l x) (hp : p.Valid) (hg : p.Tendsto g l y) :
    p.Tendsto (fun i => f i + g i) l (x + y) := by
  intro δ hδ
  filter_upwards [hf _ (half_pos hδ), hg _ (half_pos hδ)] with i h k
  simpa only [sub_add_sub_comm, add_halves] using hp.add h k

theorem sub [AddCommGroup E] [Module ℝ E]
    (hf : p.Tendsto f l x) (hp : p.Valid) (hg : p.Tendsto g l y) :
    p.Tendsto (fun i => f i - g i) l (x - y) := by
  intro δ hδ
  filter_upwards [hf _ (half_pos hδ), hg _ (half_pos hδ)] with i h k
  rw [sub_sub_sub_comm]
  exact add_halves δ ▸ hp.sub h k

end Tendsto

theorem tendsto_prod [Sub E] [Sub F] {f : ι → E × F} {x : E × F} :
    (p.prod q).Tendsto f l x ↔
      p.Tendsto (fun i => (f i).1) l x.1 ∧ q.Tendsto (fun i => (f i).2) l x.2 :=
  ⟨fun h => ⟨fun _ hr => (h _ hr).mono fun _ h => h.1, fun _ hr => (h _ hr).mono fun _ h => h.2⟩,
   fun h _ hr => (h.1 _ hr).and (h.2 _ hr)⟩

theorem Tendsto.prodMk [Sub E] [Sub F] {f : ι → E} {x : E} {g : ι → F} {y : F}
    (hf : p.Tendsto f l x) (hg : q.Tendsto g l y) :
    (p.prod q).Tendsto (fun i => (f i, g i)) l (x, y) :=
  tendsto_prod.mpr ⟨hf, hg⟩

theorem around_prod [Sub E] [Sub F] (x : E × F) :
    (p.prod q).around x = p.around x.1 ×ˢ q.around x.2 := by
  apply le_antisymm
  · obtain ⟨h, k⟩ := tendsto_prod.mp (tendsto_around_iff.mp
      (tendsto_id (x := (p.prod q).around x)))
    exact tendsto_id'.mp (h.around.prodMk k.around)
  · exact tendsto_id'.mp (tendsto_around_iff.mpr
      (tendsto_prod.mpr ⟨tendsto_around_iff.mp tendsto_fst, tendsto_around_iff.mp tendsto_snd⟩))

end Around

section Smooth

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

structure SmoothNear (p : Gauge E) (q : Gauge F) (d : ℕ) (f : E → F) (x : E) : Prop where
  src : p.Valid
  tgt : q.Valid
  mem : p.mem x
  boxes : ∀ M : ℝ, ∃ δ > 0, ∃ C : ℝ, ∀ b : Box, b.dim ≤ d → ∀ y : Cu E,
    b.At (p (y - x) δ) → p.box b y M → q.box b (f y) C

namespace SmoothNear

variable {d : ℕ} {x : E} {f g : E → F} (hf : p.SmoothNear q d f x)

include hf

theorem of_le {n : ℕ} (hn : n ≤ d) : p.SmoothNear q n f x where
  src := hf.src
  tgt := hf.tgt
  mem := hf.mem
  boxes M := by
    obtain ⟨δ, hδ, C, h⟩ := hf.boxes M
    exact ⟨δ, hδ, C, fun b hb => h b (hb.trans hn)⟩

theorem apply_mem : q.mem (f x) := by
  obtain ⟨M, hM⟩ := hf.mem
  obtain ⟨δ, hδ, C, h⟩ := hf.boxes M
  exact ⟨C, of_const_box (h (Box.unit ∅) (Nat.zero_le _) x
    (fun _ _ => by rw [sub_self]; exact hf.src.zero_of_nonneg hδ.le)
    (hf.src.box_const hM _))⟩

theorem congr (he : ∀ᶠ y in p.around x, f y = g y) : p.SmoothNear q d g x where
  src := hf.src
  tgt := hf.tgt
  mem := hf.mem
  boxes M := by
    obtain ⟨δ, hδ, C, h⟩ := hf.boxes M
    obtain ⟨η, hη, e⟩ := hf.src.around_iff.mp he
    refine ⟨_, lt_min hδ hη, C, fun b hb y hy hz => box_congr (h b hb y ?_ hz) ?_⟩
    · exact fun _ hi => hf.src.mono (hy hi) (min_le_left ..)
    · exact fun _ hi => e _ (hf.src.mono (hy hi) (min_le_right ..))

theorem centered :
    ∃ δ > 0, ∃ C > 0, ∀ b : Box, b.dim ≤ d → ∀ y : Cu E,
      p.box b (y - x) δ → q.box b (f y) C := by
  obtain ⟨M, hM⟩ := hf.mem
  obtain ⟨δ, hδ, C, h⟩ := hf.boxes (1 + M)
  refine ⟨_, lt_min hδ zero_lt_one, _, lt_max_of_lt_left zero_lt_one, fun b hb y hy =>
    (hf.tgt.box b).mono (h b hb y ?_ ?_) (le_max_right ..)⟩
  · exact box_at ((hf.src.box b).mono hy (min_le_left ..))
  · have h₁ := (hf.src.box b).add ((hf.src.box b).mono hy (min_le_right ..))
      (hf.src.box_const hM b)
    exact box_congr h₁ (fun _ _ => sub_add_cancel ..)

omit hf in
theorem of_centered (hp : p.Valid) (hq : q.Valid) (hx : p.mem x) {δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ b : Box, b.dim ≤ d → ∀ y : Cu E, p.box b (y - x) δ → q.box b (f y) C) :
    p.SmoothNear q d f x where
  src := hp
  tgt := hq
  mem := hx
  boxes M := by
    obtain ⟨K, hK⟩ := hx
    let L := max 1 ((M + K) / δ)
    have hL : 1 ≤ L := le_max_left ..
    refine ⟨δ / 2^d, by positivity, L^d * C, fun b hb y hy hz => ?_⟩
    have hout := h (b.dilate L) hb y (hp.box_dilate ((hp.box b).sub hz (hp.box_const hK b))
      hy hL ?_ ((div_le_iff₀' hδ).mp (le_max_right ..)))
    · exact (hq.box b).mono (hq.box_undilate hout hL) (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hL hb) ((hq.box _).nonneg hout))
    · rw [← mul_div_assoc, div_le_iff₀' (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) hδ.le

theorem eventually : ∀ᶠ y in p.around x, p.SmoothNear q d f y := by
  obtain ⟨δ, hδ, C, _, h⟩ := hf.centered
  filter_upwards [hf.src.around_ball (half_pos hδ), hf.src.around_mem hf.mem] with y hy hy'
  refine of_centered hf.src hf.tgt hy' (C := C) (half_pos hδ) fun b hb z hz =>
    h b hb z ?_
  have hh := (hf.src.box b).add hz (hf.src.box_const hy b)
  rw [add_halves] at hh
  exact box_congr hh (fun _ _ => sub_add_sub_cancel ..)

/-- One fewer dimension gives Lipschitz continuity of differences. -/
theorem lip_boxes (M : ℝ) :
    ∃ δ > 0, ∃ C > 0, ∀ b : Box, b.dim < d → ∀ y z : Cu E,
      b.At (p (y - x) δ) → b.At (p (z - x) δ) →
      p.box b y M → p.box b z M →
      ∀ a : ℝ, p.box b (z - y) a → q.box b (f z - f y) (C * a) := by
  let K := max (M + M) 1
  have hK : 1 ≤ K := le_max_right ..
  obtain ⟨δ, hδ, C, h⟩ := hf.boxes K
  refine ⟨δ, hδ, max C 1, lt_max_of_lt_right zero_lt_one,
    fun b hb y z hy hz hy' hz' a ha => ?_⟩
  -- use closed to handle a = 0
  have hp := hf.src.box b
  have hM := (le_add_of_nonneg_left (hp.nonneg hy') (a := M)).trans (le_max_left _ 1)
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset b.axes
  refine (hf.tgt.box b).closed fun s hs => ?_
  have hC : 0 < max C 1 := lt_max_of_lt_right zero_lt_one
  have has := (lt_div_iff₀' hC).mpr hs
  let t := min 1 (s / max C 1)
  have ht : 0 < t := lt_min zero_lt_one ((hp.nonneg ha).trans_lt has)
  have hpt : p.box b (z - y) (K * t) := by
    rcases min_choice 1 (s / max C 1) with (e : t = _) | (e : t = _)
    · rw [e, mul_one]; exact hp.mono (hp.sub hz' hy') (le_max_left ..)
    · exact hp.mono ha (le_trans (e ▸ has.le) (le_mul_of_one_le_left ht.le hK))
  have H := h (b.extend i t ht (min_le_left ..)) (by rw [Box.dim_extend hi]; exact hb)
    (cjoin i y z) ((onCube_cjoin hi y z (fun v => p (v - x) δ)).mpr ⟨hy, hz⟩)
    ((hf.src.box_cjoin_iff hi).mpr ⟨hp.mono hy' hM, hp.mono hz' hM, hpt⟩)
  refine (hf.tgt.box b).mono (((hf.tgt.box_extend_faces_iff hi ?_ ?_).mp H).2.2) ?_
  · exact fun _ hi' => congrArg f (cjoin_zero hi y z hi')
  · exact fun _ hi' => congrArg f (cjoin_one hi y z hi')
  · exact (mul_le_mul_of_nonneg_right (le_max_left ..) ht.le).trans
      ((le_div_iff₀' hC).mp (min_le_right ..))

theorem lip (hd : 1 ≤ d) :
    ∃ δ > 0, ∃ C > 0, ∀ y z, p (y - x) δ → p (z - x) δ →
      ∀ a, p (z - y) a → q (f z - f y) (C * a) := by
  obtain ⟨K, hK⟩ := hf.mem
  obtain ⟨δ, hδ, C, hC, h⟩ := hf.lip_boxes (1 + K)
  have aux {y : E} (hy : p (y - x) (min δ 1)) : p y (1 + K) :=
    sub_add_cancel y x ▸ hf.src.add (hf.src.mono hy (min_le_right ..)) hK
  exact ⟨_, lt_min hδ zero_lt_one, C, hC, fun y z hy hz a ha => of_const_box
    (h (Box.unit ∅) hd y z (fun _ _ => hf.src.mono hy (min_le_left ..))
      (fun _ _ => hf.src.mono hz (min_le_left ..)) (hf.src.box_const (aux hy) _)
      (hf.src.box_const (aux hz) _) a (hf.src.box_const ha _))⟩

theorem around (hd : 1 ≤ d) : Filter.Tendsto f (p.around x) (q.around (f x)) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := hf.lip hd
  refine tendsto_around_iff.mpr fun ε hε => ?_
  filter_upwards [hf.src.around_ball (x := x) hδ, hf.src.around_ball (x := x) (div_pos hε hC)]
    with y hy hy'
  simpa only [mul_div_cancel₀ _ hC.ne'] using
    h x y (sub_self x ▸ hf.src.zero_of_nonneg hδ.le) hy _ hy'

theorem tendsto (hd : 1 ≤ d) {g : ι → E} (hg : p.Tendsto g l x) :
    q.Tendsto (fun i => f (g i)) l (f x) :=
  tendsto_around_iff.mp ((hf.around hd).comp hg.around)

omit hf

theorem comp {g : F → G} (hg : q.SmoothNear r d g (f x)) (hf : p.SmoothNear q d f x)
    (hd : 1 ≤ d) : p.SmoothNear r d (fun a => g (f a)) x where
  src := hf.src
  tgt := hg.tgt
  mem := hf.mem
  boxes M := by
    obtain ⟨δ, hδ, C, h⟩ := hf.boxes M
    obtain ⟨η, hη, D, k⟩ := hg.boxes C
    obtain ⟨ρ, hρ, e⟩ := hf.src.around_iff.mp
      ((tendsto_around_iff.mp (hf.around hd)) η hη)
    exact ⟨_, lt_min hδ hρ, D, fun b hb y hy hz =>
      k b hb (f y) (fun _ hi => e _ (hf.src.mono (hy hi) (min_le_right ..)))
        (h b hb y (fun _ hi => hf.src.mono (hy hi) (min_le_left ..)) hz)⟩

theorem const (hp : p.Valid) (hq : q.Valid) (hx : p.mem x) {y : F} (hy : q.mem y) :
    p.SmoothNear q d (fun _ => y) x := by
  obtain ⟨C, hC⟩ := hy
  exact ⟨hp, hq, hx, fun _ => ⟨1, zero_lt_one, C, fun b _ _ _ _ => hq.box_const hC b⟩⟩

theorem linear (hp : p.Valid) (hq : q.Valid) (hx : p.mem x)
    (L : E →ₗ[ℝ] F) (h : (p.op q).mem L) :
    p.SmoothNear q d L x := by
  obtain ⟨C, hC⟩ := h
  exact ⟨hp, hq, hx, fun M => ⟨1, zero_lt_one, C * M,
    fun _ _ _ _ hy => box_map hy L (fun _ h => hC.2 h)⟩⟩

theorem id (hp : p.Valid) (hx : p.mem x) :
    p.SmoothNear p d (fun a => a) x :=
  ⟨hp, hp, hx, fun M => ⟨1, zero_lt_one, M, fun _ _ _ _ hy => hy⟩⟩

include hf

theorem pair {g : E → G} (hg : p.SmoothNear r d g x) :
    p.SmoothNear (q.prod r) d (fun a => (f a, g a)) x where
  src := hf.src
  tgt := hf.tgt.prod hg.tgt
  mem := hf.mem
  boxes M := by
    obtain ⟨δ, hδ, C, h⟩ := hf.boxes M
    obtain ⟨η, hη, D, k⟩ := hg.boxes M
    exact ⟨_, lt_min hδ hη, max C D, fun b hb y hy hz => box_prod_iff.mpr
      ⟨(hf.tgt.box _).mono
        (h b hb y (fun _ hi => hf.src.mono (hy hi) (min_le_left ..)) hz) (le_max_left ..),
       (hg.tgt.box _).mono
        (k b hb y (fun _ hi => hg.src.mono (hy hi) (min_le_right ..)) hz) (le_max_right ..)⟩⟩

theorem map (hr : r.Valid) (L : F →ₗ[ℝ] G) (hm : (q.op r).mem L) :
    p.SmoothNear r d (fun a => L (f a)) x where
  src := hf.src
  tgt := hr
  mem := hf.mem
  boxes M := by
    obtain ⟨δ, hδ, C, h⟩ := hf.boxes M
    obtain ⟨K, hK⟩ := hm
    exact ⟨δ, hδ, K * C, fun b hb y hy hz =>
      box_map (h b hb y hy hz) L (fun _ h => hK.2 h)⟩

theorem change_tgt {q' : Gauge F} (hq : q'.Valid) (hm : (q.op q').mem _root_.id) :
    p.SmoothNear q' d f x :=
  hf.map hq .id hm

omit hf

theorem pre {z : G} (L : G →ₗ[ℝ] E) (hf : p.SmoothNear q d f (L z))
    (hr : r.Valid) (hz : r.mem z) (hm : (r.op p).mem L) :
    r.SmoothNear q d (fun a => f (L a)) z := by
  obtain ⟨δ, hδ, C, _, h⟩ := hf.centered
  obtain ⟨K, hK⟩ := hm
  have hpos := add_pos_of_nonneg_of_pos hK.1 zero_lt_one
  refine of_centered hr hf.tgt hz (C := C) (div_pos hδ hpos) fun b hb y hy =>
    h b hb (L y) (box_congr (box_map hy L ?_) (fun _ _ => L.map_sub ..))
  intro a ha
  exact hf.src.mono (hK.2 ha) ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (hr.nonneg ha)).trans_eq (mul_div_cancel₀ _ hpos.ne'))

theorem fst {f : E → F × G} (hf : p.SmoothNear (q.prod r) d f x) (hq : q.Valid) :
    p.SmoothNear q d (fun a => (f a).1) x :=
  hf.map hq (LinearMap.fst ..) ⟨1, zero_le_one, fun _ s h => (one_mul s).symm ▸ h.1⟩

theorem snd {f : E → F × G} (hf : p.SmoothNear (q.prod r) d f x) (hr : r.Valid) :
    p.SmoothNear r d (fun a => (f a).2) x :=
  hf.map hr (LinearMap.snd ..) ⟨1, zero_le_one, fun _ s h => (one_mul s).symm ▸ h.2⟩

include hf

theorem change_src {p' : Gauge E} (hp : p'.Valid) (hx : p'.mem x)
    (hm : (p'.op p).mem _root_.id) : p'.SmoothNear q d f x :=
  pre .id hf hp hx hm

theorem neg : p.SmoothNear q d (fun a => -f a) x :=
  hf.map hf.tgt (-.id) ⟨1, zero_le_one, fun _ s h => (one_mul s).symm ▸ hf.tgt.neg h⟩

theorem const_smul (c : ℝ) : p.SmoothNear q d (fun a => c • f a) x :=
  hf.map hf.tgt (c • LinearMap.id) ⟨_, abs_nonneg c, fun _ _ h => hf.tgt.smul _ h⟩

theorem add (hg : p.SmoothNear q d g x) :
    p.SmoothNear q d (fun a => f a + g a) x :=
  (hf.pair hg).map hf.tgt (LinearMap.fst .. + LinearMap.snd ..)
    ⟨2, zero_le_two, fun _ s h => two_mul s ▸ hf.tgt.add h.1 h.2⟩

theorem sub (hg : p.SmoothNear q d g x) :
    p.SmoothNear q d (fun a => f a - g a) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end SmoothNear

/-- Reflect a box bound along a linear map, given that the vertices lift. -/
theorem Valid.of_box_map (hr : r.Valid) {b : Box} (L : G →ₗ[ℝ] F) {x : Cu G}
    {A B : ℝ} (h : ∀ y, r.mem y → q (L y) A → r y B)
    (hx : b.At (r.mem x)) (hL : q.box b (L x) A) :
    r.box b x B := by
  obtain ⟨_, hm⟩ := hr.box_mem_iff.mpr hx
  have ht := (box_pull_iff L).mpr hL
  exact fun f hf => h _ ⟨_, hm f hf⟩ (ht f hf)

theorem SmoothNear.lift {d : ℕ} {f : E → F} {x : E}
    (hf : p.SmoothNear q d f x) (hr : r.Valid) (L : G →ₗ[ℝ] F)
    (h : ∀ A : ℝ, ∃ B, ∀ y, r.mem y → q (L y) A → r y B)
    {g : E → G} (he : ∀ᶠ y in p.around x, r.mem (g y) ∧ L (g y) = f y) :
    p.SmoothNear r d g x where
  src := hf.src
  tgt := hr
  mem := hf.mem
  boxes M := by
    obtain ⟨δ, hδ, C, k⟩ := hf.boxes M
    obtain ⟨η, hη, e⟩ := hf.src.around_iff.mp he
    obtain ⟨D, hD⟩ := h C
    refine ⟨_, lt_min hδ hη, D, fun b hb y hy hz => hr.of_box_map L hD
      (fun _ hi => (e _ (hf.src.mono (hy hi) (min_le_right ..))).1)
      (box_congr (k b hb y (fun _ hi => hf.src.mono (hy hi) (min_le_left ..)) hz)
        (fun _ hi => (e _ (hf.src.mono (hy hi) (min_le_right ..))).2.symm))⟩

theorem SmoothNear.pullOn {d : ℕ} {f : E → F} {x : E} {s : F → Prop}
    (hf : p.SmoothNear q d f x) (hq : (q.pullOn s _root_.id).Valid)
    (he : ∀ᶠ y in p.around x, s (f y)) :
    p.SmoothNear (q.pullOn s _root_.id) d f x := by
  refine hf.lift hq .id (fun A => ⟨A, fun _ hm h => ⟨hm.choose_spec.1, h⟩⟩) ?_
  filter_upwards [he, hf.eventually] with y hy h
  obtain ⟨_, hy'⟩ := h.apply_mem
  exact ⟨⟨_, hy, hy'⟩, rfl⟩

namespace Valid

def valₗ (hp : p.Valid) : hp.Space →ₗ[ℝ] E where
  toFun := Space.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem op_valₗ (hp : p.Valid) : (ofNorm.op p).mem hp.valₗ := by
  refine ⟨1, zero_le_one, fun _ _ h => ?_⟩
  rw [one_mul]
  exact Space.ball_iff.mpr h

variable {d : ℕ} {f : E → F}

theorem smoothNear_src_iff (hp : p.Valid) {x : hp.Space} :
    p.SmoothNear q d f x.val ↔ ofNorm.SmoothNear q d (fun y => f y.val) x := by
  refine ⟨fun h => h.pre hp.valₗ ofNorm_valid ⟨‖x‖, le_rfl⟩ hp.op_valₗ, fun h =>
    ⟨hp, h.tgt, x.mem, fun M => ?_⟩⟩
  obtain ⟨δ, hδ, C, k⟩ := h.boxes M
  refine ⟨δ, hδ, C, fun b hb y hy hz => ?_⟩
  obtain ⟨z, he, hz'⟩ := hp.exists_box_space hz
  exact box_congr (k b hb z (fun _ hi => Space.ball_iff.mp
      (by rw [Space.val_sub, he hi]; exact hy hi)) hz')
    (fun _ hi => congrArg f (he hi))

theorem smoothNear_tgt_iff (hq : q.Valid) {x : E} {g : E → hq.Space}
    (he : ∀ᶠ y in p.around x, (g y).val = f y) :
    p.SmoothNear q d f x ↔ p.SmoothNear ofNorm d g x :=
  ⟨fun h => h.lift ofNorm_valid hq.valₗ (fun A => ⟨A, fun _ _ => Space.ball_iff.mp⟩)
      (he.mono fun y hy => ⟨⟨‖g y‖, le_rfl⟩, hy⟩),
   fun h => (h.map hq hq.valₗ hq.op_valₗ).congr he⟩

theorem smoothNear_space_iff (hp : p.Valid) (hq : q.Valid)
    {x : hp.Space} {g : hp.Space → hq.Space}
    (he : ∀ᶠ y in 𝓝 x, (g y).val = f y.val) :
    p.SmoothNear q d f x.val ↔ ofNorm.SmoothNear ofNorm d g x :=
  hp.smoothNear_src_iff.trans (hq.smoothNear_tgt_iff (by rwa [around_ofNorm]))

end Valid

end Smooth

section Calculus

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} {x : E}

/-- Cube smoothness gives local bounds on affine cubes. -/
theorem SmoothNear.cube [AddCommGroup F] [Module ℝ F] {f : E → F}
    (hf : ofNorm.SmoothNear q d f x) :
    ∃ δ > 0, (q.cube d (Metric.ball x δ)).mem f := by
  obtain ⟨δ, hδ, C, h⟩ := hf.boxes (1 + ‖x‖)
  refine ⟨_, lt_min hδ zero_lt_one, max 0 C, hf.tgt.cube_box_iff.mpr
    ⟨le_max_left .., fun b hb y ha hy => ?_⟩⟩
  have hy' : b.At (‖y - x‖ < δ ∧ ‖y - x‖ < 1) := fun _ hi =>
    lt_min_iff.mp (dist_eq_norm _ x ▸ Metric.mem_ball.mp (hy hi))
  refine (hf.tgt.box b).mono (h b hb y (fun _ hi => (hy' hi).1.le)
    ((ha.mono (le_add_of_nonneg_right (_root_.norm_nonneg x))).box ?_)) (le_max_right ..)
  exact fun _ hi => (norm_le_norm_sub_add _ x).trans (add_le_add_left (hy' hi).2.le _)

theorem SmoothNear.contDiffAt [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hf : ofNorm.SmoothNear ofNorm d f x) {k : ℕ} (hk : k < d) :
    ContDiffAt ℝ k f x := by
  obtain ⟨δ, hδ, _, h⟩ := hf.cube
  exact (((cube_ofNorm_iff.mp h).2.contDiffOn zero_lt_one zero_lt_one
    (Or.inl Metric.isOpen_ball) hk).contDiffAt (Metric.ball_mem_nhds x hδ))

end Calculus

end Gauge
end

section
namespace Ultra

open Gauge

section

variable {E F : Hy (Type*)}
  [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
  [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]
  {p : Family (Gauge E)} {q : Family (Gauge F)} {f : Family (E → F)}
  {x : Family E} {d : Hy ℕ}

theorem EvValid.smoothNear (hp : EvValid p) (hq : EvValid q)
    (hx : Ev (p.mem x)) (R : Hy ℝ)
    (h : ∀ b : Hy Box, Ev (b.dim ≤ d) → ∀ y : Family (Cu E),
      (y - x ≺₀g[p.box b] 1) → (f y ≲g[q.box b] R)) :
    Ev (p.SmoothNear q d f x) := by
  obtain ⟨ε, he, he'⟩ := Budget.base.exists_eps
  obtain ⟨C, _, _, H⟩ := gbound_uniform
    (fun w : Box × Cu E => w.1.dim ≤ d ∧ p.box w.1 (w.2 - x) ε)
    (fun w => q.box w.1) (fun w => f w.2) (fun _ => R)
    (filter_all _i => fun w _ => (¡hq).box w.1)
    (fun w hw => h w.1 (hw.mono And.left) w.2 ⟨ε, hw.mono And.right, he.little⟩)
  exact filter_all _i => SmoothNear.of_centered ¡hp ¡hq ¡hx ¡he'
    (fun b hb y hy => (¡H) (b, y) ⟨hb, hy⟩)

theorem EvValid.around (hp : EvValid p) {P : Family (E → Prop)}
    (h : ∀ y : Family E, (y - x ≺₀g[p] 1) → Ev (P y)) :
    Ev (∀ᶠ y in p.around x, P y) := by
  obtain ⟨ε, he, he'⟩ := Budget.base.exists_eps
  have h' : Ev (∀ y, p (y - x) ε → P y) :=
    ev_forall'.mpr fun y => ev_imp.mpr fun hy => h y ⟨ε, hy, he.little⟩
  exact filter_all _i => (¡hp).around_iff.mpr ⟨_, ¡he', ¡h'⟩

end

end Ultra
end

namespace Gauge

open Ultra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {p : Gauge E} {q : Gauge F} {f : E → F} {x : E} {d : ℕ}

theorem Valid.around_uf_iff (hp : p.Valid) {P : E → Prop} :
    (∀ᶠ y in p.around x, P y) ↔ ∀ y : Hy E, (y - x ≺₀g[p] 1) → Ev (P y) := by
  refine ⟨fun h _ hy => ?_, fun h => ev_const.mp (hp.evValid.around h)⟩
  obtain ⟨δ, hδ, h⟩ := hp.around_iff.mp h
  exact (hp.evValid.little_one.mp hy δ hδ).mono (h _)

theorem Valid.box_at_ultra (hp : p.Valid) {b : Hy Box} {y : Family (Cu E)}
    (hn : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → vertex s y - x ≺₀g[p] 1)
    {δ : ℝ} (hδ : 0 < δ) :
    Ev (b.At (p (y - x) δ)) := by
  have h : Ev (∀ s ⊆ b.axes, p (vertex s y - x) δ) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs => hp.evValid.little_one.mp (hn s hs) δ hδ
  exact h.mono fun h => onCube_iff.mpr h

namespace SmoothNear

theorem of_ultra (hp : p.Valid) (hq : q.Valid) (hx : p.mem x)
    (h : ∀ b : Hy Box, Ev (b.dim ≤ d) → ∀ y : Family (Cu E),
      (y - x ≺₀g[p.box b] 1) → (f y ≲g[q.box b] 1)) :
    p.SmoothNear q d f x :=
  ev_const.mp (hp.evValid.smoothNear hq.evValid (ev_const.mpr hx) 1 h)

variable {b : Hy Box} {y z : Family (Cu E)} (hf : p.SmoothNear q d f x)

include hf

theorem box_ultra (hb : Ev (b.dim ≤ d))
    (hn : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → vertex s y - x ≺₀g[p] 1)
    (hy : y ≲g[p.box b] 1) :
    f y ≲g[q.box b] 1 := by
  obtain ⟨M, _, hM⟩ := (hf.src.evValid.box b).bound_one.mp hy
  obtain ⟨δ, hδ, C, h⟩ := hf.boxes M
  have hv := hf.src.box_at_ultra hn hδ
  exact ⟨C, filter_all _i => h b ¡hb y ¡hv ¡hM,
    Budget.base.of_bound (.const _)⟩

theorem lip_box_ultra (hb : Ev (b.dim < d))
    (hn : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → vertex s y - x ≺₀g[p] 1)
    (hn' : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → vertex s z - x ≺₀g[p] 1)
    (hy : y ≲g[p.box b] 1) (hz : z ≲g[p.box b] 1)
    {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B] {s : Hy ℝ}
    (h : GBound R (p.box b) (z - y) s) :
    GBound R (q.box b) (f z - f y) s := by
  obtain ⟨M, _, hM⟩ := (hf.src.evValid.box b).bound_one.mp hy
  obtain ⟨K, _, hK⟩ := (hf.src.evValid.box b).bound_one.mp hz
  obtain ⟨δ, hδ, C, _, k⟩ := hf.lip_boxes (max M K)
  have hv := hf.src.box_at_ultra hn hδ
  have hw := hf.src.box_at_ultra hn' hδ
  obtain ⟨a, ha, hs⟩ := h
  exact ⟨C * a, filter_all _i => k b ¡hb y z ¡hv ¡hw
    ((hf.src.box b).mono ¡hM (le_max_left ..)) ((hf.src.box b).mono ¡hK (le_max_right ..)) a ¡ha,
    GRel.pre (B.of_bound (.const_mul _ (.refl _))) hs⟩

end SmoothNear

end Gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
