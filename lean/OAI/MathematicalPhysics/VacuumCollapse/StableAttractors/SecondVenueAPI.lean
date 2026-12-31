module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondBoxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import Mathlib.Analysis.Normed.Affine.AddTorsor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeForgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct

-- internal

/-!
# Venue API — finite regions

Echoes, diamonds, matching and exterior domain. Most lemmas use only
`Venue.Sound`. Global facts (arena, all echoes) typically also use Deck.

Key applications:

* `hub_good`: packages the local corner setting; `tubes_diamond`
  through `branch_unique` match global beam and corner decoders
  (and their germs, hence also their derivatives).
* `closure_boxes_clock` and cognates reduce membership in boxes,
  within tubes, to scalar time comparisons. First do a single focal
  patch `spot`, using the normalized local propagation speed
  and the narrow range of vertex times (`radius_lt`). Then use
  isolation and local finiteness (`echo_local`) for the global statement.
* Density of interiors, notably `exterior_tubes_dense`: to approach
  a point of a beam from inside, first perturb time
  (even if right at a wedge face or cut), then perturb label
  within the unit directions. Useful for identities of derivatives.

See FlightAPI for the tail and local finiteness with echoes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology Veil

namespace Corner.Hub

lemma cap_subset_labels (h : Hub) (b : ℝ) :
    h.cap b ⊆ Labels h.o b := /-impl-/ by
  rintro x ⟨hx, ht, hd⟩
  exact labels_iff.mpr ⟨hx, ht, (norm_le_len _).trans hd⟩

lemma labels_subset_cap (h : Hub) (b : ℝ) :
    Labels h.o b ⊆ h.cap (2 * b) := /-impl-/ by
  intro x hx
  obtain ⟨l, t, d⟩ := labels_iff.mp hx
  have hb := (abs_nonneg _).trans t
  exact ⟨l, t.trans (le_mul_of_one_le_left hb one_le_two),
    (len_le_double _).trans (mul_le_mul_of_nonneg_left d (by norm_num))⟩

end Corner.Hub

namespace Focus.Job
variable {c : Source.Config} {b w r t : ℝ} {p x : Pt}

lemma grad4_echo {j : Job c} {n : ℤ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Pt → E) (x : Pt) :
    ER.grad4 (f ∘ j.echo n) x = ER.grad4 f (j.echo n x) := /-impl-/
  congrFun (ER.grad4_shift f _) x

section Echo
variable (j : Job c)

lemma echo_zero (p : Pt) : j.echo 0 p = p := /-impl-/ by simp [echo]

lemma echo_add (n m : ℤ) (p : Pt) :
    j.echo (n + m) p = j.echo n (j.echo m p) := /-impl-/ by
  apply X.ext_tail
  · simp only [echo, Pi.add_apply, X.cons_zero, Int.cast_add]
    ring
  · simp [echo]

lemma echo_neg_echo (n : ℤ) (p : Pt) : j.echo (-n) (j.echo n p) = p := /-impl-/ by
  rw [← echo_add, neg_add_cancel, echo_zero]

lemma echo_echo_neg (n : ℤ) (p : Pt) : j.echo n (j.echo (-n) p) = p := /-impl-/ by
  rw [← echo_add, add_neg_cancel, echo_zero]

lemma echo_time (n : ℤ) (p : Pt) :
    j.echo n p 0 = p 0 + n * j.root.L := /-impl-/ by simp [echo]

lemma echo_tail (n : ℤ) (p : Pt) : X.tail (j.echo n p) = X.tail p := /-impl-/ by
  simp [echo]

lemma echo_dist (n : ℤ) (p x : Pt) : dist (j.echo n p) (j.echo n x) = dist p x := /-impl-/
  dist_add_right _ _ _

lemma echo_reg (n : ℤ) (p : Pt) : CAt ⊤ (j.echo n) p := /-impl-/
  contDiffAt_id.add contDiffAt_const

private lemma echo_some (P : Pt → Prop) (n : ℤ) :
    (∃ m, P (j.echo m (j.echo n p))) ↔ ∃ m, P (j.echo m p) := /-impl-/ by
  simp only [← echo_add]
  symm
  apply Function.Surjective.exists (Equiv.addRight n).surjective

private lemma echo_neg_some (P : Pt → Prop) (n : ℤ) :
    (∃ m, P (j.echo (-m) (j.echo n p))) ↔ ∃ m, P (j.echo (-m) p) := /-impl-/ by
  have neg (q : Pt) : (∃ m, P (j.echo m q)) ↔ ∃ m, P (j.echo (-m) q) := neg_surjective.exists
  rw [← neg, ← neg, echo_some]

lemma echo_vertices (n : ℤ) : j.echo n p ∈ j.vertices w ↔ p ∈ j.vertices w := /-impl-/
  exists_congr
    fun i => j.echo_neg_some (fun q => ∃ t, q = (j.beam i).a.pos t ∧ |t - j.tv i| ≤ w) n

lemma echo_tubes (n : ℤ) : j.echo n p ∈ j.tubes w ↔ p ∈ j.tubes w := /-impl-/
  exists_congr fun _ => j.echo_neg_some _ n

lemma echo_boxes (n : ℤ) : j.echo n p ∈ j.boxes r ↔ p ∈ j.boxes r := /-impl-/
  exists_congr fun _ => j.echo_some _ n

lemma echo_rel (n : ℤ) (p : Pt) : j.D.rel (j.echo n p) = j.D.rel p := /-impl-/ by
  simp [Wedge.Drum.rel, j.echo_tail]

lemma echo_punct (n : ℤ) : j.echo n p ∈ j.D.punct ↔ p ∈ j.D.punct := /-impl-/ by
  simp [Wedge.Drum.punct, j.echo_tail]

open Wedge.Drum in
lemma echo_cove (n : ℤ) : j.echo n p ∈ j.D.cove r ↔ p ∈ j.D.cove r := /-impl-/ by
  simp [cove, ρ, θ, v, j.echo_rel]

variable (hd : j.root.Deck j.D)
include hd

lemma echo_arena (n : ℤ) : j.echo n p ∈ j.arena ↔ p ∈ j.arena := /-impl-/
  and_congr (j.D.wedge_echo _ (hd.nest.echo.int_mul n)) (j.echo_punct n)

lemma interior_eq : interior j.arena = interior j.D.wedge := /-impl-/ by
  rw [arena, interior_inter, j.D.isOpen_punct.interior_eq]
  exact inter_eq_self_of_subset_left hd.nest.sound.interior_punct_wedge

lemma wedge_dense : j.D.wedge ⊆ closure (interior j.arena) := /-impl-/ by
  obtain ⟨δ, h⟩ := hd.nest.sturdy
  have d := (h.hCones .wedge).lip h.pos
  rw [j.interior_eq hd, d.closure_interior]
  exact subset_closure

lemma arena_dense : j.arena ⊆ closure (interior j.arena) := /-impl-/
  inter_subset_left.trans (j.wedge_dense hd)

lemma arena_closed : closure j.arena ∩ j.D.punct ⊆ j.arena := /-impl-/
  fun _ hp => ⟨closure_minimal inter_subset_left hd.nest.sound.isClosed_wedge hp.1, hp.2⟩

end Echo

variable {j : Job c}
variable {i k : j.Id}

lemma tubes_mono (h : b ≤ w) : j.tubes b ⊆ j.tubes w := /-impl-/ by
  rintro _ ⟨i, n, d⟩; exact ⟨i, n, Beam.tube_mono h d⟩

lemma vertices_mono (h : b ≤ w) : j.vertices b ⊆ j.vertices w := /-impl-/ by
  rintro _ ⟨i, n, t, e, d⟩; exact ⟨i, n, t, e, d.trans h⟩

lemma boxes_mono (h : b ≤ r) : j.boxes b ⊆ j.boxes r := /-impl-/ by
  rintro _ ⟨i, n, x, ⟨t, d⟩, e⟩
  exact ⟨i, n, x, ⟨t.trans_le h, d.trans_le (by gcongr)⟩, e⟩

lemma tube_tubes : (j.beam i).tube j.G w ⊆ j.tubes w := /-impl-/
  fun _ h => ⟨i, 0, by simpa [j.echo_zero]⟩

lemma spot_boxes : j.spot i r ⊆ j.boxes r := /-impl-/
  fun _ h => ⟨i, 0, by simpa [j.echo_zero]⟩

lemma pos_vertices (ht : |t - j.tv i| ≤ w) :
    (j.beam i).a.pos t ∈ j.vertices w := /-impl-/
  ⟨i, 0, t, by simp [j.echo_zero], ht⟩

namespace Venue

lemma echo_cores (v : Venue j) (n : ℤ) : j.echo n p ∈ v.cores ↔ p ∈ v.cores := /-impl-/
  exists_congr fun _ => j.echo_some _ n

lemma echo_exterior (v : Venue j) (hd : j.root.Deck j.D) (n : ℤ) :
    j.echo n p ∈ v.exterior ↔ p ∈ v.exterior := /-impl-/
  and_congr (j.echo_arena hd n) (not_congr (j.echo_boxes n))

namespace Sound

variable {v : Venue j} (hv : v.Sound)
local notation "W" => (32 * j.w)
include hv

lemma half_pos : 0 < v.half := /-impl-/ by
  unfold half; linarith [hv.pos, hv.narrow]

lemma tiny : W < v.half / 10 := /-impl-/ by unfold half; linarith [hv.narrow]

lemma narrow_half : W < v.half := /-impl-/
  hv.tiny.trans (div_lt_self hv.half_pos (by norm_num))

lemma twice_half_lt : 2 * v.half < v.T := /-impl-/ by
  unfold half; linarith [hv.pos, hv.narrow]

private lemma twice_half : v.half ≤ 2 * v.half := /-impl-/
  le_mul_of_one_le_left hv.half_pos.le one_le_two

lemma narrow_T : W < v.T := /-impl-/
  hv.narrow_half.trans (hv.twice_half.trans_lt hv.twice_half_lt)

lemma beam_of (hw : w ≤ W) (i : j.Id) : (j.beam i).Good j.G j.arena w := /-impl-/
  (hv.beam i).mono hw

lemma vertices_tubes (hw : w ≤ W) : j.vertices w ⊆ j.tubes w := /-impl-/ by
  rintro _ ⟨i, n, t, e, h⟩; exact ⟨i, n, e.symm ▸ (hv.beam_of hw i).pos_mem h⟩

lemma vertices_boxes : j.vertices W ⊆ j.boxes v.half := /-impl-/ by
  rintro _ ⟨i, n, t, e, h⟩
  refine ⟨i, -n, X.cons t 0, ⟨?_, ?_⟩, by rw [Axis.lab_zero, e]⟩
  · simpa using h.trans_lt hv.narrow_half
  · simpa [radius] using mul_pos (by norm_num : (0 : ℝ) < 4) hv.half_pos

lemma tubes_avoid : j.tubes W ⊆ j.D.punct := /-impl-/ by
  rintro _ ⟨i, n, h⟩
  exact (j.echo_punct (-n)).mp (hv.avoids i h)

lemma unique_echo {m n : ℤ}
    (hi : j.echo (-m) p ∈ (j.beam i).scene j.G v.T W)
    (hk : j.echo (-n) p ∈ (j.beam k).scene j.G v.T W) :
    i = k ∧ m = n := /-impl-/ by
  have hu := hv.isolated i k (m - n) _ hi
  rw [← echo_add, show m - n + -m = -n by omega] at hu
  exact ⟨(hu hk).1, sub_eq_zero.mp (hu hk).2⟩

lemma core_iff :
    p ∈ (j.beam i).core v.T ↔ (j.beam i).a.localize p ∈ diamond (j.tv i) v.T := /-impl-/
  Axis.mem_lab (fun _ => (hv.heart i).axis_diamond)

lemma core_time (hp : p ∈ (j.beam i).core v.T) : |p 0 - j.tv i| ≤ v.T := /-impl-/ by
  simpa [Axis.localize_time] using diamond_time (hv.core_iff.mp hp)

lemma core_compact (i : j.Id) : IsCompact ((j.beam i).core v.T) := /-impl-/
  (diamond_compact ..).image_of_continuousOn fun _ hx =>
    ((hv.heart i).axis_diamond hx).lab_reg.continuousAt.continuousWithinAt

set_option linter.unusedSectionVars false in -- uniform Sound section API
lemma core_lab (hx : x ∈ diamond (j.tv i) v.T) :
    (j.beam i).a.lab x ∈ (j.beam i).core v.T := /-impl-/
  ⟨_, hx, rfl⟩

lemma core_interior (hx : |x 0 - j.tv i| + 4 * radius x < v.T) :
    (j.beam i).a.lab x ∈ interior ((j.beam i).core v.T) := /-impl-/ by
  have ha := (hv.heart i).axis_diamond (x := x) hx.le
  rw [mem_interior_iff_mem_nhds, ← ha.lab_map]
  exact image_mem_map (mem_interior_iff_mem_nhds.mp (diamond_interior hx))

/-! ### Matching corner -/

lemma hub_good [c.Ready] (hd : j.root.Deck j.D) (hb : b ∈ Icc 0 W) (i : j.Id) :
    (v.hub i b).Good := /-impl-/ by
  refine ⟨hb.1, hb.2.trans_lt hv.narrow_half, hv.small, (hv.beam i).center, hv.heart i, ?_, ?_⟩
  · rintro L x ⟨d, hx⟩
    change |x 0 - j.tv i| + 4 * radius x < v.T at d
    have h := hv.close i _ (Heart.polar_patch L d.le hx)
    have e : X.tail (L.polar x).2 = L.sgn • Corner.dir x := X.tail_cons ..
    rw [e] at h
    rwa [← one_mul (len _), ← L.abs_sgn, ← len_smul, smul_sub, smul_smul, L.sgn_sq, one_smul,
      L.abs_sgn]
  · intro x hx
    filter_upwards [mem_interior_iff_mem_nhds.mp (hv.core i (hv.core_lab hx)).1] with p hp
    have d := contDiffAt_pi.mp (hd.ice p hp.1)
    exact ⟨interior_subset (hd.temporalAt hp), hd.pull_smooth p hp, hd.ice_a p hp.1,
      d .lam, contDiffAt_pi.mpr (fun l => d (.f l)), hd.wave hp.1⟩

lemma lt_hi (ht : |t - j.tv i| ≤ v.T) : t < (j.beam i).hi := /-impl-/ by
  linarith [hv.hi i, le_abs_self (t - j.tv i)]

lemma on_side (hs : v.Seams) (ht : |t - j.tv i| ≤ v.T) : t ∈ Ioo 0 j.root.L := /-impl-/
  ⟨by linarith only [(abs_le.mp ht).1, hs.inside i], (hv.lt_hi ht).trans (hs.end_hi i)⟩

lemma isolated_times (hs : v.Seams) {n : ℤ} (hi : |t - j.tv i| ≤ v.T)
    (hk : |t + n * j.root.L - j.tv k| ≤ v.T) : i = k ∧ n = 0 := /-impl-/ by
  have h := hv.on_side hs hi
  have hn : n = 0 := (existsUnique_add_zsmul_mem_Ico (h.1.trans h.2) t 0).unique
    (by simpa using Ioo_subset_Ico_self (hv.on_side hs hk))
    (by simpa using Ioo_subset_Ico_self h)
  subst n
  refine ⟨by_contra fun ne => (hs.apart i k ne).not_ge ?_, rfl⟩
  rw [two_mul]
  exact (abs_sub_le _ t _).trans (add_le_add (by rwa [abs_sub_comm]) (by simpa using hk))

section
variable (hx : x ∈ diamond (j.tv i) v.T) (hp : 0 < radius x)
include hx hp

lemma tubes_diamond (hw : w ≤ W) :
    (j.beam i).a.lab x ∈ j.tubes w ↔ (j.beam i).a.lab x ∈ (j.beam i).punct j.G w := /-impl-/ by
  refine ⟨?_, fun h => tube_tubes (Beam.punct_tube h)⟩
  rintro ⟨k, n, h⟩
  obtain ⟨rfl, hn⟩ := hv.isolated i k _ _ (.inr (hv.core_lab hx)) (.inl (Beam.tube_mono hw h))
  rw [hn, j.echo_zero] at h
  apply ((hv.beam_of hw i).punct_or h).resolve_right
  rintro ⟨-, e⟩
  rw [← ((hv.heart i).axis_diamond hx).localize_lab, ← e, Axis.localize_pos] at hp
  simp [radius] at hp

private lemma leaf_ne (L : Branch) : x 0 ≠ ((v.heart i).back (L.polar x)).2 0 := /-impl-/
  sub_ne_zero.mp (right_ne_zero_of_mul ((hv.heart i).sgn L hx hp).ne')

lemma punct_diamond (hw : w ≤ W) :
    (j.beam i).a.lab x ∈ (j.beam i).punct j.G w ↔
      ∃ L : Branch, (v.hub i b).label L x ∈ Labels (j.beam i).o w := /-impl-/ by
  constructor
  · rintro ⟨-, y, l, e, n⟩
    rw [Axis.lab_time] at e n
    obtain ⟨L, h⟩ := Branch.exists_of_ne (sub_ne_zero.mpr n)
    have ht : |y 0 - j.tv i| ≤ v.T := (labels_time l).trans (hw.trans hv.narrow_T.le)
    have g := (hv.heart i).leaf_fire l.1 ht (diamond_time hx) L h
    rw [e, ((hv.heart i).axis_diamond hx).localize_lab] at g
    rw [← g] at l
    exact ⟨L, l⟩
  · rintro ⟨L, l⟩
    rw [← (hv.heart i).fire_leaf L hx hp]
    exact Beam.fire_punct l (hv.lt_hi (diamond_time hx)).le (hv.leaf_ne hx hp L)

variable {L : Branch}
variable (hl : (v.hub i b).label L x ∈ Labels (j.beam i).o (32 * j.w))
include hl

/-- Identification of decoder germs in axis coordinates. -/
lemma dec_germ : (j.beam i).dec ∘ (j.beam i).a.lab =ᶠ[𝓝 x] (v.hub i b).label L := /-impl-/ by
  have bh := (hv.beam i).decodes _ hl _ (hv.lt_hi (diamond_time hx)).le (hv.leaf_ne hx hp L)
  have he := bh.germ hl.1 ((hv.heart i).decodes L hx hp)
  rw [show (v.hub i b).label = (v.heart i).leaf from rfl, (hv.heart i).fire_leaf L hx hp] at he
  exact (he.comp_tendsto ((hv.heart i).axis_diamond hx).lab_reg.continuousAt).trans
    ((hv.heart i).read_germ L hx)

lemma phase_germ : (j.beam i).phase ∘ (j.beam i).a.lab =ᶠ[𝓝 x] (v.hub i b).heart.phase L := /-impl-/
  ((hv.dec_germ hx hp hl).fun_comp (· 0)).trans ((hv.heart i).phase_germ L hx hp).symm

lemma sign_label : 0 < L.sgn * (x 0 - (j.beam i).phase ((j.beam i).a.lab x)) := /-impl-/ by
  unfold Beam.phase
  rw [← Function.comp_apply (f := (j.beam i).dec), (hv.dec_germ hx hp hl).eq_of_nhds]
  exact (hv.heart i).sgn L hx hp

lemma branch_unique {L' : Branch} (hl' : (v.hub i b).label L' x ∈ Labels (j.beam i).o W) :
    L = L' := /-impl-/ by
  have h (B C : Branch) (u : ℝ) (hp : 0 < B.sgn * u) (hq : 0 < C.sgn * u) : B = C := by
    have hu := right_ne_zero_of_mul hp.ne'
    have eq := mul_right_cancel₀ hu ((B.abs_pos hp).symm.trans (C.abs_pos hq))
    revert eq; cases B <;> cases C <;> norm_num [Branch.sgn]
  exact h _ _ _ (hv.sign_label hx hp hl) (hv.sign_label hx hp hl')

end

/-! ### Boxes -/

section
variable (hr : r ≤ 2 * v.half)
include hr

private lemma axis (ht : |t - j.tv i| ≤ r) : (j.beam i).a.GoodAt j.G t := /-impl-/
  (hv.heart i).axis_short (ht.trans (hr.trans hv.twice_half_lt.le))

lemma spot_iff :
    p ∈ j.spot i r ↔ |p 0 - j.tv i| < r ∧ radius ((j.beam i).a.localize p) < 4 * r := /-impl-/ by
  exact Axis.mem_lab (fun _ hx => hv.axis hr hx.1.le)

omit hv hr in
private lemma clockCont : Continuous (fun p : Pt => |p 0 - j.tv i|) := /-impl-/
  ((continuous_apply _).sub continuous_const).abs

lemma spot_open (i : j.Id) : IsOpen (j.spot i r) := /-impl-/ by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, ⟨t, d⟩, rfl⟩
  rw [← (hv.axis hr t.le).lab_map]
  exact image_mem_map (inter_mem (clockCont.continuousAt (gt_mem_nhds t))
    (radius_continuous.continuousAt (gt_mem_nhds d)))

lemma boxes_open : IsOpen (j.boxes r) := /-impl-/ by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨i, n, h⟩
  exact ((j.echo_reg n p).continuousAt.eventually ((hv.spot_open hr i).mem_nhds h)).mono
    fun _ h => ⟨i, n, h⟩

lemma spot_bound (hp : p ∈ closure (j.spot i r)) :
    |p 0 - j.tv i| ≤ r ∧ radius ((j.beam i).a.localize p) ≤ 4 * r := /-impl-/ by
  rw [mem_closure_iff_frequently] at hp
  have ht : |p 0 - j.tv i| ≤ r := le_of_tendsto_of_frequently clockCont.continuousAt
    (hp.mono fun _ h => ((hv.spot_iff hr).mp h).1.le)
  have c := radius_continuous.continuousAt.comp (hv.axis hr ht).localize_reg.continuousAt
  exact ⟨ht, le_of_tendsto_of_frequently c (hp.mono fun _ h => ((hv.spot_iff hr).mp h).2.le)⟩

lemma spot_dom (hp : p ∈ closure (j.spot i r)) (b : ℝ) :
    (j.beam i).a.localize p ∈ (v.hub i b).dom := /-impl-/ by
  obtain ⟨t, d⟩ := hv.spot_bound hr hp
  change |(j.beam i).a.localize p 0 - j.tv i| + 4 * radius ((j.beam i).a.localize p) < v.T
  rw [Axis.localize_time]
  unfold half at hr
  linarith only [t, d, hr, hv.pos, hv.narrow]

lemma spot_core : closure (j.spot i r) ⊆ interior ((j.beam i).core v.T) := /-impl-/ by
  intro p hp
  rw [← (hv.axis hr (hv.spot_bound hr hp).1).lab_localize]
  exact hv.core_interior (hv.spot_dom hr hp 0)

lemma larger_spot (hb : b < r) : closure (j.spot i b) ⊆ j.spot i r := /-impl-/ by
  intro p hp
  obtain ⟨t, d⟩ := hv.spot_bound (hb.le.trans hr) hp
  exact (hv.spot_iff hr).mpr ⟨t.trans_lt hb, d.trans_lt (by gcongr)⟩

/-- Approach a point from either side by zooming in local coordinates. -/
private lemma zoom (ht : |p 0 - j.tv i| ≤ r) :
    ∃ f, Tendsto f (𝓝 (1 : ℝ)) (𝓝 p) ∧
      ∀ᶠ k in 𝓝 (1 : ℝ), |f k 0 - j.tv i| = k * |p 0 - j.tv i| ∧
        radius ((j.beam i).a.localize (f k)) = k * radius ((j.beam i).a.localize p) := /-impl-/ by
  have ha := hv.axis hr ht
  let x := (j.beam i).a.localize p
  let z (k : ℝ) := X.cons (j.tv i + k * (p 0 - j.tv i)) (k • X.tail x)
  have c : Tendsto z (𝓝 1) (𝓝 x) := by
    have d : Continuous z := by unfold z; fun_prop
    have e : z 1 = x := X.ext_tail (by simp [x, z, Axis.localize_time]) (by simp [z])
    exact e ▸ d.continuousAt
  have hx : (j.beam i).a.GoodAt j.G (x 0) := ha
  refine ⟨_, ha.lab_localize ▸ hx.lab_reg.continuousAt.tendsto.comp c, ?_⟩
  filter_upwards [lt_mem_nhds zero_lt_one,
    (continuous_apply 0).continuousAt.tendsto.comp c |>.eventually hx.near] with k hk h
  rw [Function.comp_apply, h.localize_lab, Axis.lab_time]
  simp [z, abs_mul, abs_of_pos hk, radius, x]

end

section
variable (hr : r ∈ Icc v.half (2 * v.half))
include hr

private lemma rpos : 0 < r := /-impl-/ hv.half_pos.trans_le hr.1

lemma closure_spot :
    p ∈ closure (j.spot i r) ↔
      |p 0 - j.tv i| ≤ r ∧ radius ((j.beam i).a.localize p) ≤ 4 * r := /-impl-/ by
  refine ⟨hv.spot_bound hr.2, ?_⟩
  rintro ⟨t, d⟩
  obtain ⟨f, c, h⟩ := hv.zoom hr.2 t
  apply mem_closure_of_tendsto (c.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT zero_lt_one]
    with k e hk
  rw [hv.spot_iff hr.2, e.1, e.2]
  have shrinks {a b : ℝ} (hab : a ≤ b) (hb : 0 < b) : k * a < b :=
    (mul_le_mul_of_nonneg_left hab hk.1.le).trans_lt ((mul_lt_iff_lt_one_left hb).mpr hk.2)
  have hr' := hv.rpos hr
  exact ⟨shrinks t hr', shrinks d (by positivity)⟩

lemma closure_outside (hp : p ∈ closure (j.spot i r)) (hn : p ∉ j.spot i r) :
    p ∈ closure (closure (j.spot i r))ᶜ := /-impl-/ by
  obtain ⟨f, c, h⟩ := hv.zoom hr.2 (hv.spot_bound hr.2 hp).1
  apply mem_closure_of_tendsto (c.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with k e hk
  rw [mem_compl_iff, hv.closure_spot hr, e.1, e.2]
  change 1 < k at hk
  rintro ⟨t, d⟩
  have grows {a b : ℝ} (hab : k * a ≤ b) (hb : 0 < b) : a < b :=
    lt_of_mul_lt_mul_left (hab.trans_lt (lt_mul_of_one_lt_left hb hk)) (by linarith only [hk])
  have hr' := hv.rpos hr
  exact hn ((hv.spot_iff hr.2).mpr ⟨grows t hr', grows d (by positivity)⟩)

lemma only_spot (h : p ∈ (j.beam i).scene j.G v.T W) {n : ℤ}
    (hp : j.echo n p ∈ closure (j.spot k r)) : i = k ∧ n = 0 := /-impl-/
  hv.isolated i k n p h (.inr (interior_subset (hv.spot_core hr.2 hp)))

variable (hp : p ∈ (j.beam i).tube j.G (32 * j.w))
include hp

lemma radius_lt (ht : |p 0 - j.tv i| ≤ r) : radius ((j.beam i).a.localize p) < 3 * r := /-impl-/ by
  obtain ⟨-, y, l, e⟩ := hp
  have hy : |y 0 - j.tv i| ≤ W := labels_time l
  have h := ((hv.heart i).radius_fire l.1 (hy.trans hv.narrow_T.le)
    (ht.trans (hr.2.trans hv.twice_half_lt.le))).2
  rw [e] at h
  have d : |p 0 - y 0| ≤ |p 0 - j.tv i| + |y 0 - j.tv i| := by
    rw [abs_sub_comm (y 0)]
    exact abs_sub_le ..
  linarith only [d, h, hy, ht, hr.1, hv.tiny, hv.pos]

lemma spot_clock : p ∈ j.spot i r ↔ |p 0 - j.tv i| < r := /-impl-/ by
  rw [hv.spot_iff hr.2, and_iff_left_iff_imp]
  intro h
  linarith [hv.radius_lt hr hp h.le, hv.rpos hr]

lemma closure_spot_clock : p ∈ closure (j.spot i r) ↔ |p 0 - j.tv i| ≤ r := /-impl-/ by
  rw [hv.closure_spot hr, and_iff_left_iff_imp]
  intro h
  linarith [hv.radius_lt hr hp h, hv.rpos hr]

lemma boxes_clock : p ∈ j.boxes r ↔ |p 0 - j.tv i| < r := /-impl-/ by
  rw [← hv.spot_clock hr hp]
  refine ⟨?_, fun h => spot_boxes h⟩
  rintro ⟨k, n, h⟩
  obtain ⟨rfl, rfl⟩ := hv.only_spot hr (.inl hp) (subset_closure h)
  rwa [j.echo_zero] at h
end

lemma exterior_clock (hp : p ∈ (j.beam i).tube j.G W) :
    p ∈ v.exterior ↔ p ∈ j.arena ∧ v.half ≤ |p 0 - j.tv i| := /-impl-/
  and_congr_right fun _ => (not_congr (hv.boxes_clock ⟨le_rfl, hv.twice_half⟩ hp)).trans not_lt

/-- Both cuts, and up to twice their sizes, lie in the arena. -/
lemma near_cut (hx : x ∈ Labels (j.beam i).o W) (ht : |t - j.tv i| ≤ 2 * v.half) :
    (j.beam i).a.fire j.G x t ∈ closure (j.spot i (2 * v.half)) ∩ interior j.arena := /-impl-/ by
  have e := (hv.closure_spot_clock ⟨hv.twice_half, le_rfl⟩
    (Beam.fire_mem hx (hv.lt_hi (ht.trans hv.twice_half_lt.le)).le)).mpr
      (by rwa [Axis.fire_time])
  exact ⟨e, (hv.core i (interior_subset (hv.spot_core le_rfl e))).1⟩

lemma exterior_punct (hw : w ≤ W) (hp : p ∈ (j.beam i).tube j.G w) (he : p ∈ v.exterior) :
    p ∈ (j.beam i).punct j.G w := /-impl-/ by
  apply ((hv.beam_of hw i).punct_or hp).resolve_right
  have d := ((hv.exterior_clock (Beam.tube_mono hw hp)).mp he).2
  exact fun h => (h.1.trans hw).not_gt (hv.narrow_half.trans_le d)

variable (hd : j.root.Deck j.D)
include hd

/-! ### Echoes on deck -/

omit hv in
lemma echo_local {s : j.Id → Set Pt} (hc : ∀ i, IsClosed (s i))
    (hb : ∀ i, ∃ a b : ℝ, ∀ᶠ y in 𝓝 p, ∀ n, j.echo n y ∈ s i → j.echo n y 0 ∈ Icc a b) :
    ∀ᶠ y in 𝓝 p, ∀ i n, j.echo n y ∈ s i → j.echo n p ∈ s i := /-impl-/ by
  apply eventually_all.mpr
  intro i
  obtain ⟨a, b, h⟩ := hb i
  let m := ⌈(a - (p 0 + 1)) / j.root.L⌉
  let M := ⌊(b - (p 0 - 1)) / j.root.L⌋
  have h' : ∀ᶠ y in 𝓝 p, ∀ n ∈ Icc m M, j.echo n y ∈ s i → j.echo n p ∈ s i := by
    exact (finite_Icc m M).eventually_all.mpr fun n _ => eventually_imp_distrib_right.mpr
      fun hh => (hc i).mem_of_frequently_of_tendsto hh (j.echo_reg n p).continuousAt
  filter_upwards [h, h', (continuous_apply 0).continuousAt.eventually
    (Icc_mem_nhds (sub_one_lt (p 0)) (lt_add_one _))] with y h g ty n hyn
  refine g n ?_ hyn
  have d := h n hyn
  rw [j.echo_time] at d
  have hl := hd.good.pos
  exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hl).mpr (by linarith only [d.1, ty.2])),
    Int.le_floor.mpr ((le_div_iff₀ hl).mpr (by linarith only [d.2, ty.1]))⟩

omit hv in
private lemma echo_closed {s : j.Id → Set Pt} (hc : ∀ i, IsCompact (s i)) :
    IsClosed {p | ∃ i n, j.echo n p ∈ s i} := /-impl-/ by
  apply isClosed_of_closure_subset
  intro p hp
  have h := echo_local (p := p) hd (fun i => (hc i).isClosed) fun i => by
    have k := (hc i).image (continuous_apply 0)
    obtain ⟨a, ha⟩ := k.bddBelow
    obtain ⟨b, hb⟩ := k.bddAbove
    exact ⟨a, b, Eventually.of_forall fun _ _ hyn => ⟨ha ⟨_, hyn, rfl⟩, hb ⟨_, hyn, rfl⟩⟩⟩
  obtain ⟨y, ⟨i, n, d⟩, e⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually h).exists
  exact ⟨i, n, e i n d⟩

lemma vertices_closed (hw : w ≤ W) : IsClosed (j.vertices w) := /-impl-/ by
  have e : j.vertices w =
      {p | ∃ i n, j.echo n p ∈ (j.beam i).a.pos '' Metric.closedBall (j.tv i) w} := by
    ext
    constructor
    · rintro ⟨i, n, t, e, h⟩; exact ⟨i, -n, t, h, e.symm⟩
    · rintro ⟨i, n, t, h, e⟩; exact ⟨i, -n, t, by rw [neg_neg, e], h⟩
  rw [e]
  exact echo_closed hd fun i => (isCompact_closedBall ..).image_of_continuousOn fun t ht =>
    ((hv.beam_of hw i).axis t ht).pos_reg.continuousAt.continuousWithinAt

lemma cores_closed : IsClosed v.cores := /-impl-/
  echo_closed hd hv.core_compact

omit hd hv in
lemma echo_pull_closure {s t : Set Pt} {n : ℤ} (h : (j.echo n) ⁻¹' s ⊆ t)
    (hp : j.echo n p ∈ closure s) : p ∈ closure t := /-impl-/
  closure_mono h ((isOpenMap_add_right _).preimage_closure_subset_closure_preimage hp)

omit hd hv in
lemma echo_pull_interior {s t : Set Pt} {n : ℤ} (h : (j.echo n) ⁻¹' s ⊆ t)
    (hp : j.echo n p ∈ interior s) : p ∈ interior t := /-impl-/
  interior_mono h (preimage_interior_subset_interior_preimage (continuous_add_const _) hp)

lemma cores_subset : v.cores ⊆ interior j.arena \ j.D.cove j.D.tail := /-impl-/ by
  rintro p ⟨i, n, h⟩
  obtain ⟨d, e⟩ := hv.core i h
  exact ⟨echo_pull_interior (fun _ => (j.echo_arena hd n).mp) d,
    fun c => e ((j.echo_cove n).mpr c)⟩

lemma closure_boxes (hr : r ≤ 2 * v.half) :
    p ∈ closure (j.boxes r) ↔ ∃ i n, j.echo n p ∈ closure (j.spot i r) := /-impl-/ by
  constructor
  · intro hp
    exact closure_minimal
      (by rintro _ ⟨i, n, h⟩; exact ⟨i, n, subset_closure h⟩)
      (echo_closed hd fun i => (hv.core_compact i).of_isClosed_subset isClosed_closure
        ((hv.spot_core hr).trans interior_subset)) hp
  · rintro ⟨i, n, h⟩
    refine echo_pull_closure ?_ h
    exact fun _ d => ⟨i, n, d⟩

lemma boxes_cores (hr : r ≤ 2 * v.half) :
    closure (j.boxes r) ⊆ interior v.cores := /-impl-/ by
  intro p hp
  obtain ⟨i, n, h⟩ := (hv.closure_boxes hd hr).mp hp
  refine echo_pull_interior ?_ (hv.spot_core hr h)
  exact fun _ d => ⟨i, n, d⟩

lemma larger_boxes (hr : r ≤ 2 * v.half) (hb : b < r) :
    closure (j.boxes b) ⊆ j.boxes r := /-impl-/ by
  intro p hp
  obtain ⟨i, n, h⟩ := (hv.closure_boxes hd (hb.le.trans hr)).mp hp
  exact ⟨i, n, hv.larger_spot hr hb h⟩

lemma closure_boxes_clock (hr : r ∈ Icc v.half (2 * v.half))
    (hp : p ∈ (j.beam i).tube j.G W) :
    p ∈ closure (j.boxes r) ↔ |p 0 - j.tv i| ≤ r := /-impl-/ by
  rw [← hv.closure_spot_clock hr hp, hv.closure_boxes hd hr.2]
  refine ⟨?_, fun h => ⟨i, 0, by rwa [j.echo_zero]⟩⟩
  rintro ⟨k, n, h⟩
  obtain ⟨rfl, rfl⟩ := hv.only_spot hr (.inl hp) h
  rwa [j.echo_zero] at h

/-! ### Exterior and density statements -/

omit hd hv in
lemma interior_exterior_iff :
    p ∈ interior v.exterior ↔ p ∈ interior j.arena ∧ p ∉ closure (j.boxes v.half) := /-impl-/ by
  rw [exterior, Set.sdiff_eq, interior_inter, interior_compl]; rfl

lemma interior_exterior_clock (hp : p ∈ (j.beam i).tube j.G W) :
    p ∈ interior v.exterior ↔ p ∈ interior j.arena ∧ v.half < |p 0 - j.tv i| := /-impl-/ by
  rw [interior_exterior_iff, hv.closure_boxes_clock hd ⟨le_rfl, hv.twice_half⟩ hp, not_le]

lemma exterior_dense : v.exterior ⊆ closure (interior v.exterior) := /-impl-/ by
  rintro p ⟨ha, hb⟩
  by_cases h : p ∈ closure (j.boxes v.half)
  · obtain ⟨i, n, h⟩ := (hv.closure_boxes hd hv.twice_half).mp h
    apply echo_pull_closure (fun _ d => echo_pull_interior
      (fun _ => (v.echo_exterior hd n).mp) d) (s := interior v.exterior) (n := n) (j := j)
    have c := hv.closure_outside ⟨le_rfl, hv.twice_half⟩ h (fun d => hb ⟨i, n, d⟩)
    have ev := mem_interior_iff_mem_nhds.mp (hv.spot_core hv.twice_half h)
    apply mem_closure_iff_frequently.mpr
    refine ((mem_closure_iff_frequently.mp c).and_eventually ev).mono ?_
    rintro y ⟨e, d⟩
    refine interior_exterior_iff.mpr ⟨(hv.core i d).1, fun hy => e ?_⟩
    obtain ⟨k, m, g⟩ := (hv.closure_boxes hd hv.twice_half).mp hy
    obtain ⟨rfl, rfl⟩ := hv.only_spot ⟨le_rfl, hv.twice_half⟩ (.inr d) g
    rwa [j.echo_zero] at g
  · apply mem_closure_iff_frequently.mpr
    exact ((mem_closure_iff_frequently.mp (j.arena_dense hd ha)).and_eventually
      (isClosed_closure.isOpen_compl.mem_nhds h)).mono fun _ => interior_exterior_iff.mpr

lemma exterior_closed : closure v.exterior ∩ j.D.punct ⊆ v.exterior := /-impl-/
  fun _ hp => ⟨j.arena_closed hd ⟨closure_mono sdiff_subset hp.1, hp.2⟩,
    closure_minimal (fun _ d => d.2) (hv.boxes_open hv.twice_half).isClosed_compl hp.1⟩

/-- Strict version of staying in the wedge. -/
lemma stay (hx : x ∈ Labels (j.beam i).o W) (ht : t ≤ (j.beam i).hi)
    (hp : (j.beam i).a.fire j.G x t ∈ j.arena) {u : ℝ} (hu : u < t) :
    (j.beam i).a.fire j.G x u ∈ interior j.arena := /-impl-/ by
  have s := (hv.beam i).stay x hx t ht hp
  have d := s u hu.le
  rw [j.interior_eq hd]
  by_contra hn
  have hdg : j.D.Guards j.G j.D.full := by
    rw [show j.G = j.root.orbit.aligned from funext (ER.tensor_pullTen _ _)]
    exact hd.nest.guards
  obtain ⟨δ, hδ, hg⟩ := hdg
  have g := hg _ d.1.1
  obtain ⟨v, hdv, hll⟩ := ((hv.beam i).clear x hx u (hu.le.trans ht)).light_path
  have ev := g.later hd.nest.sound hδ ⟨⟨subset_closure d.1, hn⟩, d.2⟩
    hdv.hasDerivWithinAt hll.future hll.ne
  obtain ⟨k, hk, h⟩ := (ev.and (Ioc_mem_nhdsGT hu)).exists
  exact hk (s k h.2).1

omit hd hv in
/-- Projecting a short chord back to unit length costs less than the slack
in the interpolated label width (project on the original direction;
radial deficit is quadratic in the separation). -/
private lemma bend {d o : X 3} (hd : len d = 1) (ho : len o = 1) (hx : ‖d - o‖ ≤ w)
    (hw : w ∈ Ioc 0 (1/10)) (ht : t ∈ Ioo 0 1) :
    let z := (1 - t) • d + t • o
    0 < len z ∧ ‖ang z - z‖ < t * w := /-impl-/ by
  intro z
  have h : 1 - w < d ⬝ᵥ o := by
    have e := len_sub_sq d o
    rw [hd, ho] at e
    have l : len (d - o) ≤ 2 * w := (len_le_double _).trans (by gcongr)
    have l' := pow_le_pow_left₀ (len_nonneg _) l 2
    have w' := mul_le_mul_of_nonneg_left hw.2 hw.1.le
    linarith only [l', e, w', hw.1]
  have low : 1 - t * w < len z := by
    have g := dot_le d z
    rw [hd, one_mul] at g
    refine lt_of_lt_of_le ?_ g
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, ← len_sq_dot, hd,
      smul_eq_mul, smul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left h ht.1]
  have hp : 0 < len z := by
    linarith only [mul_lt_mul_of_pos_right ht.2 hw.1, low, hw.2]
  have up : len z ≤ 1 := by
    apply (len_add_le ..).trans
    rw [len_smul, len_smul, hd, ho, abs_of_pos ht.1, abs_of_pos (sub_pos.mpr ht.2)]
    simp
  refine ⟨hp, (norm_le_len _).trans_lt ?_⟩
  have e : ang z - z = (1 - len z) • ang z := by rw [sub_smul, one_smul, len_smul_ang]
  rw [e, len_smul, len_ang (len_pos.mp hp), abs_of_nonneg (sub_nonneg.mpr up)]
  linarith only [low]

omit hd hv in
lemma label_density {o : Pt} (ho : Label o) (hw : w ∈ Ioc 0 (1/10)) (hx : x ∈ Labels o w) :
    ∃ᶠ y in 𝓝 x, ∃ b < w, y ∈ Labels o b := /-impl-/ by
  let g (t : ℝ) := (1 - t) • x + t • o
  have c : Tendsto g (𝓝[>] 0) (𝓝 x) := by
    have cg : Continuous g := by unfold g; fun_prop
    simpa [ContinuousWithinAt, g] using cg.continuousWithinAt (x := 0) (s := Ioi 0)
  apply (hx.1.reel_tendsto.comp c).frequently
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have d : dist (g t) o ≤ (1 - t) * w := by
    rw [show g t = _ from (AffineMap.lineMap_apply_module ..).symm, dist_lineMap_right,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2)]
    exact mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2.le)
  have h := bend hx.1.radius_eq ho.radius_eq ((labels_iff.mp hx).2.2) hw ht
  rw [← X.tail_smul, ← X.tail_smul, ← X.tail_add] at h
  have h' : dist (reel (g t)) (g t) < t * w := by
    rw [dist_pt]
    simpa [reel, g] using h.2
  exact ⟨_, (dist_triangle (reel (g t)) (g t) _).trans_lt (by linarith only [h', d]),
    label_reel h.1, le_rfl⟩

private lemma interior_time (hx : x ∈ Labels (j.beam i).o W)
    (ht : t ≤ (j.beam i).hi) (he : (j.beam i).a.fire j.G x t ∈ v.exterior) :
    ∃ᶠ u in 𝓝 t, u < (j.beam i).hi ∧ (j.beam i).a.fire j.G x u ∈ interior v.exterior := /-impl-/ by
  obtain ⟨a, h⟩ := (hv.exterior_clock (Beam.fire_mem hx ht)).mp he
  rw [Axis.fire_time] at h
  suffices H : ∃ᶠ u in 𝓝 t, u < (j.beam i).hi ∧
      (j.beam i).a.fire j.G x u ∈ interior j.arena ∧ v.half < |u - j.tv i| by
    refine H.mono ?_
    rintro u ⟨l, d, f⟩
    exact ⟨l, (hv.interior_exterior_clock hd (Beam.fire_mem hx l.le)).mpr ⟨d, f⟩⟩
  have c : ContinuousAt (fun u => |u - j.tv i|) t :=
    (continuousAt_id.sub continuousAt_const).abs
  rcases h.eq_or_lt with eq | lt
  · -- At the cut we can go either into the box or out of it; still strictly in arena.
    have d : |t - j.tv i| < 2 * v.half := by linarith only [eq, hv.half_pos]
    have f : t ∈ closure (Metric.closedBall (j.tv i) v.half)ᶜ := by
      rw [closure_compl, interior_closedBall']; exact h.not_gt
    exact ((mem_closure_iff_frequently.mp f).and_eventually
      (c.eventually (ge_mem_nhds d))).mono fun u ⟨k, g⟩ =>
        ⟨hv.lt_hi (g.trans hv.twice_half_lt.le), (hv.near_cut hx g).2, not_le.mp k⟩
  · -- Off cut just flow backwards a little.
    have f : ∃ᶠ u in 𝓝 t, u < t :=
      mem_closure_iff_frequently.mp (show t ∈ closure (Iio t) by simp)
    exact (f.and_eventually (c.eventually (lt_mem_nhds lt))).mono fun u ⟨l, d⟩ =>
      ⟨l.trans_le ht, hv.stay hd hx ht a l, d⟩

lemma exterior_tube_dense (hw : w ∈ Ioc 0 W) :
    v.exterior ∩ (j.beam i).tube j.G w ⊆
      closure (interior (v.exterior ∩ (j.beam i).tube j.G w)) := /-impl-/ by
  rintro p ⟨e, t, x, l, r⟩
  rw [← r] at e ⊢
  rw [interior_inter, ← closure_closure, mem_closure_iff_frequently]
  have B := hv.beam_of hw.2 i
  -- Perturb time first.
  apply (B.clear _ l _ t).q_unique_vel.continuousAt.frequently
  refine (hv.interior_time hd (labels_mono hw.2 l) t e).mono ?_
  rintro u ⟨k, d⟩
  rw [mem_closure_iff_frequently]
  -- Then perturb label into a narrower tube.
  have f := ((B.clear _ l _ k.le).fire_reg (B.launch l)).continuousAt.tendsto.comp
    (continuousAt_id.prodMk_nhds (continuousAt_const (y := u)))
  apply f.frequently
  have fr := label_density B.center ⟨hw.1, hw.2.trans (by linarith only [hv.small, hv.narrow])⟩ l
  refine (fr.and_eventually (f.eventually (isOpen_interior.mem_nhds d))).mono ?_
  rintro y ⟨⟨b, g, z⟩, o⟩
  have v := hv.exterior_punct (g.le.trans hw.2) (Beam.fire_mem z k.le) (interior_subset o)
  exact ⟨o, interior_mono Beam.punct_tube (B.punct_interior g v k)⟩

lemma exterior_tubes_dense (hw : w ∈ Ioc 0 W) :
    v.exterior ∩ j.tubes w ⊆ closure (interior (v.exterior ∩ j.tubes w)) := /-impl-/ by
  rintro p ⟨e, i, n, h⟩
  refine echo_pull_closure ?_
    (hv.exterior_tube_dense hd hw ⟨(v.echo_exterior hd (-n)).mpr e, h⟩)
  intro _ d
  exact echo_pull_interior (fun _ m =>
    ⟨(v.echo_exterior hd _).mp m.1, i, n, m.2⟩) d

end Sound
end Venue
end Focus.Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
