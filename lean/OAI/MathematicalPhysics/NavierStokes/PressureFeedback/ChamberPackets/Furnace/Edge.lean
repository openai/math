module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Furnace.Melt
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Staff.Primed.Frames

/-!
# Exterior solve

Here there are no angles or slow directions. The geometry on the
wall supplies cheap non-thermal spatial derivatives of the frame,
so its Gram matrix is a small absolute perturbation of that at the
box center. We choose sufficiently tiny boxes that a source outside
the forbidden core propagates (in this approximate solve) only into
the new exterior region, after the allowed margin loss. See
`Edge.answer` for the exterior atomic solve.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Furnace

open Filter Set _root_.MeasureTheory
open scoped ContDiff Topology FastNormed FastVector FastPacket

variable {p : CostBounds}

/-! ## Gram matrices -/

def square (W : Sheet) (t z) := W t z * transp (W t z)

lemma square_entry (W t z i j) : mentry (square W t z) i j = gram W i j t z := by
  simp [square, mentry_mul, gram, cells]

lemma energy (W t z x) :
    inner ℝ (square W t z x) x = ‖transp (W t z) x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← dot_eq_inner, dot_comm,
    square, mul_apply_eq_comp, ← dot_transp, dot_eq_inner]

lemma gram_diag (W : Sheet) (i t z) :
    gram W i i t z = ‖transp (W t z) (unitVec i)‖ ^ 2 := by
  rw [← energy, ← dot_eq_inner, dot_unitVec_right, ← square_entry]; rfl

lemma square_right {W : Sheet} (h : Good W) (z) :
    ContinuousOnR (fun t => square W t z) univ :=
  fun t ht => (h.continuousOnR z _ t ht).mul (h.transp.continuousOnR z _ t ht)

lemma gram_right {W : Sheet} (h : Good W) (z i) :
    ContinuousOnR (fun t => gram W i i t z) univ := by
  simp_rw [← square_entry]
  exact fun t ht => (mentryCLM ℝ i i).continuous.continuousAt.comp_continuousWithinAt
    (square_right h z t ht)

lemma square_bound [p.Ready] {W : Sheet} {t z} (h : ‖W t z‖ ≤ p.a 890) :
    ‖square W t z‖ ≤ p.a 891 := by
  refine (norm_mul_le ..).trans ?_
  rw [norm_transp]; spend [h]

lemma square_low [p.Ready] {W : Sheet} {t z} {A}
    (hi : W t z * A = 1) (ha : ‖A‖ ≤ p.a 889) (x) :
    (p.a 889.5)⁻¹ * ‖x‖^2 ≤ inner ℝ (square W t z x) x := by
  have hx := (transp A).le_opNorm (transp (W t z) x)
  rw [← mul_apply_eq_comp, ← transp_mul, hi, transp_one, one_apply_eq_self, norm_transp] at hx
  rw [energy]
  spend [ha, hx]

variable {c : Camera p} {f : Staff} {k : ℕ} {s s' : Slot} {a b : ℝ}

lemma Mild.lip {r : ScaleField} (h : Mild p k r b) (g : Good r) (t β x y) :
    |r t (y, β) - r t (x, β)| ≤ 3 * b * ‖y - x‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => diff_slice g t β x)
    (fun _ hx => (HolderJetOn.d_of_partialDeriv (fun i => h i t β)).norm_le hx) trivial trivial

lemma cell_sharp {M : R3 → Mat 3 3} (h : Sharp p k M b) (i j) :
    Sharp p k (fun x => mentry (M x) i j) b := by
  refine (h.map (mentryCLM ℝ i j)).weaken
    (mul_le_of_le_one_left (h.nonneg univ_nonempty) ?_)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun _ => by rw [one_mul]; exact norm_mentry_le ..)

lemma cell_dx {W : Sheet} (h : Good W) {d t β}
    (g : Sharp p k (slice (dx d W t) β) b) (i j) :
    Sharp p k (slice (dx d (cells W i j) t) β) b :=
  (cell_sharp g i j).congr
    (fun _ _ => .of_forall fun _ => partialDeriv_clm d (mentryCLM ℝ i j) (diff_slice h ..))

namespace Edge

def rack (p : CostBounds) : Rack p := ⟨0, True⟩

def veil (c : Camera p) (f : Staff) := c.wall.shade • f.muteInv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def copy (g : ℝ → R3 → E) (t : ℝ) (z : World) := g t z.1

lemma bare [CompleteSpace E] {g : ℝ → R3 → E} (hg : Strong p k g b) :
    Bare (rack p) k (copy g) b := by
  have hs : Good (copy g) := hg.good.comp (.of_contDiff contDiff_fst)
  refine ⟨hs, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ => (wave_zero_iff _).mpr (fun _ _ => rfl), fun t _ => hg.sharp t,
    fun t => ⟨hg.nonneg, hs.smooth t, fun l _ β _ => ?_⟩⟩
  cases l with
  | nil =>
    simpa using (show EOn p k (slice (copy g t) β) univ b from hg.sharp t)
  | cons i l =>
    have e (u : World → E) : gdir ((rack p).gen i) u = 0 := funext fun _ => map_zero _
    rw [gdirs_cons, e]
    exact HolderJetOn.zero.weaken (mul_nonneg (by positivity) hg.nonneg)

open Metric

variable [p.Ready] (h : Task f c k s s' a)
include h

open Staff.Primed in
lemma frame :
    Bare (rack p) 360 (copy (veil c f)) (p.a 884) :=
  bare ((((h.inverseWork (quiet_view f)).strong h.shade).order (by decide)).weaken (by spend []))

open Staff.Primed in
lemma cell (i j) :
    Mask (rack p) 359 (cells (copy (veil c f)) i j) (p.a 884) := by
  refine ⟨(frame h).map (mentryCLM ℝ i j) (fun _ => norm_mentry_le ..),
    fun l t β => cell_dx (frame h).good ?_ i j⟩
  have d := (((h.inverseWork (quiet_view f)).grad h.shade).order
    (show 359 ≤ 399 by decide)).sharp t
  exact (d.clm_apply (.const (unitVec l))).weaken (by rw [norm_unitVec]; spend [])

omit [p.Ready] in
lemma inside {x} (hx : ‖x‖ ≤ 1.69 * c.wall.D) (t) :
    veil c f t =ᶠ[𝓝 x] f.muteInv t := by
  have hh : ‖x‖ < 1.75 * c.wall.D := by linarith [h.radius]
  filter_upwards [Wall.shutter_around h.rad (by norm_num : (1.75 : ℝ) < 1.76) t hh] with y hy
  change c.wall.shutter _ _ t y • f.muteInv t y = _
  rw [hy]; exact one_smul ..

section

open Staff.Primed in
lemma frozen {x} (hx : ‖x‖ ≤ 1.69 * c.wall.D) :
    ∃ d : Bath p, (∀ t, d.c t = (p.a 889.5)⁻¹) ∧
      ∀ t, d.A t = square (copy (veil c f)) t (x, 0) := by
  refine ⟨⟨_, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · intro t; spend []
  · intro t; spend []
  · intro t; spend []
  · intro t
    exact (square_bound (p := p)
      (((frame h).sharp t 0).norm_le (mem_univ x) |>.trans (by spend []))).trans
      (by spend [])
  · intro t
    let A := f.o.F₀ t x
    have hi : copy (veil c f) t (x, 0) * A = 1 := by
      change veil c f t x * A = _
      rw [(inside h hx t).self_of_nhds]
      change A.inverse * A = _
      exact mat_inverse_mul ((h.woven.muted.moves 0).det_pos t x).ne'
    refine scalar_le_psd (psd_mul_transp _) (square_low hi ?_)
    have hw : x ∈ c.work :=
      mem_closedBall_zero_iff.mpr (hx.trans (by gcongr; exact h.rad.le; norm_num))
    exact (h.frameJet (quiet_view f) t x hw).norm_le.trans (by spend [])
  · exact fun _ _ => continuousWithinAt_const
  · exact square_right (frame h).good _

open Grid

def width (p : CostBounds) := (p.a 891.9)⁻¹
def near (p : CostBounds) : Close := fun z w => ‖w.1 - z.1‖ ≤ width p

variable {x : R3} {μ χ : Screen}

omit h [p.Ready] in
lemma support (tile : Tile (rack p) (near p) (p.a 893) μ χ)
    (hit : χ (x, 0) = 1) :
    Lives χ (closedBall x (width p)) ∧ Lives μ (closedBall x (width p)) := by
  have ne : χ (x, 0) ≠ 0 := by rw [hit]; exact one_ne_zero
  have l : Lives χ (closedBall x (width p)) := fun y hy β =>
    by_contra fun hh => hy (by
      rw [mem_closedBall, dist_eq_norm_sub]
      exact tile.close (z := (x, 0)) (w := (y, β)) ne hh)
  exact ⟨l, fun y hy β => by_contra fun hh => one_ne_zero ((tile.over hh).symm.trans (l y hy β))⟩

lemma box (tile : Tile (rack p) (near p) (p.a 893) μ χ)
    (hx : ‖x‖ ≤ 1.69 * c.wall.D) (hit : χ (x, 0) = 1) :
    ∃ d, Box d (rack p) ∅ k (copy (veil c f)) μ χ := by
  have hk := h.low
  obtain ⟨d, dc, da⟩ := frozen h hx
  refine ⟨d, ⟨⟨fun _ _ _ he => False.elim he⟩, hk,
    ((frame h).order (by omega)).bare (fun _ => by spend []),
    ?_, (tile.mask.order (by omega)).weaken (by spend []),
    (tile.outer.order (by omega)).weaken (by spend []),
    ⟨_, isCompact_closedBall .., (support tile hit).1⟩,
    fun _ => tile.over, ?_⟩⟩
  · intro i j _
    exact (((cell h i j).order (by omega)).weaken (by spend [])).mild
  · rintro i j _ _ t ⟨y, β⟩
    rw [Bath.glass, da, square_entry, dc, abs_mul]
    by_cases hy : χ (y, β) = 0
    · rw [hy, abs_zero, zero_mul]; spend []
    have hw := tile.close (z := (x, 0)) (by rw [hit]; exact one_ne_zero) hy
    change ‖y - x‖ ≤ (p.a 891.9)⁻¹ at hw
    have g : Mask (rack p) 359 (gram (copy (veil c f)) i j) (p.a 885) :=
      (Mask.triple (fun l => (cell h i l).mul (cell h j l))).weaken (by spend [])
    exact (mul_le_of_le_one_left (abs_nonneg _) (tile.le _)).trans
      ((g.mild.lip g.bare.good t 0 x y).trans (by spend [hw]))

end

open Grid
variable {x : R3} {μ χ : Screen}

omit [p.Ready] in
lemma back (x y) : ‖c.h x - c.h y‖ ≤ p.a 880 * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.ok.h.differentiable (by simp) z) (fun _ hz => h.ok.dh.norm_le hz)
    trivial trivial

lemma clearance {z} (hz : z ∈ s'.core c) :
    closedBall (c.e z) (width p) ⊆ c.e '' s.core c := by
  have hc : s.core c ⊆ c.C 1000 :=
    h.ok.C.mono (by linarith [h.lo.1])
  have hz' : z ∈ c.C 1000 := hc (Slot.core_anti h.ok.toFlatOk h.le hz)
  have mem {y} (hy : y ∈ closedBall (c.e z) (width p)) : c.h y ∈ s.core c := by
    have hm := h.ok.C.margin h.hi.core_level hz
    have gap : 100 - s'.loss + p.tick ≤ 100 - s.loss := by
      linarith [show p.tick ≤ s'.loss - s.loss by spend [h.diff]]
    apply h.ok.C.mono gap
    apply hm
    rw [mem_closedBall, dist_eq_norm_sub] at *
    have k := back h y (c.e z)
    rw [h.ok.left hz'] at k
    unfold width at hy
    exact k.trans (by spend [hy])
  intro x hx
  refine ⟨_, mem hx, h.ok.right ?_⟩
  intro hz0
  have ctr : c.e z ∈ closedBall (c.e z) (width p) :=
    mem_closedBall_self (by unfold width; spend [])
  obtain ⟨y, hy, e⟩ := (convex_closedBall ..).isPreconnected.intermediate_value hx ctr
    h.ok.edge.continuous.continuousOn
    (show 1 / 2 ∈ _ by rw [h.ok.one hz', hz0]; constructor <;> norm_num)
  have eq := h.ok.one (hc (mem hy))
  rw [h.ok.right (show c.edge y ≠ 0 by rw [e]; norm_num), e] at eq
  norm_num at eq

def PatchOK (_h : Task f c k s s' a) (x : R3) :=
  closedBall x (width p) ⊆ closedBall 0 (Wall.rim s'.loss * c.wall.D) ∧
  ∀ z ∈ s'.core c, c.e z ∉ closedBall x (width p)

omit [p.Ready] in
lemma patch_inside (ok : PatchOK h x) {y} (hy : y ∈ closedBall x (width p)) :
    ‖y‖ ≤ 1.69 * c.wall.D :=
  (mem_closedBall_zero_iff.mp (ok.1 hy)).trans
    (mul_le_mul_of_nonneg_right (Wall.rim_le h.hi.2) h.rad.le)

def show0 (v : Gas) (t : ℝ) := slice (v t) 0

omit [p.Ready] in
lemma recover (ok : PatchOK h x) {B Q : ℝ → ℝ} {v ℓ}
    (g : Gauge (rack p) 0 ℓ v B Q) (w : Within (closedBall x (width p)) v)
    (hb : ∀ t, B t ≤ b) :
    Ball c ℓ s' (show0 v) b ∧ c.wall.In s'.loss (show0 v) := by
  refine ⟨.ext ⟨g.good.comp (.of_contDiff (contDiff_id.prodMk contDiff_const)),
    fun t => (g.sharp t 0).weaken (hb t)⟩ ?_, ?_⟩
  · intro z hz
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (ok.2 z hz)]
      with y hy t using w t y hy 0
  · exact fun t y hy => w t y (fun hm => hy.not_ge
      (mem_closedBall_zero_iff.mp (ok.1 hm))) 0

omit [p.Ready] in
lemma match_op (ok : PatchOK h x) {v}
    (w : Within (closedBall x (width p)) v) (t y) :
    f.chill p (show0 v) t y = lap p (copy (veil c f)) v t (y, 0) := by
  change p.ν • frameLap (f.muteInv t) (show0 v t) y =
    p.ν • frameLap (veil c f t) (show0 v t) y
  by_cases hy : y ∈ closedBall x (width p)
  · rw [lap_congr (inside h (patch_inside h ok hy) t) .rfl]
  · have e : show0 v t =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz using w t z hz 0
    rw [lap_gone e, lap_gone e]

lemma mid_bound : mid p s ≤ 1.69 :=
  (sub_nonneg.mp (by spend [h.room])).trans (Wall.rim_le h.hi.2)

lemma grid : Cover (rack p) {z | ‖z.1‖ ≤ mid p s * c.wall.D} (near p) (p.a 893) := by
  let r (i : Fin 3) : Close := fun z w => |w.1 i - z.1 i| ≤ 4 / p.a 892
  refine (Cover.all (r := r) (by simp) ?_).mono le_rfl ?_
  · intro i
    refine (Cover.space (j := i) (M := p.a 892) ⟨by spend [], le_rfl⟩ ?_ 0 ?_).mono
      (by spend []) (fun _ _ => id)
    · simp [rack]
      spend []
    · intro z hz
      rw [sub_zero]
      exact (PiLp.norm_apply_le z.1 i).trans ((show ‖z.1‖ ≤ _ from hz).trans
        ((mul_le_mul_of_nonneg_right (mid_bound h) h.rad.le).trans
          (by change 1.69 * c.radius ≤ _; spend [h.ok.radius.1, h.ok.radius.2])))
  · intro z w hh
    apply (norm_le_sum_coord (w.1 - z.1)).trans
    exact (Finset.sum_le_sum (fun i _ => show ‖(w.1 - z.1) i‖ ≤ _ from hh i)).trans
      (by simp; unfold width; spend [])

variable {g : Log}

lemma patch_hit (wg : c.wall.Kept (mid p s) g)
    (hv : ∀ t z, z ∈ s.core c → g t (c.e z) = 0) {t}
    (hx : g t x ≠ 0) : PatchOK h x := by
  constructor
  · intro y hy
    rw [mem_closedBall, dist_eq_norm_sub] at hy
    have m := le_of_not_gt (fun hh => hx (wg t x hh))
    have d : width p ≤ (Wall.rim s'.loss - mid p s) * c.wall.D := by
      unfold width; spend [h.room, h.radius]
    rw [sub_mul] at d
    rw [mem_closedBall_zero_iff]
    linarith [norm_sub_norm_le y x]
  · intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := clearance h hz (mem_closedBall'.mpr hz')
    exact hx (hv t y hy)

variable [Moments p]

lemma one_tile (tile : Tile (rack p) (near p) (p.a 893) μ χ) (hb : 0 ≤ b)
    (hg : Strong p k g (p.a 872 * b)) (wg : c.wall.Kept (mid p s) g)
    (hv : ∀ t z, z ∈ s.core c → g t (c.e z) = 0) :
    Melt h (fun t x => μ (x, 0) • g t x) (b / p.a 896) := by
  by_cases zero : ∀ t x, μ (x, 0) • g t x = 0
  · exact (Melt.zero.congr zero).weaken (by spend [hb])
  push Not at zero
  obtain ⟨t, x, hn⟩ := zero
  rw [smul_ne_zero_iff] at hn
  have ok := patch_hit h wg hv hn.2
  have hit := tile.over hn.1
  obtain ⟨d, H⟩ := box h tile
    (patch_inside h ok (mem_closedBall_self (by unfold width; spend []))) hit
  have hc : CompactX (copy g) :=
    ⟨_, isCompact_closedBall .., fun t' y hy β => wg t' y
      (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hy))⟩
  obtain ⟨u, e, hu, he, wu, we, ht⟩ :=
    H.solve h.span isClosed_closedBall (support tile hit).2 (bare hg) hc
      monotone_const monotone_const (fun _ => by spend [hb])
  obtain ⟨u1, u2⟩ := recover h ok hu wu (b := p.a 897 * (b / p.a 896))
    (fun _ => by spend [hb])
  obtain ⟨e1, e2⟩ := recover h ok he we (b := (b / p.a 896) / p.a 897)
    (fun _ => by spend [hb])
  refine ⟨_, _, u1, e1, u2, e2, fun y => (ht (y, 0)).cong fun t => ?_⟩
  rw [match_op h ok wu]; rfl

theorem answer : EdgeCase h := by
  intro g b hg wg hv
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_right hg.nonneg (by spend [])
  obtain ⟨ι, inst, μ, χ, hcard, tile, sum⟩ := grid h
  refine ((Melt.sum (I := Finset.univ) (fun i _ => one_tile h (tile i) hb hg wg hv)).congr
    ?_).weaken ?_
  · intro t x
    rw [← Finset.sum_smul]
    by_cases hx : ‖x‖ ≤ mid p s * c.wall.D
    · rw [sum (x, 0) hx, one_smul]
    · simp [wg t x (not_le.mp hx)]
  · rw [Finset.card_univ]
    spend [hb, hcard, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

end Edge
end PressureFeedback.ChamberPackets.Furnace

end

end OAI.MathematicalPhysics.NavierStokes
