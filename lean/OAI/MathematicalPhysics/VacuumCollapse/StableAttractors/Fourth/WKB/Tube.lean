module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.PhaseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Foot

-- internal

/-!
# Tube geometry in short ray coordinates

For lot `l` we have fixed seam and fixed seam momentum. In the spatial
interior (`Core`) we use ray coordinates (label, time), label = foot of the
phase construction. This is a bijection:
`Core` points correspond to `Near` labels × times in slab (identifying
eventually equal points). The tube picks out labels in `l.D`.

Ray coordinates and inverse are smooth with drift estimates (one free
derivative); domain geometry uses short-flow control, the estimates also
use high band hypotheses.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB

set_option autoImplicit false

open scoped Accelerate

/-- Coordinate map (label, time). -/
@[expose] def Lot.coords (l : Lot) (x : X 4) : X 3 × ℝ :=
  (Seam.foot l.b.g l.s (x, l.p), x 0)

/-- Inverse coordinate map. -/
@[expose] def Lot.event (l : Lot) (z : X 3 × ℝ) : X 4 :=
  Seam.endpt l.b.g l.s (z.1, l.p) z.2

namespace Good
open scoped Dominance Est Price VPrice
variable {R K : Scale} {l : ℋ Lot} {σ : ℝ} (h : Good R K l σ)
include h

open Filter Topology

theorem p_ne : Ev (l.p ≠ 0) := /-impl-/
  h.mag.lo.ne_zero

theorem p_mag : K.Mag 0 l.p := /-impl-/
  (Scale.Lift.of_le h.r_le_k).mag h.mag

theorem open_all : Ev (IsOpen l.all) := /-impl-/ by
  evt [h.opened] with ho
  exact ho.preimage (continuous_apply 0)

-- begin internal

private theorem near {y : ℋ (X 3)} (hy : Ev (y ∈ l.D)) : Seam.Near l.b y := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  evt [h.inside, hy] with hi hy
  have := Metric.mem_closedBall.mp (hi hy)
  price only [this]

-- end internal

theorem tube_dist :
    Ev (∀ x ∈ l.tube, dist (X.tail x) l.b.x < l.b.r / 2) := /-impl-/ by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨ht, he⟩ := Ev.and_iff.mp hx
  obtain ⟨y, hy, e⟩ := Ev.exists_and.mp he
  have hd := h.dur_tiny h.seam ht (show (0 : ℝ) < 1 / 4 by norm_num)
    (h.flow_move h.seam ht (z := (y, l.p)) (h.near hy) h.p_ne).1
  evt [hd, hy, e, h.inside] with hd hy e hi
  rw [← e, Seam.endpt, Ray.event, X.tail_cons]
  vprice only [hi hy, hd]

theorem core_tube {x : ℋ (X 4)} (hx : Ev (x ∈ l.tube)) : Seam.Core l.b x := /-impl-/ by
  refine ⟨hx.mono (fun h => h.1), 1 / 2, by norm_num, ?_⟩
  evt [hx, h.tube_dist] with hx h
  price only [h x hx]

theorem seam_tube :
    Ev (∀ y, X.cons l.s y ∈ l.tube ↔ y ∈ l.D) := /-impl-/ by
  evt [h.seam] with hs
  intro y
  simp only [Lot.tube, Lot.all, hs, Seam.endpt, Ray.flow_self, Ray.event,
    Set.mem_ofPred_eq, X.cons_zero, true_and]
  constructor
  · rintro ⟨z, hz, e⟩
    have he : z = y := congrArg X.tail e
    exact he ▸ hz
  · exact fun hy => ⟨y, hy, rfl⟩

section
variable {x : ℋ (X 4)} (hx : Seam.Core l.b x)
include hx

theorem valid : Ev (Seam.Valid l.b.g l.s l.p x) := /-impl-/
  h.toShort.valid h.seam hx h.p_ne

theorem coords : Ev (CAt ⊤ l.coords x) ∧
    K.g.Drift ⊤ l.coords x (fun _ => K.val ^ σ) (K.val ^ (-σ)) := /-impl-/ by
  constructor
  · evt [h.valid hx] with hv
    have hf := hv.smooth_foot
    unfold Lot.coords; est
  · have hi : Seam.Slides K ⊤ σ (fun v => v) x := Seam.slides_id
    have hd := (h.hi_reg.fixed h.seam h.p_mag hx).1.prodMk (hi.apply 0)
    simp only [Seam.pitch, max_eq_left h.nonneg] at hd
    exact hd.mono (by dominance only)

theorem event_coords : Ev (l.event (l.coords x) = x) := /-impl-/
  (h.valid hx).mono fun h => h.event

theorem coords_near : Seam.Near l.b (l.coords x).1 := /-impl-/
  h.foot_near h.seam hx h.p_ne

theorem coords_tube : Ev (x ∈ l.tube ↔ (l.coords x).1 ∈ l.D) := /-impl-/ by
  rw [Ev.iff_iff]
  constructor
  · intro htube
    obtain ⟨y, hy, e⟩ := Ev.exists_and.mp (Ev.and_iff.mp htube).2
    evt [hy, e, h.foot_endpt h.seam hx.1 (z := (y, l.p)) (h.near hy) h.p_ne] with hy e he
    rw [e] at he
    exact (show (l.coords x).1 = y from he).symm ▸ hy
  · intro hd
    evt [hd, h.event_coords hx, hx.1] with hd he ht
    exact ⟨ht, _, hd, he⟩

theorem tame_cov : K.Tame x σ 0 (cov l.φ) := /-impl-/ by
  constructor
  · evt [h.valid hx] with hv
    have hd : CAt ⊤ l.φ x := hv.smooth
    unfold cov; est
  · have hc := (h.hi_reg.fixed h.seam h.p_mag hx).2.1
    simpa only [Seam.pitch, max_eq_left h.nonneg, Real.rpow_zero] using! hc.sym

theorem tame_hess (i j : Fin 4) : K.Tame x σ 0 (pds [i, j] l.φ) := /-impl-/ by
  constructor
  · evt [h.valid hx] with hv
    exact hv.smooth.pds _ le_top
  · have hc := (h.hi_reg.fixed h.seam h.p_mag hx).2.1
    have hd := (hc.slides.apply j).pd i (le_top (a := ⊤+1))
    simp only [Seam.pitch, max_eq_left h.nonneg] at hd
    exact hd.mono (by dominance only)

theorem bd_cov : R.Bd 0 (cov l.φ x) := /-impl-/
  Scale.Bd.zero_iff.mpr ((h.lo_reg (Ev.all le_rfl)).fixed h.seam h.mag hx).2.1.val

theorem bd_hess (i j : Fin 4) : R.Bd 0 (pds [i, j] l.φ x) := /-impl-/ by
  have hc := ((h.lo_reg (Ev.all le_rfl)).fixed h.seam h.mag hx).2.1
  rw [Scale.Bd.zero_iff]
  simpa [Seam.pitch] using! (hc.slides.apply j).p1 le_rfl i

end

section
variable {y : ℋ (X 3)} {t : ℋ ℝ} (hy : Seam.Near l.b y) (ht : Ev (t ∈ l.b.I))
include hy ht

theorem event : Ev (CAt ⊤ l.event (y, t)) ∧
    K.g.Drift ⊤ l.event (y, t) (fun _ => K.val ^ σ) (K.val ^ (-σ)) := /-impl-/ by
  let f : ℋ (X 3 × ℝ → Seam.Args) := fun v => (l.s, v.2, v.1, l.p)
  constructor
  · have hd : Ev (CAt ⊤ l.b.flow (f (y, t))) :=
      h.flow_smooth h.seam ht (z := (y, l.p)) hy h.p_ne
    evt [hd]
    have hf : CAt ⊤ f (y, t) := by unfold f; est
    change CAt ⊤ (fun v => X.cons v.2 (l.b.flow (f v)).1) (y, t)
    est
  · have hi : Seam.Slides K ⊤ σ (fun v => v) (y, t) := Seam.slides_id
    have hf : Seam.Slides K ⊤ σ f (y, t) :=
      (Gauge.Drift.const l.s).prodMk (hi.snd.prodMk (hi.fst.prodMk (.const l.p)))
    have hg := Seam.chain hf (h.hi_reg.flow ⟨h.seam, ht, hy, h.p_mag⟩)
    have hd := (hi.snd.prodMk hg.fst).clm
      (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
    simp only [Seam.pitch, max_eq_left h.nonneg] at hd
    exact hd.mono (by dominance only)

theorem core_event : Seam.Core l.b (l.event (y, t)) := /-impl-/
  h.endpt_core h.seam ht (z := (y, l.p)) hy h.p_ne

theorem coords_event : Ev (l.coords (l.event (y, t)) = (y, t)) := /-impl-/ by
  evt [h.foot_endpt h.seam ht (z := (y, l.p)) hy h.p_ne] with e
  exact Prod.ext e rfl

theorem event_tube : Ev (l.event (y, t) ∈ l.tube ↔ y ∈ l.D) := /-impl-/ by
  evt [h.coords_tube (h.core_event hy ht), h.coords_event hy ht] with e he
  rwa [he] at e

end

/-- Off tube in `l.all` is open; uses compactness of the label set. -/
theorem open_diff : Ev (IsOpen (l.all \ l.tube)) := /-impl-/ by
  have hd : Ev (∀ y ∈ l.D, ∀ t ∈ l.b.I, ContinuousAt l.event (y, t)) := by
    refine Ev.forall_imp.mpr fun y hy => Ev.forall_imp.mpr fun t ht => ?_
    exact (h.event (h.near hy) ht).1.mono fun h => h.continuousAt
  evt [hd, h.open_all, h.compact] with hd ho hc
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hne⟩
  have e : ∀ᶠ z in 𝓝 x, ∀ y ∈ l.D, l.event (y, z 0) ≠ z := by
    apply hc.eventually_forall_of_forall_eventually
    intro y hy
    have hr : ContinuousAt (fun q : X 4 × X 3 => l.event (q.2, q.1 0)) (x, y) :=
      (hd y hy _ hx).comp (f := fun q : X 4 × X 3 => (q.2, q.1 0)) (x := (x, y)) (by fun_prop)
    exact (hr.ne_iff_eventually_ne continuousAt_fst).mp fun e => hne ⟨hx, y, hy, e⟩
  filter_upwards [e, ho.mem_nhds hx] with z hz hm
  refine ⟨hm, ?_⟩
  rintro ⟨_, y, hy, e⟩
  exact hz y hy e

end Good

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB
