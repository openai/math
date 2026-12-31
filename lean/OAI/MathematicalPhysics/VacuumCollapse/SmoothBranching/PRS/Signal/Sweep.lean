module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooting.PathWaySpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Limiting sweeps

Supplying the optical geometry for `Stage`. We use two limiting pictures:
a course around the receiver (recentered in time), and a flat scale limit. In
either case the back sweep at the receiver vertex should be clear of caustics,
uncontaminated by the source endpoints, transverse to the source ray, and exiting
within the scope of local analysis at a terminal zone (near the chamber rim for the
first case; simply in the past in the second).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Stab.Port Ultra Filter Set MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Stab.Port.Control (Desk)
open Geometry (Lens)

def desk : V 3 ≃L[ℝ] Desk := (txCLE 2).symm

lemma desk_apply (z : V 3) : desk z = (z 0, sp z) := rfl
lemma desk_symm (l : Desk) : desk.symm l = tx l.1 l.2 := rfl

/-- The ray fan, tagged by spatial covector in addition to position. -/
def sweep (g : Met) (a : Node) (y : V 4) : Sky := sky g a (desk (sp y)) (y 0)

lemma sweep_fst (g : Met) (a : Node) (y : V 4) :
    (sweep g a y).1 = Shooting.map g a y := rfl

/-- Time, vertex phase, and ray-time data. -/
def shoot (g : Met) (a : Node) (y : V 4) : ℝ × Phase × ℝ :=
  let u : Sky := a.spot g (desk (sp y))
  (u.t, u.phase, y 0)

def momentum (g : Met) (a : Node) := (a.spot g 0).2

lemma spot_zero (g : Met) (a : Node) : a.spot g 0 = (a.event, momentum g a) := by
  simp [momentum, Node.spot]

lemma shoot_axis (g : Met) (a : Node) (t : ℝ) :
    shoot g a (axis t) = (a.time, (sp a.event, momentum g a), t) := by
  simp [axis, shoot, spot_zero]
  exact ⟨rfl, rfl⟩

lemma sweep_axis (g : Met) (a : Node) (t : ℝ) :
    sweep g a (axis t) = Sky.ofPhase t (ray g a.time (sp a.event, momentum g a) t) := by
  simp [sweep, sky, axis, spot_zero]
  rfl

lemma map_vertex (g : Met) (a : Node) :
    Shooting.map g a (axis a.time) = a.event := by
  rw [← sweep_fst, sweep_axis, ray_self]; exact tx_sp _

def ClearRay (g : Met) (a : Node) (y : V 4) : Prop :=
  let r := shoot g a y
  Shooting.Live g a (desk (sp y)) ∧ Lives g r.1 r.2.1 r.2.2

def Focus (g : Met) (a : Node) (y : V 4) : Prop :=
  let r := shoot g a y
  ClearRay g a y ∧ Lens g r.1 r.2.1 r.2.2

section
open SmoothBranching.Extensions

open Stab.Laser.Ray (Label)

private lemma pack (y : V 4) : Label.pack (desk (sp y)) (y 0) = y := by simp [Label.pack, desk_apply]

variable [Shooting.API] {g : Met} {a : Node} {y : V 4}

lemma ClearRay.contact (h : ClearRay g a y) (v : V 4) :
    wav (g (Shooting.map g a y)) (sweep g a y).2 ⬝ᵥ fderiv ℝ (Shooting.map g a) y v = sp v 0 := by
  have := Shooting.API.map_contact (t := y 0) h.1 h.2 v
  rw [pack] at this
  exact this

lemma ClearRay.diff (h : ClearRay g a y) : DifferentiableAt ℝ (Shooting.map g a) y := by
  by_contra hc
  simpa [fderiv_zero_of_not_differentiableAt hc] using h.contact (tx 0 (tx 1 0))

lemma ClearRay.step (h : ClearRay g a y) :
    fderiv ℝ (Shooting.map g a) y (axis 1) =
      tang (g (Shooting.map g a y)) (sweep g a y).2 := by
  have hd := (hasDerivAt_id' (y 0)).tx (hasDerivAt_const (y 0) (sp y))
  have he : HasFDerivAt (Shooting.map g a) (fderiv ℝ (Shooting.map g a) y) (tx (y 0) (sp y)) := by
    rw [tx_sp]; exact h.diff.hasFDerivAt
  refine (he.comp_hasDerivAt _ hd).unique ?_
  simp only [Function.comp_def, ← sweep_fst, sweep, tx_zero, sp_tx]
  exact h.2.base_deriv

lemma Focus.det (h : Focus g a y) : (jacmat (Shooting.map g a) y).det ≠ 0 := by
  have := Shooting.API.lens (t := y 0) h.1.1 h.1.2 h.2
  rw [pack] at this
  exact this

lemma Focus.lit (h : Focus g a y) :
    Lit (g (Shooting.map g a y)) (sweep g a y).2 (fderiv ℝ (Shooting.map g a) y) :=
  ⟨h.1.2.finish.1.sliced, h.1.2.finish.2,
    invertible_iff_det.mpr (det_jacmat .. ▸ h.det), h.1.step, h.1.contact⟩

omit [Shooting.API] in
lemma Focus.near [LensAPI] (h : Focus g a y) (hl : ∀ᶠ l in 𝓝 (desk (sp y)), Shooting.Live g a l) :
    ∀ᶠ z in 𝓝 y, Focus g a z := by
  have hd := (desk.continuous.comp continuous_sp).continuousAt (x := y)
  have hs := h.1.1.diff.continuousAt.comp (f := ⇑desk ∘ sp) hd
  have ht : ContinuousAt (shoot g a) y :=
    ((continuous_apply 0).continuousAt.comp hs.fst).prodMk ((hs.fst.sp.prodMk hs.snd).prodMk
      (continuous_apply _).continuousAt)
  exact ((hd.eventually hl).and (ht.eventually h.1.2.eventually)).and
    (ht.eventually (h.1.2.eventually_lens h.2))

omit [Shooting.API] in
lemma focus_axis {t : ℝ} (h : Shooting.Live g a 0)
    (ht : Lives g a.time (sp a.event, momentum g a) t)
    (hl : Lens g a.time (sp a.event, momentum g a) t) :
    Focus g a (axis t) := by
  simp only [Focus, ClearRay, shoot_axis]
  exact ⟨⟨by simpa [axis], ht⟩, hl⟩

end

/-- Sky location from the vertex with spatial momentum `p`. -/
def go (g : Met) (z : V 4) (p : V 3) (t : ℝ) := Sky.atTime g (z, p) t

lemma sweep_go (g : Met) (a : Node) (t : ℝ) :
    sweep g a (axis t) = go g a.event (momentum g a) t := sweep_axis ..

def pace (g : Met) (u : Sky) := tang (g u.1) u.2

/-- Model of the sender on the slab. Momentum magnitude is irrelevant. -/
structure Trace where
  lo : ℝ
  hi : ℝ
  sky : ℝ → Sky

/-- Exit sweeps with transverse incidence. -/
structure Sweep (g : Met) (Ω terminal : Set (V 4)) (b : Node) (e : V 3 → ℝ) (w : Trace) : Prop where
  live : ∀ᶠ l in 𝓝 (0 : Desk), Shooting.Live g b l
  exits (p) : p ≠ 0 → Shard.Exits g Ω terminal b.event p (e p)
  lens (p) : p ≠ 0 → ∀ t ∈ Ico (e p) b.time, Lens g b.time (sp b.event, p) t
  meetings (p) : p ≠ 0 → ∀ t ∈ Icc (e p) b.time, t ∈ Icc w.lo w.hi →
    let v := go g b.event p t
    (w.sky t).1 = v.1 →
      t ∈ Ioo w.lo w.hi ∧ (w.sky t).2 ≠ 0 ∧ pace g v ≠ pace g (w.sky t)

section
variable {l u x : ℝ} {l' u' x' : Hy ℝ}

lemma limit_Icc (hl : Near (𝓝 l) l') (hu : Near (𝓝 u) u')
    (hx : Near (𝓝 x) x') (he : Ev (x' ∈ Icc l' u')) :
    x ∈ Icc l u :=
  ⟨hl.le hx (he.mono fun h ↦ h.1), hx.le hu (he.mono fun h ↦ h.2)⟩

lemma near_Ioo (hl : Near (𝓝 l) l') (hu : Near (𝓝 u) u')
    (hx : Near (𝓝 x) x') (he : x ∈ Ioo l u) :
    Ev (x' ∈ Ioo l' u') :=
  (hl.ev_lt hx he.1).and (hx.ev_lt hu he.2)
end

namespace Stage

variable (s : Stage)

structure Follows (w : Trace) : Prop where
  lo (θ : Hy Dial) : Near (𝓝 0) θ → Near (𝓝 w.lo) (s.lo θ)
  hi (θ : Hy Dial) : Near (𝓝 0) θ → Near (𝓝 w.hi) (s.hi θ)
  time : Cloud 0 (fun θ ↦ ∀ r ∈ Icc (s.lo θ) (s.hi θ), s.path θ r 0 = r)
  limit (θ : Hy Dial) : Near (𝓝 0) θ → ∀ t ∈ Icc w.lo w.hi, ∀ r : Hy ℝ, Near (𝓝 t) r →
    Near (𝓝 (w.sky t).1) (s.path θ r) ∧
    Near (𝓝 (pace s.g (w.sky t))) (deriv (s.path θ) r)

structure See (b : Node) (exit : V 3 → ℝ) (w : Trace) : Prop where
  map : (s.f₀ 0).x = Shooting.map s.g b
  stop : s.stop = b.time
  momentum : s.q = momentum s.g b
  end_time : s.e = exit s.q
  follows : s.Follows w
  sweep : Sweep s.g s.Ω s.terminal b exit w

namespace See

variable {s} {b : Node} {exit : V 3 → ℝ} {w : Trace} (h : s.See b exit w)
include h

lemma vertex_eq : s.place s.stop = b.event := by rw [place, h.map, h.stop, map_vertex]

lemma place_eq (t : ℝ) : s.place t = (go s.g b.event s.q t).1 := by
  rw [place, h.map, h.momentum, ← sweep_go]; rfl

private lemma meet {θ : Hy Dial} (hθ : Near (𝓝 0) θ) {r : Hy ℝ}
    (hr : Ev (r ∈ Icc (s.lo θ) (s.hi θ))) {z : V 4} {t : ℝ}
    (ht : Near (𝓝 z) (s.path θ r)) (hz : z 0 = t) :
    Near (𝓝 t) r ∧ t ∈ Icc w.lo w.hi ∧ (w.sky t).1 = z := by
  subst t
  have ht' : Near (𝓝 (z 0)) r :=
    (ht.apply 0).congr (hr.mp ((h.follows.time hθ).mono fun hi ↦ hi _))
  have hm := limit_Icc (h.follows.lo _ hθ) (h.follows.hi _ hθ) ht' hr
  exact ⟨ht', hm, (h.follows.limit _ hθ _ hm _ ht').1.unique ht⟩

lemma miss (t : ℝ)
    (hne : t ∈ Icc w.lo w.hi → (w.sky t).1 ≠ (Signal.sweep s.g b (axis t)).1) :
    s.Miss t := by
  intro θ hθ r hr ht
  obtain ⟨-, hm, he⟩ := h.meet hθ hr ht (s.place_time t)
  rw [place, h.map] at he
  exact hne hm he

private lemma lives {p : V 3} (hp : p ≠ 0) {t : ℝ} (ht : t ∈ Icc (exit p) b.time) :
    Lives s.g b.time (sp b.event, p) t := by
  obtain ⟨hlt, he, -⟩ := h.sweep.exits p hp
  refine he.lives.sub ?_
  rw [uIcc_of_ge hlt.le]; exact ht

private lemma transverse {p : V 3} (hp : p ≠ 0) :
    (s.scene b.event).Transverse p (exit p) := by
  intro t ht e θ hθ r hr hn
  let v := go s.g b.event p t
  have hz : Near (𝓝 v.1) (s.path θ r) := by
    rw [near_nhds_iff]; simp only [dist_eq_norm]; exact hn
  have hb : Near (𝓝 0) θ := by
    rw [near_nhds_iff]; simp only [dist_eq_norm]; exact hθ
  obtain ⟨hl, hm, he⟩ := h.meet hb hr hz (t := t) rfl
  obtain ⟨hs, hne, hnv⟩ := h.sweep.meetings p hp t ht hm he
  refine ⟨near_Ioo (h.follows.lo _ hb) (h.follows.hi _ hb) hl hs, ?_⟩
  let q := wav (s.g v.1) v.2
  change 1 ≲ q ⬝ᵥ deriv (s.path θ) r
  have hd := (h.follows.limit _ hb _ hm _ hl).2
  have hc : Continuous (fun x ↦ q ⬝ᵥ x) := by fun_prop
  have hp' := (h.lives hp ht).finish
  have hnv' : pace s.g v ≠ tang (s.g v.1) (w.sky t).2 := by rwa [← he]
  have ht' : 0 < q ⬝ᵥ pace s.g (w.sky t) := by
    unfold pace; rw [he]
    exact Coeff.transverse hp'.1.sliced hp'.2 hne hnv'
  by_contra hn
  exact ht'.ne (near_zero_iff.mpr hn |>.unique (hd.map hc.continuousAt))

lemma vertex : (s.scene (s.place s.stop)).FromVertex := by
  rw [h.vertex_eq]
  exact fun p hp ↦ ⟨_, h.sweep.exits p hp, h.transverse hp, h.sweep.lens p hp⟩

lemma ne : s.q ≠ 0 := h.momentum ▸ h.sweep.live.self_of_nhds.ne

lemma focus (t : ℝ) (ht : t ∈ Ico (exit s.q) s.stop) : Focus s.g b (axis t) := by
  rw [h.stop] at ht
  have ha := h.lives h.ne (Ico_subset_Icc_self ht)
  have hl := h.sweep.lens _ h.ne t ht
  rw [h.momentum] at ha hl
  exact focus_axis h.sweep.live.self_of_nhds ha hl

lemma rear [Shooting.API] [LensAPI] : s.Rear s.e s.q := by
  rw [h.end_time]
  constructor
  · rw [h.vertex_eq]; exact h.sweep.exits _ h.ne
  · rw [h.vertex_eq]; exact h.transverse h.ne
  · intro t _
    rw [h.place_eq, ray, h.vertex_eq, h.stop]; rfl
  · intro t ht
    have hl := (h.focus t ht).lit
    rw [sweep_go, ← h.momentum] at hl
    rw [ray, h.vertex_eq, h.stop, place, J, h.map]
    exact hl
  · intro t ht
    have hd := h.sweep.live
    have hn := (h.focus t ht).near (by simpa [axis])
    simp only [J, h.map]
    exact hn.mono fun _ hf ↦ ⟨_, hf.lit⟩

end See
end Stage

/-! ## The flat sweep for scale limits -/

def cylinder (ρ lo hi : ℝ) : Set (V 4) :=
  {x | rad (sp x) < ρ ∧ x 0 ∈ Ioo lo hi}

lemma cylinder_open (ρ lo hi : ℝ) : IsOpen (cylinder ρ lo hi) :=
  (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const).inter
    (isOpen_Ioo.preimage (continuous_apply _))

def TimeLike (G : Mat 4 4) (v : V 4) : Prop := 0 < v 0 ∧ bil G v v < 0

lemma TimeLike.smul {G : Mat 4 4} {v : V 4} {a : ℝ} (h : TimeLike G v) (ha : 0 < a) :
    TimeLike G (a • v) := by
  refine ⟨mul_pos ha h.1, ?_⟩
  rw [bil_smul_left, bil_smul_right]
  exact mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg ha h.2)

def flat (G : Mat 4 4) : Met := fun _ ↦ G

namespace Flat

variable {G : Mat 4 4}

lemma regular (h : Sliced G) (x) : Regular (flat G) x :=
  ⟨contDiffAt_const, .of_forall fun _ ↦ h⟩

lemma center (G : Mat 4 4) (a : Node) (t : ℝ) :
    a.center (flat G) t = a.event + t • sliceNormal G := by
  let f := fun t : ℝ ↦ a.event + t • sliceNormal G
  have hs : (Node.drift (flat G)).Sol f univ := by
    intro u _
    constructor
    · exact contDiffAt_const (x := (u, f u)) (c := sliceNormal G) (𝕜 := ℝ) (n := 1)
    · apply HasDerivAt.hasDerivWithinAt
      simpa only [one_smul] using! ((hasDerivAt_id' u).smul_const (sliceNormal G)).const_add a.event
  have hg : (Node.drift (flat G)).Good := odeC_good _
  rw [Node.center, show a.event = f 0 by simp [f]]
  simpa [f] using hg.eq_of_sol isPreconnected_univ hs (mem_univ 0) (mem_univ t)

private lemma solution (h : Sliced G) {e : Phase} (hp : e.2 ≠ 0) (s t : ℝ) :
    ray (flat G) s e t = (e.1 + (t - s) • Bichar.vel G e.2, e.2) := by
  refine (follows (c := fun u ↦ (e.1 + (u - s) • Bichar.vel G e.2, e.2)) ?_ (by simp)).2
  intro u _
  refine ⟨⟨regular h _, hp⟩, HasDerivAt.hasDerivWithinAt ?_⟩
  have hf (z : V 4) : force (flat G) z e.2 = 0 := by
    ext; simp [force, sp, grad, pd, flat]
  simp only [field, hf]
  simpa only [one_smul] using!
    ((((hasDerivAt_id' u).sub_const s).smul_const (Bichar.vel G e.2)).const_add e.1).prodMk
      (hasDerivAt_const _ e.2)

lemma line (h : Sliced G) (z : V 4) {p : V 3} (hp : p ≠ 0) (t : ℝ) :
    go (flat G) z p t = (z + (t-z 0) • tang G p, p) := by
  change Sky.ofPhase t (ray _ (z 0) (sp z, p) t) = _
  rw [solution h hp]
  refine Prod.ext (Fin.cases ?_ ?_ |> fun h ↦ funext h) rfl
  all_goals simp [Sky.ofPhase, tang, sp]

/-- Keep the frame choice and move the event. -/
def move (a : Node) (z : V 4) : Node := (z, a.2)

variable {g : Met} {a : Node}

lemma valid (h : a.Valid g) (z : V 4) : (move a z).Valid (flat (g a.event)) :=
  ⟨h.1, h.2⟩

lemma spot (g : Met) (a : Node) (z : V 4) (u : ℝ) (p : V 2) :
    (move a z).spot (flat (g a.event)) (u, p) =
      (z + u • sliceNormal (g a.event), (a.spot g (0, p)).2) := by
  simp only [Node.spot, center, Node.momentum, Node.mat, Node.center_zero]
  rfl

lemma momentum_move (g : Met) (a : Node) (z : V 4) :
    momentum (flat (g a.event)) (move a z) = momentum g a :=
  have h := congrArg Prod.snd (spot g a z 0 0)
  h

private lemma spot_ne [Node.Theory] (h : Sliced G) (hv : a.Valid (flat G)) (l : Desk) :
    (a.spot (flat G) l).2 ≠ 0 := by
  have hg : a.Good (flat G) := ⟨hv, .of_forall fun _ ↦ ⟨contDiffAt_const, h⟩⟩
  have hi : IsUnit ((a.mat (flat G) l.1)⁻¹)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_nonsing_inv, isUnit_iff_ne_zero]
    rw [Ring.inverse_eq_inv]
    exact inv_ne_zero hg.origin.mat_det
  have hd : skyDir l.2 ≠ 0 := by
    intro he
    have he' := skyDrop_skyDir l.2
    rw [he] at he'
    change 0 = _ at he'
    rw [← he'] at he
    have := congrFun he 2
    simp [skyDir] at this
  simpa [Node.spot, Node.momentum] using (Matrix.mulVec_injective_of_isUnit hi).ne hd

lemma fan [Node.Theory] (h : Sliced (g a.event)) (hv : a.Valid g) (z : V 4) (y : V 4) :
    let x := z + sp y 0 • sliceNormal (g a.event)
    Shooting.map (flat (g a.event)) (move a z) y =
      x + (y 0 - x 0) • tang (g a.event) (a.spot g (0, sp (sp y))).2 := by
  let v := (move a z).spot (flat (g a.event)) (sp y 0, sp (sp y))
  change (go (flat (g a.event)) v.1 v.2 (y 0)).1 = _
  rw [line h _ (spot_ne h (valid hv z) _)]
  dsimp only [v]; rw [spot]

def smallRay (G : Mat 4 4) (ρ : ℝ) (x : V 4 × ℝ) : Prop :=
  let z := x.1; let t := x.2
  ∀ p : V 3, p ≠ 0 →
    Lives (flat G) (z 0) (sp z, p) t ∧ rad (sp (go (flat G) z p t).1) < ρ ∧
    (z 0 ≠ t → Lens (flat G) (z 0) (sp z, p) t)

private lemma short [LensAPI] (h : Sliced G) {ρ} (hr : 0 < ρ) :
    ∀ᶠ x in 𝓝 (0, 0), smallRay G ρ x := by
  have hu : IsOpen {z : V 4 | rad (sp z) < ρ} :=
    isOpen_lt (continuous_rad.comp continuous_sp) continuous_const
  obtain ⟨K, hK, h0, hku⟩ := exists_compact_subset hu (x := 0) (by simpa)
  rw [mem_interior_iff_mem_nhds] at h0
  have hb := short_compact hK (fun _ _ ↦ regular h _) hu hku
  let l := 𝓝 ((0 : V 4), (0 : ℝ))
  have ha : Tendsto (fun x ↦ x.1 0) l (𝓝 0) :=
    ((continuous_apply 0).comp continuous_fst).continuousAt
  have he : Tendsto (fun x ↦ (x.1 0, sp x.1, x.2)) l (𝓝 (0, 0, 0)) :=
    ha.prodMk_nhds (((continuous_sp.comp continuous_fst).continuousAt).prodMk_nhds continuousAt_snd)
  filter_upwards [continuousAt_fst.eventually h0,
    he.eventually (regular h _).allLens_short, (show Tendsto (fun x ↦ x.2 - x.1 0) l (𝓝 0) by
      simpa using Tendsto.sub continuousAt_snd ha).eventually hb] with x hx hl he p hp
  have ht := he (x.1 0) (sp x.1, p) (by simpa) hp
  rw [add_sub_cancel] at ht
  exact ⟨ht.lives, ht.mem _ right_mem_uIcc, fun hd ↦ (hl hd).lens hp⟩

def Tiny (G : Mat 4 4) (ρ T : ℝ) : Prop :=
  0 < T ∧ ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc (-T) T, smallRay G ρ (z, t)

lemma tiny [LensAPI] (h : Sliced G) {ρ} (hr : 0 < ρ) :
    ∀ᶠ T in 𝓝[>] 0, Tiny G ρ T := by
  have := short h hr
  rw [nhds_prod_eq] at this
  obtain ⟨a, ha, b, hb, hx⟩ := eventually_prod_iff.mp this
  obtain ⟨ε, hp, hs⟩ := Metric.eventually_nhds_iff.mp hb
  filter_upwards [Ioo_mem_nhdsGT hp] with T ht
  refine ⟨ht.1, ha.mono fun _ hz t ht' ↦ hx hz (hs ?_)⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨(neg_lt_neg ht.2).trans_le ht'.1, ht'.2.trans_lt ht.2⟩

def exit (T : ℝ) (_ : V 3) := -T/2
def terminal : Set (V 4) := {x | x 0 < 0}

def trace (G : Mat 4 4) (T : ℝ) (q : V 3) : Trace where
  lo := 0
  hi := T
  sky t := (t • tang G q, q)

section
variable {ρ T : ℝ}

lemma Tiny.source (h : Tiny G ρ T) (hg : Sliced G) {q : V 3} (hq : q ≠ 0)
    (t) (ht : t ∈ Icc (-T) T) : rad (sp (t • tang G q)) < ρ := by
  simpa [line hg _ hq] using (h.2.self_of_nhds t ht _ hq).2.1

structure Fits (G : Mat 4 4) (ρ T : ℝ) (z : V 4) : Prop where
  sliced : Sliced G
  time : TimeLike G z
  short : z 0 < T
  ray (t : ℝ) : t ∈ Icc (-T) T → smallRay G ρ (z, t)

lemma Tiny.fits (h : Tiny G ρ T) (hg : Sliced G) {z : V 4} (hz : TimeLike G z) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), Fits G ρ T (d • z) := by
  have hn : Tendsto (fun d ↦ d • z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0) |>.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).smul_const z
  have hp : ∀ᶠ v : V 4 in 𝓝 0, v 0 < T :=
    ((continuous_apply 0).continuousAt (x := (0 : V 4))).eventually (gt_mem_nhds h.1)
  filter_upwards [self_mem_nhdsWithin, hn.eventually hp, hn.eventually h.2] with d hd ht hr
  exact ⟨hg, hz.smul hd, ht, hr⟩

namespace Fits

variable {z : V 4} (h : Fits G ρ T z)
include h

lemma pos : 0 < T := h.time.1.trans h.short

lemma ne {p : V 3} (hp : p ≠ 0) : z ≠ z 0 • tang G p := by
  intro he
  have ht := h.time.2
  rw [he, bil_smul_left, bil_smul_right, tang_null h.sliced hp, mul_zero, mul_zero] at ht
  exact lt_irrefl _ ht

lemma skew {p q : V 3} (hp : p ≠ 0) (t : ℝ)
    (he : t • tang G q = (go (flat G) z p t).1) :
    t ≠ 0 ∧ tang G p ≠ tang G q := by
  rw [line h.sliced _ hp] at he
  dsimp only at he
  rw [sub_smul] at he
  constructor
  · rintro rfl
    apply h.ne hp; simpa [← sub_eq_add_neg, eq_comm, sub_eq_zero] using he
  · intro hpq
    apply h.ne hp; rw [← hpq] at he
    exact (eq_sub_of_add_eq he.symm).trans (by abel)

lemma lt (p) : exit T p < z 0 := lt_trans (show -T / 2 < 0 by linarith [h.pos]) h.time.1

lemma inside (p) (t) (ht : t ∈ Icc (exit T p) (z 0)) : t ∈ Ioo (-T) T :=
  ⟨(show -T < -T / 2 by linarith [h.pos]).trans_le ht.1, ht.2.trans_lt h.short⟩

lemma exits (p) (hp : p ≠ 0) :
    Shard.Exits (flat G) (cylinder ρ (-T) T) terminal z p (exit T p) := by
  have hr (t) (ht : t ∈ Icc (exit T p) (z 0)) :=
    h.ray t (Ioo_subset_Icc_self (h.inside p t ht)) p hp
  refine ⟨h.lt p, ⟨(hr _ ⟨le_rfl, (h.lt p).le⟩).1, fun t ht ↦ ?_⟩, ?_⟩
  · rw [uIcc_of_ge (h.lt p).le] at ht
    exact ⟨(hr t ht).2.1, h.inside p t ht⟩
  · change -T/2 < 0; linarith [h.pos]

end Fits

lemma Fits.sweep {b : Node} (h : Fits G ρ T b.event)
    (hl : ∀ᶠ l in 𝓝 (0 : Desk), Shooting.Live (flat G) b l) {q : V 3} (hq : q ≠ 0) :
    Sweep (flat G) (cylinder ρ (-T) T) terminal b (exit T) (trace G T q) := by
  refine ⟨hl, h.exits, fun p hp t ht ↦ ?_, fun p hp t ht hm he ↦ ?_⟩
  · exact (h.ray t (Ioo_subset_Icc_self (h.inside p t (Ico_subset_Icc_self ht))) p hp).2.2 ht.2.ne'
  · obtain ⟨ht', he⟩ := h.skew hp (q := q) t he
    refine ⟨⟨lt_of_le_of_ne hm.1 (Ne.symm ht'), (h.inside p t ht).2⟩, hq, ?_⟩
    rw [line h.sliced _ hp]
    exact he

lemma Fits.miss {b : Node} (h : Fits G ρ T b.event) (hq : momentum (flat G) b ≠ 0)
    (t : ℝ) :
    ((trace G T (momentum (flat G) b)).sky t).1 ≠ (Signal.sweep (flat G) b (axis t)).1 := by
  rw [sweep_go]
  exact fun he ↦ (h.skew hq (q := momentum (flat G) b) t he).2 rfl

end
end Flat

/-! ## Passing to zoom coordinates

Zoom parameter `σ` is signed for smooth continuation. On a single fan,
pick proper-axis label `r` to read as new origin. We'll zoom around
some spacetime origin `z` (the emission event); in zoom coordinates
`d` is the prescribed displacement of that new label origin from `z`.
In this way we can zoom simultaneously on emitting and receiving fans.

The limit at zero scale and zero label shift gives the fan through `d`
in the constant metric. Keep angular coordinates unchanged.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {n k : ℕ}

lemma Strong.time {f : Hy (E → V (n+1))} {f₀}
    (h : Strong k f f₀ x) :
    Strong k (fun z ↦ f z 0) (fun z ↦ f₀ z 0) x :=
  h.clm (ContinuousLinearMap.proj 0)

lemma Strong.sp {f : Hy (E → V (n+1))} {f₀}
    (h : Strong k f f₀ x) :
    Strong k (fun z ↦ sp (f z)) (fun z ↦ sp (f₀ z)) x :=
  (h.clm (txCLE n).symm.toContinuousLinearMap).snd

lemma Strong.tx {f : Hy (E → ℝ)} {g : Hy (E → V n)} {f₀ g₀}
    (hf : Strong k f f₀ x) (hg : Strong k g g₀ x) :
    Strong k (fun z ↦ tx (f z) (g z)) (fun z ↦ tx (f₀ z) (g₀ z)) x :=
  (hf.pair hg).clm (txCLE n).toContinuousLinearMap

end

namespace Enlarge

abbrev Frame := ℝ × ℝ × V 4

def frozen (d : V 4) : Frame := (0, 0, d)

section
variable (g : Met) (a : Node)

/-- `f` specifies `(σ, r, d)`. -/
def Fits (z : V 4) (f : Frame) : Prop :=
  a.center g f.2.1 = z + f.1 • f.2.2

def center (f : Frame) (u : ℝ) : V 4 :=
  f.2.2 + slope (a.center g) f.2.1 u f.1

def stop (f : Frame) (l : V 3) : ℝ :=
  center g a f (l 0) 0

def label (f : Frame) (l : V 3) : V 3 := Fan.relabel f.1 f.2.1 l

def start (l : V 3) : V 4 := tx (a.stamp g (l 0)) l

def walk (l : V 3) (t σ : ℝ) : V 4 :=
  if σ = 0 then t • pace g (a.spot g (desk l))
  else slope (Shooting.map g a) (start g a l) (axis t) σ

/-- The zoom fan map. -/
def map (f : Frame) (y : V 4) : V 4 :=
  tx (y 0) <| sp <| center g a f (sp y 0) +
    walk g a (label f (sp y)) (y 0 - stop g a f (sp y)) f.1

lemma sweep_start (l : V 3) : sweep g a (start g a l) = a.spot g (desk l) := by
  let u : Sky := a.spot g (desk l)
  simp only [start, sweep, sp_tx, sky, tx_zero]
  change Sky.ofPhase u.t (ray g u.t u.phase u.t) = u
  rw [ray_self]; simp [Sky.ofPhase, Sky.t, Sky.phase]

lemma smul_slope {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x v : E) (s : ℝ) :
    f (x + s • v) = f x + s • slope f x v s := by
  unfold slope; split
  · simp [‹s = 0›]
  · rw [smul_inv_smul₀ ‹_›]; abel

lemma walk_exact (l : V 3) (t σ : ℝ) :
    Shooting.map g a (start g a l + σ • axis t) = a.center g (l 0) + σ • walk g a l t σ := by
  conv_lhs => rw [smul_slope (Shooting.map g a), ← sweep_fst, sweep_start]
  unfold walk; split
  · simp [‹σ = 0›]; rfl
  · rfl

variable {g a} {z : V 4} {f : Frame}

lemma Fits.center_eq (h : Fits g a z f) (l) :
    a.center g (label f l 0) = z + f.1 • center g a f (l 0) := by
  change a.center g (f.2.1 + f.1 • l 0) = _
  rw [smul_slope (a.center g), h, center, smul_add, add_assoc]

lemma Fits.stop_eq (h : Fits g a z f) (l) :
    a.stamp g (label f l 0) = z 0 + f.1 * stop g a f l :=
  congrFun (h.center_eq l) 0

lemma Fits.map_eq (h : Fits g a z f) (y : V 4) :
    Shooting.map g a (tx (z 0 + f.1 * y 0) (label f (sp y))) =
      z + f.1 • map g a f y := by
  have e : tx (z 0 + f.1 * y 0) (label f (sp y)) =
      start g a (label f (sp y)) + f.1 • axis (y 0 - stop g a f (sp y)) := by
    rw [start, h.stop_eq]
    funext i; cases i using Fin.cases <;> simp [axis]; ring
  funext i; cases i using Fin.cases
  · rfl
  · rw [e, walk_exact, h.center_eq, add_assoc, ← smul_add]
    rfl

lemma walk_step [Shooting.API] {l} (h : ClearRay g a (start g a l)) (t σ : ℝ) :
    walk g a l t σ = slope (Shooting.map g a) (start g a l) (axis t) σ := by
  unfold walk; split
  · subst σ
    have hx : axis t = t • axis 1 := by
      funext i; cases i using Fin.cases <;> simp [axis]
    rw [slope, ite_eq_left rfl, hx, map_smul, h.step, ← sweep_fst, sweep_start]; rfl
  · rfl
end

section

variable {g : Met} {a : Node}

lemma center_step {l : Desk} (h : Shooting.Live g a l) :
    HasDerivAt (a.center g) (sliceNormal (g (a.center g l.1))) l.1 := by
  have hd := h.diff.hasFDerivAt.comp_hasDerivAt l.1 ((hasDerivAt_id' l.1).prodMk
    (hasDerivAt_const _ l.2))
  have this : HasDerivAt (a.center g) ((fderiv ℝ (a.spot g) l) (1, 0)).1 l.1 := hd.fst
  simp only [h.center, one_smul] at this
  exact this

lemma center_frozen (h : Shooting.Live g a 0) (d : V 4) (t : ℝ) :
    center g a (frozen d) t = d + t • sliceNormal (g a.event) := by
  have hs := center_step h; simp only [Prod.fst_zero, Node.center_zero] at hs
  simp [center, slope, frozen, hs.hasFDerivAt.fderiv]

lemma stop_frozen (g : Met) (a : Node) (d : V 4) :
    stop g a (frozen d) 0 = d 0 := by simp [stop, center, frozen, slope]

lemma map_frozen [Shooting.API] [Node.Theory] (hg : Regular g a.event) (hv : a.Valid g)
    (d : V 4) :
    map g a (frozen d) = Shooting.map (flat (g a.event)) (Flat.move a d) := by
  have h := Shooting.API.live hg hv
  funext y
  rw [Flat.fan hg.sliced hv, map, stop, center_frozen h, walk]
  simp only [label, frozen, Fan.relabel, desk_apply, sp_tx, tx_zero, zero_mul, add_zero,
    ↓reduceIte, pace, Node.spot, Node.center_zero]
  funext i; cases i using Fin.cases
  · simp
  · rfl

end

/-- High through vertex. -/
structure Seed (k : ℕ) (g : Met) (g' : Hy Met) (a : Node) (a' : Hy Node) : Prop where
  center : Strong k (a'.center g') (a.center g) 0
  map : Strong k (Shooting.map g' a') (Shooting.map g a) (axis a.time)
  live : ∀ᶠ l in 𝓝 0, ClearRay g a (start g a l)
  live' : Cloud 0 (fun l ↦ ClearRay g' a' (start g' a' l))

namespace Seed

variable {k j : ℕ} {g : Met} {g' : Hy Met} {a : Node} {a' : Hy Node}
    (h : Seed k g g' a a') (hj : j+1 ≤ k)
include h hj

lemma center_strong (d : V 4) (t : ℝ) :
    Strong j (fun z ↦ Enlarge.center g' a' z.1 z.2)
      (fun z ↦ Enlarge.center g a z.1 z.2) (frozen d, t) := by
  have hi := Strong.id (k := j) (x := (frozen d, t))
  exact hi.fst.snd.snd.add <| (hi.fst.snd.fst.pair (hi.snd.pair hi.fst.fst)).to (h.center.secant hj) rfl

lemma stop_strong (d : V 4) :
    Strong j (fun z ↦ stop g' a' z.1 z.2)
      (fun z ↦ stop g a z.1 z.2) (frozen d, 0) := by
  have hi := Strong.id (k := j) (x := (frozen d, (0 : V 3)))
  exact ((hi.fst.pair hi.snd.time).post (h.center_strong hj _ _)).time

variable [Shooting.API]

lemma walk_strong (t : ℝ) :
    Strong j (fun z ↦ walk g' a' z.1 z.2.1 z.2.2)
      (fun z ↦ walk g a z.1 z.2.1 z.2.2) (0, t, 0) := by
  have hi := Strong.id (k := j) (x := ((0 : V 3), t, (0 : ℝ)))
  have hs : Strong j (fun z ↦ start g' a' z.1)
      (fun z ↦ start g a z.1) (0, t, (0 : ℝ)) :=
    ((hi.fst.time.post (h.center.of_le (by omega))).time).tx hi.fst
  refine ((hs.pair ((hi.snd.fst.tx (.const (.const 0))).pair hi.snd.snd)).to
    (h.map.secant hj (v := axis t)) (by simp [axis, start])).congr
      (fun z hz ↦ (h.live' hz.fst).mono fun hi ↦ walk_step hi _ _) ?_
  exact (continuousAt_fst.eventually h.live).mono fun _ hi ↦ walk_step hi _ _

lemma map_strong (d : V 4) (t : ℝ) :
    Strong j (fun z ↦ Enlarge.map g' a' z.1 z.2)
      (fun z ↦ Enlarge.map g a z.1 z.2) (frozen d, axis t) := by
  have hi := Strong.id (k := j) (x := (frozen d, axis t))
  have hs := (hi.fst.pair hi.snd.sp).to (h.stop_strong hj d) (by simp [axis])
  have hc := (hi.fst.pair hi.snd.sp.time).post (h.center_strong hj _ _)
  have hl := (hi.fst.snd.fst.add (hi.fst.fst.smul hi.snd.sp.time)).tx hi.snd.sp.sp
  have he : label (frozen d) (sp (axis t)) = 0 := by
    simp [frozen, axis, label, Fan.relabel]
  exact hi.snd.time.tx (hc.add
    ((hl.pair ((hi.snd.time.sub hs).pair hi.fst.fst)).to
      (h.walk_strong hj _) (Prod.ext he rfl))).sp

end Seed
end Enlarge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
