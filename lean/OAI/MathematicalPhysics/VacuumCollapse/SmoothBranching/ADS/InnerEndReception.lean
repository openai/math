module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.KitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndShadeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsLens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryRim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.StripBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic

/-!
# First arrivals on the reflecting wall

Deadline calculation, visibility and wall reception geometry for the first-light
analysis. Cf. ADm.

* The deadline, first rays, continuity and convergence of reception times.
* `View.features`: geometry part of visible collapse.
* `Stage.readings`: arrival law using the observable construction with
  this wall.
* Assembly of visible collapse (`End.API`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

section
namespace Runaway

open Set Lor Filter Topology
open scoped Matrix ContDiff

variable {X : Universe} (r : Runaway X)

local instance : Nonempty X.M := ⟨X.σ 0⟩

def obsAt (p : cyl) : Tangent X.M :=
  ⟨(r.listen p.2).pt p.1, (r.listen p.2).vel p.1⟩

namespace View
variable {r} {k : ℕ} (v : r.View k)
include v
variable {θ : sph 2} {p : cyl} {s t : ℝ}

section
omit v
private lemma vel_vertical (t : ℝ) (θ : sph 2) :
    HasVelAt cyl (fun s => (s, θ)) (Pi.single 0 1) t := by
  have eq : vprod 1 2 (1, 0) = Pi.single 0 1 := by
    rw [vprod_eq_append]
    funext i
    fin_cases i <;> simp <;> rfl
  rw [← eq]
  exact (show HasVelAt line id 1 t from hasVelAt_line_iff.mpr (hasDerivAt_id t)).prodMk hasVelAt_const

private lemma field_vertical :
    Continuous (fun p : cyl => (⟨p, Pi.single 0 1⟩ : Tangent cyl)) := by
  rw [continuous_iff_continuousAt]
  intro p
  have eq t θ (h : (t, θ) ∈ (cyl.chart p).source) :
      Tangent.coord cyl (cyl.chart p) ⟨(t, θ), Pi.single 0 1⟩ = vprod 1 2 (1, 0) := by
    apply ((vel_vertical t θ).chart (reg_cyl.isChart p) h).unique
    change HasDerivAt (fun s => vprod 1 2 ((fun _ => s), (sph 2).chart p.2 θ)) _ t
    apply (vprod 1 2).hasFDerivAt.comp_hasDerivAt
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const ..)
    change HasDerivAt (fun s => (fun _ : Fin 1 => s)) 1 t
    exact hasDerivAt_pi.mpr fun _ => hasDerivAt_id _
  refine (Tangent.tendsto_iff p (cyl.mem p)).mpr ⟨tendsto_id, ?_⟩
  rw [eq p.1 p.2 (cyl.mem p)]
  exact tendsto_const_nhds.congr' (eventually_of_mem
    ((cyl.chart p).open_source.mem_nhds (cyl.mem p)) (fun q h => (eq _ _ h).symm))
end

lemma obsTime (hp : p ∈ X.W.dom r.D) : X.h.Time (r.obsAt p) :=
  v.wallD.isParam.time _ hp

lemma obsCont (hp : p ∈ X.W.dom r.D) : ContinuousAt r.obsAt p := by
  change ContinuousAt (tangentMap cyl X.M (X.W.param r.D) ∘ fun q => ⟨q, Pi.single 0 1⟩) p
  apply ContinuousAt.comp _ field_vertical.continuousAt
  exact continuousAt_tangentMap ((v.wallD.isParam.cdAt hp).of_le v.wallD.one_le)

lemma hearD (hp : p ∈ X.W.dom r.D) : (r.listen p.2).pt p.1 ∈ X.W.face r.D ∧
    X.mark ((r.listen p.2).pt p.1) = p :=
  ⟨v.wallD.isParam.maps hp, v.wallD.isParam.mark _ hp⟩

lemma listen_vel (ht : (t, θ) ∈ X.W.dom r.D) :
    HasVelAt X.M (r.listen θ).pt ((r.listen θ).vel t) t := by
  change HasVelAt X.M (X.W.param r.D ∘ fun t => (t, θ))
    (jac cyl X.M (X.W.param r.D) ((fun t => (t, θ)) t) *ᵥ Pi.single 0 1) t
  apply HasJacAt.comp_hasVelAt t _ (vel_vertical t θ)
  exact (v.wallD.isParam.cdAt ht).hasJacAt v.wallD.one_le

lemma stop_mem (θ) : (r.d θ, θ) ∈ X.W.dom r.D := v.cut ⟨θ, rfl⟩

lemma stop_end (θ) : ∃ φ, r.H.e (1, φ) = (r.listen θ).pt (r.d θ) := by
  obtain ⟨hx, he⟩ := v.hearD (v.stop_mem θ)
  exact v.cylinder_end.end_eq.symm.subset ⟨hx, θ, he.symm⟩

lemma stop_H (θ) : (r.listen θ).pt (r.d θ) ∈ r.H.complete :=
  let ⟨φ, e⟩ := v.stop_end θ; ⟨(1, φ), le_refl (1 : ℝ), e⟩

lemma up (ht : t ∈ (r.listen θ).window) : (t, θ) ∈ X.W.dom r.D :=
  Wall.dom_mono v.ud ht

lemma prehear {x : X.M} (hx : x ∈ X.face) (he : X.W.mark x = (t, θ)) :
    t ∈ (r.listen θ).window ∧ (r.listen θ).pt t = x := by
  have hd := v.wallD.param_mark (Wall.face_mono v.ud hx)
  rw [he] at hd
  exact ⟨⟨_, hx, he⟩, hd⟩

lemma listen_mem (ht : t ∈ (r.listen θ).window) : (r.listen θ).pt t ∈ X.face :=
  let ⟨_, hx, he⟩ := ht; (v.prehear hx he).2.symm ▸ hx

lemma stop_not (θ) : r.d θ ∉ (r.listen θ).window :=
  fun h => (v.bd (v.stop_H θ)).2 (v.listen_mem h).1

lemma open_window (θ) : IsOpen (r.listen θ).window :=
  v.wallU.dom_open.preimage (continuous_id.prodMk continuous_const)

lemma listen_lim (ht : (t, θ) ∈ X.W.dom r.D) :
    Tendsto (r.listen θ).pt (𝓝 t) (𝓝[r.D] ((r.listen θ).pt t)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(v.listen_vel ht).continuousAt,
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually_mem
      (v.wallD.dom_open.mem_nhds ht)).mono fun _ h => (v.hearD h).1.1⟩

variable [PathTheory]

lemma earlierD (hst : s < t) (hm : ∀ u ∈ Icc s t, (u, θ) ∈ X.W.dom r.D) :
    X.h.Chron r.D ((r.listen θ).pt s) ((r.listen θ).pt t) := by
  apply TimelikeOn.chron _ hst (fun _ h => (v.hearD (hm _ h)).1.1)
  apply TimelikeOn.of_vel
  · intro u hu
    change CdAt line X.M 1 (X.W.param r.D ∘ fun t => (t, θ)) u
    apply CdAt.comp (N := cyl)
    · exact (v.wallD.isParam.cdAt (hm u hu)).of_le v.wallD.one_le
    · exact (reg_line u).prodMk cdAt_const
  · intro u hu
    rw [(v.listen_vel (hm u hu)).vel]
    exact v.obsTime (hm u hu)

/-- Wall contains a left neighborhood of the deadline. Indeed in
the extension, points vertically just before the corner strictly precede
the corner. Since the corner is in the closure and by one-way causality,
this puts them in the pre-region. -/
lemma approach_stop (θ) :
    ∀ᶠ t in 𝓝[<] (r.d θ), t ∈ (r.listen θ).window := by
  have hm := (tendsto_id.prodMk_nhds tendsto_const_nhds)
    (v.wallD.dom_open.mem_nhds (v.stop_mem θ))
  obtain ⟨s, hs, h⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hm)
  apply eventually_of_mem (Ico_mem_nhdsLT hs)
  intro t ht
  have ct := v.earlierD ht.2 (fun _ hu => h ⟨ht.1.trans hu.1, hu.2⟩)
  have mt := v.before ct (v.bd (v.stop_H θ)).1
  obtain ⟨⟨-, mf⟩, e⟩ := v.hearD (p := (t, θ)) (h ⟨ht.1, ht.2.le⟩)
  exact ⟨_, ⟨mt, mf⟩, e⟩

variable {x : X.M}

lemma shorter (h : X.h.Chron r.D x ((r.listen θ).pt (r.d θ))) :
    ∃ t ∈ (r.listen θ).window, X.h.Chron X.U x ((r.listen θ).pt t) := by
  have lim := (v.listen_lim (v.stop_mem θ)).mono_left (nhdsWithin_le_nhds (s := Iio (r.d θ)))
  obtain ⟨t, ht, c⟩ := ((v.approach_stop θ).and (lim.eventually (v.full.openRight h))).exists
  exact ⟨t, ht, v.back c (v.listen_mem ht).1⟩

omit [PathTheory] in
lemma cut_stop (φ) : ∃ θ, (r.listen θ).pt (r.d θ) = r.H.e (1, φ) := by
  obtain ⟨hx, θ, he⟩ := v.cylinder_end.end_eq.subset (mem_range_self φ)
  exact ⟨θ, v.wallD.injOn (v.hearD (v.stop_mem θ)).1 hx ((v.hearD (v.stop_mem θ)).2.trans he)⟩

/-- Every event strictly precedes some horizon point; then continue
to the corresponding corner and perturb the target. -/
lemma visible [LimitAPI] : X.phys ⊆ X.h.chronPast X.U X.face := by
  intro x hx
  obtain ⟨_, ⟨⟨t, φ⟩, ht, rfl⟩, h⟩ := v.sees (interior_subset hx)
  obtain ⟨θ, he⟩ := v.cut_stop φ
  obtain ⟨_, hu, c⟩ := v.shorter (he.symm ▸ v.full.push.left h (v.follow _ ht le_rfl))
  exact ⟨_, v.listen_mem hu, c⟩

lemma noTrap [LimitAPI] [ShadeAPI] (h : X.Dev) : X.g.NoWeakTrap X.phys := by
  rintro ⟨P, i, ht⟩
  obtain ⟨p⟩ := ht.nonempty
  obtain ⟨x, hx, c⟩ := v.visible (ht.mem p)
  exact Set.disjoint_left.mp (ShadeAPI.hidden h ht) (mem_range_self p) ⟨x, hx, c.causal v.pre.toGoodOn⟩

variable [Wall.CausalAPI] (d : X.Dev)
include d

omit [PathTheory] [Wall.CausalAPI] v in
lemma zero_win (θ) : 0 ∈ (r.listen θ).window :=
  ⟨_, d.slice.boundary θ, d.slice.mark θ⟩

omit [PathTheory] v in
lemma window (θ) : (r.listen θ).window.OrdConnected := by
  constructor
  rintro s hs t ht u ⟨hsu, hut⟩
  exact d.whole.dom_between (x := (s, θ)) (y := (t, θ)) hs ht
    (by simpa [cylLE, θ.2]) (by simpa [cylLE, θ.2])

lemma before_stop (ht : t ∈ (r.listen θ).window) : t < r.d θ := by
  obtain ⟨s, hs, h⟩ := ((v.approach_stop θ).and eventually_mem_nhdsWithin).exists
  exact lt_of_not_ge (fun h' => v.stop_not θ ((window d θ).out hs ht ⟨le_of_lt h, h'⟩))

lemma positive_d (θ) : 0 < r.d θ := v.before_stop d (zero_win d θ)

lemma win (ht : t ∈ Ico 0 (r.d θ)) : t ∈ (r.listen θ).window := by
  obtain ⟨s, hs, hs'⟩ := Filter.nonempty_of_mem (inter_mem (v.approach_stop θ) (Ioo_mem_nhdsLT ht.2))
  exact (window d θ).out (zero_win d θ) hs ⟨ht.1, hs'.1.le⟩

omit [PathTheory] v in
lemma face_future (hx : x ∈ X.face) : x ∈ X.future ↔ 0 ≤ (X.mark x).1 := by
  let θ := (X.mark x).2
  have s := d.whole.stamp (d.slice.boundary θ)
  rw [d.slice.mark] at s
  have z : 0 = X.W.cut X.σ θ := s.mem.mp ⟨_, sphere_mem_disk θ, rfl⟩
  rw [z]
  exact (d.whole.stamp hx).future

omit [PathTheory] in
lemma listen_future (ht : t ∈ (r.listen θ).window) :
    (r.listen θ).pt t ∈ X.future ↔ 0 ≤ t := by
  rw [face_future d (v.listen_mem ht), (v.hearD (v.up ht)).2]

lemma future_eq : X.W.dom X.future = {q : cyl | 0 ≤ q.1 ∧ q.1 < r.d q.2} := by
  ext ⟨t, θ⟩
  constructor
  · rintro ⟨x, ⟨hx, hf⟩, he⟩
    have hu := hx
    obtain ⟨_, _, c⟩ := hu
    obtain ⟨ht, rfl⟩ := v.prehear ⟨c.right_mem, hf⟩ he
    exact ⟨(v.listen_future d ht).mp hx, v.before_stop d ht⟩
  · rintro ⟨h0, h⟩
    have ht := v.win d ⟨h0, h⟩
    exact ⟨_, ⟨(v.listen_future d ht).mpr h0, (v.listen_mem ht).2⟩, (v.hearD (v.up ht)).2⟩

lemma earlier (hs : s ∈ (r.listen θ).window) (ht : t ∈ (r.listen θ).window) (hst : s < t) :
    X.h.Chron X.U ((r.listen θ).pt s) ((r.listen θ).pt t) :=
  v.back (v.earlierD hst (fun _ h => v.up ((window d θ).out hs ht h))) (v.listen_mem ht).1

lemma stop_after (ht : t ∈ Ico 0 (r.d θ)) :
    X.h.Causal r.D ((r.listen θ).pt t) ((r.listen θ).pt (r.d θ)) :=
  (v.earlierD ht.2 (by
    rintro u ⟨hu, hul⟩
    rcases hul.eq_or_lt with rfl | h
    · exact v.stop_mem θ
    exact v.up (v.win d ⟨ht.1.trans hu, h⟩))).causal v.full.toGoodOn

end View

/-! ## First arrivals -/

def pos (i : Bool) (s : ℝ) : X.M := (r.γ i s).base

def send (i : Bool) (s : ℝ) : Prop :=
  s ∈ Ioo (r.a i) 0 ∧ r.pos i s ∈ X.future

def first (i : Bool) (s : ℝ) (θ : sph 2) : ℝ :=
  (r.listen θ).first X.h X.U (r.pos i s)

def heard (i : Bool) (s : ℝ) (θ : sph 2) : Set ℝ :=
  (r.listen θ).heard X.h X.U (r.pos i s)

lemma Access.stable [PathTheory] {M : Mfd 4} {g : Lor M} {U : Set M} (a : Access g U)
    {ι : Type} {l : Filter ι} {x y : M} {p q : ι → M}
    (h : g.Chron U x y) (hp : Tendsto p l (𝓝[U] x)) (hq : Tendsto q l (𝓝[U] y)) :
    ∀ᶠ i in l, g.Chron U (p i) (q i) := by
  obtain ⟨_, h₁, h₂⟩ := h.split
  filter_upwards [hp.eventually (a.openLeft h₁), hq.eventually (a.openRight h₂)] with _ h k using h.trans k

namespace View
variable {r} {k : ℕ} (v : r.View k) {i : Bool} {s t : ℝ} {θ : sph 2}
include v

lemma send_late (i) : ∀ᶠ s in 𝓝[<] (0 : ℝ), r.send i s :=
  (eventually_mem_set.mpr (Ioo_mem_nhdsLT (v.emit i).neg)).and
    ((eventually_mem_set.mpr ((v.approach i) v.tipEnd.future)).mono fun _ h => h.2)

lemma heard_eq (i s θ) : r.heard i s θ = X.reached (r.pos i s) θ := by
  ext t
  constructor
  · rintro ⟨ht, c⟩
    exact ⟨_, v.listen_mem ht, (v.hearD (v.up ht)).2, c⟩
  · rintro ⟨_, hx, he, c⟩
    obtain ⟨ht, rfl⟩ := v.prehear hx he
    exact ⟨ht, c⟩

lemma listen_dyn {ι : Type} {l : Filter ι} {f : ι → ℝ} {g : ι → sph 2}
    (ht : t ∈ (r.listen θ).window) (hf : Tendsto f l (𝓝 t)) (hg : Tendsto g l (𝓝 θ)) :
    (∀ᶠ i in l, f i ∈ (r.listen (g i)).window) ∧
      Tendsto (fun i => (r.listen (g i)).pt (f i)) l (𝓝[X.U] ((r.listen θ).pt t)) := by
  have e := hf.prodMk_nhds hg
  have mem := e.eventually_mem (v.wallU.dom_open.mem_nhds ht)
  refine ⟨mem, tendsto_nhdsWithin_iff.mpr ⟨?_, mem.mono fun i hi => (v.listen_mem hi).1⟩⟩
  exact ((v.wallD.isParam.cdAt (v.up ht)).continuousAt.tendsto.comp e)

variable [PathTheory] [Wall.CausalAPI] (d : X.Dev)
include d

lemma heard_before (hs : r.send i s) (ht : t ∈ r.heard i s θ) : t ∈ Ico 0 (r.d θ) :=
  ⟨(v.listen_future d ht.1).mp (ht.2.mem_future hs.2), v.before_stop d ht.1⟩

/-- Existence of first arrival. Late emissions reach the angle (since
they can signal the corner). Since the emission is in the future of the
initial slice, all reception times are nonnegative. -/
lemma least (hs : r.send i s) (θ) : IsLeast (r.heard i s θ) (r.first i s θ) := by
  obtain ⟨t, ht, c⟩ := v.shorter (v.elight hs.1 (v.stop_H θ))
  have heard : t ∈ r.heard i s θ := ⟨ht, c.causal v.pre.toGoodOn⟩
  have bd : 0 ∈ lowerBounds (r.heard i s θ) := fun _ h => (v.heard_before d hs h).1
  have lt : r.first i s θ < r.d θ :=
    (csInf_le ⟨_, bd⟩ heard).trans_lt (v.before_stop d ht)
  have win := v.win d ⟨le_csInf ⟨_, heard⟩ bd, lt⟩
  let l := 𝓝[r.heard i s θ] (r.first i s θ)
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure ⟨_, heard⟩ ⟨_, bd⟩)
  have lim : Tendsto (r.listen θ).pt l (𝓝 ((r.listen θ).pt (r.first i s θ))) :=
    (v.listen_vel (v.up win)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have arr := d.whole.gh.causal_of_tendsto (v.emap i hs.1) (v.listen_mem win).1
    tendsto_const_nhds lim (eventually_mem_nhdsWithin.mono fun _ h => h.2)
  exact ⟨⟨win, arr⟩, fun _ => csInf_le ⟨_, bd⟩⟩

lemma on_time (hs : r.send i s) (θ) : r.first i s θ ∈ Ico 0 (r.d θ) :=
  v.heard_before d hs (v.least d hs θ).1

lemma prompt (hs : r.send i s) (θ) :
    ¬ X.h.Chron X.U (r.pos i s) ((r.listen θ).pt (r.first i s θ)) := by
  intro h
  have b := v.least d hs θ
  obtain ⟨m, lim⟩ := v.listen_dyn b.1.1
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (r.first i s θ)))) tendsto_const_nhds
  obtain ⟨t, ht, lt, c⟩ := (m.and (eventually_mem_nhdsWithin.and
    (lim.eventually (v.pre.openRight h)))).exists
  exact not_le_of_gt lt (b.2 ⟨ht, c.causal v.pre.toGoodOn⟩)

lemma after_first (hs : r.send i s) (ht : t ∈ (r.listen θ).window) (lt : r.first i s θ < t) :
    X.h.Chron X.U (r.pos i s) ((r.listen θ).pt t) :=
  let ⟨⟨m, c⟩, _⟩ := v.least d hs θ
  v.pre.push.right c (v.earlier d m ht lt)

/-- First arrival time is continuous: use stability of “not reachable”
below it and of “strictly reachable” above. -/
lemma first_tendsto {ι : Type} {l : Filter ι} {f : ι → ℝ} {g : ι → sph 2}
    (hs : r.send i s) (hf : Tendsto f l (𝓝 s)) (hg : Tendsto g l (𝓝 θ))
    (hm : ∀ᶠ j in l, r.send i (f j)) :
    Tendsto (fun j => r.first i (f j) (g j)) l (𝓝 (r.first i s θ)) := by
  have lp : Tendsto (r.pos i ∘ f) l (𝓝[X.U] (r.pos i s)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((v.epath i).continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds hs.1)).tendsto.comp hf, hm.mono fun _ h => v.emap i h.1⟩
  have hs' := v.on_time d hs θ
  apply tendsto_order.2
  constructor
  · intro u hu
    rcases lt_or_ge u 0 with h | h
    · exact hm.mono fun _ hs => h.trans_le (v.on_time d hs _).1
    obtain ⟨t, lt, ht⟩ := exists_between hu
    have win := v.win d ⟨h.trans lt.le, ht.trans hs'.2⟩
    have nc := d.whole.gh.eventually_not_causal (v.emap i hs.1) (v.listen_mem win).1
      (fun c => ht.not_ge ((v.least d hs θ).2 ⟨win, c⟩))
    obtain ⟨m, lim⟩ := v.listen_dyn win tendsto_const_nhds hg
    have e := ((lp.mono_right nhdsWithin_le_nhds).prodMk_nhds
      (lim.mono_right nhdsWithin_le_nhds)).eventually nc
    filter_upwards [hm, m, e] with j hj mj nj
    exact lt.trans_le (le_of_not_gt fun h => nj ((v.after_first d hj mj h).causal v.pre.toGoodOn))
  · intro u hu
    obtain ⟨t, lt, ht⟩ := exists_between (lt_min hu hs'.2)
    have win := v.win d ⟨hs'.1.trans lt.le, lt_of_lt_of_le ht (min_le_right ..)⟩
    obtain ⟨m, lim⟩ := v.listen_dyn win tendsto_const_nhds hg
    filter_upwards [hm, m, v.pre.stable (v.after_first d hs win lt) lp lim] with j hj mj cj
    exact ((v.least d hj _).2 ⟨mj, cj.causal v.pre.toGoodOn⟩).trans_lt
      (ht.trans_le (min_le_left ..))

/-- First arrivals from late emissions uniformly approach deadline:
otherwise late emissions would be trapped in a compact diamond from
initial slice to a compact piece of wall. -/
lemma thin (cd : Continuous r.d) (i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝[<] (0 : ℝ), ∀ θ, r.d θ - r.first i s θ < ε := by
  let t θ := max 0 (r.d θ - ε)
  have win θ : t θ ∈ (r.listen θ).window :=
    v.win d ⟨le_max_left .., max_lt (v.positive_d d θ) (sub_lt_self _ he)⟩
  let y θ := (r.listen θ).pt (t θ)
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun θ =>
    (v.listen_dyn (win θ) (continuous_const.max (cd.sub continuous_const)).continuousAt
      tendsto_id).2.mono_right nhdsWithin_le_nhds
  have ry : range y ⊆ X.U := range_subset_iff.mpr fun θ => (v.listen_mem (win θ)).1
  have esc := v.tipEnd.escape _
    (d.whole.gh.diamond d.whole.span.isCompact_image d.cauchy.subset (isCompact_range cy) ry)
    (by rintro _ ⟨⟨_, _, c⟩, _⟩; exact v.ud c.right_mem)
  filter_upwards [v.send_late i, (v.approach i) esc] with s hs h
  intro θ
  by_contra! hn
  have le : r.first i s θ ≤ t θ := le_max_of_le_right (by linarith)
  refine h ⟨hs.2, y θ, mem_range_self θ, ?_⟩
  rcases le.eq_or_lt with he | lt
  · unfold y
    rw [← he]; exact (v.least d hs θ).1.2
  exact (v.after_first d hs (win θ) lt).causal v.pre.toGoodOn

omit [PathTheory] [Wall.CausalAPI] d in
lemma ear (ht : t ∈ (r.listen θ).window) : Obs.Ear X.phys X.U (r.listen θ) t :=
  let h := eventually_mem_set.mpr ((v.open_window θ).mem_nhds ht)
  ⟨h, h.mono fun _ ht => (v.listen_mem ht).1,
   fun _ => h.mono fun _ ht => (v.wallU.face_eq.subset (v.listen_mem ht)).2,
   fun _ _ _ _ ht => ht, 1, zero_lt_one,
   by rw [one_smul]; exact v.listen_vel (v.up ht), hasDerivAt_id _⟩

variable [GeoAPI]

omit [PathTheory] d in
lemma ray_pre {x y : X.M} (hx : x ∈ X.phys) (ne : x ≠ y)
    (c : X.h.Causal X.U x y) (nc : ¬ X.h.Chron X.U x y) :
    ∃ p, Obs.Ray X.h X.phys x y p ∧ X.h.GeoOn p (Icc 0 1) := by
  have hi : (30 : ℕ∞ω) ≤ ∞ := by decide
  obtain ⟨p, h, rfl, rfl⟩ := v.wallU.exists_nullSegment hi c nc ne
  rcases v.wallU.nullSegment_cases hi h with h1 | h2
  · exact ((v.wallU.pos hx).ne' (h1.1 0 ⟨le_rfl, zero_le_one⟩).2).elim
  · refine ⟨p, ⟨rfl, rfl, ?_, h.geo.mono Ico_subset_Icc_self, h.geo.continuousOn,
      h.causal, h.null, h.ne⟩, h.geo⟩
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht'
    · exact hx
    · exact h2.1 _ ⟨ht', ht.2⟩

lemma first_ray (hs : r.send i s) (θ) :
    ∃ p, Obs.Ray X.h X.phys (r.pos i s) ((r.listen θ).pt (r.first i s θ)) p ∧
      X.h.GeoOn p (Icc 0 1) := by
  obtain ⟨win, c⟩ := (v.least d hs θ).1
  have hx := (v.emit i).mem _ hs.1
  refine v.ray_pre hx (fun e => ?_) c (v.prompt d hs θ)
  exact (v.wallU.face_eq.subset (v.listen_mem win)).2 (e ▸ hx)

lemma arrival (cd : Continuous r.d) : r.FirstArrival := by
  intro i ε he
  filter_upwards [v.send_late i, v.thin d cd i he] with s hs late
  intro θ
  change ∃ t, IsLeast (X.reached (r.pos i s) θ) t ∧ _
  rw [← v.heard_eq]
  obtain ⟨p, hp, geo⟩ := v.first_ray d hs θ
  have h := v.least d hs θ
  have z : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨_, h, (v.on_time d hs θ).2, by linarith [late θ], p, hp.start,
    ?_, ?_, hp.mem, geo, hp.causal _ z, hp.null _ z⟩
  · rw [hp.finish]; exact v.listen_mem h.1.1
  · rw [hp.finish]; exact (v.hearD (v.up h.1.1)).2
end View

/-! ## Inputs to final leg analysis -/

def event (i : Bool) (s : ℝ) (θ : sph 2) : Tangent X.M :=
  (r.listen θ).event X.h X.U (r.pos i s)

def gap (i : Bool) (s : ℝ) (θ : sph 2) : ℝ :=
  (r.listen θ).gap X.h X.U (r.pos i s)

namespace View
variable {r} {k : ℕ} (v : r.View k)
variable [PathTheory] [Wall.CausalAPI] (d : X.Dev)
variable {i : Bool} {s : ℝ}
include v d

lemma event_out (hs : r.send i s) (θ) : (r.event i s θ).base ∈ X.U \ X.phys :=
  v.wallU.face_eq.subset (v.listen_mem (v.least d hs θ).1.1)

lemma event_stop (hs : r.send i s) (θ) :
    X.h.Causal r.D (r.event i s θ).base ((r.listen θ).pt (r.d θ)) :=
  v.stop_after d (v.on_time d hs θ)

lemma gap_pos (hs : r.send i s) (θ) : 0 < r.gap i s θ := sub_pos.mpr (v.on_time d hs θ).2

lemma continuous_first (hs : r.send i s) : Continuous (r.first i s) :=
  continuous_iff_continuousAt.mpr fun _ =>
    v.first_tendsto d hs tendsto_const_nhds tendsto_id (Eventually.of_forall fun _ => hs)

lemma continuous_event (hs : r.send i s) : Continuous (r.event i s) := by
  change Continuous (r.obsAt ∘ fun θ => (r.first i s θ, θ))
  exact continuous_iff_continuousAt.mpr fun θ =>
    (v.obsCont (v.up (v.least d hs θ).1.1)).comp (f := fun θ => (r.first i s θ, θ))
      ((v.continuous_first d hs).prodMk continuous_id).continuousAt

omit v d [PathTheory] [Wall.CausalAPI] in
lemma emit_neg : Tendsto Neg.neg (𝓝[>] (0 : ℝ)) (𝓝[<] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),
    eventually_mem_nhdsWithin.mono fun x h => show -x < 0 from neg_lt_zero.mpr h⟩

lemma first_joint (i) : ∀ᶠ s in 𝓝[<] (0 : ℝ), ∀ θ,
    ContinuousAt (fun p : ℝ × sph 2 => r.first i p.1 p.2) (s, θ) := by
  have ev := eventually_eventually_nhdsWithin.mpr (v.send_late i)
  filter_upwards [eventually_mem_nhdsWithin, ev] with s hs he
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds hs)] at he
  intro θ
  have hf := continuous_fst.tendsto (s, θ)
  exact v.first_tendsto d he.self_of_nhds hf (continuous_snd.tendsto _) (hf.eventually he)

lemma gap_emission (i) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ θ, ContinuousAt (fun t => r.gap i (-t) θ) s := by
  filter_upwards [emit_neg.eventually (v.first_joint d i)] with s hs
  intro θ
  have hf : ContinuousAt (fun t => r.first i (-t) θ) s :=
    (hs θ).comp (f := fun t => (-t, θ)) (continuous_neg.prodMk continuous_const).continuousAt
  exact (continuousAt_const (y := r.d θ)).sub hf

variable (cd : Continuous r.d)
include cd

lemma continuous_gap (hs : r.send i s) : Continuous (r.gap i s) :=
  cd.sub (v.continuous_first d hs)

lemma thin_gap {ι : Type} {l : Filter ι} {f : ι → ℝ} (hf : Tendsto f l (𝓝[<] 0))
    (i) (g : ι → sph 2) : Tendsto (fun j => r.gap i (f j) (g j)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h => ?_, fun _ h => ?_⟩
  · exact (hf.eventually (v.send_late i)).mono fun _ hj => h.trans (v.gap_pos d hj _)
  · exact (hf.eventually (v.thin d cd i h)).mono fun j hj => hj (g j)

lemma event_lim (i θ) :
    Tendsto (fun p : ℝ × sph 2 => r.event i (-p.1) p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 θ) (𝓝 (r.obsAt (r.d θ, θ))) := by
  let l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 θ
  have gap : Tendsto (fun p => r.d p.2 - r.first i (-p.1) p.2) l (𝓝 0) :=
    v.thin_gap d cd (emit_neg.comp tendsto_fst) i Prod.snd
  have t := (((cd.tendsto θ).comp tendsto_snd).sub gap)
  simp only [Function.comp_apply, sub_sub_cancel, sub_zero] at t
  exact (v.obsCont (v.stop_mem θ)).tendsto.comp (t.prodMk_nhds tendsto_snd)
end View

namespace View
variable {r} {k : ℕ} (v : r.View k)
variable [GeoAPI]
include v

/-- Obs ray already requires continuous photon data to the endpoint. In the
reflecting case it really is a geodesic including there. -/
lemma ray_segment {x y : X.M} {p} (hy : y ∈ X.U) (ray : Obs.Ray X.h X.phys x y p) :
    X.W.NullSegment X.U p := by
  obtain ⟨A, sub, reg⟩ := v.wallU.regularNear
  have reg : X.h.Regular 2 A := reg.of_le v.wallU.low
  have mem (t) (ht : t ∈ Icc 0 1) : (p t).base ∈ X.U := by
    rcases ht.2.eq_or_lt with rfl | h
    · rwa [ray.finish]
    · exact interior_subset (ray.mem t ⟨ht.1, h⟩)
  refine ⟨?_, mem, ray.causal, ray.null, ray.nz⟩
  have m : MapsTo (fun t => (p t).base) (Ico 0 1) A := fun _ h => sub (mem _ (Ico_subset_Icc_self h))
  have zs : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have lim : Tendsto p (𝓝[<] 1) (𝓝 (p 1)) :=
    (ray.cont _ (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT zero_lt_one) Ico_subset_Icc_self))

  obtain ⟨b, hb, live, -⟩ := ray.geo.endpoint reg m ordConnected_Ico zs
    (ray.nz _ (Ico_subset_Icc_self zs)) (sub (mem _ (right_mem_Icc.mpr zero_le_one)))
    (.inl (upperEnd_Ico zero_lt_one).symm) ((Tangent.continuous_base.tendsto _).comp lim)
  obtain rfl := tendsto_nhds_unique hb (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [sub_zero] at live
  have eq (t) (ht : t ∈ Ico 0 1) : p t = X.h.flow A (p 0) t :=
    (ray.geo.flow_eq reg m (ordConnected_Ico.uIcc_subset zs ht) rfl).symm
  refine ((reg.geoOn_flow _).mono ((X.h.life_ordConnected A _).out
    (reg.lives_zero (m zs)) live)).congr ?_
  intro t ht
  rcases ht.2.eq_or_lt with rfl | hlt
  · apply tendsto_nhds_unique lim
    exact ((live.continuousAt_flow reg).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))).congr'
        (eventually_of_mem (Ico_mem_nhdsLT zero_lt_one) (fun t ht => (eq t ht).symm))
  exact eq _ ⟨ht.1, hlt⟩

variable [Wall.CausalAPI]

lemma transverse {x y : X.M} {p} (hy : y ∈ X.U \ X.phys) (ray : Obs.Ray X.h X.phys x y p) :
    (jac X.M line X.Ω y *ᵥ (p 1).vec) 0 < 0 := by
  rcases v.wallU.nullSegment_cases (by decide) (v.ray_segment hy.1 ray) with h1 | h2
  · exact ((v.wallU.face_eq.subset (h1.1 0 ⟨le_rfl, zero_le_one⟩)).2
      (ray.mem 0 ⟨le_rfl, zero_lt_one⟩)).elim
  · rw [← ray.finish] at hy ⊢
    exact h2.2.2 (v.wallU.face_eq.symm.subset hy)

lemma lens_scaled {g : Lor X.M} {a : ℝ} (ha : 0 < a) (he : X.g = g.scale (a^2)) :
    Obs.Lens X.h g X.phys X.U (interior r.D) r.D := by
  have ap := pow_pos ha 2
  have rwg : g = X.g.scale (a^2)⁻¹ := by
    rw [he]
    refine Lor.ext (funext fun x => ?_)
    change g.cone x = ((g.cone x).scale _).scale _
    rw [Cone.scale_scale, inv_mul_cancel₀ ap.ne', Cone.scale_one]
  obtain ⟨_, sub, reg⟩ := v.wallD.regularNear
  refine ⟨fun x => a * X.Ω x, v.phys_eq, v.ud, ?_, interior_subset, ?_, ?_, ?_, ?_, ?_,
    v.full.toGoodOn, .inr ⟨⟨_, sub, reg.of_le v.wallD.low⟩, ?_⟩⟩
  · intro x hx
    exact (v.wallU.eventually hx).mono fun y hy hd => hy.mpr (v.wallD.nonneg hd)
  · intro x hx
    filter_upwards [v.wallD.eventually hx] with y h
    rw [mul_nonneg_iff_of_pos_left ha, mul_pos_iff_of_pos_left ha, v.wallD.interior_iff]
    exact ⟨h, and_iff_right_of_imp (fun h' => h.mpr h'.le)⟩
  · exact fun _ hx => cdAt_const.mul ((v.wallD.cdNear.cdAt hx).of_le v.wallD.low)
  · intro x hx
    have m : X.g.mat x = (X.Ω x ^ 2)⁻¹ • X.h.mat x := congrArg Cone.g (Wall.g_cone (v.wallD.pos hx))
    rw [rwg, Lor.scale_mat, Pi.smul_apply, m, smul_smul, smul_smul, mul_pow]
    have : (a^2 * X.Ω x ^ 2) * (a^2)⁻¹ * (X.Ω x ^ 2)⁻¹ = 1 := by
      have : 0 < X.Ω x := v.wallD.pos hx
      field_simp
    rw [this, one_smul]
  · constructor
    · rw [rwg]; exact same.time
    · rw [← same.causal, he]
      exact funext fun x => funext fun _ => propext ((g.cone x).scale_causal ap).symm
  · rw [rwg]; exact (v.wallD.phys.of_le v.wallD.low).scale (inv_pos.mpr ap)
  · intro x y p hy ray
    have cd := (v.wallU.cdNear.cdAt hy.1).of_le v.wallU.one_le
    have hz := (v.wallU.face_eq.symm.subset hy).2
    rw [jac_of_mul cd (q := fun _ => a) cdAt_const hz (.of_forall (fun _ => rfl)),
      Matrix.smul_mulVec, Pi.smul_apply]
    exact mul_neg_of_pos_of_neg ha (v.transverse hy ray)

lemma lens : Obs.Lens X.h X.g X.phys X.U (interior r.D) r.D :=
  v.lens_scaled zero_lt_one (by
    rw [one_pow]
    exact Lor.ext (funext fun x => (Cone.scale_one (X.g.cone x)).symm))

end View

/-! ## Regularity and slope of the deadline -/

def corner (θ : sph 2) := r.H.e (1, θ)

def clock (θ : sph 2) : cyl := X.mark (r.corner θ)

/-- Directions measured on the wall vs labels of horizon generators. -/
def angle (θ : sph 2) : sph 2 := (r.clock θ).2

def key := Function.invFun r.angle

namespace View
open SmoothBranching.Extensions

variable {r} {k : ℕ} (v : r.View k) {θ : sph 2}
include v

lemma corner_cut (θ) : r.corner θ ∈ r.cut :=
  v.cylinder_end.end_eq.subset (mem_range_self θ)

lemma corner_cd (θ) : CdAt (sph 2) X.M k r.corner θ :=
  CdAt.comp (N := cyl) (f := fun θ => (1, θ)) θ (v.cd _ (le_refl (1 : ℝ)))
    (cdAt_const.prodMk (sph.reg 2 k θ))

lemma clock_cd (θ) : CdAt (sph 2) cyl k r.clock θ :=
  ((v.wallD.cd_mark _ (v.corner_cut θ).1).comp θ (v.corner_cd θ).cdWithinAt
    (fun _ _ => (v.corner_cut _).1)).cdAt univ_mem

lemma clock_smooth (h : θ ≠ r.H.star) : CdAt (sph 2) cyl ∞ r.clock θ := by
  have hc : CdAt (sph 2) X.M ∞ r.corner θ :=
    CdAt.comp (N := cyl) (f := fun θ => (1, θ)) θ
      (v.smooth (1, θ) (le_refl (1 : ℝ)) h).self_of_nhds
      (cdAt_const.prodMk (sph.reg 2 ∞ θ))
  have mem {θ} (h : θ ≠ r.H.star) : r.corner θ ∈ X.W.face r.S :=
    ⟨(v.retained_iff le_rfl).mpr h, (v.corner_cut θ).1.2⟩
  exact ((v.wallS.cd_mark _ (mem h)).comp θ hc.cdWithinAt
    (fun _ h => mem h)).cdAt (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h)

lemma label_eq (θ) : r.clock θ = r.cutMap (r.angle θ) := by
  obtain ⟨_, φ, he⟩ := v.corner_cut θ
  change r.cutMap φ = r.clock θ at he
  rw [angle, ← he]; rfl

/-- Screen at the corner is positive definite since generator is
null orthogonal and horizon immersed. -/
lemma section_pos (θ : sph 2) (u : V 2) (hu : u ≠ 0) :
    let b := jac (sph 2) X.M r.corner θ *ᵥ u
    0 < bil (X.h.mat (r.corner θ)) b b := by
  let p := ((1:ℝ), θ)
  have hp : p ∈ Cylinder.domain := le_refl (1 : ℝ)
  unfold corner
  rw [jac_partial_right (v.cylinder.cd _ hp)]
  dsimp only
  have ne : r.H.vel 1 θ ≠ 0 := by
    intro he
    have := v.cylinder_end.transverse θ
    simp [he] at this
  have g := (v.wallD.good (v.corner_cut θ).1.1).toLorentz
  by_contra! hn
  obtain ⟨a, he⟩ := g.collinear (v.cylinder.causal p hp).1 ne hn (v.cylinder.orthogonal _ hp _)
  have vel : r.H.vel 1 θ = jac cyl X.M r.H.e p *ᵥ vprod 1 2 (Pi.single 0 1, 0) := by
    simpa using! jac_partial_left (v.cylinder.cd p hp) (Pi.single 0 1)
  change _ = a • r.H.vel 1 θ at he
  rw [vel, ← Matrix.mulVec_smul, ← map_smul] at he
  have eq := congrArg Prod.snd ((vprod 1 2).injective (v.cylinder.immersion p hp he))
  exact hu (eq.trans (smul_zero _))

lemma clock_pos (θ) : ((sph 2).pullback cyl r.clock cylMetric θ).PosDef := by
  refine posDef_iff_bil.mpr ⟨(sliced_cylMetric _).isSymm.pull _, ?_⟩
  intro u hu
  have sp := v.section_pos θ u hu
  have eq : r.corner = X.W.param r.D ∘ r.clock := funext fun θ =>
    (v.wallD.param_mark (v.corner_cut θ).1).symm
  have hc : r.clock θ ∈ X.W.dom r.D := ⟨_, (v.corner_cut θ).1, rfl⟩
  dsimp only at sp
  rw [eq, jac_comp θ ((v.wallD.isParam.cdAt hc).of_le v.wallD.one_le)
    ((v.clock_cd θ).of_le v.wallD.one_le), ← Matrix.mulVec_mulVec, ← bil_pull] at sp
  let z := jac (sph 2) cyl r.clock θ *ᵥ u
  change 0 < bil (X.W.h.first cyl (X.W.param r.D) (r.clock θ)) z z at sp
  obtain ⟨a, ha, he⟩ := v.wallD.isParam.conformal _ hc
  rw [he, smul_bil] at sp
  rw [Mfd.pullback, bil_pull]
  exact pos_of_mul_pos_right sp ha.le

private lemma corner_spacelike : Wall.SpacelikeRim k r.clock :=
  ⟨v.wallD.one_le, v.clock_cd, v.clock_pos⟩

/-- So the corner marking gives a spacelike sphere in the cylinder,
hence a graph by angle; this is the deadline graph. -/
private lemma cut_spacelike : Wall.SpacelikeRim k r.cutMap :=
  v.corner_spacelike.graph fun θ => congrArg Prod.fst (v.label_eq θ).symm

lemma deadline_cd : Cd (sph 2) line k r.d := v.cut_spacelike.cd.fst

lemma cd_angle : Cd (sph 2) (sph 2) k r.angle := v.corner_spacelike.cd_angle

lemma bij_angle : Function.Bijective r.angle := v.corner_spacelike.angle

lemma key_angle : Function.LeftInverse r.key r.angle :=
  Function.leftInverse_invFun v.bij_angle.injective

lemma angle_key : Function.RightInverse r.key r.angle :=
  Function.rightInverse_invFun v.bij_angle.surjective

lemma cd_key : Cd (sph 2) (sph 2) k r.key := v.corner_spacelike.cd_inv

lemma cut_eq : r.cutMap = r.clock ∘ r.key := by
  ext1 θ; rw [Function.comp_apply, v.label_eq, v.angle_key]

lemma key_stop (θ) : r.H.e (1, r.key θ) = (r.listen θ).pt (r.d θ) := by
  change r.corner _ = X.W.param r.D (r.cutMap θ)
  rw [v.cut_eq]
  exact (v.wallD.param_mark (v.corner_cut _).1).symm

lemma deadline_smooth (θ) (ne : θ ≠ r.scar) : CdAt (sph 2) line ∞ r.d θ := by
  obtain ⟨φ, rfl⟩ := v.bij_angle.surjective θ
  have h := v.clock_smooth (θ := φ) (fun he => ne (congrArg _ he))
  suffices k : CdAt (sph 2) cyl ∞ r.cutMap (r.angle φ) from k.fst
  rw [v.cut_eq]
  apply CdAt.comp
  · rwa [v.key_angle]
  · exact h.snd.cdAt_left_inverse (by decide) (v.corner_spacelike.det_angle φ)
      (.of_forall v.key_angle)

theorem features [KAPI] [PathTheory] [LimitAPI] [GeoAPI] [NormalAPI] [WallGeoAPI]
    [Wall.CausalAPI] [ShadeAPI] [ObserverAPI]
    (guard : r.Guard) (d : X.Dev) : r.Features k :=
  { v with
    order := v.order
    deadline_positive := v.positive_d d
    deadline_cd := v.deadline_cd
    deadline_smooth := v.deadline_smooth
    deadline_spacelike := v.cut_spacelike.spacelike
    deadline_cut := v.cut
    future_eq := v.future_eq d
    full := v.beyondD d
    smaller := v.beyondS d
    subset := v.sd
    first := v.arrival d v.deadline_cd.continuous
    cont_first i := by
      simp only [show ∀ s θ, X.reached (r.γ i s).base θ = r.heard i s θ from
        fun _ _ => (v.heard_eq _ _ _).symm]
      exact v.first_joint d i
    positive i C := by
      simpa only [one_mul] using ((v.emit i).winds rfl).signedK v.regular
        (fun _ h => (v.emit i).mem _ h) abs_one C
    negative i C := by
      simpa only [neg_one_mul, neg_lt_neg_iff] using ((v.emit i).winds rfl).signedK v.regular
        (fun _ h => (v.emit i).mem _ h) (s := -1) (by simp) (-C)
    visible := v.visible
    noTrap := v.noTrap d
    finite := v.finite guard
    slice := (Universe.initialSlice d).1
    embedding := (Universe.initialSlice d).2.1
    range_eq := (Universe.initialSlice d).2.2
    observers := v.observers guard d
    strict := v.strict }

end View

end Runaway
end

section
namespace End.Stage

open Set Lor Filter Topology Runaway
open scoped ContDiff

variable (s : Stage) [PathTheory] [Wall.CausalAPI] [GeoAPI]

/-- Compatibility with the flight geometry. The deadline key converts
wall angles to chamber labels. -/
lemma use {S a γ} (v : (s.model S a γ).View s.k) (d : s.X.Dev) (i) :
    Obs.Flight.Use s.w s.c.h s.M.s (s.model S a γ).key (s.model S a γ).listen (γ i) := by
  have m : s.w.preA s.c.h s.M.s ∩ s.w.P = s.X.phys := by
    rw [s.ok.phys]
    exact v.phys_eq.symm
  have send := View.emit_neg.eventually (v.send_late i)
  have cd := v.deadline_cd.continuous
  refine {
    lens := ?_
    gh := d.whole.gh
    push := v.full.push
    open_chron := ?_
    null_interior := ?_
    emit := ?_
    ahead := ?_
    escape := ?_
    lit := ?_
    stop θ := (v.key_stop θ).symm.trans (s.w.cylinder_e_upper _ _ zero_le_one)
    touch := ?_
    sky_mem := ?_
    sky_end := send.mono fun _ h => v.event_stop d h
    sky_cont := send.mono fun _ h => v.continuous_event d h
    sky_limit θ := ⟨_, v.event_lim d cd i θ, rfl, .inl (v.obsTime (v.stop_mem θ))⟩
    gap_cont := send.mono fun _ h => v.continuous_gap d cd h
    gap_limit θ := v.thin_gap d cd View.emit_neg i (fun _ => θ)
  }
  · rw [m, s.ok.phys]
    exact v.lens_scaled s.lower.pos s.scale
  · intro x y c
    rw [nhdsWithin_prod_eq]
    exact v.full.stable c tendsto_fst tendsto_snd
  · rw [m]
    intro x hx y hy ne c nc
    obtain ⟨p, r, -⟩ := v.ray_pre hx ne (v.past.causal c (interior_subset hy))
      (fun h => nc (h.mono v.ud))
    exact ⟨_, r⟩
  · rw [m]
    exact send.mono fun _ h => ⟨(v.emit i).mem _ h.1,
      ((v.emit i).geo _ h.1).1.hasVelAt (isOpen_Ioo.mem_nhds h.1)⟩
  · obtain ⟨t, ht, h0⟩ := exists_between (v.emit i).neg
    exact ⟨_, View.emit_neg.eventually (eventually_of_mem (Ioo_mem_nhdsLT h0)
      fun _ h => v.ecausal ht h.1.le h.2)⟩
  · intro K hk sub
    exact View.emit_neg.eventually ((v.approach i).eventually
      (v.tipEnd.escape K hk (sub.trans (union_subset s.ok.PD v.ud))))
  · intro y hy
    exact View.emit_neg.eventually ((v.approach i).eventually
      (v.light (v.cylinder_phys.subset hy).1))
  · refine (send.and (v.gap_emission d i)).mono fun t h θ => ?_
    have least := v.least d h.1 θ
    refine ⟨least, ?_, v.gap_pos d h.1 θ, ?_, h.2 θ⟩
    · rw [m]; exact v.ear least.1.1
    · rw [m]
      obtain ⟨_, r, -⟩ := v.first_ray d h.1 θ
      exact ⟨_, r⟩
  · rw [m]
    exact send.mono fun _ h => v.event_out d h

variable [Obs.Flight.API] [Obs.ArrivalAPI] [Obs.LensAPI]
  {f : Firmware} {scr : Script} {w : Obs.Dials}
  (kit : Obs.Kit f scr w s.c.T s.c.x s.c.decay s.c.gi s.c.ge s.c.h)
include kit

variable [LimitAPI] [World.SignAPI] [World.CylinderAPI] [World.Signals]
  [WallGeoAPI] [Wall.FullAPI] [ConnectAPI] [SurfaceAPI]

/-- Realize the geometry on the emitters chosen for observation, getting
the first-light conclusions even with chamber clock. -/
lemma readings :
    ∃ S a γ, (s.model S a γ).View s.k ∧
      Obs.Jacobi f scr s.X.g s.X.phys (a false) (γ false) ∧
      Obs.ArrivalAt f scr w s.X.g s.X.phys s.X.h s.X.U s.H (s.model S a γ).listen γ
        (fun i => s.w.emitTime (γ i)) := by
  obtain ⟨a, γ, chip, jac, track, red⟩ := kit.aj s.w s.X.phys s.ok.toFrame
    isOpen_interior s.subP s.inner_phys s.ok.i_match s.exitAJ
  obtain ⟨S, a', e, v⟩ := s.realize chip
  refine ⟨S, a', Obs.pair γ s.ℓ⁻¹, v, ?_, ?_⟩
  · rw [e, s.scale]
    exact Rescale.jacobi s.lower.pos.ne' jac
  have tr := track _ (inv_pos.mpr s.lower.pos)
  have d := (s.mg v).toDev
  rw [s.scale]
  refine Rescale.arrivalAt s.factor ?_ ?_
  · rw [← s.scale]
    exact v.lens.covers
  · have m : s.X.phys = s.w.preA s.c.h s.M.s ∩ s.w.P := by
      rw [s.ok.phys]
      exact v.phys_eq
    rw [m] at tr ⊢
    refine kit.arrival s.ok.toShapeA s.ok.sw rfl s.bloom.chatter
      tr (s.use v d) ?_ red
    exact Obs.GoodKey.of_cd v.angle_key v.key_angle (v.cd_key.of_le v.wallD.one_le)
      (v.cd_angle.of_le v.wallD.one_le)

end End.Stage
end

section
namespace End

open Lor

variable [PathTheory] [LimitAPI] [GeoAPI] [NormalAPI]
  [World.SignAPI] [World.CylinderAPI] [WallGeoAPI] [Wall.CausalAPI] [Wall.FullAPI]
  [ShadeAPI] [ObserverAPI] [SurfaceAPI] [KAPI] [ConnectAPI] [Emitter.API]
  [Obs.Flight.API] [Obs.ArrivalAPI] [Obs.LensAPI]

/-- From the gluing to visible collapse. -/
theorem api [Star.CoreKit] [Star.CoreBloom] [Build.API] [World.Signals] :
    API where
  collapse {_ k} hk hR {c} hc {_ _ _} kit {ℓ L μ b d _} lower upper mark := by
    obtain ⟨M, e, ok, low, up⟩ := Build.API.build hk hR hc lower upper mark
    let s : Stage := ⟨k, hk, c, Star.CoreBloom.bloom hc, ℓ, L, μ, b, d, lower, M, e, ok, low⟩
    obtain ⟨S, a, γ, v, jac, readings⟩ := s.readings kit
    have dev : s.X.Dev := (s.mg v).toDev
    exact ⟨s.X, s.model S a γ, s.mg v, s.data, ⟨_, le_rfl, v.features (s.guard _ rfl rfl) dev⟩,
      ⟨kit.valid, jac, ⟨_, readings⟩⟩,
      (fun _ inc => s.back v rfl inc), rfl, up⟩

end End
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.End.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
