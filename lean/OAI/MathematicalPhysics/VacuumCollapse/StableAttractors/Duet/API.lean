module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPBHDuetApprox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Setup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet.Mixdown -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusBoothSweep -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Order -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Finite -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailPullEstimate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawFollow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Contact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Undisturbed

-- internal

/-!
# [V] J2: forced pair cube

Mixdown constructed a `Release`: mixed field and cube force FDs
correct for the lab field equation (`Press`). We now give the
actual augmented plays `Release.plays` and prove all the
specifications of `Approx`. This includes

* wave and slot equations (using unchanged jets at the source),
* estimates including the cusp remainder (using linearity in profile),
* signal description in aligned coordinates, robust under negligible
  errors (to allow subsequent removal of the force).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet

set_option autoImplicit false

noncomputable section

open scoped Dominance

open Beat Tail Aug
open ER Veil
open Source (Config)
open Set Filter Topology

variable {c : Config}

-- begin internal

open scoped Accelerate FastAdditive
open Key (side both)
open Focus (Probe)
open Focus.Booth (carryTensor_eq)

/-! ## Playing the grid -/

namespace Show
variable (p : Show c)

def msgs : ℋ (Key → Source.Profile) := fun
  | side i a => (p.voice i a).profile
  | both .. => 0

def InBox (m : Source.Profile) : Prop := Source.Valid m ∧ tsupport m ⊆ p.d.box

lemma inBox : p.InBox p.base.profile := ⟨p.deck.good.profile, p.root.cover⟩

lemma msgs_box : Ev (∀ e, p.InBox (p.msgs e)) := by
  refine eventually_all.mpr ?_
  rintro (⟨i, a⟩ | ⟨a, b⟩)
  · exact (p.good i a).profile
  · exact Ev.all ⟨.zero, by simp [msgs]⟩

lemma comp_mod [c.Ready] {g : ℋ TenF} {n} (b : CMod p.K n g) :
    CMod p.K n (g ∘ p.φ) := by
  obtain ⟨_, hs, h⟩ := b
  exact mod_of_sym hs fun _ =>
    (Gauge.Sym.of_cb h _).comp ((Pull.drift_phi p.charts p.pos).fits_one.lower le_top)

namespace Release

variable {p} (r : p.Release)

abbrev δ : ℋ ℝ := Duet.step r.J

lemma ne [Cur] : r.δ ≠ 0 := inv_ne_zero r.J.pos.ne'

/-- The rates and slots are unchanged. -/
def plays : ℋ (Cube (Play c)) := fun i j =>
  p.base.withVars
    (p.base.rates, grid r.δ p.base.profile p.msgs i j, grid r.δ p.base.force r.force i j)
    (p.gridG r.mixed r.δ i j, p.base.slots)

lemma profile : Ev (∀ i j, p.InBox (r.plays i j).profile) :=
  p.msgs_box.mono fun h =>
    grid_closed _ p.InBox
      (fun h₁ h₂ => ⟨h₁.1.add h₂.1, (tsupport_add ..).trans (union_subset h₁.2 h₂.2)⟩)
      (fun h a => ⟨h.1.smul _, (tsupport_smul_subset_right (fun _ => a) _).trans h.2⟩)
      p.inBox h

lemma msg_fd [Cur] (e : Key) :
    e.fd r.δ (fun i j => (r.plays i j).profile) = p.msgs e :=
  grid_fd r.ne ..

lemma slots_cases (i j : Slot) : i = none ∧ j = none ∨ ∃ e : Key, e.col = i ∧ e.row = j :=
  (em _).imp_right fun h => Key.of_nonzero (not_and_or.mp h)

lemma force_fd [Cur] (e : Key) :
    e.fd r.δ (fun i j => (r.plays i j).force) = r.force e :=
  grid_fd r.ne ..

lemma metric_fd [Cur] (e : Key) :
    e.fd r.δ (fun i j => (r.plays i j).g) = p.band r.mixed e :=
  grid_fd r.ne ..

lemma comp_fd [Cur] (e : Key) :
    e.fd r.δ (fun i j => (r.plays i j).G) = p.band r.mixed e ∘ p.φ := by
  funext x
  rw [Function.comp_apply, ← r.metric_fd, e.apply, e.apply]
  rfl

lemma wave [c.Ready] [Cur] (h : p.Press r.mixed r.δ r.force) (i j) :
    EqOn ((r.plays i j).law.F (r.plays i j).g) (r.plays i j).force ((r.plays i j).lab univ) := by
  intro y hy
  suffices (fun i j => p.gridF r.mixed r.δ i j y) = fun i j => (r.plays i j).force y from
    congrFun (congrFun this i) j
  refine grid_ext r.ne (p.root.solves.sol.wave hy) ?_
  intro e
  rw [← e.apply, ← e.apply, r.force_fd]
  exact (h.agree e (p.lab_slab ▸ hy)).symm

end Release

/-! ## Unchanged ray jets

On an inlet under each tip, the perturbations vanish individually,
so the slot equations are unaffected.
-/

namespace Release
open scoped Source.Config

open PBH

variable [c.Ready] {p} (r : p.Release)

lemma play_reg : Ev (∀ i j, COn (mid c) (r.plays i j).g p.domain) :=
  r.album.grid_reg.mono fun h => h r.δ

lemma under_fd :
    Ev (∀ e, Under p.D (p.band r.mixed e ∘ p.φ) 0) := by
  refine eventually_all.mpr ?_
  rintro (⟨i, a⟩ | ⟨a, b⟩)
  · evt [(p.good i a).below] with h
    intro t
    have hc := cove_near p.root.sound t p.root.sound.tail_pos
    unfold inlet
    filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with x hx hb
    have hz : p.chord i x a = 0 := h x hx (le_of_lt hb)
    have eq := congrFun (p.line_pull i a) (p.φ x)
    rw [carryTensor_eq, show p.ψ (p.φ x) = x from p.charts.psi_phi x, hz,
      ContinuousLinearMap.map_zero] at eq
    exact eq.symm
  · evt [r.album.sleeps] with sleep
    intro t
    have no : p.ψ (p.φ (p.D.axis t)) ∉ p.audibleSet := by
      rw [show p.ψ (p.φ _) = _ from p.charts.psi_phi _]
      exact fun h => audible_punct h rfl
    have hz := (p.charts.phi_reg _).continuousAt.eventually (sleep _ no)
    filter_upwards [inlet_good p.root.sound t, inlet_nhds hz] with x hx hz
    exact congrFun (congrFun (hz ⟨x, hx.1, rfl⟩) a) b

lemma under :
    Ev (∀ i j, Under p.D ((r.plays i j).g ∘ p.φ) (p.g ∘ p.φ)) := by
  evt [r.under_fd] with h
  intro i j t
  filter_upwards [eventually_all.mpr fun e => h e t] with x hx
  have eq : (fun i j => (r.plays i j).g (p.φ x)) = (fun _ _ => p.g (p.φ x)) := by
    refine grid_ext r.ne rfl fun e => ?_
    rw [← e.apply, r.metric_fd, e.const]
    exact hx e
  exact congrFun (congrFun eq i) j

lemma jets :
    Ev (∀ i j t, JEq (p.base.ray t) (mid c) (r.plays i j).g p.g) := by
  evt [r.play_reg, r.under] with reg under
  intro i j t
  have hz : p.base.ray t ∈ p.domain := ⟨_, p.root.valid.ray t, rfl⟩
  apply JEq.of_closure (reg i j _ hz) (p.g_reg _ hz)
  have hd : p.D.Sound := p.root.sound
  let f := p.charts.homeo
  rw [show p.base.ray t = f (p.D.axis t) by rw [Wedge.Drum.axis, hd.center]; rfl]
  apply mem_closure_of_tendsto ((f.continuous.tendsto _).mono_left inlet_nhds)
  filter_upwards [(under i j).germ p.root.sound t] with x hx
  rw [mem_interior_iff_mem_nhds, ← f.map_nhds_eq]
  exact hx

lemma solves : Ev (∀ i j, (r.plays i j).Solves) := by
  have b := p.root.solves
  evt [r.play_reg, r.jets, r.album.grid_per, r.pressed] with reg jet per h
  intro i j
  have g := reg i j
  have dom : (r.plays i j).lab univ = p.domain := p.lab_slab
  refine {
    periodic := ⟨b.periodic.slots, per r.δ i j,
      grid_periodic _ b.periodic.force h.per _ _⟩
    reg := ⟨b.reg.slots, fun z hz => g z (dom ▸ hz)⟩
    sol := {
      reg := ⟨b.sol.reg.slots, fun z hz => (g z (dom ▸ hz)).lower (by exact_mod_cast c.W_mid)⟩
      ok := ⟨b.sol.ok.pose, fun z hz => h.temporal i j z (dom ▸ hz)⟩
      wave := r.wave h i j
      slots := fun t ht => ?_
    }
  }
  have e := (jet i j t).lower (show (c.arity+1 : ℕ∞) ≤ mid c by budget c [])
  have eq : (r.plays i j).velocity t = p.base.velocity t :=
    DataJet.velocity_congr (p.deck.host.usable _) e.left (e.tape (by exact_mod_cast le_rfl))
  rw [eq]
  exact b.sol.slots t ht

end Release

/-! ## Cusp remainder

Zero mixed FD for the profile. With rates and slots fixed, the cusp
only sees the (unchanged) ray values of the metric and is linear in
profile, so it too has zero mixed FD; the tail side FD agrees with the
old single tangent.
-/

/-- Cusp with the jets and slots frozen, as only the profile varies. -/
def cusp (m : Source.Profile) : TenF := fun x =>
  Source.cusp (p.g (p.base.ray (x 0))) (p.base.slots (x 0)) p.base.rates p.L
    (fun _ => m) (x 0) (X.tail x)

lemma cusp_zero : p.cusp 0 = 0 :=
  funext fun _ => Source.cusp_zero

lemma cusp_eq (m : Source.Profile) (g f : TenF)
    (hg : ∀ t, g (p.base.ray t) = p.g (p.base.ray t)) :
    (p.base.withVars (p.base.rates, m, f) (g, p.base.slots)).cusp = p.cusp m := by
  funext x
  unfold Play.cusp cusp
  rw [← hg]
  rfl

variable [c.Ready]

lemma rates : Source.Good c p.base.rates := p.deck.host.feed.rates

lemma cusp_add {u v} (hu : Source.Valid u) (hv : Source.Valid v) :
    p.cusp (u+v) = p.cusp u + p.cusp v :=
  funext fun _ => Source.cusp_add p.rates p.pos
    (hu.playlist.lower le_top) (hv.playlist.lower le_top)

lemma cusp_smul {u} (hu : Source.Valid u) (t : ℝ) :
    p.cusp (t • u) = t • p.cusp u :=
  funext fun _ => Source.cusp_smul p.rates p.pos (hu.playlist.lower le_top) t

lemma linCusp (v : Probe) (hv : Source.Valid v.profile)
    (h : ∀ t, v.g (p.base.ray t) = 0) :
    p.base.linCusp v.feed v.run = p.cusp v.profile := by
  funext x
  unfold Play.linCusp Play.lin
  have eq (t : ℝ) :
      (p.base.withVars (p.base.feed + t • v.feed) (p.base.path + t • v.run)).cusp x =
        p.cusp p.base.profile x + t • p.cusp v.profile x := by
    change (p.base.withVars (p.base.rates + t • 0, p.base.profile + t • v.profile, _)
      (p.g + t • v.g, p.base.slots + t • 0)).cusp x = _
    simp only [smul_zero, add_zero]
    rw [p.cusp_eq, p.cusp_add p.inBox.1 (hv.smul t), p.cusp_smul hv]
    · rfl
    · intro t
      rw [Pi.add_apply, Pi.smul_apply, h, smul_zero, add_zero]
  rw [funext eq, deriv_const_add, deriv_smul_const (c := fun x => x) differentiableAt_id,
    deriv_id'', one_smul]

lemma grid_cusp (δ : ℝ) (f : Key → Source.Profile) (hf : ∀ e, Source.Valid (f e)) (i j) :
    p.cusp (grid δ p.base.profile f i j) =
      grid δ (p.cusp p.base.profile) (fun e => p.cusp (f e)) i j := by
  let R (x : Source.Profile × TenF) := Source.Valid x.1 ∧ p.cusp x.1 = x.2
  have add : ∀ {x y}, R x → R y → R (x + y) := fun hx hy =>
    ⟨hx.1.add hy.1, (p.cusp_add hx.1 hy.1).trans (congrArg₂ (· + ·) hx.2 hy.2)⟩
  have smul : ∀ {x}, R x → ∀ t : ℝ, R (t • x) := fun hx t =>
    ⟨hx.1.smul t, (p.cusp_smul hx.1 t).trans (congrArg _ hx.2)⟩
  have h := grid_closed δ R add smul (x := (p.base.profile, p.cusp p.base.profile))
    ⟨p.inBox.1, rfl⟩ (v := fun e => (f e, p.cusp (f e))) (fun e => ⟨hf e, rfl⟩) i j
  cases i <;> cases j <;> exact h.2

namespace Release

variable {p} (r : p.Release)

def expected : ℋ (Key → TenF) := fun
  | side i a => p.base.linTail (p.voice i a).feed (p.voice i a).run
  | both a b => p.band r.mixed (both a b) ∘ p.φ

lemma tail_fd (e : Key) :
    Ev (e.fd r.δ (fun i j => (r.plays i j).tail) = r.expected e) := by
  evt [r.jets, p.msgs_box] with h hf
  have hr i j t := (h i j t).value
  have zero t : p.band r.mixed e (p.base.ray t) = 0 := by
    rw [← r.metric_fd, e.apply, show (fun i j => (r.plays i j).g (p.base.ray t)) = _
      from funext fun i => funext fun j => hr i j t]
    exact e.const ..
  have hc : (fun i j => (r.plays i j).cusp) =
      grid r.δ (p.cusp p.base.profile) (fun e => p.cusp (p.msgs e)) := by
    funext i j
    exact (p.cusp_eq _ _ _ (hr i j)).trans (p.grid_cusp _ _ (fun e => (hf e).1) ..)
  unfold Play.tail
  rw [e.sub, r.comp_fd, hc, grid_fd r.ne]
  cases e with
  | both a b =>
    rw [show p.msgs (both a b) = 0 from rfl, p.cusp_zero, sub_zero]; rfl
  | side i a =>
    rw [expected, Play.linTail,
      p.linCusp _ (hf (side i a)).1 zero,
      funext (p.base.linG_fixed (z := (p.voice i a).run) rfl)]
    rfl

lemma tail (i j) (h : i ≠ none ∨ j ≠ none) :
    CMod p.K (c.r + 17000) (Cube.diff r.δ (fun i j => (r.plays i j).tail) i j) := by
  obtain ⟨e, rfl, rfl⟩ := Key.of_nonzero h
  have g : CMod p.K (c.r + 17000) (r.expected e) := by
    cases e with
    | both a b => exact p.comp_mod (r.album.mixed_mod a b _)
    | side i a =>
      obtain ⟨s, hs, hb⟩ := (p.good i a).tail
      exact ⟨s, hs, hb.mono fun b => b.lower (by omega)⟩
  obtain ⟨s, hs, hb⟩ := g
  refine ⟨s, hs, ?_⟩
  evt [r.tail_fd e, hb] with he b
  rw [← Key.fd, he]
  exact b

end Release

/-! ## Reprise in aligned coordinates -/

abbrev floor := interior p.arena

omit [c.Ready] in
lemma floor_eq : p.floor = interior p.D.wedge := p.interior_arena

/-- Interior observer with a standard limit, both in aligned coordinates. -/
structure Spot (x : Pt) (y : ℋ Pt) : Prop where
  mem : x ∈ p.floor
  cv : Cv y x

variable {p} {x : Pt} {y : ℋ Pt}

omit [c.Ready] in section

lemma Spot.inside (h : p.Spot x y) : Ev (y ∈ p.floor) := h.cv.ev (isOpen_interior.mem_nhds h.mem)
lemma Spot.arena (h : p.Spot x y) : x ∈ p.arena := interior_subset h.mem

end

lemma Spot.room (h : p.Spot x y) : p.Room x (p.φ y) := by
  refine p.room_of (h.cv.post (p.charts.phi_reg _).continuousAt) (h.inside.mono fun a => ?_)
  apply p.interior_domain.mpr
  rwa [show p.ψ (p.φ y) = y from p.charts.psi_phi y]

namespace Release

variable (r : p.Release)

omit [c.Ready] in
lemma pull_fd [Cur] (e : Key) :
    e.fd r.δ (pullCube r.plays) = pullTen p.φ (p.band r.mixed e) := by
  funext z
  rw [carryTensor_eq, ← r.metric_fd, e.apply, e.apply,
    ← ContinuousLinearMap.coe_coe, e.map]
  congr 1
  funext i j
  exact carryTensor_eq ..

lemma symbol (h : p.Spot x y) (i j) :
    Fast p.K y (p.K.val^10) (Cube.diff r.δ (pullCube r.plays) i j) := by
  have hn := h.room.1
  have hp := h.arena.2
  have hr := p.charts.phi_reg x
  rcases slots_cases i j with ⟨rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact pullsym h.cv hr (by dominance) ((hn.fast hp hn.bed_g).mono (by dominance))
  · conv_rhs => ext; rw [← Key.fd, r.pull_fd]
    refine pullsym h.cv hr (by dominance) ?_
    cases e with
    | side i a => exact ((hn.line_fast hp i).apply a).mono (by dominance)
    | both a b => exact (((r.album.speed _).apply a).apply b).mono (by dominance)

end Release
end Show

/-! ## Hearing a cube -/

/-- The lines and beats of a cube of lab or aligned metrics. -/
def vocal (δ : ℝ) (u : Cube TenF) (i : Bool) : Two :=
  fun y a => (side i a).fd δ u y

def chorus (δ : ℝ) (u : Cube TenF) : FourVoices :=
  fun y a b => (both a b).fd δ u y

lemma color_diff (δ : ℝ) (u : Cube TenF) (i j x l) :
    Cube.diff δ (color u) i j x l = Complex.ofReal (Cube.diff δ u i j x l) := by
  simp only [← Cube.diff_apply]
  exact (Cube.map_diff _ Complex.ofRealAm.toLinearMap ..).symm

lemma single_eq (δ : ℝ) (u : Cube TenF) (i : Bool) :
    single δ u i = fun x => combine (vocal δ u i x) := by
  have : single δ u i =
      (side i false).fd δ (color u) + Complex.I • (side i true).fd δ (color u) := by cases i <;> rfl
  rw [this]
  funext x l
  simp only [Pi.add_apply, Pi.smul_apply, Key.fd, color_diff, combine_apply, smul_eq_mul]
  have aux (a b : ℝ) : (a : ℂ) + Complex.I * b = ⟨a, b⟩ := by
    apply Complex.ext <;> simp
  exact aux ..

lemma mixed_eq (δ : ℝ) (u : Cube TenF) :
    mixed δ u = fun x => combine (diag true (chorus δ u x)) := by
  rw [mixed, Cube.beat_eq]
  funext x l
  simp only [Pi.add_apply, Pi.smul_apply, color_diff, combine_apply, smul_eq_mul,
    diag_real, diag_imag, show sign true = 1 from rfl, one_smul]
  have aux (a b c d : ℝ) :
      (a : ℂ) + Complex.I * b + Complex.I * (c + Complex.I * d) = ⟨a-d, c+b⟩ := by
    apply Complex.ext <;> simp [add_comm, sub_eq_add_neg]
  exact aux ..

lemma mute_reg (δ : ℝ) {f : Tone} {φ : ScalF} {x}
    (hf : CAt ⊤ f x) (hp : CAt ⊤ φ x) :
    CAt ⊤ (mute δ φ f) x :=
  (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hp)).cexp.smul hf

namespace Show

variable {p : Show c} {r : p.Release} {u : ℋ (Cube TenF)} {x : Pt} {y : ℋ Pt}

abbrev Close (r : p.Release) (u : ℋ (Cube TenF)) :=
  Transfer p.D p.K r.J r.plays u

namespace Close

variable (g : Close r u)
include g

/-! ## Wave estimates after transfer

Test internally at Spots. FD side pair is the old single (pullback,
i.e. chord) up to silence. Thus, in half, demodulated wave is
close to the prescribed tone. Mixed four-voice block is the mixed
field pulled back, again up to silence. -/

lemma smooth_fd : Ev (∀ e : Key, COn ⊤ (e.fd r.δ u) p.floor) := by
  evt [g.smooth] with h
  intro e z hz
  exact e.closed _ (fun f => CAt ⊤ f z) (fun h h' => h.sub h')
    (fun h a => contDiffAt_const.smul h) (fun i j => h i j z (p.floor_eq ▸ hz))

lemma smooth_single (i) : Ev (COn ⊤ (single r.δ u i) p.floor) := by
  evt [g.smooth_fd] with h
  rw [single_eq]
  exact fun z hz => (combine (ι := IdS)).contDiff.contDiffAt.comp z
    (contDiffAt_pi.mpr fun a => h (side i a) z hz)

lemma smooth_mixed : Ev (COn ⊤ (Beat.mixed r.δ u) p.floor) := by
  evt [g.smooth_fd] with h
  rw [mixed_eq]
  exact fun z hz => (combine (ι := IdS)).contDiff.contDiffAt.comp z
    ((diag (E := T) true).contDiff.contDiffAt.comp z (contDiffAt_pi.mpr fun a =>
      contDiffAt_pi.mpr fun b => h (both a b) z hz))

lemma error (h : p.Spot x y) (e : Key) :
    Silent p.K y (e.fd r.δ u - pullTen p.φ (p.band r.mixed e)) := by
  conv_rhs => ext; rw [← r.pull_fd]
  exact Muffled.of_fast (g.tiny _ _ y x (p.floor_eq ▸ h.mem) h.cv)

lemma errV (h : p.Spot x y) (i) :
    Silent p.K y (vocal r.δ u i - p.chord i) :=
  Muffled.pi fun a => g.error h (side i a)

lemma quiet_of_lab [c.Ready] (h : p.Spot x y) (e : Key)
    (f : Silent p.K (p.φ y) (p.band r.mixed e)) :
    Silent p.K y (e.fd r.δ u) := by
  have b : Silent p.K y (pullTen p.φ (p.band r.mixed e)) :=
    fun a => pullsym h.cv (p.charts.phi_reg x) .refl (f a)
  exact ((g.error h e).add b).congr
    (Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))

lemma quietV [c.Ready] (h : p.Spot x y) {i}
    (hx : x ∉ p.d.tubes i p.aperture) :
    Silent p.K y (vocal r.δ u i) :=
  Muffled.pi fun a => g.quiet_of_lab h (side i a)
    ((h.room.1.line_silent h.arena.2 hx).proj a)

lemma quietC [c.Ready] (h : p.Spot x y) (hx : x ∉ p.active) :
    Silent p.K y (chorus r.δ u) :=
  Muffled.pi fun a => Muffled.pi fun b => g.quiet_of_lab h (both a b)
    (((r.album.off h.room hx).proj a).proj b)

end Close

namespace Close

variable [c.Ready] (g : Close r u)
include g

lemma hit_sym (h : p.Spot x y) {i} (hx : x ∈ p.half i) :
    Slow p.K y (p.K.val ^ (-1/8 : ℝ)) (mute p.K.val (p.note i) (single r.δ u i) - p.tone i) := by
  have a := h.room.1.leading hx
  conv at a => arg 2; ext; rw [show p.ψ (p.φ y) = y from p.charts.psi_phi y]
  have hp := fixed_slow (K := p.K) h.cv (p.note_moves (p.half_sub hx)).reg
  have err := solo_iff.mp ((g.errV h i).solo hp (-1/8))
  refine (err.add (a.mono (by unfold Focus.a; dominance))).congr ?_
  evt []
  refine Eventually.of_forall fun z => ?_
  simp only [single_eq, Pi.sub_apply, mute, ContinuousLinearMap.map_sub, smul_sub]
  rw [sub_add_sub_cancel]
  rfl

lemma duet (h : p.Spot x y) (hs : x ∈ p.slab) (hx : ∀ i, x ∈ p.d.punct i p.w) :
    Duo p.K y 1 (p.note false) (p.note true) (chorus r.δ u) := by
  have hp i := fixed_slow (K := p.K) h.cv (p.note_moves (hx i)).reg
  by_cases ha : x ∈ p.active
  · have both_here := (r.album.seat h.room hs).mix ha
    have t := (both_here.comp
      (fixed_fits (t := 1) h.cv (p.charts.phi_reg x) .refl)).map
        (fixed_slow h.cv (strap_reg (p.charts.phi_reg x)))
    have e (i) : p.score i ∘ p.φ = p.note i :=
      funext fun z => congrArg (p.note i) (p.charts.psi_phi z)
    simp_rw [e] at t
    let v : ℋ FourVoices := fun z a b => strap p.φ z (r.mixed (p.φ z) a b)
    have d : Silent p.K y (chorus r.δ u - v) := by
      refine Muffled.pi fun a => Muffled.pi fun b => (g.error h (both a b)).congr ?_
      evt []
      apply Eventually.of_forall; intro z
      simp only [Pi.sub_apply, carryTensor_eq]
      rfl
    refine (((d.duo (hp _) (hp _) 0).mono (by dominance)).add
      (t.mono (by dominance))).congr ?_
    exact Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
  · exact ((g.quietC h ha).duo (hp _) (hp _) 0).mono (by dominance)

end Close

/-! ## From Spot estimates to Beat patches -/

structure Patch (p : Show c) (q : Pt → Prop) (U : Set Pt) : Prop where
  floor : U ⊆ p.floor
  mem : ∀ x ∈ U, q x
  test (y : ℋ Pt) (_ : Ev (y ∈ U)) : ∃ x, p.Spot x y ∧ q x

lemma patch_basis {q : Pt → Prop} (hx : x ∈ p.floor) (hq : ∀ᶠ z in 𝓝 x, q z) :
    ∀ᶠ U in patches x, p.Patch q U := by
  obtain ⟨B, xB, sub, kB⟩ := LocallyCompactSpace.local_compact_nhds x
    (p.floor ∩ {z | q z}) (inter_mem (isOpen_interior.mem_nhds hx) hq)
  filter_upwards [patches_subset xB] with U u
  refine ⟨fun _ z => (sub (u z)).1, fun _ z => (sub (u z)).2, fun y hy => ?_⟩
  obtain ⟨z, hz, cv⟩ := exists_cv_mem kB (hy.mono fun g => u g)
  exact ⟨z, ⟨(sub hz).1, cv⟩, (sub hz).2⟩

variable {q : Pt → Prop} {U : Set Pt}

lemma Patch.slow (h : p.Patch q U) {f : ℋ Tone} {a : ℝ}
    (hf : Ev (COn ⊤ f U))
    (hs : ∀ z y, p.Spot z y → q z → Slow p.K y (p.K.val ^ a) f) :
    Beat.Bound p.K U 0 a f := by
  refine ⟨hf, fun y hy => ?_⟩
  obtain ⟨z, t, hz⟩ := h.test y hy
  simp only [Real.rpow_zero]
  exact hs z y t hz

lemma Patch.tiny (h : p.Patch q U) {f : ℋ Tone}
    (hf : Ev (COn ⊤ f p.floor))
    (hs : ∀ z y, p.Spot z y → q z → Silent p.K y f) :
    Tiny p.K U f := by
  refine fun a => ⟨hf.mono fun s _ z => s _ (h.floor z), fun y hy => ?_⟩
  obtain ⟨z, t, hz⟩ := h.test y hy
  simp only [Real.rpow_one]
  exact (hs z y t hz).fast a

namespace Close
open scoped Price

variable [c.Ready] (g : Close r u)
include g

lemma leads (hx : x ∈ p.floor) {i} (hi : p.half i ∈ 𝓝 x) :
    let f : ℋ Tone := mute p.K.val (p.note i) (single r.δ u i)
    ∀ᶠ U in patches x, Beat.Bound p.K U 0 0 f ∧
      COn ⊤ (p.tone i) U ∧ Beat.Bound p.K U 0 (-1/8) (f - p.tone i) := by
  intro f
  filter_upwards [patch_basis hx hi] with U h
  have hr : COn ⊤ (p.tone i) U :=
    fun z hz => p.tone_reg (interior_subset (h.floor hz)).1 (h.mem z hz)
  have hf : Ev (COn ⊤ f U) :=
    (g.smooth_single i).mono fun s z hz =>
      mute_reg _ (s z (h.floor hz)) (p.note_moves (p.half_sub (h.mem z hz))).reg
  refine ⟨h.slow hf ?_, hr, h.slow (hf.mono fun s z hz => (s z hz).sub (hr z hz))
    (fun _ _ t hz => g.hit_sym t hz)⟩
  intro z y t hz
  simp only [Real.rpow_zero]
  exact (((g.hit_sym t hz).mono (by dominance)).add
    (fixed_slow t.cv (p.tone_reg t.arena.1 hz))).congr
    (Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))

lemma carries (hx : x ∈ p.floor) {i} (hi : p.half i ∈ 𝓝 x) :
    Carries p.K (single r.δ u i) (p.note i) x :=
  (g.leads hx hi).mono fun _ b => b.1

lemma carries_pair (hx : x ∈ p.floor) (hs : |x 0| < p.L/2) (hi : ∀ i, p.half i ∈ 𝓝 x) :
    CarriesPair p.K r.δ u p.note x := by
  refine ⟨fun i => g.carries hx (hi i), ?_⟩
  have near : ∀ᶠ z in 𝓝 x, z ∈ p.slab ∧ ∀ i, z ∈ p.d.punct i p.w := by
    refine Eventually.and ?_ (eventually_all.mpr fun i => mem_of_superset (hi i) p.half_sub)
    exact (continuous_apply 0).abs.continuousAt.eventually (ge_mem_nhds hs)
  filter_upwards [patch_basis hx near] with U h
  refine h.slow (g.smooth_mixed.mono fun s z hz => ?_) ?_
  · have reg i := (p.note_moves ((h.mem z hz).2 i)).reg
    exact mute_reg _ (s z (h.floor hz)) ((reg _).add (reg _))
  · rintro z y t ⟨hl, hp⟩
    have b := solo_iff.mp (g.duet t hl hp true)
    simp only [mix, show sign true = 1 from rfl, one_smul] at b
    simp_rw [Real.rpow_zero, mixed_eq]
    exact b

lemma quiet (hx : x ∈ p.floor) (hi : ∀ i, x ∉ p.d.tubes i p.aperture) :
    Quiet p.K r.δ u x := by
  have off : ∀ᶠ z in 𝓝 x, ∀ i, z ∉ p.d.tubes i p.aperture := by
    refine eventually_all.mpr fun i => ?_
    have nc : x ∉ closure (p.d.tubes i p.aperture) :=
      fun b => hi i ((p.sound i).tubes_closed p.deck (p.ap_lt.le.trans p.wide)
        ⟨b, (interior_subset hx).2⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds nc] with z hz
    exact fun s => hz (subset_closure s)
  filter_upwards [patch_basis hx off] with U h
  constructor
  · refine fun i => h.tiny (g.smooth_single i) fun z _ t hz => ?_
    simp_rw [single_eq]
    exact (g.quietV t (hz i)).clm combine
  · refine h.tiny g.smooth_mixed fun z _ t hz => ?_
    simp_rw [mixed_eq]
    have ha : z ∉ p.active := fun b => hz true (b.2 true)
    exact ((g.quietC t ha).clm (diag true)).clm combine

omit [c.Ready] g in
lemma half_near (hx : x ∈ p.floor) {i} (hi : x ∈ p.d.punct i 0) :
    p.half i ∈ 𝓝 x :=
  p.open_wider (interior_subset hx) hi (half_pos p.setup.wpos) p.half_lt.le

theorem waveforms : Waveforms p.s p.mode p.trip p.a p.d.phase p.d.F p.ε p.K r.δ u where
  probe i t m := by
    obtain ⟨a, b⟩ := p.setup.probe i t m
    exact g.carries a.mem (half_near a.mem b)
  hit i :=
    let hx := p.setup.event.mem
    ⟨_, p.hit i, (g.leads hx (half_near hx (p.setup.event_punct i))).mono fun _ b => b.2⟩
  arc t m := by
    have hx := (p.setup.listen t m).mem
    by_cases h : ∀ i, (p.trip.listen p.s t).1 ∉ p.d.tubes i p.aperture
    · exact .inl (g.quiet hx h)
    push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨ht, b, f⟩ := p.focused.arc i t m hi
    refine .inr ⟨ht, g.carries_pair hx ?_ fun l => mem_interior_iff_mem_nhds.mp (f l)⟩
    change |t| < p.s.L / 2
    price only [b, abs_nonneg t]

/-! ## Tail decay

In forward mode, all nonconstant FD values become negligible on a
tail tube. Here there needn't be any Spot with limit in the interior;
use the separate low estimate from Transfer. The forced solution itself
already fades: use the weighted dark estimate on each side; for a mixed
FD use literal vanishing.
-/

lemma low_fade (hy : Ev (y ∈ p.floor ∧ y ∉ p.audibleSet)) (hd : ∀ i, p.Dim i y)
    (e : Key) : p.K.Negl (e.fd r.δ u y) := by
  have inside := hy.mono fun h => h.1
  have low : p.K.Negl (e.fd r.δ (pullCube r.plays) y) := by
    conv_rhs => ext; rw [r.pull_fd]
    cases e with
    | side i b =>
      intro a
      refine Scale.bd_iff_dom.mpr (((p.good i b).dark _ p.b_ap y (hd i).1 (hd i).2 a).val.trans ?_)
      have rp := inside.mono fun h => p.root.rho_pos (interior_subset h).2
      change p.K.g.Dom (p.K.val^a * p.j.ρ y ^ p.j.m) (p.K.val^a)
      dominance only [rp, p.root.rho_unit (P := p.K.g) y, p.m_large]
    | both b b' =>
      refine Scale.Negl.zero.congr ?_
      evt [hy, r.album.sleeps] with hz sleep
      have h := sleep (p.φ y) (by rw [show p.ψ (p.φ y) = y from p.charts.psi_phi y]; exact hz.2)
      have zero : p.band r.mixed (both b b') (p.φ y) = 0 :=
        congrFun (congrFun (h.self_of_nhds ⟨y, (interior_subset hz.1).1, rfl⟩) b) b'
      rw [carryTensor_eq, zero, ContinuousLinearMap.map_zero]
  have diff : p.K.Negl (e.fd r.δ u y - e.fd r.δ (pullCube r.plays) y) :=
    g.low _ _ _ (p.floor_eq ▸ inside)
  exact (diff.add low).congr (Ev.all (sub_add_cancel ..))

theorem fades (m : p.mode = .forward) :
    ∃ U ∈ 𝓝 p.trip.z, ∃ t : ℝ, ∀ z : ℋ Z, Ev (z ∈ tailTube p.s U t) →
      ∀ i j, (i ≠ none ∨ j ≠ none) → p.K.Negl (Cube.diff r.δ u i j z.1) := by
  obtain ⟨U, hU, t, d, hd, tube⟩ := p.setup.tail m
  refine ⟨U, hU, t, fun z hz i j h => ?_⟩
  obtain ⟨e, rfl, rfl⟩ := Key.of_nonzero h
  have hy := hz.mono (tube z)
  refine g.low_fade (hy.mono fun f => ⟨f.1, fun a => (f.2 true).1 (a true)⟩) (fun i => ?_) e
  have narrow := p.b_ap.le.trans p.ap_lt.le
  exact ⟨hy.mono fun f => ⟨interior_subset f.1, fun h => (f.2 i).1 (p.tubes_mono i p.ap_lt.le h)⟩,
    d, hd, hy.mono fun f y a => (f.2 i).2 y (Focus.Job.vertices_mono narrow a)⟩

end Close

end Show

/-! ## Result -/

namespace Show

theorem result [c.Ready] (p : Show c) :
    ∃ J u, Approx p.s p.D p.d.box p.mode p.trip p.a p.d.phase p.d.F p.ε p.K J u := by
  let r := p.release.some
  refine ⟨r.J, r.plays, {
    isStep := r.step
    center := Ev.all rfl
    fixed := Ev.all (fun _ _ => ⟨rfl, rfl, rfl⟩)
    solves := r.solves
    profile := r.profile
    msg i j h n := ?_
    force i j := ?_
    metric i j h := ?_
    tail := r.tail
    sym i j _ _ h cv := r.symbol ⟨p.floor_eq.symm ▸ h, cv⟩ i j
    wave := Close.waveforms
    fades := Close.fades
  }⟩
  · obtain ⟨e, rfl, rfl⟩ := Key.of_nonzero h
    conv_rhs => ext; rw [← Key.fd, r.msg_fd]
    cases e with
    | side i a => exact (p.good i a).msg n
    | both => exact ⟨0, .zero, Ev.all CBd.zero⟩
  · rcases Release.slots_cases i j with ⟨rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨0, .zero, Ev.all CBd.zero⟩
    · exact ⟨_, r.cost, r.pressed.mono fun h => by rw [← Key.fd, r.force_fd]; exact h.force e⟩
  · obtain ⟨e, rfl, rfl⟩ := Key.of_nonzero h
    conv_rhs => ext; rw [← Key.fd, r.comp_fd]
    exact p.comp_mod (r.album.band_mod e)

end Show

-- end internal

/-- Build a forced cube for a good setup (`Approx`). -/
public theorem approximate [c.Ready] {s : Station c} {R : ℝ} {m : Mode} {r : Trip}
    {d : Setup s} {a : Bool → Target} {ε : ℝ}
    (hd : d.Good R m r) (ha : r.Aims s a) (he : 0 < ε) (K : Scale) :
    ∃ J p, Approx s d.D d.box m r a d.phase d.F ε K J p := /-impl-/ by
  exact Show.create
    (fun s m r d a ε K => ∃ J p, Approx s d.D d.box m r a d.phase d.F ε K J p)
    (fun p => p.result) hd ha he K

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet
