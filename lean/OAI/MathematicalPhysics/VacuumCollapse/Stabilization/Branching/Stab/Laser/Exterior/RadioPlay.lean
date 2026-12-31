module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Repeats
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Audio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserVenue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPageJet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Playback on the exterior domains

Exact twist, smoothness and vanishing above and below the active
band. Also tape bookkeeping for joint estimates.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open scoped SmoothBranching.Weyl.Fast

variable {θ : Turf}

/-! ## Twisted tapes -/

lemma Turns.seminorm {E : Type} [AddCommGroup E] [Module ℝ E]
    {z : ℂ} {x y : Duo E} (h : Turns z x y) (p : Seminorm ℝ E) (j : Bool) :
    p (y j) ≤ ‖z‖ * (p (x false) + p (x true)) := by
  have hz : ‖Duo.key j * z‖ = ‖z‖ := by cases j <;> simp [Duo.key]
  rw [h j, zMix_def, mul_add, ← hz]
  refine (map_sub_le_add ..).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (apply_nonneg _ _))
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (apply_nonneg _ _))

section
open Branching.Cusp SmoothBranching.Cusp
variable {P R : ℝ} {z : ℂ} {p : Duo RunList}

lemma Repeats.fed (h : Repeats z 1 univ p)
    (hp : ‖z‖ = 1 ∨ p = 0) (hR : 0 < R)
    (hb : ∀ i j, Page.In R (p i j)) (i : Bool) :
    Fed θ P (p i) := by
  rcases hp with hp | rfl
  · let r := Weyl.size (θ.S ^ 4) (p false 0) + Weyl.size (θ.S ^ 4) (p true 0)
    have hz : z ≠ 0 := norm_ne_zero_iff.mp (hp ▸ one_ne_zero)
    refine ⟨R, hR, r, fun j => ⟨hb i j, ?_⟩⟩
    have g : Turns (z ^ j) (fun i => p i 0) (fun i => p i j) := by
      simpa using h.zsmul hz (by simp) j 0 trivial
    have hle := g.seminorm (Weyl.size (θ.S ^ 4)) i
    rw [norm_zpow, hp, one_zpow, one_mul] at hle
    exact hle.trans (le_mul_of_one_le_right ((Weyl.size_nonneg _ _).trans hle)
      (Real.one_le_exp (by positivity)))
  · exact fed_zero

lemma tsupport_long_box {f : Page} (hb : Function.support f ⊆ Page.box R) :
    tsupport (Page.long θ f) ⊆ Page.box R :=
  (Page.tsupport_long ..).trans (closure_minimal hb (Page.isClosed_box _))

lemma Repeats.long (h : Repeats z 1 univ p) (θ) :
    Repeats z 1 univ (fun i j => Page.long θ (p i j)) :=
  h.map (Page.long θ).toLinearMap

lemma Repeats.fed_long (h : Repeats z 1 univ p)
    (hp : ‖z‖ = 1 ∨ p = 0) (hR : 0 < R)
    (hb : ∀ i j, Function.support (p i j) ⊆ Page.box R) (i : Bool) :
    Fed θ P (fun j => Page.long θ (p i j)) := by
  refine (h.long θ).fed (hp.imp_right ?_) hR (fun i j x hx =>
    (tsupport_long_box (θ := θ) (hb i j) (subset_closure hx)).1) i
  rintro rfl
  exact funext fun _ => funext fun _ => map_zero _

end

/-! ## Echo law -/

section
open Branching.Cusp SmoothBranching.Cusp
variable [Engine] [EmitAPI]
variable (hθ : θ.Valid) {cut P : ℝ} (hP : 0 < P)
variable {i : Input θ} (hi : i.Well cut univ)
variable {p : RunList} (hp : Fed θ P p)
variable (hsi : i.shift P = i) (hsp : ∀ j, p (j+1) = p j)
include hθ hP hi hp hsi hsp

lemma echo_play :
    Function.Periodic (i.play cut P p).uncurry (tx P 0) := by
  intro x
  have h := EmitAPI.shift hθ hP hp 1 (t := x 0) (hi.view trivial)
  simp only [Int.cast_one, one_mul, hsi, hsp] at h
  rw [Ground.uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, ← h]
  rfl

lemma echo_dplay {z : ℂ} {v : Duo (Input θ)} {dp : Duo RunList}
    (hv : Turns z v (fun k => (v k).shift P))
    (hd : ∀ k, Fed θ P (dp k))
    (he : Repeats z 1 univ dp) :
    Repeats z (tx P 0) univ (fun k => (i.dplay (v k) cut P p (dp k)).uncurry) := by
  have hj : Turns z (fun k => i.dplay (v k) cut P p (dp k))
      (fun k => i.dplay ((v k).shift P) cut P p (fun j => dp k (j+1))) :=
    (hv.map ((i.dplay₁ cut P).flip p)).add
      ((repeats_univ.mp he).map (i.play cut P))
  intro x _
  refine ((hj.apply (x 0)).apply (sp x)).congr (fun _ => rfl) (fun k => ?_)
  have h := EmitAPI.dshift hθ hP hp (hd k) 1 (v := v k) (t := x 0) (hi.view trivial)
  simp only [Int.cast_one, one_mul, hsi, hsp] at h
  beta_reduce
  rw [Ground.uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, ← h]

end

/-! ## Smoothness -/

section
open Branching.Cusp SmoothBranching.Cusp
variable {i : Input θ}

structure ClearStem (i : Input θ) : Prop where
  q : ContDiff ℝ ∞ i.q
  u : ContDiff ℝ ∞ i.u.uncurry

lemma ClearStem.tip (h : ClearStem i) : ContDiff ℝ ∞ i.tip :=
  contDiff_iff_contDiffAt.mpr fun _ => Frame.Slot.cd_pt h.q.contDiffAt.fst contDiffAt_id

lemma ClearStem.view (h : ClearStem i) : ContDiff ℝ ∞ i.view :=
  contDiff_const.prodMk (h.q.prodMk (h.u.comp h.tip))

lemma ClearStem.dview (h : ClearStem i) {v : Input θ} (hv : ClearStem v) :
    ContDiff ℝ ∞ (i.dview v) :=
  contDiff_const.prodMk (hv.q.prodMk ((hv.u.comp h.tip).add
    (((h.u.fderiv_right le_rfl).comp h.tip).clm_apply
      (contDiff_iff_contDiffAt.mpr fun _ =>
        Frame.Slot.cd_pt hv.q.contDiffAt.fst contDiffAt_const))))

variable [Engine] [EmitAPI]
variable (hθ : θ.Valid) {cut P : ℝ} (hP : 0 < P)
variable (hi : i.Well cut univ) (hg : ClearStem i)
variable {p : RunList} (hp : Fed θ P p) (hs : ShortTape p)
variable {x : V 4} (hx : ‖sp x‖ ≤ 0.6) (hne : sp x ≠ (i.frame (x 0)).X 0)
include hθ hP hi hg hp hs hx hne

lemma cd_play : ContDiffAt ℝ ∞ (i.play cut P p).uncurry x := by
  unfold Ground.uncurry
  simp only [EmitAPI.play, tx_sp]
  exact (EmitAPI.off_short hθ hP hp hs (hi.view trivial) hx hne).1.comp x
    (contDiffAt_id.prodMk (hg.view.comp (contDiff_apply ℝ ℝ 0)).contDiffAt)

lemma cd_dplay {v : Input θ} (hv : ClearStem v)
    {dp : RunList} (hd : Fed θ P dp) (hds : ShortTape dp) :
    ContDiffAt ℝ ∞ (i.dplay v cut P p dp).uncurry x := by
  unfold Ground.uncurry
  simp only [EmitAPI.dplay hθ hP p dp (hi.view trivial), tx_sp]
  have hz : ContDiffAt ℝ ∞ (fun y => (y, i.view (y 0))) x :=
    contDiffAt_id.prodMk (hg.view.comp (contDiff_apply ℝ ℝ 0)).contDiffAt
  exact ((((EmitAPI.off_short hθ hP hp hs (hi.view trivial) hx hne).1.fderiv_right le_rfl).comp
    x hz).clm_apply (contDiffAt_const.prodMk ((hg.dview hv).comp
      (contDiff_apply ℝ ℝ 0)).contDiffAt)).add
    ((EmitAPI.off_short hθ hP hd hds (hi.view trivial) hx hne).1.comp x hz)

end

namespace Board

open Branching.Wedge SmoothBranching.Wedge Branching.Cusp SmoothBranching.Cusp
variable (B : Board θ)

/-! ## Use on the board -/

structure Auditorium : Prop where
  valid : θ.Valid
  pos : 0 < B.P
  settings : Function.Periodic B.τ.tip.s B.P
  venue_pos : 0 < B.venue
  box : Page.box (B.venue + 4) ⊆ B.M.cone B.τ.rates
  clear {l} : B.Fitted l → ∀ x ∈ B.now l, ‖sp x‖ ≤ 0.6 ∧ sp x ≠ (l.frame (x 0)).X 0
  small {l} : B.Fitted l → ∀ z ∈ B.top ∪ B.S.lower, ‖sp (Frame.chart l.frame z)‖ ≤ 0.6

structure Play (l : Lilt θ) (p : RunList) : Prop where
  fit : B.Fitted l
  under : ContDiff ℝ ∞ l.under
  well : (B.stem l).Well B.τ.cut univ
  slot_echo : Repeats 1 B.P univ (fun _ => l.slots)
  under_echo : Repeats 1 (tx B.P 0) univ (fun _ => l.under)
  pages_echo : Repeats 1 1 univ (fun _ => p)
  box (j) : Function.support (p j) ⊆ Page.box (B.venue + 4)

structure PlayPair (z : ℂ) (d : Duo (Lilt θ)) (dp : Duo RunList) : Prop where
  slots (i) : ContDiff ℝ ∞ (d i).slots
  under (i) : ContDiff ℝ ∞ (d i).under
  slot_echo : Repeats z B.P univ (fun i => (d i).slots)
  under_echo : Repeats z (tx B.P 0) univ (fun i => (d i).under)
  pages_echo : Repeats z 1 univ dp
  box (i j) : Function.support (dp i j) ⊆ Page.box (B.venue + 4)
  pin : ‖z‖ = 1 ∨ dp = 0

structure Ring (l : Lilt θ) (f : Next.TenField) : Prop where
  cd : ∀ x ∈ B.now l, ContDiffAt ℝ ∞ f x
  high (z) : z ∈ B.top → f (Frame.chart l.frame z) = 0
  low (z) : z ∈ B.S.lower → f (Frame.chart l.frame z) = 0

structure RingPair (l : Lilt θ) (z : ℂ) (f : Duo Next.TenField) : Prop where
  ring (i) : B.Ring l (f i)
  echo : Repeats z (tx B.P 0) univ f

variable {B} {l : Lilt θ} {p : RunList} {z : ℂ} {d : Duo (Lilt θ)} {dp : Duo RunList}

lemma Play.clear (h : B.Play l p) : ClearStem (B.stem l) where
  q := h.fit.slots_cd
  u := (Ground.uncurry_curry _).symm ▸ h.under

lemma PlayPair.clear (h : B.PlayPair z d dp) (i : Bool) : ClearStem (B.dStem (d i)) where
  q := h.slots i
  u := (Ground.uncurry_curry _).symm ▸ h.under i

lemma Play.shift (h : B.Play l p) (a : B.Auditorium) :
    (B.stem l).shift B.P = B.stem l := by
  refine Prod.ext rfl (Prod.ext (funext a.settings)
    (Prod.ext (funext fun t => funext fun x => ?_)
      (funext (repeats_one_univ_diag.mp h.slot_echo))))
  change l.under (tx (t+B.P) x) = _
  simpa only [← tx_add, add_zero] using! repeats_one_univ_diag.mp h.under_echo (tx t x)

lemma PlayPair.shift (h : B.PlayPair z d dp) :
    Turns z (fun i => B.dStem (d i)) (fun i => (B.dStem (d i)).shift B.P) := by
  have hu : Turns z (fun i => (B.dStem (d i)).u)
      (fun i => ((B.dStem (d i)).shift B.P).u) := by
    refine Turns.pi (fun t => Turns.pi (fun x => ?_))
    simpa only [← tx_add, add_zero] using! h.under_echo (tx t x) trivial
  exact Turns.zero.prodMk (Turns.zero.prodMk (hu.prodMk (repeats_univ.mp h.slot_echo)))

lemma cone_clear (B : Board θ) (z) (hz : z ∈ B.top ∪ B.S.lower) :
    sp z ∉ B.M.cone B.τ.rates := by
  rintro ⟨h, hl, hu⟩
  change 0 < B.S.ρ (sp z) at h
  change z 1 ≤ (B.M.hi - _) * B.S.ρ (sp z) at hu
  change (B.M.lo + _) * B.S.ρ (sp z) ≤ z 1 at hl
  rcases hz with ⟨-, hz⟩ | ⟨-, -, -, hz⟩
  · linarith
  · change z 1 < B.S.ρ (sp z) * B.M.lo at hz
    linarith

namespace Auditorium

variable (a : B.Auditorium)
include a

lemma of_hushed (hf : B.Fitted l) {f : Ground (EAlg.Ten ℝ)}
    (h : B.M.Hushed (Wedge.View.slot B.τ.rates l.frame) f) (z) (hz : z ∈ B.top ∪ B.S.lower) :
    f.uncurry (Frame.chart l.frame z) = 0 := by
  apply h _ (a.small hf z hz)
  have he := congrArg sp (Frame.unchart_chart (z := z) (hf.ok _))
  rw [Frame.unchart, sp_tx] at he
  change (l.frame _).inv _ ∉ B.M.cone B.τ.rates
  exact he.symm ▸ B.cone_clear z hz

lemma pos' : 0 < B.venue + 4 := add_pos a.venue_pos (by norm_num)

lemma short (hp : ∀ j, Function.support (p j) ⊆ Page.box (B.venue + 4)) :
    ShortTape (fun j => Page.long θ (p j)) :=
  ⟨_, a.pos', fun j => tsupport_long_box (hp j)⟩

lemma cone (hp : ∀ j, Function.support (p j) ⊆ Page.box (B.venue + 4)) (j : ℤ) :
    tsupport (Page.long θ (p j)) ⊆ B.M.cone B.τ.rates :=
  (tsupport_long_box (hp j)).trans a.box

lemma fed (h : B.Play l p) : Fed θ B.P (B.packet l p).tape :=
  h.pages_echo.fed_long (.inl norm_one) a.pos' (fun _ => h.box) false

lemma fed_pair (g : B.PlayPair z d dp) (i) : Fed θ B.P (B.pvar (d i) (dp i)).tape :=
  g.pages_echo.fed_long g.pin a.pos' g.box i

section
variable [Engine] [EmitAPI] [FlashAPI]

lemma play (h : B.Play l p) :
    B.RingPair l 1 (fun _ => B.capsule.cusp (B.packet l p)) := by
  have hush := Mold.hushed_play (M := B.M) a.valid a.pos h.well (a.fed h) (a.cone h.box)
  have t := a.of_hushed h.fit hush
  refine ⟨fun _ => ⟨fun x hx => ?_, fun z hz => t z (.inl hz), fun z hz => t z (.inr hz)⟩,
    repeats_one_univ_diag.mpr ?_⟩
  · obtain ⟨bx, ne⟩ := a.clear h.fit x hx
    exact cd_play a.valid a.pos h.well h.clear (a.fed h) (a.short h.box) bx ne
  · exact echo_play a.valid a.pos h.well (a.fed h) (h.shift a)
      (repeats_one_univ_diag.mp (h.pages_echo.long θ))

lemma dplay (h : B.Play l p) (g : B.PlayPair z d dp) :
    B.RingPair l z (fun i => B.capsule.dcusp (B.packet l p) (B.pvar (d i) (dp i))) where
  ring i := by
    have hush := Mold.hushed_dplay (M := B.M) a.valid a.pos h.well (a.fed h) (a.cone h.box)
      (B.dStem (d i)) (a.fed_pair g i) (a.cone (g.box i))
    have t := a.of_hushed h.fit hush
    refine ⟨fun x hx => ?_, fun z hz => t z (.inl hz), fun z hz => t z (.inr hz)⟩
    obtain ⟨bx, ne⟩ := a.clear h.fit x hx
    exact cd_dplay a.valid a.pos h.well h.clear (a.fed h) (a.short h.box) bx ne
      (g.clear i) (a.fed_pair g i) (a.short (g.box i))
  echo := by
    have hx := echo_dplay a.valid a.pos h.well (a.fed h) (h.shift a)
      (repeats_one_univ_diag.mp (h.pages_echo.long θ))
      (v := fun i => B.dStem (d i)) (dp := fun i j => Page.long θ (dp i j))
      g.shift (a.fed_pair g) (g.pages_echo.long θ)
    exact hx

end

/-! ## Joint tape estimates -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Set X} {p : Hy (X → RunList)} {β : Budget}

lemma tapes_of_notes {z : Hy ℂ} {A : Hy ℝ}
    (hp : B.Notes β A z U p)
    (hU : IsOpen U)
    (hb : Ev (∀ x ∈ U, ∀ j, Function.support (p x j) ⊆ Page.box (B.venue + 4)))
    (hz : Ev (‖z‖ = 1 ∨ ∀ x ∈ U, p x = 0)) :
    B.capsule.Tapes β U (fun t => A * fare B.P z t) (fun x j => Page.long θ (p x j)) where
  box := ⟨_, a.pos', hb.mono fun h x hx j => tsupport_long_box (h x hx j)⟩
  clears := hb.mono fun h x hx j => B.M.clears (a.cone (h x hx) j)
  joint x hx j y t := by
    have hj := (hp x hx j y).long (f := fun x => p x j) θ
    rcases ev_or.mp hz with hz | hz
    · exact hj.mono (.of_ev_eq (hz.mono fun hz => by rw [fare_of_unit _ hz, fare_of_unit _ hz]))
    · apply AllJetAt.zero.congr
      filter_upwards [hz, hx] with _ hz hx
      filter_upwards [continuousAt_fst.eventually (hU.eventually_mem hx)] with v hv
      simp [hz v.1 hv]

lemma tapes {z : Hy ℂ}
    (hp : B.Notes β 1 z U p)
    (hU : IsOpen U)
    (hb : Ev (∀ x ∈ U, ∀ j, Function.support (p x j) ⊆ Page.box (B.venue + 4)))
    (hz : Ev (‖z‖ = 1 ∨ ∀ x ∈ U, p x = 0)) :
    B.capsule.Tapes β U (fare B.P z) (fun x j => Page.long θ (p x j)) := by
  simpa only [one_mul] using a.tapes_of_notes hp hU hb hz

lemma tapes_one (hp : B.Notes β 1 1 U p) (hU : IsOpen U)
    (hb : Ev (∀ x ∈ U, ∀ j, Function.support (p x j) ⊆ Page.box (B.venue + 4))) :
    B.capsule.Tapes β U 1 (fun x j => Page.long θ (p x j)) := by
  have h := a.tapes hp hU hb (.of_forall (.inl norm_one))
  have e : fare B.P 1 = 1 := funext (fare_one _)
  simpa only [e] using h

lemma box_venue : Page.box B.venue ⊆ Page.box (B.venue + 4) :=
  Page.box_mono a.venue_pos (le_add_of_nonneg_right (by norm_num))

lemma box_plus : Page.box (B.venue + 2) ⊆ Page.box (B.venue + 4) :=
  Page.box_mono (add_pos a.venue_pos (by norm_num)) (by linarith)

end Auditorium

lemma Axle.auditorium_of_box (a : B.Axle) [Engine] {k}
    (l : B.τ.Live k)
    (hv : 0 < B.venue)
    (hb : Page.box (B.venue + 4) ⊆ B.M.cone B.τ.rates) :
    B.Auditorium where
  valid := l.valid
  pos := a.P_pos
  settings := l.periodic.s
  venue_pos := hv
  box := hb
  clear f x hx := ⟨(a.now_sp f hx).trans (by norm_num), a.now_ne f hx⟩
  small f z hz := by
    refine le_trans (b := 0.25) ?_ (by norm_num)
    rcases hz with hz | hz
    · exact a.top_sp f hz
    · have bz := a.sector_valid.lower_subset hz
      rw [← a.Y_sector f bz]
      exact a.now_sp f ⟨_, a.sector_sub ⟨_, bz, rfl⟩, rfl⟩

lemma Axle.auditorium [Keys] [Album.Base] [Port.Control.Base]
    [Ray.Layout] [Plan] [Mount] [Engine] {e} (a : (board e).Axle)
    (h : Plan.Good e) {k} (l : (board e).τ.Live k) :
    (board e).Auditorium :=
  a.auditorium_of_box l h.venue_pos h.box

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
