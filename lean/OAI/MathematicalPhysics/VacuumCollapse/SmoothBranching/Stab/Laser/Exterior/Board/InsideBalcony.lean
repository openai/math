module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.InsideMixer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Stress

/-!
# Exterior rig: edges

The common wave charts are read only in the overlap. Here the moving
coordinate map is the identity and the primitive wave variables agree
with actual slow, phase (on aperture), and amplitude. Outside the
aperture the phase need not agree -- but then every amplitude used has
zero germ. Since this region is away from the senders, the sample
contribution to the equation increment vanishes there as well.

We also check the rest state. Together with the smooth estimates,
this finishes verification of the small-family part of the engine
interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Topology Ultra
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

set_option genInjectivity false
set_option genSizeOf false

open GlobalK Engine Next EAlg WJ Ray
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {θ : Turf} (B : Board θ)

/-- Geometry used in the common wave charts. -/
structure Seating (φ : Scalar) : Prop extends B.Theatre where
  cube {x} : x ∈ B.D → sp x ∈ Ha.cube
  clear (i) : Disjoint (B.fleet.diamond i B.fleet.maxT) B.τ.setup.locus
  phase : Set.EqOn φ B.fleet.phase (B.rays 10)

variable {B} {i : Fin B.count} {T : ℝ} {x : Sp}

namespace Axle

variable (a : B.Axle) (t : B.key.Range T)
include a t

omit a in
lemma balcony_big (hx : x ∈ B.key.overlap i T) :
    x ∈ B.fleet.diamond i B.fleet.maxT := by
  exact B.fleet.diamond_mono _ t.to_max hx.1

lemma balcony (hx : x ∈ B.key.overlap i T) :
    x ∈ B.E :=
  ⟨a.fleet_core.diamond i (balcony_big t hx), hx.2⟩

lemma balcony_off (hx : x ∈ B.key.overlap i T) :
    x ∉ B.chip := fun h => Set.disjoint_left.mp (a.chip_clear i) h
      (subset_closure (balcony_big t hx))

lemma balcony_aperture (hx : x ∈ B.key.overlap i T) :
    x ∈ B.key.aperture i T ↔ x ∈ B.rays 10 := by
  constructor
  · rintro ⟨-,s,l,hl,hw⟩
    rw [← a.fleet_core.on_label hl] at hw
    exact ⟨a.balcony t hx,hl.lanes,hw⟩
  · rintro ⟨-,h,hw⟩
    obtain ⟨j,k,s,hs⟩ := Fleet.label_spec h
    obtain ⟨rfl,rfl⟩ := a.fleet_core.own hs (balcony_big t hx)
    exact ⟨hx,s,_,(Fleet.echo_zero _ _ _ _ _).mp hs,hw⟩

lemma off_two_small (hx : x ∈ B.key.overlap i T) (hn : x ∉ B.key.aperture i T) :
    B.Off 2 x :=
  a.off_rays (a.balcony t hx) ((a.balcony_aperture t hx).not.mp hn)
    (by norm_num) (by norm_num)

omit t in
lemma rays_open {w : ℝ} : IsOpen (B.rays w) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hl,hw⟩
  have hc := (B.fleet.cd_size (m := ∞)).continuous.continuousAt.comp
    (a.fleet_core.smoothD.label hl hx.1).continuousAt
  filter_upwards [a.isOpen_E.mem_nhds hx, a.fleet_core.lanes_open.mem_nhds hl,
    hc.eventually (gt_mem_nhds hw)] with _ a b c using ⟨a,b,c⟩

end Axle

namespace Seating

variable {φ : Scalar} (s : B.Seating φ)
include s

lemma bare {x} (hx : x ∈ B.fleet.diamond i B.fleet.maxT) : B.BareAt x :=
  ⟨congrFun (Take.base_shrink s.sample.shrink) _,
    (Ha.Scene.all_act_off s.sample.shrink (s.cube (s.toAxle.fleet_core.diamond i hx))
      (fun h => Set.disjoint_left.mp (s.clear _) hx (.inr h))).self_of_nhds⟩

lemma same {x} (hx : x ∈ B.rays 10) :
    grad φ x = B.fleet.k x :=
  grad_congr (s.phase.eventuallyEq_of_mem (s.toAxle.rays_open.mem_nhds hx))

lemma null {x} (hx : x ∈ B.rays 10) :
    GlobalK.eik (B.key.base x, grad φ x) = 0 := by
  rw [s.same hx]
  exact s.core.lane_eik hx.1.1 hx.2.1

end Seating

variable (B)

def reprV (r : Rep) : View := (r.g, r.φ, r.amp)

/-- Reading the balcony. -/
structure WindowSeat (i : Fin B.count) (T : ℝ) (r : Rep) (u : View) : Prop where
  face : B.key.Face i T u (reprV r)
  quiet : ∀ x ∈ B.key.overlap i T, x ∉ B.key.aperture i T →
    ∀ t, r.amp =ᶠ[𝓝 (x,t)] 0

variable {B}

namespace WindowSeat

variable {r : Rep} {u : View} (h : B.WindowSeat i T r u)
    (a : B.Axle) (ht : B.key.Range T)
include h a ht

lemma phased (hx : x ∈ B.key.aperture i T) :
    Key.phaseJet u x = eikArgs r x :=
  h.face.phase_jet a.core ht hx

/- Outside aperture, wave args lose the (irrelevant) phase. -/

lemma del (p : ℝ) (m : EnvFn) (hx : x ∈ B.key.overlap i T) (t : ℝ) :
    Reduced.qform.Del (B.key.waveArgs i T p (m x) u (x,t)) =
      Exterior.del p m r (x,t) := by
  rw [h.face.wave_args a.core ht hx]
  unfold Exterior.del delArgs Key.waveArgs reprV
  dsimp
  split_ifs with hy
  · rfl
  rw [jFast_congr (h.quiet x hx hy t), jFast_zero, QForm.Del_no_amp,
    QForm.Del_no_amp]

variable {v w : View} {dr : Rep}

lemma dDel (k : B.WindowSeat i T dr w)
    (p : ℝ) (m dm : EnvFn) (hx : x ∈ B.key.overlap i T) (t : ℝ)
    (hg : Reduced.Good (r.g x)) :
    Reduced.qform.dDel (B.key.waveArgs i T p (m x) u (x,t))
      (B.key.waveArgs i T 0 (dm x) w (x,t)) =
    Exterior.dDel p m dm r dr (x,t) := by
  rw [h.face.wave_args a.core ht hx, k.face.wave_args a.core ht hx]
  unfold Exterior.dDel delArgs Key.waveArgs reprV
  dsimp
  split_ifs with hy
  · rfl
  rw [jFast_congr (h.quiet x hx hy t), jFast_congr (k.quiet x hx hy t), jFast_zero,
    QForm.dDel_no_amp, QForm.dDel_no_amp] <;>
    exact Reduced.qform_smooth hg

omit h a ht

lemma eval (h : B.WindowSeat i T r (B.key.full v)) (hx : x ∈ B.key.overlap i T)
    {b K : ℝ} (he : b^4 = K⁻¹) :
    B.key.realize b v x = r.eval K x := by
  let f := B.key.full v
  have g : f.1 x = r.g x := h.face.mean hx
  have amp (t) : f.2.2 (x,t) = r.amp (x,t) := h.face.wave hx
  change f.1 x + b^4 • f.2.2 (x, f.2.1 x / b^4) =
    r.g x + K⁻¹ • r.amp (x,K⁻¹⁻¹ * r.φ x)
  rw [g, amp, he, div_eq_inv_mul]
  by_cases hy : x ∈ B.key.aperture i T
  · rw [show f.2.1 x = r.φ x from h.face.phase hy]
  · have e (t) : r.amp (x,t) = 0 := (h.quiet x hx hy t).self_of_nhds
    rw [e,e]

lemma affine (h : B.WindowSeat i T r (B.key.full v)) (k : B.WindowSeat i T dr w)
    (b : ℝ) :
    B.WindowSeat i T (r + b • dr) (B.key.full (v + b • w)) where
  face := by
    have e : B.key.full (v + b • w) = B.key.full v + b • w := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · exact (add_assoc _ _ _).symm
      · exact (add_assoc _ _ _).symm
    rw [e]
    exact h.face.add (k.face.smul b)
  quiet x hx hy t := by
    filter_upwards [h.quiet x hx hy t, k.quiet x hx hy t] with y hy hy'
    change r.amp y + b • dr.amp y = _
    rw [hy, hy']
    simp

lemma variation (h : B.WindowSeat i T r (B.key.full v)) (k : B.WindowSeat i T dr w)
    (hx : x ∈ B.key.overlap i T) {b K : ℝ} (he : b^4 = K⁻¹) (hk : K ≠ 0)
    {m : ℝ → EnvFn} {dm : EnvFn}
    (hp : Performs (WJ.angle ((r + (0 : ℝ) • dr) : Rep).φ K⁻¹ x) m dm
      (fun s => r + s • dr) dr) :
    B.key.variation b v w x = dEval K r dr x := by
  unfold Key.variation
  rw [funext fun s => (h.affine k s).eval hx he]
  simpa only [zero_smul, add_zero] using (hp.eval (r := fun s => r + s • dr) hk).here.deriv

end WindowSeat

/-- Exact matching on actual overlaps. -/
structure Balcony (B : Board θ) (z : ℂ) (S : Folio θ) (v : View) (dv : Duo View) :
    Prop where
  legal : S.Legal B z
  root (i : Fin B.count) (T : ℝ) (t : B.key.Range T) : B.WindowSeat i T S.r.rep (B.key.full v)
  tangent (i : Fin B.count) (T : ℝ) (t : B.key.Range T) (j : Bool) : B.WindowSeat i T (S.dr j).rep (dv j)

lemma quiet_seat {l : Lilt θ} {w : Wave}
    (a : B.Axle) (t : B.key.Range T) (hf : B.Fitted l) (hq : B.Shine 2 l w)
    (hx : x ∈ B.key.overlap i T) (hn : x ∉ B.key.aperture i T) (θ : ℝ) :
    w.amp =ᶠ[𝓝 (x,θ)] 0 := by
  have no := a.closed.isOpen_compl.mem_nhds (a.balcony_off t hx)
  filter_upwards [continuousAt_fst.tendsto.eventually ((a.off_two_small t hx hn).and no)]
    with y hy
  obtain ⟨⟨hy,hn⟩,ho⟩ := hy
  simpa only [a.Y_off hf ho] using! hq y.1 hy hn y.2

section Reveal

variable {φ : Scalar} {l dl : Lilt θ} {g dg : TenField}
variable {f df : FlashRaw B.count}
variable (s : B.Seating φ) (t : B.key.Range T) (hf : B.Fitted l)
include s t hf

lemma reveal_seat (he : Set.EqOn l.g (B.key.base + g) (B.E \ B.chip))
    (hq : B.Shine 2 l (B.reveal φ l f)) :
    B.WindowSeat i T ((B.reveal φ l f).rep l.g) (B.key.full (g,f.1.1,f.2.1)) := by
  have a := s.toAxle
  refine ⟨⟨fun x hx => (he ⟨a.balcony t hx, a.balcony_off t hx⟩).symm, ?_, ?_⟩,
    fun x => quiet_seat a t hf hq⟩
  · intro x hx
    have hy := (a.balcony_aperture t hx.1).mp hx
    have e := congrFun (hf.reveal_phase φ f) x
    rw [Function.comp_apply, a.Y_off hf (a.balcony_off t hx.1), Pi.add_apply, s.phase hy] at e
    exact e.symm
  · rintro ⟨x,u⟩ hx
    have hy := a.balcony_off t hx
    have e := congrFun (hf.reveal_amp φ f) (x,u)
    rw [Function.comp_apply, a.YA_off hf hy, B.carrierFilm_off (a.lamp_off hy)] at e
    exact e.symm

lemma dReveal_seat (hv : B.FitVar l dl) (he : Set.EqOn dl.g dg (B.E \ B.chip))
    (hq : B.Shine 2 l (B.dReveal φ l dl f df)) :
    B.WindowSeat i T ((B.dReveal φ l dl f df).rep dl.g) (dg,df.1.1,df.2.1) := by
  have a := s.toAxle
  refine ⟨⟨fun x hx => (he ⟨a.balcony t hx, a.balcony_off t hx⟩).symm, ?_, ?_⟩,
    fun x => quiet_seat a t hf hq⟩
  · intro x hx
    have e := congrFun (hf.dReveal_phase φ dl f df) x
    rw [a.follow_off hf hv (a.balcony_off t hx.1)] at e
    exact e.symm
  · rintro ⟨x,u⟩ hx
    have hy := a.balcony_off t hx
    have e := congrFun (hf.dReveal_amp φ dl f df) (x,u)
    rw [a.followA_off hf hv hy, B.dCarrierFilm_off _ _ _ _ (a.lamp_off hy)] at e
    exact e.symm

end Reveal

variable {o : Organ θ} {φ : Scalar}

lemma balcony_record (s : B.Seating φ) {z : ℂ} {p : ℝ}
    {act : Duo EnvFn} {q : Duo TenField} {v : B.Ink} {dv : Duo B.Ink}
    (h : (B.record o φ z p act q v dv).Legal B z)
    (hl : B.Lights 2 (B.record o φ z p act q v dv))
    (he : Set.EqOn (B.scroll o φ v).l.g (B.key.base + v.1.field) (B.E \ B.chip))
    (hd : ∀ j, Set.EqOn (B.dscroll o φ z v dv j).l.g (dv j).1.field (B.E \ B.chip)) :
    B.Balcony z (B.record o φ z p act q v dv) (Ink.view v) (fun j => Ink.view (dv j)) :=
  let hf := h.scroll.lilt.fit
  ⟨h, fun _ _ t => reveal_seat (f := v.2) s t hf he hl.1, fun _ _ t j =>
    dReveal_seat (f := v.2) (df := (dv j).2) s t hf (h.pair.lilt.fit j) (hd j) (hl.2 j)⟩

variable {m : Mode} {L : Rates}
open Metric

namespace Amplifier
variable [Tracks] [Cusp.Engine]
variable (ha : B.Amplifier o φ m L)
include ha

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {p : Hy (P → ℝ)} {v : Hy (P → B.Ink)} {dv : Hy (P → Duo B.Ink)} {r : ℝ}

lemma dispatch (hr : 0 < r) (h : B.Rehearsal m r v dv) :
    B.Dispatch o φ m (ball 0 r) v dv :=
  let ⟨_,ho⟩ := ha.tuned
  h.dispatch ho ha.decodes hr ha.admits.allowed

lemma balcony [Sample.API] (s : B.Seating φ) (hr : 0 < r)
    (h : B.Rehearsal m r v dv) (hp : Cheap L r p) :
    Ev (∀ q ∈ ball 0 r, B.Balcony m.z (B.showpiece o φ m L p v dv q)
      (Ink.view (v q)) (fun j => Ink.view (dv q j))) := by
  have d := ha.dispatch hr h
  have g := ha.run hr h hp
  filter_upwards [g.hi.legal, g.sharp (show (0 : ℝ) < 2 by norm_num), d.hums.off, d.pair.off]
    with _ hl hq he hd q hb
  exact balcony_record s (hl q hb) (hq q hb) (he q hb) (hd q hb)

end

lemma tiny_balcony [Sample.API] (s : B.Seating φ)
    {p : Hy ℝ} {g d : Hy (Duo B.Ink)} (h : (B.rig o φ m L).Tiny p g d) :
    Ev (B.Balcony m.z (B.mix o φ m L p g d)
      (Ink.view (B.bed m.tangent g d))
      (fun j => Ink.view (B.part m.tangent d j))) :=
  let k := rig_tiny_path h
  (ha.balcony s zero_lt_one (rig_path_raw ha.admits k) (rig_path_cheap k)).mono
    fun h => h 0 (mem_ball_self zero_lt_one)

end Amplifier

namespace Balcony

variable {z : ℂ} {S : Folio θ} {v : View} {dv : Duo View}
    (h : B.Balcony z S v dv) (a : B.Axle) (ht : B.key.Range T)
include h a ht

lemma static (hx : x ∈ B.key.overlap i T) :
    S.r.l.Y x = x :=
  a.Y_off h.legal.scroll.lilt.fit (a.balcony_off ht hx)

lemma window (hx : x ∈ B.key.overlap i T) :
    x ∈ B.now S.r.l :=
  ⟨x,a.balcony ht hx,h.static a ht hx⟩

omit a in
lemma realize {b K : ℝ} (he : b^4 = K⁻¹) :
    Set.EqOn (B.key.realize b v) (S.r.rep.eval K) (B.key.overlap i T) :=
  fun _ hx => (h.root _ _ ht).eval hx he

lemma variation (j : Bool) {b K : ℝ} (he : b^4 = K⁻¹) (hk : K ≠ 0) :
    Set.EqOn (B.key.variation b v (dv j))
      (dEval K S.r.rep (S.dr j).rep) (B.key.overlap i T) := by
  intro x hx
  have c := (h.legal.lit j (a.balcony ht hx)).self_of_nhds
  rw [h.static a ht hx] at c
  exact (h.root _ _ ht).variation (h.tangent _ _ ht j) hx he hk (c.performs _)

end Balcony

/-- Edge readings encode first variations for tangent requests. -/
def Display (B : Board θ) (i : Fin B.count) (T : ℝ) (k : Kind) (f : TenField) (b : ℝ)
    (v dv d : View) :=
  (∀ x ∈ B.key.aperture i T, B.key.phaseDefect k v dv x = d.2.1 x) ∧
  ∀ x ∈ B.key.overlap i T, ∀ t,
    B.key.waveDefect i T k f b v dv (x,t) = d.1 x + d.2.2 (x,t)

namespace Balcony

variable {z : ℂ} {S : Folio θ} {v : View} {dv : Duo View}
    (h : B.Balcony z S v dv) (a : B.Axle) (ht : B.key.Range T)
    {b : ℝ} (hp : S.p = b^4)
    (hm : Set.EqOn S.m B.key.param (B.key.overlap i T))
include h a ht hp hm

lemma main (j : Bool) (g : View) (f : TenField) :
    B.Display i T .nonlinear f b g v (B.views false S j) := by
  have w := h.root i T ht
  constructor
  · intro x hx
    rw [Key.phaseDefect, ite_eq_left rfl, w.phased a ht hx,
      views_phase _ _ _ _ ((a.balcony_aperture ht hx.1).mp hx)]
    change _ = eik S.r.rep (S.r.l.Y x)
    rw [h.static a ht hx.1]; rfl
  · intro x hx t
    unfold Key.waveDefect
    rw [views_sum _ _ _ _ (a.balcony ht hx)]
    simp only [ite_true]
    rw [← hp, ← hm hx, w.del a ht _ _ hx t]
    change _ = del _ _ _ (S.r.l.YA (x,t))
    rw [a.YA_off h.legal.scroll.lilt.fit (a.balcony_off ht hx)]

lemma linear {k : Kind} (hk : k ≠ .nonlinear) (j : Bool)
    (hd : Set.EqOn (S.dm j) 0 (B.key.overlap i T))
    {f : TenField} (hf : S.q j = b^4 • f) :
    B.Display i T k f b v (dv j) (B.views true S j) := by
  have w := h.root i T ht
  have r := h.tangent i T ht j
  have fit := h.legal.scroll.lilt.fit
  have mov := h.legal.pair.lilt.fit j
  constructor
  · intro x hx
    rw [Key.phaseDefect, ite_eq_right hk, w.phased a ht hx, r.phased a ht hx,
      views_phase _ _ _ _ ((a.balcony_aperture ht hx.1).mp hx)]
    exact (a.follow_off fit mov (a.balcony_off ht hx.1)
      (eik S.r.rep) (dEik S.r.rep (S.dr j).rep)).symm
  · intro x hx t
    have hg := h.legal.g _ (h.window a ht hx)
    have e := w.dDel a ht r S.p S.m (S.dm j) hx t hg
    have de : S.dm j x = 0 := hd hx
    rw [hm hx, de] at e
    unfold Key.waveDefect
    rw [views_sum _ _ _ _ (a.balcony ht hx)]
    dsimp only
    rw [ite_eq_right hk, ← hp, e]
    have hd := a.followA_off fit mov (a.balcony_off ht hx) t
      (del S.p S.m S.r.rep)
      (dDel S.p S.m (S.dm j) S.r.rep (S.dr j).rep - S.q j ∘ Prod.fst)
    refine Eq.trans ?_ hd.symm
    rw [hf,hp]; rfl

end Balcony

/-- Compatibility of exterior actuation and the common edge job. -/
structure Credits (B : Board θ) (m : Mode) (L : Rates) (C : Cast) : Prop where
  tangent : m.tangent = false ↔ C.kind = .nonlinear
  off : Ev (∀ j i, Set.EqOn (L.act j) 0 (B.fleet.diamond i B.fleet.maxT))
  force (j) : Ev (L.force j = C.force j)

lemma Seating.clear_settings {z : ℂ} (s : B.Seating φ) (ht : B.key.Range T)
    {b : ℝ} {v : B.Ink} {dv : Duo B.Ink} {act : Duo EnvFn} {q : Duo TenField}
    (ho : ∀ j i, Set.EqOn (act j) 0 (B.fleet.diamond i B.fleet.maxT)) :
    let S := B.record o φ z b act q v dv
    Set.EqOn S.m B.key.param (B.key.overlap i T) ∧
      ∀ j, Set.EqOn (S.dm j) 0 (B.key.overlap i T) := by
  dsimp only
  constructor
  · intro x hx
    have e := s.bare (Axle.balcony_big ht hx)
    exact (e.profile _ _).trans (e.env _).symm
  · intro j x hx
    have e := s.bare (Axle.balcony_big ht hx)
    change denv B.τ.scene _ _ _ x + act j x = 0
    rw [e.dprofile,zero_add]
    exact ho _ _ (Axle.balcony_big ht hx)

lemma display_mix {z : ℂ} (s : B.Seating φ) (ht : B.key.Range T)
    {b : ℝ} {g d : Duo B.Ink} {act : Duo EnvFn} {q : Duo TenField} {k : Kind}
    {τ : Bool} (hk : τ = false ↔ k = .nonlinear) (j : Bool)
    (ho : ∀ j i, Set.EqOn (act j) 0 (B.fleet.diamond i B.fleet.maxT))
    (bg : g j = g false) (dd : τ = false → d j = d false) :
    let v := B.bed τ g d
    let dv := B.part τ d
    let S := B.record o φ z (b^4) ((b^4) • act) ((b^4) • q) v dv
    B.Balcony z S (Ink.view v) (fun j => Ink.view (dv j)) →
    B.Display i T k (q j) b (Ink.view (g j)) (Ink.view (d j)) (B.views τ S j) := by
  dsimp only
  have ho' (j i) : Set.EqOn ((b^4 • act) j) 0 (B.fleet.diamond i B.fleet.maxT) := by
    intro x hx
    change b^4 • act j x = 0
    rw [ho j i hx]
    exact smul_zero _
  intro h
  have ⟨hm, hd⟩ := s.clear_settings (i := i) (o := o) (z := z) (b := b^4)
    (q := (b^4) • q) (v := B.bed τ g d) (dv := B.part τ d) ht ho'
  cases τ with
  | false =>
    rw [hk.mp rfl, dd rfl]
    exact h.main s.toAxle ht rfl hm ..
  | true =>
    rw [bg]
    exact h.linear s.toAxle ht rfl hm (hk.not.mp (by decide)) j (hd j) rfl

lemma diag_channel {X : Type} {g : Duo X} (h : Diag g) (j) : g j = g false := by
  cases j
  · rfl
  · exact h

lemma Amplifier.display [Cusp.Engine] [Tracks] [Sample.API]
    {C : Cast} {b : Hy ℝ} {g d : Hy (Duo B.Ink)}
    (ha : B.Amplifier o φ m L) (s : B.Seating φ) (hc : B.Credits m L C)
    (ht : B.key.Range T) (h : (B.rig o φ m L).Tiny (b^4) g d) (j : Bool) :
    Ev (B.Display i T C.kind (C.force j) b (Ink.view (g j)) (Ink.view (d j))
      ((B.rig o φ m L).F (b^4) g d j)) := by
  have k := ha.tiny_balcony s h
  obtain ⟨_,_,_,_,bg,ad⟩ := h
  have gd := (space_screen (m := .straight)).mp bg |>.2.2
  have dd := (space_screen (m := m)).mp ad |>.2.2
  filter_upwards [k,gd,dd,hc.off,hc.force j] with _ k gd dd ho fq
  rw [← fq]
  exact display_mix s ht hc.tangent j ho (diag_channel (gd rfl) j)
    (fun ht => diag_channel (dd ht) j) k

/-! ## Reading the root -/

def plainRep (g : TenField) : Rep := (g,0,0)

/-- Operations at zero wavelength use sensor averages even though they
still involve the wave. We exploit that here. -/
def HeardOn (B : Board θ) (g : TenField) :=
  ∀ x ∈ B.τ.setup.sensors, ContDiffAt ℝ 2 g x

def HeardEq (B : Board θ) (f g : TenField) :=
  ∀ x ∈ B.τ.setup.sensors, f =ᶠ[𝓝 x] g

variable {f g : TenField}

lemma HeardOn.reg (h : B.HeardOn g) :
    Sample.Reg B.τ.scene (plainRep g) :=
  ⟨h, fun _ _ => contDiffAt_const, fun _ _ _ => contDiffAt_const⟩

lemma HeardOn.zero : B.HeardOn 0 := fun _ _ => contDiffAt_const

lemma HeardEq.spin (h : B.HeardEq g f) :
    Sample.Spin B.τ.scene 0 (plainRep f) (plainRep g) :=
  fun _ hx => (h _ hx).mono (fun _ hy => ⟨hy,rfl,fun _ => rfl⟩)

lemma plain_round : Sample.Round B.τ.scene (plainRep g) :=
  fun _ _ => .of_forall fun _ _ => rfl

lemma plain_quiet : Sample.Quiet B.τ.scene (plainRep g) :=
  fun _ _ => .of_forall fun _ _ => rfl

namespace Theatre

variable (h : B.Theatre)
include h

lemma heard (hf : ∀ x ∈ B.E, ContDiffAt ℝ ∞ f x) : B.HeardOn f :=
  fun _ hx => (hf _ (h.toAxle.sensor_flat hx).1).of_le (by decide)

lemma heardEq (e : Set.EqOn f g B.E) : B.HeardEq f g :=
  fun _ hx => e.eventuallyEq_of_mem (h.toAxle.isOpen_E.mem_nhds (h.toAxle.sensor_flat hx).1)

lemma plain :
    Sample.Proper B.τ.scene 0 (plainRep B.key.base) where
  toReg := (h.heard (fun _ hx => h.core.base_cd hx.1)).reg
  good _ hx _ := by
    rw [zero_smul,add_zero]
    exact h.core.base_good (h.toAxle.sensor_flat hx).1.1

variable [Sample.API]

lemma panel (e : Set.EqOn f B.key.base B.E) :
    Sample.actual B.τ.scene f = B.key.param := by
  have k := Sample.API.exact h.sample
  have H := k.spin h.plain plain_round (h.heardEq e).spin
  rw [k.quiet plain_quiet, k.quiet plain_quiet] at H
  -- base uncurry u; actual curries again
  simpa only [Sample.actual, plainRep, Rep.g, Board.key, Ground.curry_uncurry] using H

lemma speaker {g' : TenField} (e : Set.EqOn f B.key.base B.E)
    (hg : B.HeardOn g) (he : B.HeardEq g' g) :
    Sample.dactual B.τ.scene f g' = Sample.dactual B.τ.scene B.key.base g := by
  have k := Sample.API.exact h.sample
  have H := k.dspin h.plain plain_round (h.heardEq e).spin hg.reg plain_round he.spin
  rw [k.dquiet plain_quiet plain_quiet, k.dquiet plain_quiet plain_quiet] at H
  exact H

lemma mute :
    Sample.dactual B.τ.scene f 0 = 0 := by
  have k := Sample.API.exact h.sample
  exact (k.dquiet (p := 0) (r := plainRep f) (dr := plainRep 0) plain_quiet plain_quiet).symm.trans k.zero

lemma scale_panel (a : ℝ) :
    Sample.dactual B.τ.scene f (a • g) = a • Sample.dactual B.τ.scene f g := by
  have k := Sample.API.exact h.sample
  have e : plainRep (a • g) = a • plainRep g := Prod.ext rfl (smul_zero a).symm
  have H := k.smul (p := 0) (r := plainRep f) (dr := plainRep g) a
  rw [← e, k.dquiet plain_quiet plain_quiet, k.dquiet plain_quiet plain_quiet] at H
  exact H

end Theatre

/-- The rest state. -/
structure Bedrock (B : Board θ) (l : Lilt θ) : Prop where
  field : Set.EqOn l.g B.key.base B.E
  Y : l.Y = id
  Z : l.Z = id

lemma Root.bedrock {pg : Page} {l : Lilt θ} (h : B.Root pg l) :
    B.Bedrock l :=
  ⟨h.field, by rw [Lilt.Y, h.ξ, add_zero], by rw [Lilt.Z,h.ζ,add_zero]⟩

def closeViewL (B : Board θ) : View →ₗ[ℝ] View where
  toFun := B.closeView
  map_add' _ _ := Prod.ext (Set.indicator_add ..)
    (Prod.ext (Set.indicator_add ..) (Set.indicator_add ..))
  map_smul' c x := Prod.ext (Set.indicator_const_smul _ c x.1)
    (Prod.ext (Set.indicator_const_smul _ c x.2.1) (Set.indicator_const_smul _ c x.2.2))

lemma close_congr {u v : View} (hm : Set.EqOn u.1 v.1 B.E)
    (hp : Set.EqOn u.2.1 v.2.1 (B.rays 10))
    (hw : Set.EqOn u.2.2 v.2.2 (padded B.E)) :
    B.closeView u = B.closeView v :=
  Prod.ext (Set.indicator_congr hm) (Prod.ext (Set.indicator_congr hp) (Set.indicator_congr hw))

lemma render_congr {u v : Defect} (hp : Set.EqOn u.2 v.2 (B.rays 10))
    (hw : Set.EqOn u.1 v.1 (padded B.E)) :
    B.render u = B.render v := by
  have hm : ∀ x ∈ B.E, circleMean (fun t => u.1 (x,t)) = circleMean (fun t => v.1 (x,t)) :=
    fun _ hx => congrArg _ (funext fun _ => hw hx)
  apply close_congr (fun _ hx => hm _ hx) hp
  exact fun _ hx => congrArg₂ (· - ·) (hw hx) (hm _ hx)

lemma render_zero : B.render 0 = 0 := by
  dsimp [render]
  simp only [circleMean_zero]
  change B.closeView (0,0,0 - 0) = 0
  rw [sub_zero]
  exact map_zero B.closeViewL

lemma quiet_del [Reduced.ReducedAPI] {r : Rep} (h : r.amp = 0)
    (p : ℝ) (m : EnvFn) :
    del p m r = ress m r.g ∘ Prod.fst := by
  funext y
  unfold del delArgs
  rw [h,jFast_zero, QForm.Del_no_amp, Reduced.qform_one]
  rfl

lemma quiet_dDel [Reduced.ReducedAPI] {r dr : Rep}
    (h : r.amp = 0) (hd : dr.amp = 0) {y : Pad} (hg : Reduced.Good (r.g y.1))
    (p : ℝ) (m dm : EnvFn) :
    dDel p m dm r dr y = dRess m dm r.g dr.g y.1 := by
  unfold dDel delArgs
  rw [h, hd, jFast_zero, QForm.dDel_no_amp, Reduced.qform_one]
  · rfl
  · exact Reduced.qform_smooth hg

namespace Seating

variable (s : B.Seating φ)
include s

lemma rest_ress (e : Set.EqOn f B.key.base B.E) (hx : x ∈ B.E) :
    ress B.key.param f x = 0 := by
  unfold ress
  rw [j2_congr (e.eventuallyEq_of_mem (s.toAxle.isOpen_E.mem_nhds hx))]
  exact s.core.wave hx.1

lemma rest_eik {r : Rep} (e : Set.EqOn r.g B.key.base B.E)
    (he : r.φ = φ) (hx : x ∈ B.rays 10) :
    Exterior.eik r x = 0 := by
  unfold Exterior.eik eikArgs
  rw [he, e hx.1]
  exact s.null hx

variable [Reduced.ReducedAPI] [Sample.API]

lemma rest_ink {r : Scroll θ} (h : B.Bedrock r.l) (he : r.rep.φ = φ)
    (ha : r.rep.amp = 0) (p : ℝ) :
    B.render (r.ink p (env B.τ.scene p r.rep)) = 0 := by
  have eq := (Sample.API.exact s.sample).quiet (p := p) (r := r.rep)
    (fun _ _ => by rw [ha]; exact .of_forall fun _ _ => rfl)
  rw [eq, s.toTheatre.panel (f := r.rep.g) h.field]
  unfold Scroll.ink Lilt.YA
  rw [quiet_del ha, h.Y]
  refine (render_congr (v := 0) ?_ ?_).trans render_zero
  · exact fun _ hx => s.rest_eik h.field he hx
  · exact fun _ hx => s.rest_ress h.field hx

end Seating

lemma Bedrock.wave_phase {l : Lilt θ} (h : B.Bedrock l) (f : FlashRaw B.count) :
    (B.reveal φ l f).φ = φ + f.1.1 := by
  change (φ + f.1.1) ∘ l.Z = _
  rw [h.Z,Function.comp_id]

lemma zero_scroll_phase (h : B.Bedrock (o.run 0)) :
    (B.scroll o φ 0).rep.φ = φ :=
  (h.wave_phase 0).trans (add_zero _)

lemma zero_scroll_amp :
    (B.scroll o φ 0).rep.amp = 0 :=
  reveal_mute (φ := φ) (f := 0) rfl

lemma straight_rest [Reduced.ReducedAPI] [Sample.API] (s : B.Seating φ)
    (h : B.Bedrock (o.run 0)) (z p act q dv) :
    B.views false (B.record o φ z p act q 0 dv) = 0 :=
  funext fun _ => s.rest_ink (r := B.scroll o φ 0) h (zero_scroll_phase h) zero_scroll_amp p

def restScroll (θ : Turf) : Scroll θ := ⟨0,⟨0,0⟩⟩

lemma dReveal_none (B : Board θ) (φ : Scalar) (l : Lilt θ) (f : FlashRaw B.count) :
    B.dReveal φ l 0 f 0 = ⟨0,0⟩ := by
  unfold dReveal
  congr 1
  · funext y
    have e (y) : (0 : Lilt θ).ξA y = 0 := rfl
    dsimp only
    rw [B.dCarrierFilm_zero, show (0 : FlashRaw B.count).2 = 0 from rfl, map_zero,
      e, map_zero, sub_zero]
    rfl
  · funext x
    have e (x) : (0 : Lilt θ).ξ x = 0 := rfl
    rw [e,map_zero,sub_zero]
    rfl

lemma dscroll_none (z v j) :
    B.dscroll o φ z v 0 j = restScroll θ := by
  have eq : (fun i => ((0 : Duo B.Ink) i).1) = 0 := rfl
  unfold dscroll
  rw [eq, map_zero]
  exact congrArg (Scroll.mk 0) (dReveal_none ..)

lemma no_dDel (p : ℝ) (m : EnvFn) (r : Rep) :
    dDel p m 0 r 0 = 0 := by
  funext y
  have h : delArgs 0 0 0 y = 0 := by
    change ((_,_,j2 0 y.1), jCov 0 y.1, jFast 0 y) = _
    rw [reads_j2.zero, jCov_zero, jFast_zero]
    rfl
  rw [dDel,h,map_zero]
  rfl

lemma no_dEik (r : Rep) :
    Exterior.dEik r 0 = 0 := by
  funext x
  have h : eikArgs 0 x = 0 :=
    Prod.ext rfl (funext fun i => pd_const 0)
  rw [Exterior.dEik,h,map_zero]
  rfl

lemma no_dink (p : ℝ) (m : EnvFn) (r : Scroll θ) :
    r.dink (restScroll θ) p m 0 0 = 0 := by
  unfold Scroll.dink
  rw [show (restScroll θ).rep = 0 from rfl, no_dDel, no_dEik]
  refine Prod.ext (funext fun y => ?_) (funext fun x => ?_)
  · dsimp only [Lilt.followA, along]
    rw [show (restScroll θ).l.ξA y = 0 from rfl,map_zero,add_zero]
    exact sub_zero _
  · dsimp only [Lilt.follow, along]
    rw [show (restScroll θ).l.ξ x = 0 from rfl,map_zero,add_zero]
    rfl

lemma tangent_rest [Sample.API] (s : B.Seating φ) (z p v) :
    B.views true (B.record o φ z p 0 0 v 0) = 0 := by
  funext j
  let r := B.scroll o φ v
  let dr := B.dscroll o φ z v 0 j
  change B.render (r.dink dr p _
    (denv B.τ.scene p r.rep dr.rep + 0) 0) = 0
  have e : dr = restScroll θ := dscroll_none ..
  rw [add_zero, e, show (restScroll θ).rep = (0 : Rep) from rfl,
    (Sample.API.exact s.sample).zero, no_dink, render_zero]

variable [Tracks] [Cusp.Engine]

lemma Amplifier.bedrock (ha : B.Amplifier o φ m L) :
    B.Bedrock (o.run 0) :=
  let ⟨_, h⟩ := ha.tuned
  h.root.bedrock

variable [Sample.API] [Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI] {C : Cast}

theorem Amplifier.smooth (ha : B.Amplifier o φ m L) (s : B.Seating φ) (hc : B.Credits m L C) :
    (B.rig o φ m L).Smooth B.port C where
  output h := ha.output h
  shape h := ha.shape h
  edge i j _ {_ _ _} ht _ h := ha.display (i := i) s hc ht h j
  zero {p g} hp _ := by
    change Ev (B.views m.tangent (B.record o φ m.z p (p • L.act) (p • L.force)
      (B.bed m.tangent g 0) (B.part m.tangent 0)) = 0)
    cases h : m.tangent with
    | false =>
      exact .of_forall (straight_rest s ha.bedrock ..)
    | true =>
      have e : Ev (p = 0) := hp.resolve_right (hc.tangent.not.mp (by simp [h]))
      filter_upwards [e] with _ hp
      rw [hp, zero_smul, zero_smul]
      exact tangent_rest s ..
  diag hn _ := rig_F_diag _ _ _ _ _ (hc.tangent.mpr hn)
  mirror h _ := ha.mirror h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board
