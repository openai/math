module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Correction.Contest
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Cabin
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.ClosetAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Turn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Correction.Game

open scoped Names

open_stabilization_methods

/-!
# The score for a matching game

The nonlinear construction of trials during correction, Hm4.
See `Laser.Contest` and `Phi.Cabin.Cabin`.

Here we prepare a matching game with its trial and score properties.
In particular it's controlled on boxes, the detuning is set along
the way (even off the root locus), and through credit at approximate
centers we have the clearance to evaluate period fits.

Later we'll show the loading property at centers, using linearized
resolution.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Filter Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg Phi Phi.Cabin SmoothBranching.Stab.Codec
open scoped Topology SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

local notation "𝕡" => pulse.poly

/-! Product-norm helpers for bounds. -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {G : Hy ℝ → Hy ℝ → Prop} {b : Budget} [r : GRel G b]
  {x y : Hy E} {w : Hy F} {u : Hy (E × F)}

include r

theorem bd_fst (h : G ‖u‖ 1) : G ‖u.1‖ 1 :=
  GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_left ..))) h

theorem bd_snd (h : G ‖u‖ 1) : G ‖u.2‖ 1 :=
  GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_right ..))) h

theorem bd_add (h : G ‖x‖ 1) (g : G ‖y‖ 1) : G ‖x+y‖ 1 :=
  GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (GRel.add h g)

theorem bd_sub (h : G ‖x‖ 1) (g : G ‖y‖ 1) : G ‖x-y‖ 1 :=
  GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))) (GRel.add h g)

theorem bd_zero : G ‖(0:E)‖ 1 := by
  simp only [norm_zero]
  exact GRel.zero

theorem bd_pair (h : G ‖x‖ 1) (g : G ‖w‖ 1) : G ‖(x,w)‖ 1 :=
  GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall (max_le
    (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))))) (GRel.add h g)

omit r in
theorem bd_app [NormedSpace ℝ E] [NormedSpace ℝ F] {L : Hy (E →L[ℝ] F)}
    (h : ‖L‖ ≲[b] 1) (g : ‖x‖ ≲[b] 1) : ‖L x‖ ≲[b] 1 :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm x))) (h.mul_left g)

end

variable {θ : Turf} {r : Gear.Rack}

/-! ## The input gauge -/

section

variable {P R : ℝ}

abbrev span (P : ℝ) (k : ℕ) (L : Band θ →ₗ[ℝ] Film) :=
  (Iso k univ).pullOn (fun b => Function.Periodic (L b) P ∧ (L b).Per univ) L

theorem span_valid {k} {L} : (span (θ := θ) P k L).Valid :=
  Iso_valid.pullOn
    (by rw [map_zero]; exact ⟨fun _ => rfl, fun _ _ => .zero⟩)
    (fun x y hx hy => by
      rw [map_add]
      exact ⟨hx.1.add hy.1, fun t ht => (hx.2 t ht).add (hy.2 t ht)⟩)
    (fun a x hx => by
      rw [map_smul]
      exact ⟨fun t => congrArg (a • ·) (hx.1 t), fun t ht => (hx.2 t ht).const_smul a⟩)
    (fun _ _ _ _ => map_add ..) (fun _ _ _ => map_smul ..)

abbrev purse (θ : Turf) (R : ℝ) : Gauge (Band θ) :=
  (Page.gauge (fret θ)).pullOn (fun b => Function.support b.page ⊆ Page.box R) Band.page

theorem purse_valid : (purse θ R).Valid :=
  (Page.gauge_valid _).pullOn
    (by rw [map_zero]; exact (Page.supported _).zero_mem)
    (fun x y hx hy => by rw [map_add]; exact (Page.supported _).add_mem hx hy)
    (fun a x hx => by rw [map_smul]; exact (Page.supported _).smul_mem a hx)
    (fun _ _ _ _ => map_add ..) (fun _ _ _ => map_smul ..)

abbrev slot (θ : Turf) : Gauge (Band θ) :=
  (Gauge.ofNorm.cube θ.pitch univ).pull Band.slots

theorem slot_valid : (slot θ).Valid :=
  (Gauge.ofNorm_valid.cube ..).pull (map_add _) (map_smul _)

theorem valid : (level θ P R).Valid :=
  span_valid.both (purse_valid.both (slot_valid.both span_valid))

theorem via_ring {c : Hy (Band θ)}
    (h : Band.Ringing R (θ.S + 7000 * θ.B) c) (g : Ev (Band.Time P c)) :
    c ≲g[𝕡, level θ P R] 1 := by
  rw [level, span_valid.evValid.both_iff
      (purse_valid.both (slot_valid.both span_valid)).evValid,
    purse_valid.evValid.both_iff (slot_valid.both span_valid).evValid,
    slot_valid.evValid.both_iff span_valid.evValid]
  exact ⟨h.u.map (filter_all _i => fun _ z =>
      ⟨⟨(¡g).u, ¡(h.per)⟩, Iso_of_le z (Nat.sub_le ..)⟩),
    (h.page _).map (filter_all _i => fun _ z => ⟨¡(h.box), z⟩),
    h.slots, h.source.bound.map (filter_all _i => fun _ z =>
      ⟨⟨(¡g).source, ¡(h.per_source)⟩, z⟩)⟩

variable {G : Hy ℝ → Hy ℝ → Prop} {budget : Budget} [rel : GRel G budget]
  {b : Hy (Band θ)}

theorem book (h : GBound G (level θ P R) b 1) :
    Ev (Function.Periodic b.u P ∧ b.u.Per univ) :=
  h.mem.mono fun ⟨_,g⟩ => g.1.1

theorem scale_u (h : GBound G (level θ P R) b 1) :
    GBound G (Iso (θ.sound-100) univ) b.u 1 :=
  h.map (.of_forall fun [_] {_} z => z.1.2)

include rel in
theorem rich_u [RegAPI] (ok : θ.Valid) (h : GBound G (level θ P R) b 1) :
    GBound G (rich θ) b.u 1 :=
  (scale_u h).fit_ws ((book h).mono fun h => h.2) (by turf_pay ok)

def eye : Band θ →ₗ[ℝ] Frame.Slot θ.a :=
  { toFun := fun v => (v.slots 0).1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem scale_eye (h : GBound G (level θ P R) b 1) :
    GBound G Gauge.ofNorm (eye b) 1 := by
  have g : GBound G (Gauge.ofNorm.cube θ.pitch univ) b.slots 1 :=
    h.map (.of_forall fun [_] {_} z => z.2.2.1)
  exact (g.cube_apply (.of_forall (mem_univ 0))).map
    (.of_forall fun [_] {_} z => (max_le_iff.mp z).1)

/-- Going from page budget to the tape footprint. -/
theorem ink {z : Hy Page} (v : θ.Valid) (hp : Ev (Page.In R z))
    (h : GBound G (Page.gauge (fret θ)) z 1) :
    GBound G (Page.ink (θ.S^4) R) (Page.long θ z) 1 := by
  refine h.map ?_
  filter_upwards [hp] with _ hp r hr
  have le : θ.S^4 + θ.μ ≤ fret θ := by
    unfold fret
    have : 1 ≤ θ.S := by turf_pay v
    exact (Nat.add_comm ..).le.trans (Nat.add_le_add_left
      (Nat.pow_le_pow_right this (by decide)) _)
  exact ⟨hp.long θ, (Weyl.size_Dv ..).trans ((Weyl.size_mono le _).trans hr)⟩

theorem ink_page (v : θ.Valid) (pos : 0 < R) (h : GBound G (level θ P R) b 1) :
    GBound G (Page.ink (θ.S^4) (R+1)) (Page.long θ b.page) 1 :=
  ink v (h.mem.mono fun ⟨_,g⟩ => Page.In.mono
    (fun _ hx => (g.2.1.1 hx).1) pos (le_add_of_nonneg_right zero_le_one))
    (h.map (.of_forall fun [_] {_} z => z.2.1.2))

theorem ink_move {k : Hy Cord} {x : Hy X} (v : θ.Valid) (k' : Chord θ R k)
    (hx : ‖x‖ ≲[𝕡] 1) :
    Page.long θ (k x) ≲g[𝕡, Page.ink (θ.S^4) (R+1)] 1 :=
  ink v (k'.box.mono fun g _ hx => (g x hx).1) (k'.cost x hx)

end

def glance {a : ℕ} (s : Frame.Slot a) := (Bichar.normed s.ray, s.norms)

theorem glance_cd {n a : ℕ} {s : Frame.Slot a} (g : s.OK) :
    ContDiffAt ℝ n glance s :=
  let L : Frame.Slot a →ₗ[ℝ] Frame.Rates :=
    { toFun := Frame.Slot.norms
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ((Bichar.cd_normed (e := s.ray) (g.normal_ne _)).comp _
    (Frame.Slot.cd_ray contDiffAt_id g)).prodMk
    L.toContinuousLinearMap.contDiff.contDiffAt

/-! ## The game -/

variable [Radio] {τ : Take θ}

abbrev booth (τ : Take θ) (ρ : Rod r) : Setup θ r := ⟨τ.P,ρ⟩

def tuneUp (τ : Take θ) (ρ : Rod r) (k : Cord) (b : Band θ) (x : Move) :
    Ticket (booth τ ρ) where
  x := (booth τ ρ).key.write b.u + x.1.1
  norm := (b.take τ).norms + x.1.2
  goal := 0
  seed := (b.take τ).red
  stamp := { b.take τ with tape := Page.long θ (b.page + k x.2) }
  source := b.source

variable [Cusp.Engine]

def board (τ : Take θ) (ρ : Rod r) (k : Cord) (p : Props) : Game θ r where
  score b x :=
    let z := tuneUp τ ρ k b x
    (z.stream p, z.y, z.play.rates - τ.rates)
  result b x :=
    let z := tuneUp τ ρ k b x
    Band.mk b.source (b.page + k x.2) (Body.mk z.play.u z.play.slots)

theorem housing {ρ : Rod r} {k : Cord} {b : Band θ} {x : Move} (off : τ.k = 0) :
    let t := (tuneUp τ ρ k b x).play
    t.P = τ.P ∧ t.scene = τ.scene ∧ t.damp = τ.damp ∧ t.k = 0 ∧ t.cut = τ.cut := by
  cases τ; exact ⟨rfl,rfl,rfl,off,rfl⟩

theorem period_eq {ρ : Rod r} {k : Cord} {b : Band θ} {x : Move} :
    (tuneUp τ ρ k b x).play.P = τ.P := by cases τ; rfl
theorem result_eq {ρ : Rod r} {k : Cord} {p : Props} {b : Band θ} {x : Move}
    (h : (board τ ρ k p).score b x = 0) :
    ((board τ ρ k p).result b x).take τ = (tuneUp τ ρ k b x).play := by
  let t := (tuneUp τ ρ k b x).play
  have reduction : ((board τ ρ k p).result b x).take τ = { t with rates := τ.rates } := by
    unfold t; cases τ; rfl
  refine reduction.trans ?_
  have e : t.rates = τ.rates :=
    sub_eq_zero.mp (congrArg (fun x => x.2.2) h)
  rw [← e]

variable [Tracks] {ρ : Rod r} {k : Hy Cord} {R : ℝ} {p : Hy Props}
  {c : Hy (Band θ)}

structure Here (τ : Take θ) (ρ : Rod r) (k : Hy Cord) (R : ℝ) (p : Hy Props)
    (c : Hy (Band θ)) : Prop
    extends Local τ r k p c, Geared (booth τ ρ) τ.u where
  base : τ.Live ⊤
  off : τ.k = 0
  pos : 0 < R
  chord : Chord θ R k
  size : c ≲g[𝕡, level θ τ.P R] 1

namespace Here

variable (h : Here τ ρ k R p c)

include h

theorem centers :
    Ev (Centers (tuneUp τ ρ k c 0) (c.take τ)) := by
  filter_upwards [h.playing, h.calibrated] with _ play tune
  refine ⟨rfl,play,?_,add_zero _,rfl,add_zero _,tune⟩
  change { c.take τ with tape := Page.long θ (c.page + k 0) } = _
  rw [map_zero, add_zero]
  rfl

theorem jet (n : ℕ) (s : Hy (Frame.Slot θ.a))
    (near : ‖s - eye c‖ ≺[𝕡] 1) :
    JetAt 𝕡 n 1 glance s := by
  apply JetAt.of_near (glance_cd (h.base.aligned.good 0).ok)
  have g : ‖eye c - τ.frame 0‖ ≺₀ 1 := h.close
  have a : ‖s - eye c‖ ≺ 1 := fun e => near (pulse.poly.of_bound e)
  rw [near_nhds_iff]
  conv => lhs; ext; rw [dist_eq_norm_sub, ← sub_add_sub_cancel s (eye c) (τ.frame 0)]
  vgrow [a,g]

variable [RegAPI]

theorem dock : Dock 𝕡 (booth τ ρ) τ.u (c.take τ) 0 :=
  ⟨.of_forall rfl,h.playing.mono (fun g => ⟨_,g⟩), h.calibrated,
    (rich_u h.valid h.size).ws_of_le (by turf_pay h.valid) (by turf_pay h.valid), h.approach⟩

section

variable {b : Hy (Band θ)} {x : Hy Move}
  (nb : b - c ≺₀g[𝕡, level θ τ.P R] 1)
  (nx : ‖x‖ ≺₀[𝕡] 1)

omit h [RegAPI] [Tracks] [Cusp.Engine] [Radio] in
theorem squint (nb : b - c ≺₀g[𝕡, level θ τ.P R] 1) :
    ‖eye b - eye c‖ ≺[𝕡] 1 := by
  have g := gbound_ofNorm_iff.mp (scale_eye nb)
  simp only [map_sub] at g
  vgrow [g]

include nb nx

theorem near :
    NearDock 𝕡 τ.u (c.take τ) 0 (tuneUp τ ρ k b x) := by
  refine ⟨h.dock, ?_, ?_⟩
  · refine (normOK.add (h.write ((book nb).mono fun g => g.1)
      (rich_u h.valid nb)) (gbound_ofNorm_iff.mpr (bd_fst (bd_fst nx)))).congr ?_
    exact .of_forall (fun [_] => by rw [map_sub, map_sub]; exact sub_add_eq_add_sub ..)
  · change ‖(0 : Dial r) - 0‖ ≺₀[𝕡] 1
    vgrow []

variable [MR.IsoAPI] [MR.RackBox]

local notation "z" => tuneUp τ ρ k b x

theorem trial : Solar.Trial pulse τ c.u (z).temp :=
  ⟨.of_forall ⟨rfl,rfl,rfl,h.off⟩,
    .of_forall ⟨(h.field_canon z).1,h.field_periodic z⟩,
    ((h.near nb nx).field h.toGeared).fit_iso (by turf_pay h.valid)⟩

theorem retake :
    Take.Retake.K 𝕡 τ (c.take τ) (z).temp (z).seed (z).norm := by
  have g := squint nb
  have j : ‖glance (eye b) - glance (eye c)‖ ≺[𝕡] 1 :=
    fun i => g (i.trans (lip_of_halo_jet (h.jet 1) g))
  refine ⟨⟨.of_forall rfl, .of_forall rfl, .of_forall rfl,
    .of_forall h.base.shrink, .of_forall (h.field_periodic z),
    .of_forall (h.field_canon z)⟩,
    h.playing.mono (fun p => p.smooth), h.aiming, .of_forall rfl,
    h.credit.studio (h.trial nb nx), (h.near nb nx).field h.toGeared, ?_, ?_⟩
  · change ‖(glance (eye b) - glance (eye c)).1‖ ≺₀[𝕡] 1
    exact bd_fst j.little
  · have a : ‖(glance (eye b) - glance (eye c)).2 + x.1.2‖ ≺₀[𝕡] 1 :=
      bd_add (bd_snd j.little) (bd_snd (bd_fst nx))
    simp only [Prod.snd_sub, sub_add_eq_add_sub] at a
    exact a

end

/-! ## Clearance -/

section

variable {B : Hy Ultra.Box} {b : HC (Band θ)} {x : HC Move}
  (q : Patch τ.P R c B b x)

include q

local notation "z" => tuneUp τ ρ k b x

omit [RegAPI] in
theorem tape :
    (z).play.tape ≲g[𝕡, (Page.ink (θ.S^4) (R+1)).box B] 1 := by
  have v := (Page.ink_valid (θ.S^4) (R+1)).evValid
  refine ((v.box B).add
      (q.inputs.box_map v ((Page.long θ).toLinearMap.comp Band.page)
        (fun _ => ink_page h.valid h.pos))
      ((boxNorm_prod.mp q.moves).2.box_map v ((Page.long θ).toLinearMap.comp k)
        (fun _ g => ink_move h.valid h.chord (gbound_ofNorm_iff.mp g)))).box_congr ?_
  exact .of_forall fun _ => (map_add (Page.long θ) _ _).symm

omit [RegAPI] in
theorem start :
    B.N (glance (eye b)).1 ≲[𝕡] 1 ∧ B.N ((glance (eye b)).2 + x.1.2) ≲[𝕡] 1 := by
  have pc := Budget.PowClosed.const (b := pulse.poly) 4
  have m := (q.inputs.box_map normOK eye (fun _ => scale_eye)).box_N (pc.of_le q.dim)
  have j : B.N (glance (eye b)) ≲[𝕡] 1 := by
    refine cube_of_jet_halo (x := eye b) (f := glance) (h.jet 4) pc q.dim
      (fun s hs => squint (q.close s hs)) ?_
    exact .trans (.of_le (.of_forall (B.osc_nonneg _)) (.of_forall (B.osc_le_N _))) m
  have n := ((boxNorm_prod.mp (boxNorm_prod.mp q.moves).1).2).box_N (pc.of_le q.dim)
  constructor
  · exact .trans (.of_le (.of_forall (B.N_nonneg _)) (.of_forall (B.N_fst_le _))) j
  · have a : B.N (glance (eye b)).2 ≲[𝕡] 1 :=
      .trans (.of_le (.of_forall (B.N_nonneg _)) (.of_forall (B.N_snd_le _))) j
    exact .trans (.of_le (.of_forall (B.N_nonneg _)) (.of_forall (B.N_add_le _ _))) (a.add n)

omit [RegAPI] [Tracks] h in
theorem charge : Charged 𝕡 B (z).play (z).source := by
  have sz := q.inputs.box_map (q := Iso (boost θ) univ) Iso_evValid Band.source
    (s := 1) (S := pulse.poly.Bound) (fun _ g => g.map
      (.of_forall fun [_] {_} m => Iso_of_le m.2.2.2.2 (show boost θ ≤ _ by unfold boost; omega)))
  refine ⟨ev_at.mpr fun s hs => ?_,sz⟩
  filter_upwards [(q.inputs.vertex hs).mem,(sz.vertex hs).mem] with _ g i
  obtain ⟨_,w⟩ := g
  change Charge θ (tuneUp τ ρ k (vertex s b) (vertex s x)).play.P _
  rw [period_eq]
  exact ⟨w.2.2.2.1.1,w.2.2.2.1.2,i⟩

variable [MR.IsoAPI]

theorem gray : Gray 𝕡 B τ.u z where
  dim := q.dim.mono fun d => d.trans (by decide)
  want s hs := (h.near (q.close s hs) (q.tiny s hs)).want h.toGeared
  x := (normOK.box B).add (q.inputs.box_map normOK
    ((booth τ ρ).key.write.comp Band.u)
    (fun _ g => h.write ((book g).mono fun g => g.1) (rich_u h.valid g)))
    (boxNorm_prod.mp (boxNorm_prod.mp q.moves).1).1
  goal := (normOK.box B).zero

variable [MR.RackBox] [RetakeAPI]

theorem green : Green 𝕡 B p z := by
  have dim := q.dim.mono (q := B.dim ≤ 16) fun d => d.trans (by decide)
  have low := (h.gray q).field h.toGeared
  have start := h.start q
  have moves (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ B.axes)) :=
    h.retake (q.close s hs) (q.tiny s hs)
  have g : Take.Retake.Bounds 𝕡 B τ (z).play :=
    RetakeAPI.laser_cube (σ := (z).temp) h.base dim (fun s hs => ⟨_,moves s hs⟩) low
      start.1 start.2
  have ok (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ B.axes)) :=
    RetakeAPI.laser h.base (moves s hs)
  have detail (k' : ℕ) (le : k' ≤ 3) :
      (z).play.slots ≲g[𝕡, (Gauge.ofNorm.cube k' univ).box B] 1 :=
    g.slots.map (.of_forall fun [_] {_} m f hf =>
      Gauge.cube_of_le (m f hf) (le.trans (by turf_pay h.valid)))
  have pos : 0 < R+1 := add_pos h.pos one_pos
  have reach := (h.gray q).reaches h.toGeared
  refine {
    stack := ?_
    charged := charge q
    period := .of_forall (fun _ => period_eq)
    norms := ev_at.mpr fun s hs => (ok s hs).norms
    reaches := reach
    x := (h.gray q).x
    y := (h.gray q).y h.toGeared
    detail := detail 3 le_rfl
  }
  refine ClosetAPI.stack h.base h.credit dim
    (.of_forall fun _ => housing h.off) ?_
    (reach.mono fun w _ m => (w m).tune)
    (fun s hs => (h.trial (q.close s hs) (q.tiny s hs)).tiny)
    low (gbound_box_of_N g.rates) (detail 2 (by decide)) g.sleeve ⟨_,pos,h.tape q⟩
  refine ev_at.mpr fun s hs => ?_
  filter_upwards [(ok s hs).live, ((h.tape q).vertex hs).mem] with _ a m
  obtain ⟨_,w⟩ := m
  exact ⟨a, _, pos, w.1⟩

variable [PhiAPI]

theorem score :
    (board τ ρ k p).score b x ≲g[𝕡, Gauge.ofNorm.box B] 1 :=
  have a := h.green q
  boxNorm_prod.mpr ⟨a.stream h.toSound, boxNorm_prod.mpr
    ⟨a.y, (normOK.box B).sub a.rates (boxNorm_const _)⟩⟩

theorem bright (zero : Ev (B.At ((board τ ρ k p).score b x = 0))) :
    (((board τ ρ k p).result b x).take τ).image ≲g[𝕡, (Take.brightness θ).box B] 1 :=
  ((h.green q).bright h.toSound (q.dim.mono fun d => d.trans (by decide))
    (zero.mono fun g _ hs => congrArg Prod.fst (g hs))).box_congr
    (zero.mono fun g _ hs => congrArg (fun t : Take θ => t.image) (result_eq (g hs)).symm)

end

variable [MR.IsoAPI] [MR.RackBox] [RetakeAPI]

section

variable {b : Hy (Band θ)} {x : Hy Move}
  (nb : b - c ≺₀g[𝕡, level θ τ.P R] 1)
  (nx : ‖x‖ ≺₀[𝕡] 1)

include nb nx

theorem solid : Green 𝕡 default p (tuneUp τ ρ k b x) :=
  h.green (b := b) (x := x)
    ⟨.of_forall (fun [_] => by decide),
     (show b ≲g[𝕡, level θ τ.P R] 1 by
       simpa only [sub_add_cancel] using valid.evValid.add nb.bound h.size).const_box valid.evValid _,
     ((gbound_ofNorm_iff.mpr nx).bound).const_box normOK _, fun _ _ => nb, fun _ _ => nx⟩

theorem good :
    Ev (Cabin.Good p (tuneUp τ ρ k b x)) :=
  ev_at.mp (h.solid nb nx).good ∅ (.of_forall (fun [_] => Finset.empty_subset _))

theorem like (zero : Ev ((board τ ρ k p).score b x = 0)) :
    Cusp.Like univ (((board τ ρ k p).result b x).take τ).tip τ.tip := by
  intro t ht
  have j := Budget.little_base.mpr ((RetakeAPI.laser h.base (h.retake nb nx)).like t ht)
  apply Budget.little_base.mp
  refine gbound_ofNorm_iff.mp ((gbound_ofNorm_iff.mpr j).congr ?_)
  filter_upwards [zero] with _ g
  rw [result_eq g]
  rfl

theorem root [PhiAPI] (zero : Ev ((board τ ρ k p).score b x = 0)) :
    Ev (let u := (board τ ρ k p).result b x
        u.source = b.source ∧ u.page = b.page + k x.2 ∧
        (u.take τ).tune r = 0 ∧ (u.take τ).Playing b.source) := by
  filter_upwards [h.good nb nx,zero] with _ g hz
  dsimp only
  rw [result_eq hz]
  exact ⟨rfl,rfl,g.reaches.tune,g.silence h.toSound (congrArg Prod.fst hz)⟩

end

theorem solid_zero : Green 𝕡 default p (tuneUp τ ρ k c 0) :=
  h.solid (by simpa only [sub_self] using valid.evValid.zero) (by vgrow [])

theorem plays [PhiAPI] :
    Ev ((board τ ρ k p).score c 0 = 0 ∧ (board τ ρ k p).result c 0 = c) := by
  have g := h.good (b := c) (x := 0)
    (by simpa only [sub_self] using valid.evValid.zero) (by vgrow [])
  filter_upwards [g,h.centers] with _ g i
  refine ⟨Prod.ext (i.stream h.toSound g) (Prod.ext (i.y h.toSound) ?_), ?_⟩
  · have eq := congrArg Take.rates (i.play h.toSound)
    exact sub_eq_zero.mpr eq
  · change Band.mk _ (c.page + k 0) (Body.mk (tuneUp τ ρ k c 0).play.u
      (tuneUp τ ρ k c 0).play.slots) = _
    rw [map_zero, add_zero, i.play h.toSound]
    rfl

end Here

end

/-!
# Loading for a matching game

See Hm4. We want approximate surjectivity at the Jacobian of a
matching-game score, at each approximate center. The input is
the Powered resolution of the linearized equation with tape
control. First use this to load smoothly-decoded targets exactly,
via ordinary single-ray uniqueness, and then use control of the
compact part of the score and quantitative truncation.
-/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Filter Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg Phi Phi.Cabin SmoothBranching.Stab.Codec
open scoped Topology SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

local notation "𝕡" => pulse.poly

variable {θ : Turf} {r : Gear.Rack}

variable [Radio] [Cusp.Engine]

def ping (θ : Turf) (k : Cord) (x : Move) (y : Score r) : Direction r :=
  ⟨x.1.1,x.1.2,Page.long θ (k x.2),y.1,y.2.1,y.2.2⟩

variable {τ : Take θ} {ρ : Rod r}

abbrev rayPath (τ : Take θ) (ρ : Rod r) (k : Cord) (c : Band θ) (x : Move) (s : ℝ) :=
  tuneUp τ ρ k c (s • x)

theorem ray {k : Cord} {p : Props} {c : Band θ} {x : Move} {y : Score r}
    (g : Cabin.Good p (tuneUp τ ρ k c 0))
    (hz : (board τ ρ k p).score c 0 = 0)
    (ad : Ad (Page.long θ (k x.2)))
    (h : HasDerivAt (fun s : ℝ => (board τ ρ k p).score c (s • x)) y 0) :
    Ray p (rayPath τ ρ k c x) (ping θ k x y) where
  start := by rw [rayPath, zero_smul]; exact g
  silence := by rw [rayPath, zero_smul]; exact congrArg Prod.fst hz
  source _ := rfl
  setup _ := rfl
  freq _ := rfl
  cut _ := rfl
  damp _ := rfl
  goal _ := rfl
  ad := ad
  tape s := by
    change Page.long θ (c.page + k (s • x.2)) -
      Page.long θ (c.page + k ((0:ℝ) • x.2)) = _
    rw [zero_smul,map_zero,add_zero,map_add,add_sub_cancel_left,map_smul,map_smul]
    rfl
  dx := by
    have d := ((hasDerivAt_id' (0 : ℝ)).smul_const x.1.1).const_add
      ((booth τ ρ).key.write c.u)
    rw [one_smul] at d
    exact d
  dn := by
    have d := ((hasDerivAt_id' (0 : ℝ)).smul_const x.1.2).const_add (c.take τ).norms
    rw [one_smul] at d
    exact d
  stream := h.fst
  dy := h.snd.fst
  dr := by
    have d := h.snd.snd.add_const τ.rates
    simp only [board,sub_add_cancel] at d
    exact d

namespace Here

variable [Tracks] {k : Hy Cord} {R : ℝ} {p : Hy Props} {c : Hy (Band θ)}
    (h : Here τ ρ k R p c)

local notation "A" => fderiv ℝ (Game.score (board τ ρ k p) c) 0

include h

theorem patch {B : Hy Ultra.Box} {x : HC Move} (d : Ev (B.dim ≤ 4))
    (t : TinyVertices 𝕡 B x) (g : x ≲g[𝕡, Gauge.ofNorm.box B] 1) :
    Patch τ.P R c B c x :=
  ⟨d, h.size.const_box valid.evValid _,g,
    fun _ _ => valid.evValid.zero.congr (.of_forall (sub_self _).symm),
    fun s hs => (t s hs).little⟩

variable [RegAPI] [MR.IsoAPI] [MR.RackBox] [RetakeAPI] [PhiAPI]

theorem smooth : C11 𝕡 ((board τ ρ k p).score c) :=
  fun B d _ _ t g =>
    (h.score (h.patch (d.mono fun m => m.trans (by decide)) t (gbound_box_of_N g))).box_N
      ((Budget.PowClosed.const 2).of_le d)

variable {x : Hy Move}

theorem derivative_ray :
    Ev (Ray p (rayPath τ ρ k c x) (ping θ k x (A x))) := by
  have d := h.smooth.diff (x := 0) (by vgrow [])
  have g := ev_at.mp h.solid_zero.good ∅ (.of_forall (fun [_] => Finset.empty_subset _))
  filter_upwards [d,g,h.plays,h.chord.box] with _ d g z page
  apply ray g z.1 ⟨_,add_pos h.pos one_pos, Page.In.long (fun _ hp => (page x.2 hp).1) _⟩
  have i := d.hasFDerivAt.hasLineDerivAt x
  simp only [HasLineDerivAt, zero_add] at i
  exact i

variable [MessageAPI]

omit [PhiAPI] [MessageAPI] in
theorem edges (hx : ‖x‖ ≲[𝕡] 1) :
    Edges 𝕡 p (rayPath τ ρ k c x) where
  green d :=
    have g := line_bud (gbound_ofNorm_iff.mpr hx) d
    h.green (h.patch (d.axes.mono fun eq => by
      rw [Ultra.Box.dim,eq,Finset.card_singleton]; decide) g.1 g.2)

local notation "K" => booth τ ρ

theorem window (hx : ‖x‖ ≲[𝕡] 1) :
    (A x).1 - x.1.1 ≲g[𝕡,(K).key.window] 1 := by
  obtain ⟨_,a,b⟩ := (h.edges hx).receipt h.toSound
  exact ⟨_,filter_all _i => (¡(h.derivative_ray (x := x))).window h.toSound (¡b),a⟩

omit [MR.IsoAPI] [MR.RackBox] [PhiAPI] [MessageAPI] in
theorem return_center : Ev ((rayPath τ ρ k c x 0).play = c.take τ) :=
  h.centers.mono fun j => by rw [rayPath,zero_smul,j.play h.toSound]

variable {y : Hy (Score r)}

section
variable [SlotUniqueness] [LiftAPI] [StackAPI] [QuotientAPI] [Cusp.SecantAPI] [LawAPI]

theorem hit {s : Hy (Song θ)} (hx : ‖x‖ ≲[𝕡] 1)
    (shot : Ev (Shot K p (c.take τ) (ping θ k x y) s)) :
    Ev (A x = y) := by
  obtain ⟨_,_,b⟩ := (h.edges hx).receipt h.toSound
  filter_upwards [h.derivative_ray (x := x),b,h.return_center (x := x),shot] with _ d b eq g
  rw [← eq] at g
  obtain ⟨a,i,j⟩ := d.produces h.toSound b g rfl rfl rfl
  exact Prod.ext a (Prod.ext i j)

end

/-! ## Smoothly loaded targets -/

variable [TaylorAPI]
  (size : c.u ≲g[𝕡, Iso θ.sound univ] 1)

include size

omit [PhiAPI] in
theorem push {Y : Hy X}
    (cost : (K).key.read Y ≲g[𝕡, Iso (θ.S+θ.B) univ] 1) :
    let f : Hy Film := (c.take τ).push p ((K).key.read Y)
    Ev (Function.Periodic f τ.P) ∧
    f ≲g[𝕡, WS (θ.S+499) 0 univ] 1 ∧
    f ≲g[𝕡, Iso (θ.pct 98) univ] 1 := by
  let v : Hy Film := (K).key.read Y
  let t : Hy (Take θ) := (tuneUp τ ρ k c 0).play
  have eq : Ev (t = c.take τ) := h.centers.mono fun i => i.play h.toSound
  have j : t.u ≲g[𝕡, Iso θ.sound univ] 1 :=
    size.congr (eq.mono fun j => congrArg Take.u j.symm)
  have stage := h.solid_zero.stack
  obtain ⟨a,b⟩ := MessageAPI.push_high (τ := t) (v := v) stage.toPulseBoard le_rfl
    (j.const_box Iso_evValid _) (.of_forall fun _ => (h.key.canon _).1)
    (cost.const_box Iso_evValid _)
  have same := eq.mono (fun e => congrArg (fun t => t.push p v) e)
  refine ⟨?_, (a.of_const_box.congr same).ws_of_le (by linarith) le_rfl,
    b.of_const_box.congr same⟩
  have ok : Ev (Admits p t) := ev_at.mp stage.admits ∅ (.of_forall fun [_] => Finset.empty_subset _)
  filter_upwards [eq,ok] with _ e g s
  rw [e] at g
  change (c.take τ).push p v (s + (c.take τ).P) = _
  rw [← g.correct.push_shift (h.read_low Y)]
  have shift : (fun t => v (t + (c.take τ).P)) = v :=
    funext (h.key.periodic Y)
  rw [shift]

variable [SlotUniqueness] [LiftAPI] [StackAPI] [QuotientAPI] [Cusp.SecantAPI] [LawAPI]

theorem exact_target (hy : ‖y‖ ≲[𝕡] 1)
    (cost : (K).key.read y.1 ≲g[𝕡, Iso (θ.S+θ.B) univ] 1) :
    ∃ x : Hy Move, ‖x‖ ≲[𝕡] 1 ∧ Ev (A x = y) := by
  obtain ⟨f,g,i⟩ := h.push size cost
  obtain ⟨u,s,bu,_,song,bs,seat,rem⟩ :=
    h.powered _ y.2.2 f g i (bd_snd (bd_snd hy))
  let x : Hy Move := (((K).feed y.1 y.2.1 s, norms s), u)
  have tune : Ev ((c.take τ).TuneOn true univ s) :=
    (h.playing.and song).mono fun ⟨g,w⟩ => w.1.1.tune g.toBasic
  have period : Ev (Function.Periodic s.u τ.P) := by
    filter_upwards [song] with _ g
    have e := congrArg (fun t => t.body.u) g.2.1
    simp only [Song.body_shift, Body.u_shift, Int.cast_one, one_mul] at e
    exact congrFun e
  have rich_s : s.u ≲g[𝕡, rich θ] 1 :=
    bs.fit_ws (tune.mono fun g => g.per) (by turf_pay h.valid)
  have rich_y : (K).key.read y.1 ≲g[𝕡, rich θ] 1 :=
    cost.fit_ws (.of_forall (h.key.canon _).1) (by turf_pay h.valid)
  have rich_rod := (gbound_ofNorm_iff.mpr (bd_fst (bd_snd hy))).from_small
    WS_valid _ h.rod_rich
  have hx : ‖x‖ ≲[𝕡] 1 := by
    have m := gbound_ofNorm_iff.mp (h.write
      (period.mono fun g => g.sub ((h.key.periodic _).add (h.rod_periodic _)))
      (WS_evValid.sub rich_s (WS_evValid.add rich_y rich_rod)))
    have n : ‖norms s‖ ≲[𝕡] 1 := by
      change ‖Capture.marking θ (s.slots 0)‖ ≲[𝕡] 1
      exact bd_app (pulse.poly.of_bound (.const _)) seat
    exact bd_pair (bd_pair (bd_add (bd_fst hy) m) n) bu
  refine ⟨x,hx,h.hit (s := s) hx ?_⟩
  filter_upwards [tune,period,song,rem,rich_s.mem,rich_y.mem,cost.mem]
    with _ a b c' d e f g
  have rts : s.rates = y.2.2 := congrArg Drive.rates c'.2.2.1
  change Shot K p (c.take τ) ⟨x.1.1,x.1.2,_,y.1,y.2.1,y.2.2⟩ s
  rw [← rts]
  refine write_shot h.toSound _ rfl a b ?_ (congrArg Drive.force c'.2.2.1)
    (congrArg Drive.tape c'.2.2.1) c'.2.2.2 d e f ?_
  · have q := congrArg (fun t => t.body.slots) c'.2.1
    simp only [Song.body_shift, Body.slots_shift, Int.cast_one,one_mul] at q
    exact congrFun q
  · obtain ⟨_,j⟩ := iso_ws (s := θ.mid) (j := 1) g (h.key.canon _).1
      (by unfold Turf.mid; turf_pay h.valid)
    exact ⟨_,ws_wave j (h.low_class_neat (h.read_low _)) .univ ⟨le_rfl, le_rfl⟩⟩

/-! ## Passing to general targets -/

theorem load (y : Hy (Score r)) (ε : Hy ℝ) (hy : ‖y‖ ≲[𝕡] 1)
    (pos : Ev (0 < ε)) (inv : ε⁻¹ ≲[𝕡] 1) :
    ∃ x : Hy Move, ‖x‖ ≲[𝕡] 1 ∧ Ev (‖A x - y‖ ≤ ε) := by
  let x₀ : Hy Move := ((y.1,0),0)
  have hx : ‖x₀‖ ≲[𝕡] 1 := bd_pair (bd_pair (bd_fst hy) bd_zero) bd_zero
  let z : Hy (Score r) := A x₀ - y
  have hz : ‖z‖ ≲[𝕡] 1 := by
    have g : ‖A‖ ≲[𝕡] 1 := h.smooth.bound_fderiv (by vgrow [])
    exact bd_sub (bd_app g hx) hy
  obtain ⟨R,w,i⟩ : z.1 ≲g[𝕡, (K).key.window] 1 := h.window hx
  obtain ⟨C,a⟩ := h.key.bounds
  let n : Hy ℕ := ⌈(C*R*ε⁻¹)^8⌉₊
  have hn : Nat.cast n ≲[𝕡] 1 := by
    have b : (C*R*ε⁻¹)^8+1 ≲[𝕡] 1 := by ugrow [i,inv]
    refine .trans (.of_le (.of_forall (Nat.cast_nonneg _)) ?_) b
    exact .of_forall fun [_] => (Nat.ceil_lt_add_one (by positivity)).le
  let t : Hy (Score r) := (Codec.proj n z.1,z.2)
  have ht : ‖t‖ ≲[𝕡] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (max_le_max (proj_le ..) le_rfl))) hz
  have cost : (K).key.read t.1 ≲g[𝕡, Iso (θ.S+θ.B) univ] 1 := by
    obtain ⟨D,_,j,g⟩ := h.key.project (θ.S+θ.B)
    have jz : ‖z.1‖ ≲[𝕡] 1 := bd_fst hz
    have big := (hn.add Budget.Bound.rfl).pow j
    simp only [one_pow] at big
    exact ⟨D*‖z.1‖*(n+1:ℝ)^j, .of_forall (g n z.1),by ugrow [jz, big]⟩
  obtain ⟨x',hx',hit⟩ := h.exact_target size ht cost
  refine ⟨x₀-x',bd_sub hx hx',?_⟩
  filter_upwards [pos,w,hit] with _ hp g e
  rw [map_sub,e,sub_right_comm]
  change max ‖z.1 - Codec.proj n z.1‖ ‖z.2-z.2‖ ≤ ε
  rw [sub_self,norm_zero]
  have b := a.write_tail (h.key.periodic _) g.1 n
  rw [g.2] at b
  refine max_le (b.trans ((div_le_iff₀ (Lens.saving_pos n)).mpr ?_)) hp.le
  rw [mul_comm ε, ← div_le_iff₀ hp, div_eq_mul_inv]
  by_cases nn : 0 ≤ C*R*ε⁻¹
  · have q : (C*R*ε⁻¹)^8 ≤ (n:ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
    rw [Lens.saving,one_div,Real.le_rpow_inv_iff_of_pos nn (by positivity) (by norm_num)]
    simpa using q
  exact (le_of_not_ge nn).trans (Lens.saving_pos n).le

theorem ready : Correction.Good τ R c k (board τ ρ k p) :=
  ⟨h.plays,fun q => h.score q,fun i j => h.root i j,h.like,fun q => h.bright q,h.load size⟩

end Here

variable [Tracks] [RegAPI] [MR.IsoAPI] [MR.RackBox] [RetakeAPI] [PhiAPI]
    [MessageAPI] [StackAPI] [TaylorAPI] [SlotUniqueness] [LiftAPI]
    [QuotientAPI] [Cusp.SecantAPI] [LawAPI] [FocusAPI] [Keys]

theorem playable {e : Cal.Env} {τ : Take e.θ} {R : ℝ}
    {k : Hy Cord} {p : Hy Props} {a : Arc e (Band e.θ)}
    (c : Contest τ r R k p a) :
    ∃ g : Hy (Game e.θ r), ∀ x : Hy (Cue e), Ev (‖x‖ < 5) →
      Correction.Good τ R (a.fn x) k g := by
  have v := c.base.valid
  have : ∃ ρ : Rod r, Geared (booth τ ρ) τ.u := by
    apply geared v (zero_lt_one.trans_le c.base.one) c.meters
    intro y
    obtain ⟨u,g,s,h,t⟩ := c.columns y
    exact ⟨_,g,s,iso_ws h g.1 (by turf_pay v),t⟩
  obtain ⟨ρ,h⟩ := this
  refine ⟨board τ ρ k p, fun x hx => ?_⟩
  have w := (c.house.chair x hx).toRinging
  exact Here.ready
    ⟨c.point x hx,h,c.base,c.off,c.pos,c.chord,via_ring w (c.house.time x hx)⟩ w.u

end

/-! ## Recognizing velocities -/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Filter Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg Phi Phi.Cabin SmoothBranching.Stab.Codec
open scoped Topology SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

local notation "𝕡" => pulse.poly

variable {θ : Turf} {r : Gear.Rack}

variable [Cusp.Engine] {τ : Take θ} {R : ℝ} {z : ℝ → Band θ} {v : Band θ}

theorem glint [RegAPI] (h : Exit τ R z v) {d : Hy ℝ} (i : Near (𝓝[>] 0) d) :
    Glint ((z 0).take τ) ((z 0).take τ) ((z d).take τ) d v.tape := by
  have pos : Ev (0 < d) := i.mem self_mem_nhdsWithin
  have a : Near (𝓝 0) d := i.tendsto.mono_right nhdsWithin_le_nhds
  have small : d ≺₀ 1 := by
    simp only [near_nhds_iff, Real.dist_eq, sub_zero] at a
    ugrow [a]
  obtain ⟨l,p₀⟩ := h.plays.self_of_nhds
  have tail := a.tendsto.eventually h.plays

  let f (s : ℝ) := (z s).take τ
  have bright : d⁻¹ • ((f d).image - (f 0).image) ≲g[Take.brightness θ] 1 := by
    obtain ⟨C,g⟩ := h.lip
    refine ⟨C, ?_, Budget.base.of_bound (.const _)⟩
    filter_upwards [a.tendsto.eventually g,pos] with _ w j
    have m := (Take.brightness_valid θ).smul d⁻¹ w
    rw [mul_left_comm, Real.norm_eq_abs, abs_of_pos j,
      abs_of_pos (inv_pos.mpr j), inv_mul_cancel₀ j.ne', mul_one] at m
    exact m
  have b : Near (𝓝[≠] 0) d := i.tendsto.mono_right (nhdsGT_le_nhdsNE _)
  have vp : Page.In R v.page := fun _ hx => (h.page hx).1
  have vt : Page.In R v.tape := vp.long θ
  have ink₀ : d⁻¹ • ((f d).tape - (f 0).tape) - v.tape ≺₀g[Page.ink (θ.S^4) R] 1 := by
    let w : Hy Page := d⁻¹ • ((z d).page - (z 0).page) - v.page
    have g : w ≺₀g[Page.gauge (fret θ)] 1 :=
      (Page.gauge_valid _).evValid.little_one.mpr fun ε hp =>
        b.tendsto.eventually (h.slope_page ε hp)
    apply (ink l.valid _ g).congr
    · exact .of_forall (fun [_] => by unfold w; rw [map_sub,map_smul,map_sub]; rfl)
    · filter_upwards [tail] with _ r
      exact ((Page.In.sub (fun _ hx => (r.2 hx).1) (fun _ hx => (p₀ hx).1)).smul _).sub vp
  have ink₁ := cut_step pos small (Page.ink_valid _ _)
    (show d⁻¹ • ((f d).tape - (f 0).tape) ≲g[Page.ink (θ.S^4) R] 1 by
      simpa only [sub_add_cancel] using
        (Page.ink_valid ..).evValid.add ink₀.bound
          ((Page.ink_valid ..).bound_const ⟨_,vt,le_rfl⟩))
  refine ⟨l.toBasic,.of_forall l,tail.mono (fun _ g => g.1),.self l.toBasic,?_,
    .of_forall ⟨rfl,rfl⟩,.of_forall rfl,pos,⟨_,h.pos,vt⟩,⟨_,h.pos,ink₀⟩,bright⟩
  have close := cut_step pos small (Take.brightness_valid θ) bright
  have close_u : (f d).u - (f 0).u ≺₀g[Iso (θ.S-100) univ] 1 :=
    close.map (.of_forall fun [_] {_} g => g.1)
  refine Approaching.simple (tail.mono fun _ g => g.1.toBasic) (.of_forall ⟨rfl,rfl,rfl⟩)
    (.of_forall rfl) (.of_forall rfl)
    (close_u.fit_ws (tail.mono fun _ g t ht => (g.1.per t ht).sub (l.per t ht)) (by turf_pay l.valid))
    (close.map (.of_forall fun [_] {_} g => Gauge.cube_of_le g.2.1 (by turf_pay l.valid)))
    ?_ ⟨_,h.pos,ink₁⟩
  change ‖τ.rates - τ.rates‖ ≺₀ 1
  simp; exact .zero

variable [RegAPI] [Tracks] [QuotientAPI] [Cusp.SecantAPI] [LawAPI] [Radio] [FocusAPI]

theorem loop (h : Exit τ R z v) : ((z 0).take τ).Loop v.tape v.song := by
  obtain ⟨d,i⟩ := exists_near (𝓝[>] (0 : ℝ))
  obtain ⟨s,g,a,_⟩ := (glint h i).song
  have b : Near (𝓝[≠] 0) d := i.tendsto.mono_right (nhdsGT_le_nhdsNE _)
  have fu : d⁻¹ • ((z d).u - (z 0).u) - v.u ≺₀g[Iso (θ.S-100) univ] 1 :=
    Iso_evValid.little_one.mpr fun _ hp => b.tendsto.eventually (h.slope_u _ hp)
  have fs : d⁻¹ • ((z d).slots - (z 0).slots) - v.slots ≺₀g[grain θ θ.pitch] 1 :=
    (normOK.cube ..).little_one.mpr fun _ hp => b.tendsto.eventually (h.slope_slots _ hp)
  have eq : s = v.song :=
    Song.ext (by rw [a.1,Band.drive_song,h.source]; rfl)
      (Body.ext
        (tendsto_nhds_unique g.near_body (near_iso fu))
        (tendsto_nhds_unique (near_grain g.ds) (near_grain fs)))
  rwa [← eq]

variable [Keys] [MR.IsoAPI] [MR.RackBox] [RetakeAPI] [PhiAPI]
  [MessageAPI] [StackAPI] [TaylorAPI] [SlotUniqueness] [LiftAPI]

public theorem provideGameAPI : GameAPI := ⟨fun _ _ _ => valid,playable,loop⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Correction.Game.provideGameAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Correction.Game
