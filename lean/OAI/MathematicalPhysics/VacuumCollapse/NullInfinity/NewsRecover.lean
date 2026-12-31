module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalCap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelLandfall
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference.Sew
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.API
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Statement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsCut
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryComplete
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsMoments
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Round
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Switch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Radio

/-!
# Incoming news

Recovery for all close-enough news at some finite order, and for a
Hilbert cube preserving even the leading tails.

This is Paper II Theorem C (existence part), near a regular past leg.
We need recovery in *any* frame (with early shear
zero). We extract in some frame from the leg and transfer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching
section
namespace Radiation

open Set Filter SmoothBranching.News SmoothBranching.NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Transfer by a conformal change of coordinates

A round marking and its news can be carried over to conformally
related charts. The Christoffel correction for the conformal change
affects only the trace part of the shear computation (see `Radio`).
-/

section
open SmoothBranching.Coord

structure Face where
  g : V 4 → Mat 4 4
  Ω : V 4 → ℝ
  S : Set (V 4)

namespace Face

def Has (F : Face) : News → Prop := Carries F.g F.Ω F.S

structure Regular (F : Face) : Prop where
  metric {x} : x ∈ F.S → IsMetricAt 1 F.g x
  cdΩ {x} : x ∈ F.S → ContDiffAt ℝ 1 F.Ω x
  zero {x} : x ∈ F.S → F.Ω x = 0

def FaceEq (F G : Face) (φ : V 4 → V 4) (a : V 4 → ℝ) (x : V 4) : Prop :=
  pullback φ G.g x = a x ^ 2 • F.g x ∧ G.Ω (φ x) = a x * F.Ω x

/-- Conformal change up to the face. -/
structure Change (F G : Face) (φ ψ : V 4 → V 4) (a : V 4 → ℝ) : Prop where
  maps : MapsTo φ F.S G.S
  invMaps : MapsTo ψ G.S F.S
  left {x} : x ∈ F.S → ψ ∘ φ =ᶠ[𝓝 x] id
  right {y} : y ∈ G.S → φ ∘ ψ =ᶠ[𝓝 y] id
  cd {x} : x ∈ F.S → ContDiffAt ℝ ∞ φ x
  invCd {y} : y ∈ G.S → ContDiffAt ℝ ∞ ψ y
  cdA {x} : x ∈ F.S → ContDiffAt ℝ ∞ a x
  pos {x} : x ∈ F.S → 0 < a x
  fields {x} : x ∈ F.S → ∃ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, FaceEq F G φ a z

end Face

namespace Face.Change

variable {F G : Face} {φ ψ : V 4 → V 4} {a : V 4 → ℝ} (h : Change F G φ ψ a)
  {x : V 4}

private lemma diff_near (hf : ContDiffAt ℝ ∞ φ x) : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ φ t :=
  ((hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)).mono
    fun _ ht => ht.differentiableAt (by decide)

include h

lemma symm : Change G F ψ φ (fun t => (a (ψ t))⁻¹) where
  maps := h.invMaps
  invMaps := h.maps
  left := h.right
  right := h.left
  cd := h.invCd
  invCd := h.cd
  cdA hy := ((h.cdA (h.invMaps hy)).comp _ (h.invCd hy)).inv (h.pos (h.invMaps hy)).ne'
  pos hy := inv_pos.mpr (h.pos (h.invMaps hy))
  fields {y} hy := by
    have hx := h.invMaps hy
    have c := (h.invCd hy).continuousAt
    have d := diff_near (h.invCd hy)
    have v : ∀ᶠ t in 𝓝 y, FaceEq F G φ a (ψ t) →
        FaceEq G F ψ (fun t => (a (ψ t))⁻¹) t := by
      filter_upwards [c.eventually ((h.cdA hx).continuousAt.eventually_ne (h.pos hx).ne'),
        c.eventually (diff_near (h.cd hx)), d, pullback_congr (h.right hy) G.g, h.right hy]
        with t ha dc e g i ⟨m, s⟩
      rw [pullback_comp dc e, pullback_id, pullback, m, smul_pull] at g
      change φ (ψ t) = t at i
      rw [i] at s
      unfold FaceEq
      rw [← g, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha), one_smul, s,
        inv_mul_cancel_left₀ ha]
      exact ⟨rfl, rfl⟩
    have t := (h.cd hx).continuousAt.tendsto
    rw [show φ (ψ y) = y from (h.right hy).eq_of_nhds] at t
    -- Pull frequent changes along ψ by testing any neighborhood via φ.
    intro n
    obtain ⟨x, ex, eq, dy, vy, ny⟩ := ((h.fields hx).and_eventually
      ((h.left hx).and (t.eventually (d.and ((eventually_eventually_nhds.mpr v).and n))))).exists
    have eq : ψ (φ x) = x := eq
    rw [← eq] at ex
    exact ny ((dy.continuousAt.eventually ex).mp vy)

lemma bij : BijOn φ F.S G.S :=
  ⟨h.maps, LeftInvOn.injOn (fun _ hx => (h.left hx).eq_of_nhds),
    fun _ hy => ⟨_, h.invMaps hy, (h.right hy).eq_of_nhds⟩⟩

lemma d (hx : x ∈ F.S) : DifferentiableAt ℝ φ x :=
  (h.cd hx).differentiableAt (by decide)

lemma det (hx : x ∈ F.S) : (jacmat φ x).det ≠ 0 := by
  rw [← mulVec_injective_iff_det_ne]
  have e := (h.left hx).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (h.symm.d (h.maps hx)) (h.d hx), fderiv_id] at e
  refine Function.LeftInverse.injective (g := fderiv ℝ ψ (φ x)) fun u => ?_
  rw [jacmat_mulVec, ← ContinuousLinearMap.comp_apply, e]
  rfl

variable [CurvatureAPI] [ConformalAPI]

lemma transfer (hF : F.Regular) (hG : G.Regular) {f : News} (hf : F.Has f) : G.Has f := by
  obtain ⟨sm, z, w, v, σ, cd, bijZ, r, sh, prim⟩ := hf
  have m := bijZ.mapsTo
  let z' := φ ∘ z
  let w' p := w p / a (z p)
  let v' p := fderiv ℝ φ (z p) (v p)
  have c p hp := (h.cd (m hp)).comp p (cd p hp)
  suffices hh : ∀ p ∈ cyl, RoundAt G.g G.Ω z' w' v' p ∧ ShearAt G.g z' w' v' σ p from
    ⟨sm, z', w', v', σ, c, h.bij.comp bijZ,
      fun p hp => (hh p hp).1, fun p hp => (hh p hp).2, prim⟩
  intro p hp
  have x := m hp
  have y := h.maps x
  have e : z' (Radio.old 1 p) = φ (z p) := by rw [Radio.old_one]; rfl
  have pair : Radio.Pair F.g G.g F.Ω G.Ω z z' φ a 1 p := by
    refine ⟨one_pos, hp, hF.metric x, e.symm ▸ hG.metric y,
      hF.cdΩ x, e.symm ▸ hG.cdΩ y,
      (cd p hp).of_le (by decide), (Radio.old_one p).symm ▸ (c p hp).of_le (by decide),
      (h.cd x).of_le (by decide), h.det x, (h.cdA x).of_le (by decide),
      h.pos x, hF.zero x, ?_, ?_⟩
    · exact mem_closure_iff_frequently.mpr ((h.fields x).mono fun _ h =>
        mem_interior_iff_mem_nhds.mpr (h.mono fun _ h =>
          ⟨h.1, by rw [one_mul]; exact h.2⟩))
    · exact Eventually.of_forall fun t => (congrArg z' (Radio.old_one t)).symm
  have r₀ := r p hp
  have s₀ := sh p hp
  have rf : RoundAt F.g F.Ω z (fun _ => w p) (fun _ => v p) p :=
    { r₀ with cdW := contDiffAt_const, cdV := contDiffAt_const }
  have rr := pair.round (w p) (v p)
  have ss := pair.shear (σ' := σ) _ _ rf s₀.1
  simp only [Radio.old_one, inv_one, one_smul] at rr ss
  exact ⟨{ rr.mp rf with
    cdW := r₀.cdW.div ((h.cdA x).comp p (cd p hp)) (h.pos x).ne'
    cdV := (((h.cd x).fderiv_right (by decide)).comp p (cd p hp)).clm_apply r₀.cdV },
    (ss s₀.1 trivial).mp s₀⟩

theorem iff (hF : F.Regular) (hG : G.Regular) (f : News) : F.Has f ↔ G.Has f :=
  ⟨h.transfer hF hG, h.symm.transfer hG hF⟩

end Face.Change

end

/-!
## Incoming news on a straight collar

On a valid collar, any marking in the sense of `Carries` gives another
collar-valid marking: one needs to check the explicit radial-generator
and angular-diffeomorphism conditions of `Parametrizes`.
Immediate by the frame switching result.
-/

section
variable {X : Collar} {f₀ f : News}

def face (X : Collar) : Face := ⟨X.g, X.Ω, scri \ {0}⟩

theorem regular (h : X.Valid f₀) : (face X).Regular where
  metric hx :=
    let m := h.sub hx.1
    let t := h.isOpen.mem_nhds m
    ⟨(h.cdG.contDiffAt t).of_le (by decide),
      eventually_of_mem t fun _ hy => (h.sliced _ hy).isSymm, (h.sliced _ m).det_ne⟩
  cdΩ hx := (h.cdΩ.contDiffAt (h.isOpen.mem_nhds (h.sub hx.1))).of_le (by decide)
  zero hx := h.zero _ hx.1

theorem has (h : X.Valid f₀) (s : Smooth f₀) : (face X).Has f₀ := by
  obtain ⟨w, v, σ, r, t, p⟩ := h.mark
  have e := h.parametrizes
  exact ⟨s, X.z, w, v, σ, e.cd, e.bij, r, t, p⟩

open Frames in
theorem valid (h : X.Valid f₀) (k : (face X).Has f) :
    ∃ z, ({ X with z }).Valid f := by
  obtain ⟨_, z, w, v, σ, d, m, r, t, p⟩ := k
  refine ⟨z, { h with parametrizes := ?_, mark := ⟨w, v, σ, r, t, p⟩ }⟩
  obtain ⟨_, _, _, ro, -⟩ := h.mark
  change Parametrizes z
  have hz := h.parametrizes
  let := switchAPI
  obtain ⟨l, _, e⟩ := SwitchAPI.switch (z' := z) (w' := w) isOpen_univ
    (convex_univ ..) univ_nonempty (valid_face h) hz ro (fun p hp _ =>
      let s := r p hp
      ⟨m.mapsTo hp, d p hp, s.positive, s.cut, s.gradient⟩)
  have eq : EqOn z (X.z ∘ l.map) cyl := fun p hp => (e p hp trivial).1
  refine ⟨d, m, ?_, fun p hp => ?_⟩
  · obtain ⟨ψ, h, a⟩ := hz.angle
    refine ⟨_, sky_comp h l.sky_ψ, fun p hp => ?_⟩
    rw [eq hp, Function.comp_apply, a _ (l.mem hp), Label.map_sp]; rfl
  · have dz := (hz.cd _ (l.mem hp)).differentiableAt infinity
    rw [pd0_congr hp eq.eventuallyEq_nhdsWithin ((d p hp).differentiableAt infinity)
        (dz.comp _ (l.df hp)), l.pd0_comp hp dz]
    exact mul_neg_of_pos_of_neg (l.pos hp) (hz.decreasing _ (l.mem hp))

end

/-!
## News in threaded coordinates

The straight threaded domain used for preparation carries exactly
the same news fields as the original leg: it only makes a conformal
change of coordinates. See `News.Geometry.Thread`.
-/

section

open SmoothBranching.Coord

def leg (l : Leg) : Face := ⟨l.g, l.Ω, l.face \ {l.v}⟩

def straight (r : Rig) : Face := ⟨r.g0, r.Ω0, scri \ {0}⟩

variable {l : Leg} (t : l.Collar)

lemma leg_regular (hl : l.Good ∞) : (leg l).Regular where
  metric hx := (hl.eqs hx.1.1).metric.of_le (by decide)
  cdΩ hx := (hl.eqs hx.1.1).cdΩ.of_le (by decide)
  zero hx := hx.1.2

variable [Static.API]

lemma thread : Face.Change (straight t.rig) (leg l) t.c.Y t.c.Z
    (fun z => (t.a (t.c.Y z))⁻¹) := by
  have u {z} (hz : z ∈ (straight t.rig).S) := t.sub (t.lower hz.1)
  have b {x} (hx : x ∈ (leg l).S) := t.basin (.inl hx.1.1)
  refine {
    maps := fun _ hz => ⟨t.scri_face (t.lower hz.1) hz.1, t.Y_ne (u hz) hz.2⟩
    invMaps := ?_
    left := fun hz => (t.c.open_U.eventually_mem (u hz)).mono fun _ h => t.c.ZY h
    right := fun hx => (t.c.isOpen.eventually_mem (b hx)).mono fun _ h => t.c.YZ h
    cd := fun hz => t.c.cdY (u hz)
    invCd := fun hx => t.c.cdZ (b hx)
    cdA := fun hz =>
      (t.dress.cd.contDiffAt.comp _ (t.c.cdY (u hz))).inv (t.dress.pos _).ne'
    pos := fun _ => inv_pos.mpr (t.dress.pos _)
    fields := ?_
  }
  · intro x hx
    have e := t.c.YZ (b hx)
    have hn : t.c.Z x ≠ 0 := by
      intro h
      exact hx.2 (show x = l.v by rw [← e, h, t.c.Y_zero])
    have hp := t.time_pos (z := t.c.Z x) ⟨x, .inl hx.1.1, rfl⟩ hn
    refine ⟨(t.scri_iff (t.c.to_Z (b hx)) hp.le).mpr ?_, hn⟩
    rw [e]
    exact hx.1.2
  · intro z hz
    suffices ∀ᶠ z in 𝓝 z, _ from fun h => h.self_of_nhds this
    filter_upwards [t.c.open_U.eventually_mem (u hz)] with z h
    constructor
    · change pullback _ l.g z = _ • t.rig.g0 z
      rw [t.g0 h, Leg.Collar.gZ, pullback, pullback, Leg.Skeleton.conf, smul_pull,
        smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (t.dress.pos _).ne'), one_smul]
    · change l.Ω _ = _ * t.rig.Ω0 z
      rw [t.omega0_apply, inv_mul_cancel_left₀ (t.dress.pos _).ne']

theorem news_iff [CurvatureAPI] [ConformalAPI] {X : Collar} {f₀ : News}
    (h : X.Valid f₀) (hg : X.g = t.rig.g0) (hΩ : X.Ω = t.rig.Ω0) (f : News) :
    (face X).Has f ↔ Carries l.g l.Ω (l.face \ {l.v}) f := by
  have e : face X = straight t.rig := by
    unfold face
    rw [hg, hΩ]
    rfl
  rw [e]
  exact (thread t).iff (e ▸ regular h) (leg_regular t.leg) f

end

open SmoothBranching.NP.Alt

/-!
## Recovery in any marking

Change frames, transporting information about prescribed radiation
and the Hilbert cube. For each hierarchy level of neighborhood,
we can use all sufficiently small balls in the prescribed frame:
in the preparation frame one ball suffices for recovery; and inside
any chosen ball in the prescribed frame there still sits a transported
ball (for putting the Hilbert cube in).
-/

variable {S T : News → News} {f : News} {d : Data} {m : ℝ}

section

variable [Cau.CBG40] [Cau.CBG] [Cau.DevSeed]
  [Lor.GeoAPI] [Lor.LimitAPI] [Lor.PathTheory] [CurvatureAPI] [UAPI] [UniversalAPI]

lemma solves (h : Frames.Good T)
    (wide : ∀ j, Wide j d) (model : PositiveModel d)
    (ret : ∀ ⦃M : Mfd 4⦄ ⦃g : Lor M⦄ ⦃σ : V 3 → M⦄,
      g.MG univ σ → g.data σ = d → g.Retarded univ f) :
    Solves (T f) d := by
  obtain ⟨M, g, σ, mg, e⟩ := (wide 0).toSmoothVac.exists_mg
  obtain ⟨X, ι, ⟨r, -⟩, -⟩ := ret mg e
  obtain ⟨z, hz⟩ := h.valid r.collar
  have r' : Retarded g univ ({ X with z }) ι (T f) := { r with collar := hz }
  exact ⟨wide, model, M, g, σ, ⟨_, _, r'.universal mg, UAPI.early hz⟩, UniversalAPI.complete r',
    mg, e⟩

end

lemma family {F : Power.HilbertCube → News} {p w} {s : Set News} {u : Set Data}
    (h : Frames.Good T) (left : ∀ N, Smooth N → S (T N) = N) (c : Power.Cube p w F)
    (mem : ∀ t, T (F t) ∈ s)
    (realize : ∀ t, ∃ e ∈ u, Solves (T (F t)) e ∧ e.Fine m ∧ e.HasADM (tx m 0)) :
    Family s u m (fun t => T (F t)) := by
  obtain ⟨R, b⟩ := c.support
  obtain ⟨R', b'⟩ := h.band R
  have sm (t) := (c.schwartz t).toSmooth
  have eq (t t') := h.power (sm t) (sm t') (c.power_eq t t')
  refine {
    mem := mem
    support := ⟨R', fun t => b' _ (b t)⟩
    continuous := ?_
    injective := ?_
    memory := fun t t' => h.memory (sm t) ⟨R, b t⟩ (sm t') ⟨R, b t'⟩ (c.memory_eq t t')
    jump := ?_
    power := eq
    energy := ?_
    recovers := realize }
  · intro t k v ε hε
    obtain ⟨δ, hδ, sub⟩ := h.small k v ε hε
    exact (c.continuous t k v _ hδ).mono fun _ h' => sub (sm _) (sm _) h'
  · intro t t' e
    have a := congrArg S e
    rw [left _ (sm t), left _ (sm t')] at a
    exact c.embedding.injective a
  · intro t
    exact Power.jump (h.schwartz (c.schwartz t)) ⟨R', b' _ (b t)⟩
  · intro t t' n hn
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    dsimp only
    rw [pair_self, pair_self]
    exact congrArg ((1/8) * ·) (eq t t' _ (Power.tx_sky u hn))

variable [Cau.CBG40] [Cau.CBG] [Cau.DevSeed]
  [Lor.GeoAPI] [Lor.LimitAPI] [Lor.PathTheory] [CurvatureAPI] [UAPI] [UniversalAPI]
  [Power.CubeAPI] [PersistAPI] [BlueprintAPI] [MarkAPI] [PositiveAPI] [MeterAPI]

lemma recover {r : Rig} {t : NP.Reference} {o}
    (p : Port r t o m)
    (ref : (∀ j, Wide j r.data) ∧ r.data.HasADM (tx m 0))
    (h : Frames.Good T) (h' : Frames.Good S)
    (left : ∀ N, Smooth N → S (T N) = N)
    (right : ∀ N, Smooth N → T (S N) = N) :
    RecoversNear r.data m (T t.f) := by
  have sm := p.center.smooth
  refine ⟨ref, ?_, ?_⟩
  · intro k
    obtain ⟨_, ctl⟩ := p.center.decay k
    obtain ⟨_, _, b⟩ := h.bound k 4
    exact ⟨_, b (fun _ hp => (sm.angular _ hp).cd) ctl⟩
  intro j u hu hd
  obtain ⟨k, ρ, hρ, land⟩ := p.extract hu hd
  obtain ⟨ε, hε, pull⟩ := h'.small k 3.9 ρ hρ
  refine ⟨k, ε, hε, fun δ hδ => ?_⟩

  -- Make a cube fitting inside the ball after pushing forward.
  obtain ⟨δ', pos, lt⟩ := exists_between hδ.1
  obtain ⟨η, hη, push⟩ := h.small k 3.9 δ' pos
  obtain ⟨F, c, -, ctl, v, -, hit⟩ := Power.CubeAPI.cube _ p.center _ p.positive k _
    (lt_min hη hρ) 0 (fun _ => 0) (fun _ => continuous_const)
  have mem (i) : T (F i) ∈ controlBall k (T t.f) δ :=
    ⟨h.schwartz (c.schwartz i), _, lt, push (c.schwartz i).toSmooth sm
      (Control.mono (ctl i) (min_le_left ..))⟩
  have op := ball_open (h.smooth sm) k δ
  let t₀ : Power.HilbertCube := fun _ => ⟨0, le_rfl, zero_le_one⟩
  refine ⟨⟨_, mem t₀⟩, op, op.dense, ?_, ⟨_, family h left c mem ?_⟩⟩
  · rintro N ⟨sch, x, hx, control⟩
    have b := pull sch.toSmooth (h.smooth sm) (Control.mono control (hx.le.trans hδ.2))
    rw [left _ sm] at b
    obtain ⟨e, he, wide, model, -, ret⟩ := land (S N) (h'.schwartz sch) b
    rw [← right N sch.toSmooth]
    exact ⟨e, he, solves h wide model (fun _ _ _ mg => ret mg)⟩
  · intro t
    obtain ⟨e, he, wide, model, match_, ret⟩ :=
      land _ (c.schwartz t) (Control.mono (ctl t) (min_le_right ..))
    exact ⟨e, he, solves h wide model (fun _ _ _ mg => ret mg), match_ v (hit t)⟩

end Radiation
end

/-!
## Recovery for a reference leg

Pass between the leg and the sewn leg by transferring the marking,
which only needs agreement through first derivatives on the face.
-/

namespace Reference

open Radiation
open scoped ContDiff Matrix.Norms.Elementwise

lemma Past.faceRegular {L : Reference} {d v} (h : L.Past ∞ d v) :
    Face.Regular ⟨L.c.g, L.c.Ω, L.face \ {v}⟩ where
  zero hx := hx.1.2
  cdΩ hx := (h.fields hx.1.1).self_of_nhds.omega.of_le (by decide)
  metric hx := by
    have e := h.fields hx.1.1
    have s := e.self_of_nhds
    exact ⟨s.metric.of_le (by decide), e.mono fun _ hq => hq.lor.1, s.lor.det_ne⟩

open SmoothBranching.NP.Alt

public theorem recover [Static.API] [Quiet.EdgeAPI] [CurvatureAPI] [ConformalAPI]
    [BianchiAPI] [SecondAPI] [Upgrade.API]
    [SurfaceAPI] [Cartan.GeometryAPI] [Cartan.GaugeAPI] [Cartan.YMAPI]
    [NP.G.GAPI] [Static.AspectTheory] [MeterAPI] [NP.G.IntegralAPI] [CottonAPI]
    [PersistAPI] [BlueprintAPI] [MarkAPI] [WideAPI] [PositiveAPI] [Launch.StrongLift]
    [Cau.CBG40] [Cau.CBG] [Cau.DevSeed]
    [Lor.GeoAPI] [Lor.LimitAPI] [Lor.PathTheory]
    [NP.UAPI] [UniversalAPI] [News.Power.CubeAPI] [FramesAPI]
    {L : Reference} {d v}
    (h : L.Past ∞ d v) :
    (∃ f, Carries L.c.g L.c.Ω (L.face \ {v}) f) ∧
      ∀ f, Carries L.c.g L.c.Ω (L.face \ {v}) f → RecoversNear d L.m f := by
  obtain ⟨l, hl, hd, hm, P, cd, inv, hv, face, eq⟩ :=
    sew (k := ∞) (n := ∞) (by decide) le_rfl le_rfl h
  have set (q) : q ∈ l.face \ {l.v} ↔ P.symm q ∈ L.face \ {v} := by
    obtain ⟨_, rfl⟩ := P.surjective q
    simp [face, hv]
  have C : Face.Change (leg l) ⟨L.c.g, L.c.Ω, L.face \ {v}⟩
      P.symm P (fun _ => 1) :=
    { maps := fun _ => (set _).mp
      invMaps := fun _ hx => (set _).mpr (by rwa [P.symm_apply_apply])
      left := fun _ => Filter.Eventually.of_forall P.apply_symm_apply
      right := fun _ => Filter.Eventually.of_forall P.symm_apply_apply
      cd := fun _ => inv.contDiffAt
      invCd := fun _ => cd.contDiffAt
      cdA := fun _ => contDiffAt_const
      pos := fun _ => one_pos
      fields := fun hx => (eq _ hx.1).mono fun _ h => (h.1.and h.2).mono fun _ h =>
        ⟨by rw [one_pow, one_smul]; exact h.1.symm, by rw [one_mul]; exact h.2.symm⟩ }
  have iff (f) : Carries L.c.g L.c.Ω (L.face \ {v}) f ↔ Carries l.g l.Ω (l.face \ {l.v}) f :=
    (C.iff (leg_regular hl) h.faceRegular f).symm
  simp_rw [iff]
  rw [← hd, ← hm]
  have pos : 0 < l.m := hm.symm ▸ h.mass
  obtain ⟨c⟩ := hl.collar
  obtain ⟨k, o, p⟩ := port pos c
  have hx := (p.latitude.rig.seal p.latitude.ref).cap.toValid
  have carries := (news_iff c hx rfl rfl _).mp (has hx p.center.smooth)
  refine ⟨⟨_, carries⟩, fun f hf => ?_⟩

  obtain ⟨_, marked⟩ := valid hx ((news_iff c hx rfl rfl f).mpr hf)
  obtain ⟨_, _, t, s, left, right, rfl⟩ := FramesAPI.change carries.1 hf.1 hx marked
  rw [← c.data]
  refine Radiation.recover p ?_ t s left right

  rw [c.data]
  have vac : l.d.SmoothVac := by
    rw [hd, ← d.flipK_flipK]
    exact Data.SmoothVac.flipK ⟨h.cd_data, fun _ => h.constraints trivial⟩
  exact ⟨fun _ => Wide.of_static vac hl.static_end,
    PositiveAPI.rest le_rfl (Launch.StrongLift.of_static vac pos hl.static_end _)⟩

end Reference

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity
