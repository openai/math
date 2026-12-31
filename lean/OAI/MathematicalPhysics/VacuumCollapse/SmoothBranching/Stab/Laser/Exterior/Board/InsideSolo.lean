module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board.InsideBalcony
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.PlateauScreen

/-!
# Exterior obstruction solver: pure amplitude variations

Here we insert the wave transport normal form into the engine
output at beat zero. Front variable inputs in these tests are *only*
amplitude inputs, including leading circular carrier (so leading
frequency data can be nonzero). The sensor mean sees only the slow
background, and the phase equation has no amplitude terms here.
In straight mode the wave equation gives transport plus a quadratic;
on leading circular waves that quadratic is pure mean. In tangent
mode we can test a two-variable family: besides transport the result
is then just a cross term. This cross test drives the shifted
(stress-producing) input, while the pure transport tests allow us
to retire each remaining wave obstruction.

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

open scoped Ultra.Grow

variable {θ : Turf} (B : Board θ)

/-- The view of a pure wave. -/
def waveView (A : Carrier) : View := B.closeView (0,0,A)

variable {B}

/-- This assumption on the transport result comes from matching to a
mean-zero obstruction. -/
def PureTone (B : Board θ) (A : Carrier) : Prop :=
  ∀ x ∈ B.E, Continuous (fun t => A (x,t)) ∧ circleMean (fun t => A (x,t)) = 0

lemma PureTone.zero : B.PureTone 0 :=
  fun _ _ => ⟨continuous_const, circleMean_const _⟩

lemma PureTone.congr {A D : Carrier} (h : B.PureTone A)
    (he : Set.EqOn D A (padded B.E)) : B.PureTone D := by
  intro x hx
  rw [show (fun t => D (x,t)) = fun t => A (x,t) from funext (fun _ => he hx)]
  exact h _ hx

lemma waveView_congr {A D : Carrier} (he : Set.EqOn D A (padded B.E)) :
    B.waveView D = B.waveView A := close_congr (fun _ _ => rfl) (fun _ _ => rfl) he

lemma waveView_zero : B.waveView 0 = 0 := map_zero B.closeViewL

lemma mean_lin {A D Q : ℝ → Ten ℝ} {y z : ℝ} (ha : Continuous A)
    (hm : circleMean A = 0) (hd : Continuous D)
    (h : ∀ t, D t = y • A t + z • Q t) :
    circleMean D = z • circleMean Q := by
  rw [← circleMean_smul,
    show (fun t => z • Q t) = fun t => D t - y • A t from funext
      fun t => by rw [h, add_sub_cancel_left],
    circleMean_sub hd (show Continuous (fun t => y • A t) from ha.const_smul y),
    circleMean_smul, hm, smul_zero, sub_zero]

lemma views_lin [Reduced.ReducedAPI] {τ : Bool} {S : Folio θ} {c : ℂ}
    (hl : S.Legal B c) (i : Bool) {A Q : Carrier} (h : B.PureTone A) (y z : ℝ)
    (hw : ∀ x ∈ B.E, ∀ t, (S.front τ i).1 (x,t) = y • A (x,t) + z • Q (x,t))
    (hp : ∀ x ∈ B.rays 10, (S.front τ i).2 x = 0) :
    B.views τ S i = y • B.waveView A + z • B.render (Q,0) := by
  have hm (x : Sp) (hx : x ∈ B.E) :
      circleMean (fun t => (S.front τ i).1 (x,t)) = z • circleMean (fun t => Q (x,t)) := by
    refine mean_lin (h _ hx).1 (h _ hx).2 ?_ (hw x hx)
    have a := hl.lit i hx
    rw [funext (a.front τ)]
    exact a.proper.pulse τ
  let m := fun x => circleMean (fun t => Q (x,t))
  change _ = y • B.closeViewL (0,0,A) + z • B.closeViewL (m,0,Q - m ∘ Prod.fst)
  rw [← map_smul, ← map_smul, ← map_add]
  refine close_congr ?_ ?_ ?_
  · intro x hx
    change _ = y • 0 + z • m x
    rw [smul_zero, zero_add]
    exact hm _ hx
  · intro x hx
    change _ = y • (0 : ℝ) + z • (0 : ℝ)
    rw [smul_zero, smul_zero, zero_add]
    exact hp _ hx
  · rintro ⟨x,t⟩ hx
    change (S.front τ i).1 (x,t) - circleMean _ = y • A (x,t) + z • (Q (x,t) - m x)
    rw [hm x hx, hw x hx, smul_sub, add_sub_assoc]

variable (B)

def snap (l : Lilt θ) (φ : Scalar) (A : Carrier) : Scroll θ :=
  ⟨l,{φ := φ, amp := A}⟩

def quadratic (φ : Scalar) (A : Carrier) : Carrier := fun w =>
  Reduced.qform.fastQuad (B.key.param w.1, B.key.base w.1)
    (grad φ w.1) (jFast A w)

def bridge (φ : Scalar) (A D : Carrier) : Carrier := fun w =>
  Reduced.qform.cross (B.key.param w.1, B.key.base w.1)
    (grad φ w.1) (jFast A w) (jFast D w)

variable {B} {φ : Scalar} {l : Lilt θ} {x : Sp}

namespace Seating
variable (s : B.Seating φ) (h : B.Bedrock l)
include s h

lemma snap_args (A : Carrier) (hx : x ∈ B.E) (t) :
    delArgs 0 B.key.param (snap l φ A).rep (x,t) =
    ((0, B.key.state x), jCov φ x, jFast A (x,t)) := by
  rw [Key.state,← j2_congr (h.field.eventuallyEq_of_mem (s.toAxle.isOpen_E.mem_nhds hx))]
  rfl

section
variable [Reduced.ReducedAPI]

lemma snap_del (y : ℝ) (A : Carrier) (hx : x ∈ B.E) (t) :
    del 0 B.key.param (snap l φ (y • A)).rep (x,t) =
    y • B.key.W φ A (x,t) + y^2 • B.quadratic φ A (x,t) := by
  rw [del,s.snap_args h _ hx,jFast_smul,QForm.Del_zero_smul,Reduced.qform_one,
    s.core.wave hx.1,zero_add]
  · rfl
  · exact Reduced.qform_smooth (s.core.base_good hx.1)

lemma snap_dDel (b y : ℝ) (A D : Carrier) (hx : x ∈ B.E) (t) :
    dDel 0 B.key.param 0 (snap l φ (b • A)).rep (snap (θ := θ) 0 0 (y • D)).rep (x,t) =
    y • B.key.W φ D (x,t) + (b*y) • B.bridge φ A D (x,t) := by
  have e :
      delArgs 0 0 (snap (θ := θ) 0 0 (y • D)).rep (x,t) = (0, 0, y • jFast D (x,t)) := by
    change ((0,0,j2 0 x), jCov 0 x, jFast (y • D) (x,t)) = _
    rw [reads_j2.zero,jCov_zero,jFast_smul]
    rfl
  rw [dDel,s.snap_args h _ hx,e,QForm.dDel_fast,Reduced.qform_one]
  · rw [← LC.transportL_apply, Prod.smul_snd, Prod.smul_fst, map_smul,
      jFast_smul, map_smul, map_smul, smul_apply, smul_smul, mul_comm y]
    rfl
  · exact Reduced.qform_smooth (s.core.base_good hx.1)

end

variable [Sample.API] {z : ℂ} {A : Carrier} {ds : Duo (Scroll θ)}
  (hl : (B.mark 0 0 0 (snap l φ A) ds).Legal B z)
include hl

lemma snap_env : env B.τ.scene 0 (snap l φ A).rep = B.key.param ∧
    ∀ i, (ds i).l = 0 →
      denv B.τ.scene 0 (snap l φ A).rep (ds i).rep = 0 := by
  have hs : B.ScrollProper (snap l φ A) := hl.scroll
  have hf := hs.lilt.fit
  have hp := s.toTheatre.proper hs hl.beat
  have hr := (s.toAxle.sensor_rounds (s := snap l φ A) hf hs.flash).1
  have ex := Sample.API.exact s.sample
  refine ⟨(ex.at_zero hp hr).trans (s.toTheatre.panel h.field), fun i hi => ?_⟩
  have hc := s.toAxle.sensor_reg (s := ds i) hf (hl.pair.lilt.lit i) (hl.pair.flash i)
  refine (ex.dat_zero hp hr hc (s.toAxle.sensor_rounds hf (hl.pair.flash i)).1).trans ?_
  rw [show (ds i).rep.g = 0 from congrArg Lilt.g hi, s.toTheatre.mute]

omit hl
variable [Reduced.ReducedAPI]

lemma straight_snap {y : ℝ}
    (hl : (B.mark 0 0 0 (snap l φ (y • A)) ds).Legal B z) (i : Bool)
    (ht : B.PureTone (B.key.W φ A)) :
    B.views false (B.mark 0 0 0 (snap l φ (y • A)) ds) i =
      y • B.waveView (B.key.W φ A) + y^2 • B.render (B.quadratic φ A,0) := by
  let r := snap l φ (y • A)
  refine views_lin hl i ht _ _ ?_ ?_
  · intro x hx t
    change del 0 (env _ _ r.rep) r.rep (l.Y x,t) = _
    have e : env B.τ.scene 0 r.rep = _ := (s.snap_env h hl).1
    rw [h.Y, e]
    exact s.snap_del h y A hx t
  · intro x hx
    change Exterior.eik r.rep (l.Y x) = _
    rw [h.Y]
    exact s.rest_eik h.field rfl hx

lemma tangent_snap {b y : ℝ} {D : Carrier}
    (hl : (B.mark 0 0 0 (snap l φ (b • A)) ds).Legal B z) (i : Bool)
    (hd : ds i = snap 0 0 (y • D)) (ht : B.PureTone (B.key.W φ D)) :
    B.views true (B.mark 0 0 0 (snap l φ (b • A)) ds) i =
      y • B.waveView (B.key.W φ D) + (b*y) • B.render (B.bridge φ A D,0) := by
  let r := snap l φ (b • A)
  have ee : (ds i).l = 0 := by rw [hd]; rfl
  have arg (x) : eikArgs (ds i).rep x = 0 := by
    rw [hd]
    exact Prod.ext rfl (funext fun j => pd_const 0)
  refine views_lin hl i ht _ _ ?_ ?_
  · intro x hx t
    change dDel 0 (env _ _ r.rep) (denv _ _ r.rep (ds i).rep + 0) r.rep (ds i).rep
      (l.Y x,t) - 0 + fderiv ℝ _ _ ((ds i).l.ξA (x,t)) = _
    obtain ⟨e,u⟩ := s.snap_env h hl
    unfold r
    rw [ee,show (0 : Lilt θ).ξA (x,t) = 0 from rfl,map_zero,add_zero,
      add_zero,sub_zero,h.Y,e,u i ee,hd]
    exact s.snap_dDel h b y A D hx t
  · intro x hx
    change Exterior.dEik r.rep (ds i).rep (l.Y x) +
      fderiv ℝ _ _ ((ds i).l.ξ x) = _
    rw [ee,show (0 : Lilt θ).ξ x = 0 from rfl,map_zero,add_zero,
      Exterior.dEik,arg,map_zero]

end Seating

variable {o : Organ θ}

def loud (B : Board θ) (a : Duo (AmpRaw B.count)) : Duo B.Ink :=
  fun i => Ink.mk 0 (0,a i)

lemma loud_smul (a : Duo (AmpRaw B.count)) (b : ℝ) (i : Bool) :
    (b • B.loud a) i = Ink.mk 0 (0,b • a i) :=
  Prod.ext (smul_zero ..) (Prod.ext (smul_zero ..) rfl)

lemma snap_loud (h : B.Bedrock (o.run 0)) (a : Duo (AmpRaw B.count)) (b : ℝ) :
    B.scroll o φ ((b • B.loud a) false) =
      snap (o.run 0) φ (b • B.carrierFilm (o.run 0) (a false)) := by
  rw [loud_smul]
  refine congrArg (Scroll.mk _) ?_
  change B.reveal φ (o.run 0) (0,b • a false) = _
  unfold reveal
  congr 1
  · dsimp only
    rw [map_smul,h.Z]
    rfl
  · rw [show ((0,b • a false) : FlashRaw B.count).1.1 = 0 from rfl,add_zero,h.Z]
    rfl

lemma snap_d_loud (h : B.Bedrock (o.run 0)) (z : ℂ) (a d : Duo (AmpRaw B.count))
    (b y : ℝ) (i) :
    B.dscroll o φ z ((b • B.loud a) false) (y • B.loud d) i =
      snap 0 0 (y • B.carrierFilm (o.run 0) (d i)) := by
  have e : (fun j => ((y • B.loud d) j).1) = 0 := funext fun _ => smul_zero ..
  rw [loud_smul,dscroll,e,map_zero]
  dsimp only
  rw [loud_smul]
  refine congrArg (Scroll.mk _) ?_
  unfold dReveal
  congr 1
  · funext w
    change B.dCarrierFilm _ 0 _ (y • d i) _ - fderiv ℝ _ _ 0 = _
    rw [map_zero,sub_zero,dCarrierFilm_zero,map_smul,h.Z]
    rfl
  · funext x
    change 0 - fderiv ℝ _ _ 0 = (0 : ℝ)
    rw [map_zero,sub_zero]

lemma tiny_test {R : Type} [AddCommGroup R] [Module ℝ R] {S : Screen R}
    {w : Scale} {v : Hy R} {y : Hy ℝ} (s : S.Valid) (h : S.Ok w.sub 1 v)
    (hy : Ev (|y| ≤ w.a^2)) : S.Ok .base w.a (y • v) := by
  obtain ⟨C,hc,-,h'⟩ := s.tight h (wide_sub w).loose
  have b : y ≲ w.a^2 := Bound.of_abs_le (hy.mono fun e => e.trans (le_abs_self _))
  exact s.mono (s.smul (B := w.a^2) h' (by ugrow [b])) le_rfl (by ugrow [w.a_sub, hc])

variable {m : Mode} {L : Rates}

namespace Amplifier
variable [Tracks] [Cusp.Engine] [Sample.API] (ha : B.Amplifier o φ m L)
include ha

lemma legal_pair {g d : Hy (Duo B.Ink)}
    (hg : (B.space .straight).screen.Ok B.ω.sub 1 g)
    (hd : (B.space m).screen.Ok B.ω.sub 1 d) :
    Ev (∀ᶠ z : ℝ × ℝ in 𝓝 0, (B.mix o φ m L 0 (z.1 • g) (z.2 • d)).Legal B m.z) := by
  have aux : Ev (∀ z : ℝ × ℝ, |z.1| ≤ B.ω.a^2 → |z.2| ≤ B.ω.a^2 →
      (B.mix o φ m L 0 (z.1 • g) (z.2 • d)).Legal B m.z) := by
    simp only [ev_forall, ev_imp]
    intro z hb hy
    exact ha.legal ⟨B.ω.a, B.ω.a_pos, by ugrow [B.ω.a_sub], by ugrow [],
      tiny_test (B.space_ok _).valid hg hb, tiny_test (B.space_ok _).valid hd hy⟩
  filter_upwards [aux, B.ω.a_pos] with i k hp
  have ha2 : 0 < B.ω.a^2 := by positivity
  filter_upwards [
    continuous_fst.abs.continuousAt.eventually (ge_mem_nhds (by simpa using ha2)),
    continuous_snd.abs.continuousAt.eventually (ge_mem_nhds (by simpa using ha2))]
    using k

end Amplifier

def recordTest (B : Board θ) (o : Organ θ) (φ : Scalar) (τ : Bool) (z : ℂ)
    (g d : Duo B.Ink) :=
  B.record o φ z 0 0 0 (B.bed τ g d) (B.part τ d)

lemma mix_zero [UIdx] (g d : Duo B.Ink) :
    B.mix o φ m L 0 g d = B.recordTest o φ m.tangent m.z g d := by
  rw [mix, zero_smul, zero_smul]
  rfl

lemma F_zero [UIdx] (g d : Duo B.Ink) :
    (B.rig o φ m L).F 0 g d = B.views m.tangent (B.recordTest o φ m.tangent m.z g d) := by
  rw [← mix_zero (L := L)]
  rfl

def backTerm (B : Board θ) (φ : Scalar) (τ : Bool) (A D : Carrier) : View :=
  if τ then B.render (B.bridge φ A D,0) else B.render (B.quadratic φ D,0)

lemma wave_test [Sample.API] [Reduced.ReducedAPI] {z : ℂ} {τ : Bool}
    (s : B.Seating φ) (h : B.Bedrock (o.run 0))
    (a d : Duo (AmpRaw B.count)) (b y : ℝ) (i : Bool)
    {A D : Carrier} (ha : B.carrierFilm (o.run 0) (a false) = A)
    (hd : B.carrierFilm (o.run 0) (d (if τ then i else false)) = D)
    (ht : B.PureTone (B.key.W φ D)) :
    let t := B.recordTest o φ τ z (b • B.loud a) (y • B.loud d)
    t.Legal B z →
      B.views τ t i = y • B.waveView (B.key.W φ D) +
        (if τ then b*y else y^2) • B.backTerm φ τ A D := by
  subst A D
  cases τ
  · simp only [recordTest, bed, Bool.false_eq_true, ↓reduceIte, record] at ht ⊢
    rw [snap_loud h]
    exact fun hl => s.straight_snap h hl i ht
  · simp only [recordTest, bed, part, ↓reduceIte, record] at ht ⊢
    rw [snap_loud h]
    exact fun hl => s.tangent_snap h hl i (snap_d_loud h ..) ht

namespace Amplifier

variable [Tracks] [Cusp.Engine] [Sample.API] [Reduced.ReducedAPI]
  (k : B.Amplifier o φ m L) (s : B.Seating φ)
include k s

lemma wave_rect {a d : Hy (Duo (AmpRaw B.count))} {A : Hy Carrier} {D : Hy (Duo Carrier)}
    (hg : (B.space .straight).screen.Ok B.ω.sub 1 (B.loud a))
    (hd : (B.space m).screen.Ok B.ω.sub 1 (B.loud d))
    (ha : Ev (B.carrierFilm (o.run 0) (a false) = A))
    (he : Ev (∀ i, B.carrierFilm (o.run 0) (m.feed d i) = D i))
    (ht : Ev (∀ i, B.PureTone (B.key.W φ (D i)))) :
    Ev (∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ i,
      (B.rig o φ m L).F 0 (z.1 • B.loud a) (z.2 • B.loud d) i =
      z.2 • B.waveView (B.key.W φ (D i)) +
        (if m.tangent then z.1*z.2 else z.2^2) • B.backTerm φ m.tangent A (D i)) := by
  filter_upwards [k.legal_pair hg hd, ha, he, ht] with _ hl ha he ht
  filter_upwards [hl] with z hz i
  rw [mix_zero] at hz
  rw [F_zero]
  exact wave_test s k.bedrock _ _ _ _ i ha (he i) (ht i) hz

lemma wave_line {d : Hy (Duo (AmpRaw B.count))} {D : Hy (Duo Carrier)}
    (hd : (B.space m).screen.Ok B.ω.sub 1 (B.loud d))
    (he : Ev (∀ i, B.carrierFilm (o.run 0) (m.feed d i) = D i))
    (ht : Ev (∀ i, B.PureTone (B.key.W φ (D i)))) :
    Ev (∀ᶠ y : ℝ in 𝓝 0, (B.rig o φ m L).F 0 0 (y • B.loud d) =
      y • (fun i => B.waveView (B.key.W φ (D i))) +
      y^2 • (if m.tangent then 0 else fun i => B.render (B.quadratic φ (D i),0))) := by
  filter_upwards [k.wave_rect s (a := 0) (B.space_ok _).valid.zero hd (.of_forall rfl) he ht]
    with _ h
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h] with y hy
  funext i
  dsimp only [id] at hy
  rw [← zero_smul ℝ (B.loud 0),hy]
  by_cases h : m.tangent = true
  · rw [ite_eq_left h, ite_eq_left h,zero_mul,zero_smul,smul_zero,add_zero,add_zero]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,backTerm,ite_eq_right h]
    rfl

end Amplifier

/-! ## Wave cancellation -/

private lemma deriv_lin {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f : ℝ → R} {a : R} (b : R)
    (h : f =ᶠ[𝓝 0] fun y => y • a + y^2 • b) :
    deriv f 0 = a := by
  rw [h.deriv_eq, (((hasDerivAt_id' (0:ℝ)).smul_const a).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).smul_const b)).deriv]
  simp

lemma diff_lin {F : ℝ → Output} {a b : Output}
    (h : ∀ᶠ y in 𝓝 0, F y = y • a + y^2 • b) : Rig.diff F = a := by
  funext i
  unfold Rig.diff
  refine Prod.ext (funext fun x => deriv_lin ((b i).1 x) ?_) (Prod.ext
    (funext fun x => deriv_lin ((b i).2.1 x) ?_) (funext fun x => deriv_lin ((b i).2.2 x) ?_))
  all_goals filter_upwards [h] with y hy; rw [hy]; rfl

/-- The part of a job used to write down the wave and mean
cancellation identities. -/
structure Soundtrack [Tracks] [Cusp.Engine] (B : Board θ) (o : Organ θ) (φ : Scalar)
    (m : Mode) (L : Rates) (C : Cast) : Prop where
  seats : B.Seating φ
  amp : B.Amplifier o φ m L
  credits : B.Credits m L C

abbrev Screens (B : Board θ) := Slot B.key → Hy View

section
variable [Tracks] [Cusp.Engine]
structure Revue (B : Board θ) (o : Organ θ) (φ : Scalar)
    (m : Mode) (L : Rates) (C : Cast)
    (n : ℕ) (s : Stage) (T : ℝ) (S : Hy Output) (u : B.Screens) (t : Hy Timbre) :
    Prop extends B.Soundtrack o φ m L C where
  two : 2 ≤ n
  start : C.kind.start ≤ n
  live : Rig.Live n s
  range : B.key.Range T
  eligible : (B.rig o φ m L).Eligible B.key C n s S
  face (q) : Ev (B.key.Face q.1 T (S q.2) (u q))
  sheet : B.SheetMusic m.z (pitch θ m.tangent) n S t

variable {C : Cast} {n : ℕ} {s : Stage} {T : ℝ}
  {S : Hy Output} {u : B.Screens} {t : Hy Timbre}
  {J : Badge B.Ink}

lemma Soundtrack.channel (k : B.Soundtrack o φ m L C) (i : Bool)
    (hi : C.kind = .nonlinear → i = false) : m.channel i = i := by
  unfold Mode.channel
  split
  · rfl
  · rename_i h; exact (hi (k.credits.tangent.mp (Bool.eq_false_iff.mpr h))).symm

namespace Revue
variable (h : B.Revue o φ m L C n s T S u t)
include h

lemma feed : Ev (∀ i, S (m.channel i) = S i) := by
  cases hk : m.tangent
  · filter_upwards [h.eligible.diag (h.credits.tangent.mp hk)] with _ hd i
    simpa only [Mode.channel, hk, Bool.false_eq_true, ↓reduceIte] using
      (diag_channel hd i).symm
  · exact .of_forall fun i => by rw [Mode.channel,ite_eq_left hk]

lemma face_t (q : Slot B.key) :
    Ev (B.key.Face q.1 T ((t.1 q.2).1,t.2.1 q.2,t.2.2 q.2) (u q)) := by
  filter_upwards [h.sheet.eq, h.face q] with _ e f
  rw [e] at f
  have a := h.seats.toAxle
  refine Key.Face.trans ?_ f
  exact
    { mean := fun _ hx => (Set.indicator_of_mem (a.balcony h.range hx) _).symm
      phase := fun _ hx => (Set.indicator_of_mem
        ((a.balcony_aperture h.range hx.1).mp hx) _).symm
      wave := fun y hx => (Set.indicator_of_mem (show y ∈ padded B.E from
        a.balcony h.range hx) _).symm }

variable (hs : s ≠ .a)
include hs

lemma high : n ≠ 2 := by
  have l : 3 ≤ n := by cases s <;> first | exact h.live | contradiction
  exact Nat.ne_of_gt l

lemma no_slow : Ev (Rig.SlowZero S) := by
  cases s
  · contradiction
  · exact h.eligible.stageB rfl
  · exact (h.eligible.stageC rfl).mono fun e => by rw [e]; exact fun _ => ⟨rfl,rfl⟩

variable {v : Hy (Duo Carrier)} (hv : B.Shout m.z n v)
  (hw : ∀ i, Ev (∀ y ∈ padded B.E, B.key.W φ (v i) y = - t.2.2 i y))
include hw

lemma voice : Ev (∀ i, B.PureTone (B.key.W φ (m.feed v i)) ∧
    B.waveView (B.key.W φ (m.feed v i)) = - S i) := by
  obtain ⟨_,hm⟩ := h.eligible.music
  filter_upwards [eventually_all.mpr hw, hm, h.sheet.eq, h.feed, h.no_slow hs] with _ e g k eq sz i
  rw [← eq i]
  let j := m.channel i
  have es : (S j).2.2 = (padded B.E).indicator (t.2.2 j) := by rw [k]; rfl
  constructor
  · intro x hx
    have he (u) : B.key.W φ (m.feed v i) (x,u) = -(S j).2.2 (x,u) := by
      rw [es, Set.indicator_of_mem (show (x,u) ∈ padded B.E from hx)]
      exact e j _ hx
    rw [funext he]
    exact ⟨(g j x).trig.continuous.neg, by rw [circleMean_neg, (g j x).mean, neg_zero]⟩
  · have ew : S j = B.closeViewL (0,0,t.2.2 j) :=
      Prod.ext ((sz j).1.trans (Set.indicator_zero (Ten ℝ) B.E).symm) (Prod.ext
        ((sz j).2.trans (Set.indicator_zero ℝ (B.rays 10)).symm) es)
    rw [show S (m.channel i) = _ from ew, ← map_neg]
    exact close_congr (fun _ _ => (neg_zero ..).symm)
      (fun _ _ => (neg_zero ..).symm) (fun _ => e j _)

include hv
variable [Sample.API] [Reduced.ReducedAPI]

lemma wave_hit : (B.rig o φ m L).Hit B.key C J n s S (B.tenor m (B.silent v)) 0 := by
  have k := hv.coeff h.amp.admits
  have vn := h.voice hs hw
  refine ⟨k, fun e => (h.high hs e).elim, fun _ => ModeReady.tenor_slow,
    fun f => (hs f.2).elim, fun _ => .of_forall rfl, ?_⟩
  have film : Ev (∀ i, B.carrierFilm (o.run 0) (m.feed (m.feed (B.silent v)) i) =
      m.feed v i) := by
    refine .of_forall fun i => ?_
    simp [Mode.feed, Mode.channel,silent]
  have eq := h.amp.wave_line h.seats (d := m.feed (B.silent v)) k.ok film
    (vn.mono fun a i => (a i).1)
  filter_upwards [eq, vn] with _ he vn
  refine ⟨0, fun f => (hs f.2).elim, fun _ => rfl, ?_⟩
  have de : Rig.diff (fun y => (B.rig o φ m L).F 0 0 (y • B.tenor m (B.silent v))) = -S :=
    (diff_lin he).trans (funext fun i => (vn i).2)
  rw [de,add_neg_cancel,add_zero]
  exact ⟨fun _ => ⟨rfl,rfl⟩, fun _ _ => rfl⟩

lemma wave_win {w} (he : B.OnEdge T v w) :
    (B.rig o φ m L).Won B.port C J n s S T fun q => waveMove n (w q) := by
  refine Rig.Won.wave (h.wave_hit hs hv hw) fun q hq => (he q).mono fun e =>
    ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  change Set.EqOn (v (m.channel q.2)) (w q) _
  rw [h.toSoundtrack.channel _ hq]
  exact e

omit hv hw hs

omit [Sample.API] [Reduced.ReducedAPI] in
lemma pulled_iff {a : Half} {w} :
    B.Pulled T n t.2.2 a w ↔ ∀ q, B.key.WaveDriven q.1 T n (u q) a (w q) := by
  constructor
  · intro hp q
    refine ⟨(hp q).reg, ?_⟩
    filter_upwards [(hp q).eqn, h.face_t q] with _ e f y hy
    exact (e y hy).trans (congrArg Neg.neg (f.wave hy.1))
  · intro hp q
    refine ⟨(hp q).reg, ?_⟩
    filter_upwards [(hp q).eqn, h.face_t q] with _ e f y hy
    exact (e y hy).trans (congrArg Neg.neg (f.wave hy.1).symm)

lemma wave_game (hs : s ≠ .a) (p : B.WavePlayer φ) (Γ : Seed B.key) (χ : Exchange B.key) :
    B.key.EGame T n s C Γ χ u ((B.rig o φ m L).Won B.port C J n s S T) := by
  have n2 := h.high hs
  cases s
  · contradiction
  · rw [Key.EGame, ite_eq_right n2]
    obtain ⟨w,k,r⟩ := p.drive h.amp.admits.allowed h.range h.sheet.wave
    refine ⟨w,h.pulled_iff.mp k,fun v hv => ?_⟩
    obtain ⟨_,a,e,b⟩ := r v (h.pulled_iff.mpr hv)
    exact h.wave_win hs a b e
  · rw [Key.EGame, ite_eq_right n2]
    intro w hw
    obtain ⟨_,a,e,b⟩ := p.receive h.amp.admits.allowed h.range hw
    refine h.wave_win hs a (fun i => ?_) e
    filter_upwards [b i,h.sheet.eq,h.eligible.stageC rfl] with _ eq k z y hy
    have he : t.2.2 i y = (B.hears t i).2.2 y := (Set.indicator_of_mem hy _).symm
    rw [eq y hy,he,← k,z]
    exact (neg_zero ..).symm

end Revue
end

/-! ## Kick (circular wave) -/

def strike (B : Board θ) (a : AmpRaw B.count) : Duo B.Ink :=
  B.loud fun _ => a

variable {Γ : Seed B.key} {a : Hy (AmpRaw B.count)}

lemma Burst.strike_coeff (h : B.Burst φ Γ a) (m : B.ModeReady .straight) :
    Rig.Coeff (B.space .straight) B.ω.slim 1 (B.strike a) :=
  m.tenor_coeff h.ok (fun _ => by simpa using h.mirror) ⟨1,fun _ => h.tuned⟩

lemma louder_coeff {X : Type} [AddCommGroup X] [Module ℝ X] {s : Space X}
    {β : Budget} {n : ℕ} {x : Hy X} (v : s.Ok) (h : Rig.Coeff s β n x)
    {b : Hy ℝ} (hb : b ≲[β] 1) :
    Rig.Coeff s β n (b • x) where
  ok := v.valid.smul_one h.ok hb
  parity := by
    filter_upwards [v.mirror,h.parity] with _ hm hx
    rw [smul_comm _ b]
    exact hm.smul b (x := (x,_)) hx
  tuned := by
    obtain ⟨k,hk⟩ := h.tuned
    refine ⟨k, ?_⟩
    filter_upwards [v.tuned k,hk] using fun _ h => h.smul _

lemma Burst.strike_sub (h : B.Burst φ Γ a) (m : B.ModeReady .straight) :
    (B.space .straight).screen.Ok B.ω.sub 1 (B.strike a) :=
  (B.space_ok _).valid.mono (h.strike_coeff m).ok B.ω.slim_le .rfl

lemma Burst.strike_face (h : B.Burst φ Γ a) (ax : B.Axle)
    (hl : B.Level l) {T : ℝ} (ht : B.key.Range T) (i) :
    Ev (B.key.Face i T (Ink.view (B.strike a false)) (0,0,Γ i)) := by
  filter_upwards [(h.leading hl).edge ht i] with _ e
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro ⟨x,t⟩ hx
  exact (B.carrierFilm_off (ax.lamp_off (ax.balcony_off ht hx)) t l a).symm.trans (e hx)

lemma render_constant {Q : Carrier}
    (h : ∀ x ∈ B.E, ∃ c, ∀ t, Q (x,t) = c) :
    (B.render (Q,0)).2.2 = 0 := by
  change (padded B.E).indicator _ = _
  rw [show (0 : Carrier) = (padded B.E).indicator 0 from (Set.indicator_zero (Ten ℝ) (padded B.E)).symm]
  apply Set.indicator_congr
  rintro ⟨x,t⟩ hx
  obtain ⟨c,hc⟩ := h x hx
  change Q (x,t) - circleMean (fun u => Q (x,u)) = 0
  rw [hc,funext hc,circleMean_const,sub_self]

lemma pureTone_null {W : Carrier} (h : ∀ y ∈ padded B.E, W y = 0) : B.PureTone W :=
  PureTone.zero.congr (fun _ => h _)

lemma waveView_null {W : Carrier} (h : ∀ y ∈ padded B.E, W y = 0) : B.waveView W = 0 :=
  (waveView_congr (A := 0) (fun _ => h _)).trans waveView_zero

section
variable [Tracks] [Cusp.Engine] {C : Cast} {J : Badge B.Ink}

lemma Amplifier.level (k : B.Amplifier o φ m L) : B.Level (o.run 0) := by
  obtain ⟨_,h⟩ := k.tuned
  exact level_of_lens h.lens

variable [Sample.API] [Reduced.ReducedAPI]

lemma Amplifier.strike_badged (k : B.Amplifier o φ .straight L)
    (s : B.Seating φ) (h : B.Burst φ Γ a) (hc : C.gain ≲[B.ω.slim] 1)
    (hk : ∀ [UIdx], J.kick = C.gain • B.strike a) :
    (B.rig o φ .straight L).Badged B.port Γ C J where
  coeff := by
    simp only [hk]
    exact louder_coeff (B.space_ok _) (h.strike_coeff k.admits) hc
  edge i T ht := by
    simp only [hk]
    filter_upwards [h.strike_face s.toAxle k.level ht i] with _ f
    rw [port,Pi.smul_apply,map_smul]
    simpa using f.smul C.gain
  defect := by
    simp only [hk]
    let A : Hy Carrier := B.carrierFilm (o.run 0) a
    have g := h.leading k.level
    have test := k.wave_line s (d := fun _ => a) (D := fun _ => A)
      (h.strike_sub k.admits) (.of_forall fun _ => rfl)
      (g.wave.mono fun e _ => pureTone_null e)
    filter_upwards [test,g.wave,g.quad] with _ test hw hq
    refine ⟨C.gain^2 • (fun _ => B.render (B.quadratic φ A,0)), ?_, ?_⟩
    · intro i
      change C.gain^2 • (B.render (B.quadratic φ A,0)).2.2 = _
      rw [render_constant, smul_zero]
      exact hq
    · have tc : Tendsto (fun y => y * C.gain) (𝓝 0) (𝓝 0) :=
        by simpa only [id,zero_mul] using (show Tendsto id (𝓝 (0 : ℝ)) _ from tendsto_id).mul_const C.gain
      filter_upwards [tc.eventually test] with y hy
      rw [smul_smul]
      refine hy.trans ?_
      rw [ite_eq_right (by decide),
        show (fun _ : Bool => B.waveView (B.key.W φ A)) = 0 from
          funext (fun _ => waveView_null hw),
        smul_zero,zero_add,mul_pow,smul_smul]
end

/-! ## Closing row A from a mean response -/

/-- This is what the mean solver has to produce given the stress
`Y` it may count on (zero in the free case). The closing
lemmas below then rebuild `Won`, in particular using a shifted
kick family satisfying `ShiftReply` in the pinned case. -/
def Coda (B : Board θ) (o : Organ θ) (φ : Scalar) (m : Mode) (L : Rates)
    (C : Cast) (J : Badge B.Ink) (n : ℕ) (T : ℝ) (S : Hy Output)
    (Y : Hy (Duo TenField)) (g : Slot B.key → Hy MeanFn)
    (b d : Slot B.key → Hy PhaseFn) : Prop :=
  ∃ D : Hy (Duo B.Ink),
    Rig.Coeff (B.space m) B.ω.sub n D ∧
    (n = 2 → (B.space m).slow.Ok B.ω.slim 1 (D - B.ω.L • J.col)) ∧
    (∀ q, (C.kind = .nonlinear → q.2 = false) →
      Ev (B.key.Face q.1 T (Ink.view (D q.2)) (g q,B.key.combine q.1 (b q) (d q),0))) ∧
    Ev (let R := S + Rig.diff (fun y => (B.rig o φ m L).F 0 0 (y • D))
        (∀ i, (R i).1 + B.E.indicator (Y i) = 0 ∧ (R i).2.1 = 0) ∧
        (n = 2 → Rig.WaveZero R))

variable {C : Cast} {J : Badge B.Ink} {n : ℕ} {T : ℝ} {S : Hy Output}
    {Y : Hy (Duo TenField)} {g : Slot B.key → Hy MeanFn}
    {b d : Slot B.key → Hy PhaseFn}

lemma Coda.free (h : B.Coda o φ m L C J n T S 0 g b d) (hk : C.kind ≠ .pin) :
    (B.rig o φ m L).Won B.port C J n .a S T (fun q => B.key.meanMove q.1 n (g q) (b q) (d q)) := by
  obtain ⟨D,c,k,f,e⟩ := h
  refine Rig.Won.mean (D := D) ⟨c,k,(fun _ => ModeReady.space_slow.mpr (space_screen.mp c.ok).1),
    fun t => (hk t.1).elim,fun _ => .of_forall rfl,?_⟩ f
  filter_upwards [e] with _ e
  refine ⟨0,fun t => (hk t.1).elim,fun _ => rfl,?_⟩
  rw [add_zero]
  refine ⟨fun i => ⟨?_, (e.1 i).2⟩, fun n2 => e.2 (n2.resolve_left (fun hn => hn rfl))⟩
  have h := (e.1 i).1
  have ez : B.E.indicator ((0 : Duo TenField) i) = 0 := Set.indicator_zero (Ten ℝ) B.E
  rw [ez,add_zero] at h
  exact h

lemma shout_odd {z : Hy ℂ} {v : Hy (Duo WaveFn)} (h : B.Shout z 1 v) (hn : Odd n) :
    B.Shout z n v where
  ok := h.ok
  tuned := h.tuned
  mirror i := by simpa only [hn.neg_one_pow,pow_one] using h.mirror i

def strain (B : Board θ) (φ : Scalar) (A : Carrier) (v : Duo Carrier) : Output :=
  fun i => B.render (B.bridge φ A (v i),0)

lemma strain_stress {A : Carrier} {v : Duo Carrier} {y : Duo TenField} {R : Output}
    (h : ∀ i, Set.EqOn (B.crossMean φ A (v i)) (y i) B.E)
    (k : ∀ i, (R i).1 + B.E.indicator (y i) = 0 ∧ (R i).2.1 = 0) :
    Rig.SlowZero (R + B.strain φ A v) := by
  intro i
  constructor
  · change (R i).1 + B.E.indicator (B.crossMean φ A (v i)) = 0
    rw [Set.indicator_congr (h i)]
    exact (k i).1
  · change (R i).2.1 + (B.rays 10).indicator 0 = 0
    rw [(k i).2,zero_add]
    exact Set.indicator_zero ℝ (B.rays 10)

structure Drum (B : Board θ) (φ : Scalar) (Γ : Seed B.key)
    (a : Hy (AmpRaw B.count)) (C : Cast) (J : Badge B.Ink) : Prop where
  burst : B.Burst φ Γ a
  ready : B.ModeReady .straight
  gain : C.gain ≲[B.ω.slim] 1
  bg : Ev (J.bgKick = C.gain • B.strike a)

lemma strike_loud (B : Board θ) (a : AmpRaw B.count) (b : ℝ) :
    b • B.strike a = B.loud (fun _ => b • a) :=
  funext fun _ => loud_smul _ _ _

variable [Tracks] [Cusp.Engine] [Sample.API] [Reduced.ReducedAPI]

lemma Drum.roll (h : B.Drum φ Γ a C J)
    (k : B.Soundtrack o φ m L C) (ht : m.tangent = true)
    {v : Hy (Duo WaveFn)} (hv : B.Shout m.z 1 v) (ew : B.WaveZero φ v) :
    Ev (∀ᶠ z : ℝ × ℝ in 𝓝 0,
      (B.rig o φ m L).F 0 (z.1 • J.bgKick) (z.2 • B.tenor m (B.silent v)) =
      (z.1 * z.2) • B.strain φ (C.gain • B.carrierFilm (o.run 0) a) v) := by
  have ok := (B.space_ok _).valid.smul_one (h.burst.strike_sub h.ready)
    (C := C.gain) (by ugrow [B.ω.slim_le, h.gain])
  simp only [strike_loud] at ok
  have aux : Ev (∀ i, B.carrierFilm (o.run 0) (m.feed (m.feed (B.silent v)) i) = v i) := by
    simp only [silent,Mode.feed,Mode.channel,ht,↓reduceIte, carrierFilm_muted]
    exact .of_forall fun _ => trivial
  have w := eventually_all.mpr ew
  have test := k.amp.wave_rect k.seats (d := m.feed (B.silent v))
    (A := C.gain • B.carrierFilm (o.run 0) a) ok
    (hv.coeff k.amp.admits).ok (.of_forall (map_smul ..)) aux
    (Ev.mono w fun e i => pureTone_null (e i))
  filter_upwards [test,h.bg,w] with _ e bg t
  filter_upwards [e] with z hz
  funext i
  rw [bg,strike_loud]
  refine (hz i).trans ?_
  rw [waveView_null (t i),smul_zero,zero_add,ite_eq_left ht,backTerm,ite_eq_left ht]
  rfl

lemma Coda.pin {w : Slot B.key → Hy (ℝ → WaveFn)} {v t u}
    (h : B.Coda o φ m L C J n T S Y g b d)
    (r : B.Revue o φ m L C n .a T S u t)
    (p : B.Drum φ Γ a C J)
    (hp : C.kind = .pin)
    (poly : ∀ q, ∃ k, Ev (P1 k (w q)))
    (hs : B.ShiftReply φ m.z T (C.gain • B.carrierFilm (o.run 0) a) w (fun i => Y i) v) :
    (B.rig o φ m L).Won B.port C J n .a S T
      (fun q => B.key.pinMove q.1 n (g q) (b q) (d q) (w q)) := by
  have hn : C.kind ≠ .nonlinear := by rw [hp]; decide
  have ht : m.tangent = true := Bool.eq_true_of_not_eq_false (hn ∘ r.credits.tangent.mp)
  have n4 : 4 ≤ n := show Kind.pin.start ≤ n from hp ▸ r.start
  have odd : Odd (n - 1) := by
    obtain ⟨j,hj⟩ := show Even n from r.live
    exact ⟨j-1,by omega⟩
  obtain ⟨D,c,k,f,e⟩ := h
  have ny : ∀ s : ¬Rig.Shifted C .a, False := fun s => s ⟨hp,rfl⟩
  refine Rig.Won.pin poly (fun ℓ => ⟨D,B.tenor m (B.silent (v ℓ)),
    ⟨c,k,(fun _ => ModeReady.space_slow.mpr (space_screen.mp c.ok).1),
      (fun _ => ⟨(shout_odd (hs.shout ℓ) odd).coeff r.amp.admits,ModeReady.tenor_slow⟩),
      fun a => (ny a).elim,?_⟩, ?_⟩)
  · filter_upwards [p.roll r.toSoundtrack ht (hs.shout ℓ) (hs.wave ℓ),
      e,eventually_all.mpr (hs.stress ℓ)] with _ hr he hk
    exact ⟨_,fun _ => hr,fun a => (ny a).elim, strain_stress hk he.1,
      fun j => (show False from by rcases j with j|j; contradiction; omega).elim⟩
  · intro q
    filter_upwards [f q (fun h => (hn h).elim),hs.edge q] with _ e k
    refine ⟨e, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    change Set.EqOn (v ℓ (m.channel q.2)) _ _
    rw [Mode.channel,ite_eq_left ht]
    exact k _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board
