module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Reel
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.CastleProof
import OAI.Analysis.AsymptoticField.Stress.Raw.Proof.Uniqueness
import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

open OAI.Analysis

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Seam

open AsymptoticField Raw.Proof
open Set Metric Filter Function Matrix
open scoped Topology AsymptoticField.FastCol Matrix.Norms.Elementwise

variable [AsymptoticField.Scale]

/-! ## View at a good snapshot -/

def Center (T : Tube) (X : State) (δ : 𝓡) :=
  EqOn (still T X δ).C 0 T.space

variable {T : Tube} {s : Straight} {X Y : State} {δ : 𝓡} {x : AsymptoticField.AsymptoticVector3}

private lemma view_off' (b : BijOn (still T X δ).S T.space T.space) (hx : x ∉ T.space) :
    view T X δ x = 0 := by
  refine indicator_of_notMem ?_ _
  exact fun h => hx (b.mapsTo.image_subset h)

private lemma view_on' {Z : AsymptoticField.AsymptoticVector3 → AsymptoticField.AsymptoticVector3}
    (b : BijOn Z T.space T.space)
    (e : EqOn Z (still T X δ).S T.space) (hx : x ∈ T.space) :
    view T X δ (Z x) = warp (AsymptoticField.jacobianWithin univ Z x) (X (δ, x)).2 := by
  rw [e hx, view, Frame.raw, show (still T X δ).tube = T from rfl,
    indicator_of_mem (mem_image_of_mem _ hx), Function.comp_apply,
    (b.congr e).injOn.leftInvOn_invFunOn hx,
    AsymptoticField.jacobianWithin_congr (e.eventuallyEq_of_mem (T.isOpen_space.mem_nhds hx))]
  rfl

lemma Center.S (c : Center T X δ) : EqOn (still T X δ).S id T.space := by
  intro x hx
  change x + inj2 ((still T X δ).C x) = x
  rw [c hx, Pi.zero_apply, map_zero, add_zero]

lemma Center.inside (c : Center T X δ) (hx : x ∈ T.space) :
    view T X δ x = (X (δ, x)).2 := by
  rw [← id_eq x, view_on' (bijOn_id _) c.S.symm hx,
    AsymptoticField.jacobianWithin_id, warp_one]
  rfl

lemma Center.off (c : Center T X δ) (hx : x ∉ T.space) : view T X δ x = 0 :=
  view_off' ((bijOn_id _).congr c.S.symm) hx

section
variable [Params] [FarApart]

lemma still_good (h : State.Good T s X) (hδ : δ ∈ phases) :
    (still T X δ).Good s :=
  ⟨h, idle_good h.ready, hδ⟩

lemma still_bounds [PhysicalAPI] (h : State.Good T s X) (hδ : δ ∈ phases) :
    (still T X δ).Bounds :=
  bounds (still_good h hδ)

lemma still_bij (h : State.Good T s X) (hδ : δ ∈ phases) :
    BijOn (still T X δ).S T.space T.space :=
  Dynamics.FG.bij_shiftX (still_good h hδ)

lemma view_off (h : State.Good T s X) (hδ : δ ∈ phases) (hx : x ∉ T.space) :
    view T X δ x = 0 :=
  view_off' (still_bij h hδ) hx

lemma view_on (h : State.Good T s X) (hδ : δ ∈ phases) (hx : x ∈ T.space) :
    view T X δ ((still T X δ).S x) =
    warp (AsymptoticField.jacobianWithin univ (still T X δ).S x) (X (δ, x)).2 :=
  view_on' (still_bij h hδ) (fun _ _ => rfl) hx

lemma view_congr (h : State.Good T s X) (hδ : δ ∈ phases) (e : EqOn X Y T.dom) :
    view T X δ = view T Y δ := by
  have z : EqOn (still T X δ).S (still T Y δ).S T.space := fun x hx =>
    congrArg (fun v => x + inj2 (Voxel.shift v)) (e ⟨hδ, hx⟩)
  have b := still_bij h hδ
  funext x
  by_cases hx : x ∈ T.space
  · obtain ⟨y, hy, rfl⟩ := b.surjOn hx
    rw [view_on h hδ hy, view_on' b z hy, e ⟨hδ, hy⟩]
  · rw [view_off' b hx, view_off' (b.congr z) hx]

end

/-! ## Symmetry -/

/-- Signed action on both physical vectors. -/
def act (g : O2) (v : Tile) : Tile :=
  (g.sign • g.act v.1, g.sign • g.act v.2.1, v.2.2)

lemma act_sub (g : O2) (u v : Tile) : act g (u - v) = act g u - act g v := by
  simp [act, smul_sub]

lemma act_norm (g : O2) (v : Tile) : ‖act g v‖ = ‖v‖ := by
  simp [act, Prod.norm_def, norm_smul]

/-- O₂-symmetric state on the tube domain. -/
def Symmetric (T : Tube) (X : State) :=
  ∀ g, EqOn (X.orient g) X T.dom

variable [Params]

lemma Symmetric.center (σ : Symmetric T X)
    (h : State.Good T s X) (hδ : δ ∈ phases) :
    Center T X δ := by
  intro x hx
  let y := mk3 0 (x 2)
  have hy : y ∈ T.space := Tube.axis_mem hx
  let v := Voxel.shift (X (δ, y))
  have e (g : O2) : g.act2 v = v := by
    have m : g⁻¹.act y = y := by simp [y, O2.act_mk3]
    have eq := congrArg Voxel.shift (σ g (show (δ, y) ∈ T.dom from ⟨hδ, hy⟩))
    simp only [State.orient, m] at eq
    exact eq
  exact ((Dynamics.SG.adm h).axis hδ hx hy rfl).trans
    (O2.eq_zero_of_invariant v (fun t => e (O2.proper t)))

section
variable [FarApart] [PhysicalAPI]

lemma view_orient (h : State.Good T s X) (hδ : δ ∈ phases)
    (g : O2) (x : AsymptoticField.AsymptoticVector3) :
    view T (X.orient g) δ (g.act x) = act g (view T X δ x) := by
  have e : (still T X δ).orient g = still T (X.orient g) δ := by
    unfold Frame.orient still Stage.orient
    simp
  rw [view, ← e]
  exact orient_raw (still_good h hδ) g x

lemma Symmetric.view_act (σ : Symmetric T X)
    (h : State.Good T s X) (hδ : δ ∈ phases) (g : O2) (x : AsymptoticField.AsymptoticVector3) :
    view T X δ (g.act x) = act g (view T X δ x) :=
  (congrFun (view_congr h hδ (σ g).symm) _).trans (view_orient h hδ g x)

lemma Symmetric.horizontal (σ : Symmetric T X)
    (h : State.Good T s X) (hδ : δ ∈ phases) (x : AsymptoticField.AsymptoticVector3) :
    (view T X δ).ω x 2 = 0 ∧ (view T X δ).W x 2 = 0 := by
  have e (g : O2) (hg : g.act x = x) : act g (view T X δ x) = view T X δ x := by
    rw [← σ.view_act h hδ, hg]
  exact ⟨O2.axial_of_signed fun g hg => congrArg Prod.fst (e g hg),
    O2.axial_of_signed fun g hg => congrArg (fun v => v.2.1) (e g hg)⟩

lemma Symmetric.div (σ : Symmetric T X)
    (h : State.Good T s X) (hδ : δ ∈ phases) (x) :
    AsymptoticField.cdiv univ (fun y => (view T X δ).a y ^ 2 • (view T X δ).W y) x = 0 := by
  refine O2.cdiv_pseudo ?_ x
  intro g y
  unfold Raw.a Raw.W
  rw [σ.view_act h hδ]
  simp [act, smul_smul, mul_comm]

end

/-! ## Readback through play -/

abbrev zone : Set AsymptoticField.AsymptoticVector3 := closedBall 0 1

omit [Params] in
lemma warp_zero (M : AsymptoticField.AsymptoticMatrix3) :
    warp M 0 = 0 := by simp [warp]

namespace Take

variable (p q : Take) {t : 𝓡}

lemma zone_iff (t) (x) : p.play.f t x ∈ zone ↔ x ∈ zone := by
  rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff,
    ← max_eq_left_iff, (p.play_good.atAll t).norm x, max_eq_left_iff]

lemma covers (t) : zone ⊆ p.play.f t '' zone := by
  intro y hy
  obtain ⟨x, rfl⟩ := (p.play_good.atAll t).right.surjective y
  exact ⟨x, (p.zone_iff ..).mp hy, rfl⟩

def screen (t : 𝓡) : Raw := view p.T (p.X t) p.δ

lemma pull_off {f : Raw} (h : support f ⊆ zone) (t : 𝓡) (hx : x ∉ zone) :
    pull (p.play.f t) f x = 0 := by
  have e : f (p.play.f t x) = 0 := by
    by_contra g
    exact hx ((p.zone_iff ..).mp (h g))
  rw [pull, e, warp_zero]

lemma chart [FarApart] [HarmCol] {S : Set 𝓡} (hs : IsOpen S) {C} (h : dn 500 ≤ C) :
    Chart S zone p.play.prog p.play.f C where
  time := hs
  zone := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  space t _ := p.play.prog_regular t
  map := p.play_good.regular_f.onSet
  ode {t x} _ hx := AsymptoticField.dirDerivWithin_of_hasDerivAt ((p.play_good.atAll t).ode
    ((mem_closedBall_zero_iff.mp hx).trans p.play_good.workspace))
  det {t x} _ _ := (p.play_good.atAll t).det x
  jacobian {t _} _ _ := (p.geometry t _).jac.trans ((show dn 1.1 ≤ dn 500 by tfast).trans h)

variable [FarApart] [PhysicalAPI]

lemma push (ht : t ∈ dates) (x) :
    p.r t (p.play.f t x) = warp
      (AsymptoticField.jacobianWithin univ (p.play.f t) x) (p.screen t x) := by
  have b := p.estimates ht
  have h := p.tracks.state ht
  by_cases hx : x ∈ p.T.space
  · let F := still p.T (p.X t) p.δ
    obtain ⟨y, hy, rfl⟩ := (still_bij h p.phase).surjOn hx
    have j : (p.f t).J y = AsymptoticField.jacobianWithin univ (p.play.f t)
      (F.S y) * AsymptoticField.jacobianWithin univ F.S y :=
      AsymptoticField.jacobianWithin_comp (p.geometry t _).reg.diff
        (((still_bounds h p.phase).reg_S.regAt (p.T.isOpen_space.mem_nhds hy)).diff)
    rw [screen, view_on h p.phase hy, warp_warp, ← j]
    exact b.raw_S hy
  · rw [screen, view_off h p.phase hx, warp_zero]
    by_contra g
    obtain ⟨y, hy, eq⟩ := b.support g
    have e := (p.play_good.atAll t).left.injective eq
    exact hx (e ▸ b.bij_shiftX.mapsTo (Tube.marked_subset hy))

lemma pull_eq (ht : t ∈ dates) :
    pull (p.play.f t) (p.r t) = p.screen t := by
  funext x
  rw [pull, p.push ht, warp_warp, adjugate_mul,
    (p.play_good.atAll t).det, one_smul, warp_one]

lemma same (ht : t ∈ dates) {u} (hu : u ∈ dates)
    (e : p.play.f t = q.play.f u) (d : p.screen t = q.screen u) :
    p.r t = q.r u := by
  funext y
  obtain ⟨x, rfl⟩ := (p.play_good.atAll t).right.surjective y
  rw [p.push ht, e, d, q.push hu]

lemma of_boundary (ht : t ∈ dates) {K : Kit} (e : p.play.f t = K.root)
    {w : Wire} (d : w.raw = p.screen t)
    {f : Raw} (h : K.Boundary w f) :
    f = p.r t := by
  funext y
  obtain ⟨x, rfl⟩ := (p.play_good.atAll t).right.surjective y
  rw [p.push ht, e, ← d]
  exact h x

lemma norm_screen (ht : t ∈ dates) (x) : ‖p.screen t x‖ ≤ dn 500 :=
  ((still_bounds (p.tracks.state ht) p.phase).window.jetNorm x).norm

lemma ni [DriveAPI] [HarmCol] (x : AsymptoticField.AsymptoticVector3) :
    AsymptoticField.NearlyInternalOn (fun t => p.screen t x) dates := by
  by_cases hx : x ∈ zone
  · have a := ((p.chart dates_open le_rfl).reg_pull p.reg_r).holdRight hx
    exact a.ni.congr (fun t ht => congrFun (p.pull_eq ht).symm x)
  · have e (t) (ht : t ∈ dates) : p.screen t x = 0 :=
      view_off (p.tracks.state ht) p.phase
        (fun h => hx (mem_closedBall_zero_iff.mpr (Tube.norm_le_one h)))
    exact (NearlyInternalOn.const _).congr e

end Take

/-! ## Booking endpoints -/

variable {B : Booking} {K : Kit} {d : Dial}

lemma start_date (h : B.Good K T) : K.start ∈ dates :=
  h.start ▸ h.span B.A.start_mem

lemma park_date (h : B.Good K T) : K.park ∈ dates := by
  refine h.span (B.A.seg_subset B.A.pos ?_)
  have hs : B.A.t 0 = K.start := h.start
  exact ⟨hs.trans_le h.first.visit.order.le, by rw [zero_add]; exact h.first.lt.le⟩

section
variable (h : B.Good K T) (hd : d.OK) (hs : s.Good T)
include h hd hs

lemma start_sym : Symmetric T (B.M.run d T s K.start) :=
  h.symm hd hs

variable [DriveAPI] [DynamicAPI]

lemma straight_view (hδ : δ ∈ phases) (x) :
    view T (B.M.run d T s tEnd) δ x = (s.initial (0, x)).2 := by
  have e := h.good.straight hd hs
  have c : Center T (B.M.run d T s tEnd) δ :=
    fun _ hx => congrArg Voxel.shift (e ⟨hδ, hx⟩)
  by_cases hx : x ∈ T.space
  · exact (c.inside hx).trans (congrArg Prod.snd (e ⟨hδ, hx⟩))
  rw [c.off hx]
  have n : x ∉ T.marked := fun h => hx (Tube.marked_subset h)
  exact (hs.initial_off _ n).symm

lemma start_good : State.Good T s (B.M.run d T s K.start) :=
  (h.good.tracks hd hs).state (start_date h)

lemma start_center (hδ : δ ∈ phases) :
    Center T (B.M.run d T s K.start) δ :=
  (start_sym h hd hs).center (start_good h hd hs) hδ

/-- Recover straight data, also outside the tube. -/
lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Booking.Good.raw_end
    [FarApart] [PhysicalAPI] (x) :
    B.M.raw d T s tEnd x = (s.initial (0, x)).2 := by
  let p := canon h.good hd hs zero_phase
  have e : p.play.f tEnd = id := ((h.after (.inl le_rfl)).play zero_phase).f
  have a := p.push straight_date x
  rw [e, AsymptoticField.jacobianWithin_id, warp_one] at a
  exact a.trans (straight_view h hd hs zero_phase x)

end

/-! ## A visit as a solo

Switching to a new take permits, in particular, working in the standard
orientation of the kit despite schedule conjugation by symmetry. We rely
only on the slicing of cylinder tracks; with view / push this will let us
avoid a separate slicing theorem for physical solutions.
-/

structure Solo (K : Kit) (d : Dial) (T : Tube) (s : Straight)
    (A : 𝓡 → State) : Prop where
  nice : K.Nice T
  ok : d.OK
  tracks : Tracks T s (K.solo.drive d.solo) dates A

private lemma tracks_mono {A : 𝓡 → State} {I J} {p}
    (h : Tracks T s p J A) (e : I ⊆ J) : Tracks T s p I A where
  state ht := h.state (e ht)
  ni := h.ni.mono (prod_mono e Subset.rfl)
  deriv ht hx := (h.deriv (e ht) hx).mono e

lemma dur_span (h : K.Nice T) : uIcc 0 K.dur ⊆ dates :=
  short_dates.conn.uIcc_subset zero_date (show ‖K.dur‖ ≤ 1 from h.norm.le)

section
variable [DriveAPI]

private lemma tracks_extend {A : 𝓡 → State} (k : K.Nice T) (hd : d.OK)
    (h : Tracks T s (K.solo.drive d.solo) (Icc 0 K.dur) A) :
    ∃ X, Solo K d T s X ∧ EqOn (X 0) (A 0) T.dom ∧ EqOn (X K.dur) (A K.dur) T.dom := by
  have span : Icc 0 K.dur ⊆ dates := Icc_subset_uIcc.trans (dur_span k)
  have z := left_mem_Icc.mpr k.pos.le
  have g := k.solo.good_drive hd.solo
  obtain ⟨hx, e⟩ := tracks_follow short_dates (g dates) zero_date (h.state z)
  have short : Short (Icc 0 K.dur) :=
    ⟨ordConnected_Icc, fun ha hb => short_dates.small (span ha) (span hb)⟩
  exact ⟨_, ⟨k, hd, hx⟩, e, unique_tracks short (g _) (tracks_mono hx span) h z e _
    (right_mem_Icc.mpr k.pos.le)⟩

lemma solo_visit [DynamicAPI] (h : B.Good K T) (hd : d.OK) (hs : s.Good T)
    {a b g} (v : Visit K B.M a b g) (ha : a ∈ dates) (hb : b ∈ dates) :
    ∃ X, Solo K d T s X ∧
      EqOn (X 0) ((B.M.run d T s a).orient g⁻¹) T.dom ∧
      EqOn (X K.dur) ((B.M.run d T s b).orient g⁻¹) T.dom := by
  have tr := v.tracks_solo h.good hd
    (tracks_mono (h.good.tracks hd hs) (short_dates.conn.out ha hb))
  simpa only [mul_zero, add_zero, ← v.stop] using tracks_extend h.nice hd tr

end

variable {A : 𝓡 → State}

namespace Solo

variable (a : Solo K d T s A)

def take (a : Solo K d T s A) (hδ : δ ∈ phases) : Take :=
  ⟨T, s, K.solo, legWidth, d.solo, A, δ, a.nice.solo, a.ok.solo, a.tracks, hδ⟩

include a

lemma fin : K.dur ∈ dates := a.nice.norm.le

lemma start (hδ : δ ∈ phases) : (a.take hδ).play.f 0 = K.root :=
  (a.nice.loop_start hδ (.inl le_rfl)).f

lemma finish (hδ : δ ∈ phases) : (a.take hδ).play.f K.dur = K.root :=
  (a.nice.loop_end hδ (.inl le_rfl)).f

lemma stress (hδ : δ ∈ phases) :
    (a.take hδ).M.stress (a.take hδ).d = (fun _ => d.base) := by
  funext t
  change d.base - 0 * 0 = _
  rw [zero_mul, sub_zero]

variable [FarApart] [PhysicalAPI]

/-- Longitudinal stretch makes physical vorticity small during the whole visit. -/
lemma small (hδ : δ ∈ phases) {t} (ht : t ∈ dates) (y) :
    ‖((a.take hδ).r t).ω y‖ ≤ dn (-4e-21) :=
  ((a.take hδ).frame ht).small_vort (fun x hx => a.nice.long t (δ, x) ⟨hδ, hx⟩) y

lemma picture [HarmCol] [DriveAPI] [NearlyInternal.ColKernelTheory] (hδ : δ ∈ phases) :
    Raw.Picture dates (K.loop δ).prog (fun _ => loopScale * d.clock)
      (fun _ => d.base) (dn 500) (a.take hδ).r := by
  rw [← a.stress hδ]
  exact (a.take hδ).picture

end Solo

/-! ## Actual-clock comparison -/

section

variable {S I : Set 𝓡} {c C : ℝ}

omit [Params]

/-- Restrict and widen the jet window. -/
lemma picture_sub {f v μ τ} (h : Raw.Picture S v μ τ c f)
    (e : I ⊆ S) (m : c ≤ C) : Raw.Picture I v μ τ C f :=
  ⟨h.reg.mono (prod_mono e Subset.rfl), fun t ht => expand (h.window t (e ht)) m,
    fun t ht => h.eqn t (e ht)⟩

private lemma tight_sub {u} (h : Raw.Tight S u c)
    (e : I ⊆ S) (m : c ≤ C) : Raw.Tight I u C := by
  intro s hs
  obtain ⟨r, hr, X, reg, ok⟩ := h s (e hs)
  refine ⟨r, hr, X, reg.mono (prod_mono e Subset.rfl), fun x hx => ⟨(ok x hx).1, fun t ht => ?_⟩⟩
  obtain ⟨a, b, d, j⟩ := (ok x hx).2 t (e ht)
  exact ⟨a, b, d, j.trans m⟩

end

variable {S : Set 𝓡} {C : ℝ}

lemma shows_span {w μ τ f} (k : K.Nice T) (h : K.Shows w δ μ τ C S f) :
    uIcc 0 K.dur ⊆ S := by rw [uIcc_of_le k.pos.le]; exact h.span

omit [Params] in
private lemma orient_one (X : State) : X.orient 1 = X := by
  funext x
  simp [State.orient, Voxel.orient_apply]
  rfl

variable [FarApart] [PhysicalAPI] [HarmCol] [DriveAPI] [DynamicAPI] [NearlyInternal.ColKernelTheory]

/-- Agreement across the first loop with a solution provided separately,
starting from launch data, at actual clock. -/
lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Booking.Good.first_match
    (h : B.Good K T)
    (hd : d.OK) (hs : s.Good T)
    (one : d.clock = 1)
    {C S f} (hf : K.Shows (B.launchWire K d T s) 0 loopScale d.base C S f)
    (hb : ‖d.base‖ < C⁻¹ ^ 32)
    {D} (ht : Raw.Tight S (fun t => (f t).vel ((K.loop 0).prog t) loopScale) D)
    (hD : D ≤ dn 1e-21) :
    B.M.raw d T s K.park = f K.dur := by
  have park := park_date h
  obtain ⟨A, a, e₁, e₂⟩ := solo_visit h hd hs h.first.visit (start_date h) park
  rw [inv_one, orient_one] at e₁ e₂
  have e : (B.launchWire K d T s).raw = view T (A 0) 0 :=
    view_congr (start_good h hd hs) zero_phase e₁.symm
  let p := a.take zero_phase
  trans p.r K.dur
  · -- Park matched by the solo replay.
    refine (canon h.good hd hs zero_phase).same p park a.fin ?_ ?_
    · refine ((h.park ?_).play zero_phase).f.trans (a.finish zero_phase).symm
      rw [sub_self, norm_zero]
      exact Real.exp_pos _
    · exact (view_congr (a.tracks.state a.fin) zero_phase e₂).symm
  -- Solo agrees with the given solution by small-curl uniqueness.
  have pic := a.picture zero_phase
  rw [one, mul_one] at pic
  have reg : AsymptoticField.Regular (uncurry (K.loop 0).prog) := p.play_good.regular_prog
  have hε : ‖d.base‖ < (max C (dn 500))⁻¹ ^ 32 := by
    rcases max_choice C (dn 500) with g | g
    · rw [g]; exact hb
    · rw [g]; exact hd.base.trans_lt (by tfast)
  symm
  exact small_unique (hf.isOpen.inter dates_open) reg.onSet
    (.const _) (.const _) (fun _ _ => norm_loopScale_lt.le) hε (fun _ _ => le_rfl)
    (picture_sub hf.picture inter_subset_left (le_max_left ..))
    (picture_sub pic inter_subset_right (le_max_right ..))
    (fun t h => hf.confined t h.1)
    (fun t h => p.confined t h.2)
    (show 1 ≤ dn 1e-21 by tfast) (le_max_of_le_right (by tfast))
    (tight_sub ht inter_subset_left hD)
    (fun _ h => a.small zero_phase h.2) (by tfast)
    (subset_inter (shows_span h.nice hf) (dur_span h.nice)) (by rw [sub_zero, h.nice.norm])
    (p.of_boundary zero_date (a.start zero_phase) e hf.start)

end HarmonicTransfer.BufferedCylinder.Seam

end

end OAI.MathematicalPhysics.NavierStokes
