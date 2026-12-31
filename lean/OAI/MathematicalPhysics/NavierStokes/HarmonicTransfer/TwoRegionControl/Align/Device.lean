module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Align
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Align.Seal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Workshop
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active

/-! # Alignment toolbox

* Clocks play pairs of winds on $[0,1]$.
* `Pass` for transport of cargo (packed labels plus a margin) and
  of target material. To bound jets in the labels, we just check
  near-internality, size and disc tests. `Pier` for waypoints.
* Localization. Saddle (slider). Amplification, sandwiching a tiny
  actuator between two fixed saddles.
* `Device` packages the price of fixed and actuated parts. A device
  to leave and one to enter give `Ready`. -/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace HarmonicTransfer.TwoRegionControl.Align

open Analysis.AsymptoticField
open scoped FastCol Matrix

open Workshop

variable [Scale]

section

lemma zero_I : 0 ∈ I := left_mem_Icc.mpr zero_le_one
lemma one_I : 1 ∈ I := right_mem_Icc.mpr zero_le_one

/-! ### Clocks on the two halves -/

def shift (i : Bool) : 𝓡 := if i then -1 else 0
def halfClock (i : Bool) (t) := cstep (shift i + 2 * t)
def speed (i : Bool) (t) := stepDot (shift i + 2 * t) * 2

lemma halfClock_mem (i t) : halfClock i t ∈ I := ⟨cstep_nonneg _, cstep_le_one _⟩

lemma halfClock_start (i) : halfClock i 0 = 0 :=
  cstep_zero_of_nonpos (by cases i <;> norm_num [shift])

lemma halfClock_end (i) : halfClock i 1 = 1 :=
  cstep_one_of_one_le (by cases i <;> norm_num [shift])

lemma halves (t) : halfClock true t = 0 ∧ speed true t = 0 ∨
    halfClock false t = 1 ∧ speed false t = 0 := by
  rcases le_total (2 * t) 1 with h | h
  · have h' : shift true + 2 * t ≤ 0 := by unfold shift; simp; linarith
    exact .inl ⟨cstep_zero_of_nonpos h',
      mul_eq_zero_of_left (stepDot_silent (fun hx => h'.not_gt hx.1)) _⟩
  · have h' : 1 ≤ shift false + 2 * t := by simpa [shift]
    exact .inr ⟨cstep_one_of_one_le h',
      mul_eq_zero_of_left (stepDot_silent (fun hx => h'.not_gt hx.2)) _⟩

lemma speed_off (i) {t} (ht : t ∉ Ioo (0 : 𝓡) 1) : speed i t = 0 := by
  refine mul_eq_zero_of_left (stepDot_silent ?_) _
  rintro ⟨h, k⟩
  apply ht
  cases i <;> simp [shift] at h k <;> constructor <;> linarith

lemma halfClock_regular (i) : Regular (halfClock i) := regular_cstep.after (by fun_prop)
lemma speed_regular (i) : Regular (speed i) :=
  (regular_stepDot.after (by fun_prop)).mul (.const 2)

lemma halfClock_deriv (i t) : HasDerivAt (halfClock i) (speed i t) t :=
  (hasDerivAt_cstep _).comp t (show HasDerivAt (fun s => shift i + 2 * s) 2 t by
    simpa using ((hasDerivAt_id' t).const_mul 2).const_add (shift i))

lemma halfClock_jet (i t) : JetBound (closedBall 0 1) (halfClock i) t 1 := by
  refine (cjet_cstep _).comp_affine_one _ _ (fun x hx => ?_)
  show ‖2 * x‖ ≤ 1
  trop [mem_closedBall_zero_iff.mp hx]

lemma speed_jet (i t) : JetBound (closedBall 0 1) (speed i) t 1 := by
  refine (((jetNorm_stepDot _).comp_affine_one _ _ ?_).mul (.const _)).mono (by trop [])
  exact fun x hx => mem_closedBall_zero_iff.mpr (by trop [mem_closedBall_zero_iff.mp hx])

def retime (i : Bool) : Wind →ₗ[𝓡] Wind where
  toFun v t x := speed i t • v (halfClock i t) x
  map_add' _ _ := funext fun _ => funext fun _ => smul_add ..
  map_smul' c v := funext fun t => funext fun x => smul_comm _ c (v (halfClock i t) x)

def run (v w : Wind) : Wind := retime false v + retime true w

lemma run_apply (v w t x) : run v w t x =
    speed false t • v (halfClock false t) x + speed true t • w (halfClock true t) x := rfl

/-! ### Joining journeys -/

/-- Stability region for discs of labels. -/
abbrev Basin (U : Set AsymptoticVector3) (A : ℝ) := DiscRegion 𝓡 U (closedBall 0 A⁻¹)

def Tests (U : Set AsymptoticVector3) (A : ℝ) (f : ReturnData) :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃v⦄, ‖v‖ ≤ A⁻¹ → Disc (fun z : 𝓡 => f (x + z • v))

/-- Chart at a waypoint: analytic test at width inverse `A`,
position budget `R`. -/
structure Pier (U : Set AsymptoticVector3) (A : ℝ) (f : ReturnData) (R : ℝ) : Prop where
  ni : NearlyInternalOn f U
  tests : Tests U A f
  bound (x) (hx : x ∈ U) : ‖f x‖ ≤ R

variable {v w : Wind} {U : Set AsymptoticVector3} {A R : ℝ} {f g h : ReturnData}

lemma Pier.raise (hf : Pier U A f R) {R'} (hr : R ≤ R') :
    Pier U A f R' :=
  ⟨hf.ni, hf.tests, fun x hx => (hf.bound x hx).trans hr⟩

lemma tests_id : Tests U A id :=
  fun _ _ _ _ => (Disc.const _).add (Disc.id.smul (.const _))

variable [Params]

/-- Waypoint for cargo labels. -/
abbrev Here := Pier cargo (price 304)

/-- Travel over unit time: waypoint bounds throughout, and velocity `v`. -/
structure Flight (v : Wind) (U : Set AsymptoticVector3) (A : ℝ) (F : Wind) : Prop where
  ni : NearlyInternalOn (uncurry F) (I ×ˢ U)
  tests (t) (ht : t ∈ I) : Tests U A (F t)
  bound (t) (ht : t ∈ I) (x) (hx : x ∈ U) : ‖F t x‖ ≤ wi 0.5
  drives (x) (hx : x ∈ U) (t) (ht : t ∈ I) : HasDerivWithinAt (fun s => F s x) (v t (F t x)) I t

lemma Flight.roads {F} (hf : Flight v U A F) (hu : Basin U A) (ha : wi 0.5 ≤ A)
    {U'} (hs : U' ⊆ U) :
    Roads v U' A F := by
  have d t (ht : t ∈ I) : DiscMap 𝓡 U (closedBall 0 A⁻¹) (F t) A :=
    fun _ hx _ hv => (hf.tests t ht hx (mem_closedBall_zero_iff.mp hv)).bdisc
      (fun _ hz => (hf.bound t ht _ (hu.add_smul hx hv hz)).trans ha)
  exact ⟨hf.ni.mono (prod_mono_right hs),
    fun t ht => ((d t ht).regOn hu (hf.ni.holdLeft ht)).mono hs,
    fun x hx => ⟨hf.ni.holdRight (hs hx), hf.drives x (hs hx)⟩,
    fun t ht _ hx => (d t ht).cjet hu (hf.ni.holdLeft ht) (hs hx),
    fun t ht _ hx => hf.bound t ht _ (hs hx)⟩

/-- Travel between two endpoint charts. -/
def Pass (v : Wind) (U : Set AsymptoticVector3) (A : ℝ) (f g : ReturnData) :=
  ∃ F, Flight v U A F ∧ EqOn (F 0) f U ∧ EqOn (F 1) g U

/-- `Pass` for cargo labels. -/
abbrev Freight (v) := Pass v cargo (price 304)
/-- `Pass` for target labels, to supply reserve. -/
abbrev Tender (l : Shore) (v) := Pass v l.target (price 274)

lemma Pass.link (ha : Pass v U A f g) (hb : Pass w U A g h) :
    Pass (run v w) U A f h := by
  obtain ⟨F, hv, hs, hm⟩ := ha
  obtain ⟨G, hw, hn, he⟩ := hb
  refine ⟨(fun t x => F (halfClock false t) x + (G (halfClock true t) x - G 0 x)),
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have n i : NearlyInternalOn (halfClock i) I := (halfClock_regular i).ni.onSet
    exact (hv.ni.compLeft (n _) (fun _ _ => halfClock_mem ..)).add
      ((hw.ni.compLeft (n _) (fun _ _ => halfClock_mem ..)).sub (hw.ni.holdLeft zero_I).liftRight)
  · intro t _ x hx y hy
    exact (hv.tests _ (halfClock_mem ..) hx hy).add
      ((hw.tests _ (halfClock_mem ..) hx hy).sub (hw.tests _ zero_I hx hy))
  · intro t _ x hx
    trop [hv.bound _ (halfClock_mem false t) x hx, hw.bound _ (halfClock_mem true t) x hx,
      hw.bound _ zero_I x hx]
  · intro x hx t ht
    refine ((hv.drives x hx _ (halfClock_mem ..)).scomp t
      (halfClock_deriv false t).hasDerivWithinAt (fun _ _ => halfClock_mem ..)).add
      (((hw.drives x hx _ (halfClock_mem ..)).scomp t
        (halfClock_deriv true t).hasDerivWithinAt
          (fun _ _ => halfClock_mem ..)).sub_const _) |>.congr_deriv ?_
    rw [run_apply]
    rcases halves t with e | e
    · simp [e.1, e.2]
    · simp [e.1, e.2, hm hx, hn hx]
  · intro x hx
    simp [halfClock_start, hs hx]
  · intro x hx
    simp [halfClock_end, hm hx, hn hx, he hx]

section
omit [Params]

def lerp (x y : AsymptoticVector3) (t : 𝓡) := x + t • (y - x)

end

lemma straight (hf : Pier U A f R) (hg : Pier U A g R)
    (hr : R ≤ wi 0.5)
    (hv : ∀ x ∈ U, ∀ t ∈ I, v t (lerp (f x) (g x) t) = g x - f x) :
    Pass v U A f g := by
  refine ⟨fun t x => lerp (f x) (g x) t,
    ⟨hf.ni.liftRight.add (.smul (.fst .id) (hg.ni.sub hf.ni).liftRight),
      fun t _ _ hx _ hy => (hf.tests hx hy).add
        ((Disc.const t).smul ((hg.tests hx hy).sub (hf.tests hx hy))),
      fun _ ht x hx => (seg_box (hf.bound x hx) (hg.bound x hx) ht).trans hr, ?_⟩,
    fun _ _ => by simp [lerp], fun _ _ => by simp [lerp]⟩
  intro x hx t ht
  rw [hv x hx t ht]
  simpa only [lerp, one_smul] using
    (((hasDerivAt_id' t).smul_const (g x - f x)).const_add (f x)).hasDerivWithinAt (s := I)

lemma Pier.rest (hf : Pier U A f R) (hr : R ≤ wi 0.5)
    (hv : ∀ t ∈ I, ∀ x ∈ U, v t (f x) = 0) : Pass v U A f f :=
  straight hf hf hr fun x hx t ht => by simpa [lerp] using hv t ht x hx

/-! ### Velocity price -/

abbrev widthJet := (e 183)⁻¹
abbrev Hard (v A) := Motor v (e 183) A

/-- Soft scheduling: a motor upon smooth retiming. -/
def Soft (v : Wind) (A : ℝ) := ∀ i, Hard (retime i v) A

variable [FarApart]

lemma soft (hr : Regular (uncurry v))
    (hj : ∀ p, JetBound (closedBall 0 widthJet) (uncurry v) p A)
    (hd : ∀ t x, cdiv univ (v t) x = 0)
    (hs : ∀ t ∈ I, ∀ x, v t x ≠ 0 → ‖x‖ ≤ wi 0.5) :
    Soft v A := by
  intro i
  refine ⟨((speed_regular i).after (.fst .id)).smul
    (hr.after (((halfClock_regular i).after (.fst .id)).prod (.snd .id))), ?_, ?_, ?_⟩
  · intro p
    have hu : 0 < widthJet := by trop []
    have hu' : widthJet ≤ 1 := by trop []
    have hi := CJetOffset.id_closedBall p hu.le
    have ht := CJetOffset.narrow_ball (B := widthJet) (halfClock_jet i p.1).toOffset hu hu' (by simp)
    have hg := (ht.comp (ball_map hi.fst)).prod_same hi.snd
    have ha := (speed_jet i p.1).comp (ball_map (hi.fst.mono hu'))
    exact (ha.smul ((hj _).comp (ball_map hg))).mono (one_mul _).le
  · intro t x
    change cdiv univ (fun x => speed i t • v (halfClock i t) x) x = 0
    rw [cdiv_smul_post, hd, smul_zero]
  · intro t x h
    change speed i t • v (halfClock i t) x ≠ 0 at h
    exact ⟨by_contra fun ht => h (by rw [speed_off _ ht, zero_smul]),
      hs _ (halfClock_mem ..) x (fun hx => h (by rw [hx, smul_zero]))⟩

lemma softer (hv : Hard v A) : Soft v A :=
  soft hv.reg hv.jet hv.div (fun _ _ _ h => (hv.supp h).2)

/-! ### Fixed + linear actuators -/

abbrev Console := Knob → Wind
abbrev noise := ‖anchorGain‖ * mist

/-- Fixed part and linear actuator within velocity budgets. -/
def DeviceWith (price : Wind → ℝ → Prop) (F : Console) :=
  ∃ u : Wind, price u (e 183) ∧
    ∃ v : Knob →ₗ[𝓡] Wind, (∀ k, price (v k) (noise * ‖k‖)) ∧ ∀ k, F k = u + v k

/-- Velocity budgets after smooth retiming (on either half clock). -/
abbrev Device := DeviceWith Soft
/-- Works on the whole interval as is. Result of linking two devices. -/
abbrev Complete := DeviceWith Hard

variable {F G : Console}

lemma Complete.device : Complete F → Device F
  | ⟨_, hu, _, hv, he⟩ => ⟨_, softer hu, _, fun k => softer (hv k), he⟩

section
omit [FarApart]

lemma soft_zero (hA : 0 ≤ A) : Soft 0 A :=
  fun _ => by rw [map_zero]; exact Motor.zero hA

lemma fixed (hv : Soft v (e 183)) : Device (fun _ => v) :=
  ⟨v, hv, 0, fun _ => soft_zero (by trop []), fun _ => (add_zero _).symm⟩

lemma lifted (hv : Soft v (e 183))
    (hf : ∀ k, Soft (F k) (noise * ‖k‖))
    (ha : ∀ k k', F (k + k') = F k + F k')
    (hs : ∀ (a : 𝓡) k, F (a • k) = a • F k) :
    Device (fun k => v + F k) :=
  ⟨_, hv, ⟨⟨_, ha⟩, hs⟩, hf, fun _ => rfl⟩

lemma actuator (hf : ∀ k, Soft (F k) (noise * ‖k‖))
    (ha : ∀ k k', F (k + k') = F k + F k')
    (hs : ∀ (a : 𝓡) k, F (a • k) = a • F k) :
    Device F := by
  simpa only [zero_add] using lifted (soft_zero (by trop [])) hf ha hs

lemma Device.finish (hf : Device F) (hg : Device G) :
    Complete (fun k => run (F k) (G k)) := by
  obtain ⟨u, hu, T, ht, he⟩ := hf
  obtain ⟨v, hv, S, hs, hd⟩ := hg
  refine ⟨run u v, (hu _).add (hv _), (retime false).comp T + (retime true).comp S,
    fun k => (ht k _).add (hs k _), fun k => ?_⟩
  dsimp only
  rw [run, he, hd, map_add, map_add, add_add_add_comm]
  rfl

end

lemma Device.link (hf : Device F) (hg : Device G) :
    Device (fun k => run (F k) (G k)) :=
  (hf.finish hg).device

/-! ### Installing devices and recoding -/

omit [FarApart] in
lemma Complete.install (hf : Complete F) :
    ∃ v, Hard v (e 183) ∧ ∃ L : Knob →L[𝓡] Handle,
      (∀ k, Hard (L k).wind (noise * ‖k‖)) ∧ ∀ k, F k = v + (L k).wind := by
  obtain ⟨u, hu, T, ht, he⟩ := hf
  let L : Knob →ₗ[𝓡] Handle := {
    toFun := fun k => .ofNormedAddCommGroup (uncurry (T k))
      (continuousOn_univ.mp (ht k).reg.continuousOn) _ (fun x => ((ht k).jet x).norm)
    map_add' := fun k k' => BoundedContinuousFunction.ext fun x =>
      congrFun (congrFun (T.map_add k k') x.1) x.2
    map_smul' := fun c k => BoundedContinuousFunction.ext fun x =>
      congrFun (congrFun (T.map_smul c k) x.1) x.2
  }
  have hb (k) : ‖L k‖ ≤ noise * ‖k‖ :=
    norm_of_mem_handleBox (a := L k) (ht k)
  exact ⟨_, hu, L.mkContinuous _ hb, ht, he⟩

open scoped Pointwise

variable {dest : ReturnData}

/-- Join recoding to two consoles that would work given a knob.
The diagnostic is recoded once (to a knob); then just feed both
actuators. -/
lemma ready {l : Shore} (hl : l.Good) (r : Recoding l)
    (hf : Complete F) (hg : Complete G)
    (ok : ∀ B, Ok l B → ∀ q, Seal l B q →
      Success l B (F (knobs l B q)) (G (knobs l B q)) dest) : ∃ m, Ready l m dest := by
  obtain ⟨f, uf, L, hL, he⟩ := hf.install
  obtain ⟨g, ug, R, hR, hd⟩ := hg.install
  let code := fun B => knobs l B (r.coeff B)
  let M := R.prod L
  refine ⟨⟨f, g, fun B => M (code B)⟩, uf, ug, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro B hB
    have hb : ‖code B‖ ≤ 1 := (r.cert ⟨hl, hB⟩).knobs_bound ⟨hl, hB⟩
    have ha : ‖anchorGain⁻¹‖ * (noise * ‖code B‖) ≤ mist := by trop [hb]
    exact ⟨anchorGain⁻¹ • M (code B),
      ⟨((hR _).smul anchorGain⁻¹).mono ha, ((hL _).smul anchorGain⁻¹).mono ha⟩,
      smul_inv_smul₀ (cpowN_pos _).ne' _⟩
  · intro U hu hd
    exact (r.disc ⟨fun z hz => ⟨hl, hu z hz⟩, hd⟩).map M
  · intro B B' δ h h' hd
    change ‖M (code B) - M (code B')‖ ≤ _
    rw [← map_sub]
    have hm k : ‖M k‖ ≤ noise * ‖k‖ :=
      max_le (norm_of_mem_handleBox (a := R k) (hR k)) (norm_of_mem_handleBox (a := L k) (hL k))
    refine (hm _).trans ?_
    trop [r.lip ⟨hl, h⟩ ⟨hl, h'⟩ hd, cove_nonneg hd]
  · intro B h
    have t := ok B ⟨hl, h⟩ _ (r.cert ⟨hl, h⟩)
    rw [he, hd] at t
    exact t

/-! ### The two programs -/

def LocalTo (s : Set AsymptoticVector3) (v : Wind) :=
  ∀ t ∈ I, ∀ x, v t x ≠ 0 → x ∈ s

omit [Params] [FarApart] in
lemma LocalTo.link {s} (hv : LocalTo s v) (hw : LocalTo s w) : LocalTo s (run v w) := by
  intro t _ x hx
  by_cases h : v (halfClock false t) x = 0
  · exact hw _ (halfClock_mem true t) x (fun h' => hx
      (by rw [run_apply, h, h', smul_zero, smul_zero, add_zero]))
  exact hv _ (halfClock_mem false t) x h

omit [Params] [FarApart] in
lemma LocalTo.mono {s t} (hv : LocalTo s v) (hs : s ⊆ t) : LocalTo t v :=
  fun _ hr _ hx => hs (hv _ hr _ hx)

abbrev Thin (v) := LocalTo {x | thin x} v
abbrev Clears (v) := LocalTo (reserveᶜ) v

def Placement (l : Shore) (B : ReturnData) (v : Wind) :=
  Freight v id (fun x => graph l (launch l B x)) ∧ Tender l v l.fromSub id ∧ ∃ c, Restrained l v c

def Entry (dest : ReturnData) (l : Shore) (B : ReturnData)
    (q : MotionJet.GermDictionary.Q) (v : Wind) :=
  Freight v (arrival l B q) dest ∧ Clears v

/-- Console for placement. -/
def Leaves (l : Shore) (F : Console) :=
  Complete F ∧ ∀ B, Ok l B → ∀ q, Placement l B (F (knobs l B q))

/-- Console for registration. -/
def Enters (l : Shore) (dest : ReturnData) (F : Console) :=
  Complete F ∧ ∀ B, Ok l B → ∀ q, Seal l B q → Entry dest l B q (F (knobs l B q))

omit [FarApart] in
lemma cargo_basin : Basin cargo (price 304) := by
  rw [Basin, ← um_box_eq]
  exact discRegion_ball (by trop []) le_rfl

lemma target_basin {l : Shore} (hl : l.Good) : Basin l.target (price 274) := by
  refine ⟨closedBall_mem_nhds _ (by trop []), ?_⟩
  intro x y hx hy t ht
  rw [mem_closedBall_zero_iff] at hy
  constructor
  · rw [plane_add, add_sub_right_comm]
    trop [hx.1, hl.norm_s, ht, hy, norm_plane_le (t • y)]
  · have h := norm_le_pi_norm (l.flat (x + t • y) - l.flat x) 2
    rw [hl.flat_norm_sub, add_sub_cancel_left, Pi.sub_apply] at h
    trop [hx.2, h, ht, hy]

lemma seal_ready {l : Shore} (hl : l.Good) (r : Recoding l)
    (hf : Leaves l F) (hg : Enters l dest G) : ∃ m, Ready l m dest := by
  refine ready hl r hf.1 hg.1 ?_
  intro B h q hq
  obtain ⟨⟨U, hu, hu0, hu1⟩, ⟨_, ht, ha, hb⟩, hs⟩ := hf.2 B h q
  obtain ⟨⟨V, hv, hv0, hv1⟩, hc⟩ := hg.2 B h q hq
  refine ⟨hs, ⟨_, ht.roads (target_basin hl) (by trop []) Subset.rfl, ha, hb⟩,
    fun t ht x hx => by_contra fun hn => hc t ht x hn hx, U, V,
    hu.roads cargo_basin (by trop []) packed_cargo,
    hv.roads cargo_basin (by trop []) packed_cargo, fun x hx => ?_⟩
  replace hx := packed_cargo hx
  refine ⟨hu0 hx, ?_, ?_, hv1 hx⟩
  · rw [hv0 hx]
    exact (hq.arrival_match h hx).1
  · rw [hv0 hx, hu1 hx]
    exact (hq.arrival_match h hx).2

end

variable [Params]

/-! ### Localization -/

/-- A mask supported in the workspace. -/
structure Screen where
  mask : Mask widthJet
  off : ∀ x, wi 0.5 < ‖x‖ → mask.off x

def Screen.cut (s : Screen) (v : Wind) : Wind := s.mask.cover v

/-- Velocity price on unit ball before localization. -/
structure Budget (v : Wind) (A : ℝ) : Prop where
  reg : Regular (uncurry v)
  jet (p) (hx : ‖p.2‖ ≤ 1) : JetBound (closedBall 0 widthJet) (uncurry v) p A
  div (t x) : cdiv univ (v t) x = 0

lemma budget_translation (v : AsymptoticVector3) {A} (hv : ‖v‖ ≤ A) :
    Budget (fun _ _ => v) A where
  reg := .const _
  jet _ _ := (JetBound.const _).mono hv
  div _ _ := cdiv_const ..

lemma budget_vertical {f : AsymptoticVector3 → 𝓡} {A}
    (hr : Regular f)
    (hj : ∀ x, ‖x‖ ≤ 1 → JetBound (closedBall 0 widthJet) f x A)
    (hp : ∀ x, f (plane x) = f x) : Budget (fun _ x => vertical (f x)) A where
  reg := (hr.after (.snd .id)).clm vertical
  jet p hx := by
    have h := (hj p.2 hx).clm vertical
    have g := h.mono (mul_le_of_le_one_left (hj _ hx).nonneg norm_vertical_le)
    exact g.comp (ball_map (CJetOffset.id_closedBall p (by trop [])).snd)
  div _ x := by
    simp only [cdiv, (hr.regAt Filter.univ_mem).cdr.dirDerivWithin_clm]
    simp [Fin.sum_univ_three, vertical_apply, shear_dirDerivWithin hr hp]

namespace Screen

variable (s : Screen) {v : Wind} {A : ℝ}

lemma cut_on {x} (hx : s.mask.on x) (t) : s.cut v t x = v t x := hx.cover v t
lemma cut_off {x} (hx : s.mask.off x) (t) : s.cut v t x = 0 := hx.cover v t

lemma cut_local {R : Set AsymptoticVector3} (hs : ∀ x, ¬s.mask.off x → x ∈ R) :
    LocalTo R (s.cut v) :=
  fun _ _ _ h => hs _ (fun hx => h (s.cut_off hx _))

variable [FarApart]

lemma cut_soft (h : Budget v (widthJet * A)) : Soft (s.cut v) A := by
  refine soft (s.mask.cover_regular h.reg) ?_ (fun _ => s.mask.cover_div h.reg (h.div _))
    (s.cut_local (R := {x | ‖x‖ ≤ wi 0.5}) (fun x hn => le_of_not_gt fun hx => hn (s.off x hx)))
  intro p
  exact (s.mask.cover_jet_all (by trop []) (by trop []) le_rfl
    (fun x hx => s.off x (hx.trans' (by trop []))) h.reg h.jet p).mono (by
      rw [mul_comm widthJet, mul_assoc, mul_one_div_cancel (by trop []), mul_one])

lemma constant (h : Budget v 1) : Soft (s.cut v) (e 183) :=
  s.cut_soft (by
    rw [show widthJet * e 183 = 1 by trop []]
    exact h)

lemma variable_device (F : Console)
    (hf : ∀ k, Budget (F k) (widthJet * (noise * ‖k‖)))
    (ha : ∀ k k', F (k + k') = F k + F k')
    (hs : ∀ (a : 𝓡) k, F (a • k) = a • F k) :
    Device (fun k => s.cut (F k)) := by
  refine actuator (fun k => s.cut_soft (hf k)) (fun k k' => ?_) (fun a k => ?_)
  · rw [ha]; exact s.mask.cover_add (hf _).reg (hf _).reg
  · rw [hs]; exact s.mask.cover_smul (hf _).reg _

end Screen

variable {f g : ReturnData} {R : ℝ} {v : Wind}

/-! ### Saddles -/

def gen : AsymptoticVector3 →L[𝓡] AsymptoticVector3 := ((2 : 𝓡) • vertical.comp last) - planeL
def saddle (a b : 𝓡) : Wind := fun t x => pace a b t • gen x

section
omit [Params]

lemma gen_apply (x) : gen x = (2 : 𝓡) • vertical (x 2) - plane x := rfl

lemma gen_norm : ‖gen‖ ≤ 1 := by
  refine gen.opNorm_le_bound zero_le_one fun x => ?_
  rw [gen_apply]
  trop [vertical_norm (x 2), norm_plane_le x, norm_le_pi_norm x 2]

lemma gen_div (x) : cdiv univ gen x = 0 := by
  have h (j) : dirDerivWithin univ (asymptoticUnitVec j) gen x = gen (asymptoticUnitVec j) :=
    (RegularAt.id.cdr.dirDerivWithin_clm _ _).trans
      (by rw [dirDerivWithin_id uniqueDiffWithinAt_univ])
  simp only [cdiv, h]
  simp [gen_apply, vertical_apply, plane, asymptoticUnitVec, Fin.sum_univ_three]
  ring

lemma log_pair {z : 𝓡 → 𝓡} {t w} (hp : z t ≠ 0)
    (hd : HasDerivAt z (w * z t) t) :
    HasDerivAt (fun s => (z s)⁻¹) (-(w * (z t)⁻¹)) t ∧
    HasDerivAt (fun s => z s ^ 2) (w * (2 * z t ^ 2)) t := by
  constructor
  · exact (hd.inv hp).congr_deriv (by field_simp)
  · exact (hd.pow 2).congr_deriv (by ring)

lemma dilate_smul (z x) :
    dilate z x = z⁻¹ • plane x + z ^ 2 • vertical (x 2) := by
  rw [dilate_apply, ← map_smul]
  rfl

lemma saddle_deriv {a b} (ha : 0 < a) (hb : 0 < b) (x t) :
    HasDerivAt (fun s => dilate (slider a b s) x) (saddle a b t (dilate (slider a b t) x)) t := by
  obtain ⟨hi, hj⟩ := log_pair (slider_pos ha hb t).ne' (hasDerivAt_slider ..)
  rw [saddle, gen_apply, dilate_plane, dilate_last, ← smul_eq_mul, map_smul]
  simp only [dilate_smul]
  exact ((hi.smul_const _).add (hj.smul_const _)).congr_deriv (by module)

def dilated (a : 𝓡) (f : ReturnData) := fun x => dilate a (f x)

lemma dilated_one (f) : dilated 1 f = f := funext fun _ => dilate_one _

lemma norm_dilate (z x) :
    ‖dilate z x‖ = max (‖z‖⁻¹ * ‖plane x‖) (‖z‖ ^ 2 * ‖x 2‖) := by
  rw [plane_split_norm, dilate_plane, dilate_last, norm_smul, norm_mul, norm_pow, norm_inv]

end

lemma saddle_budget [FarApart] (a b) : Budget (saddle a b) 1 where
  reg := ((regular_pace a b).after (.fst .id)).smul ((RegularOn.id.snd).clm gen)
  jet p hx := by
    have hi := CJetOffset.id_closedBall p (show 0 ≤ widthJet by trop [])
    have hp := (jet_pace a b p.1).comp (ball_map (hi.fst.mono (by trop [])))
    have hg := ((hi.snd.mono (by trop [] : widthJet ≤ 1)).cjet hx).clm gen
    exact (hp.smul hg).mono (by trop [gen_norm])
  div t x := (cdiv_smul_post ..).trans (by rw [gen_div, smul_zero])

/-- We can pass between the state and its dilate served at radius R. -/
structure Staged (R : ℝ) (z : 𝓡) (f : ReturnData) : Prop where
  base : Here f R
  reach (x) (hx : x ∈ cargo) : ‖dilate z (f x)‖ ≤ R
  pos : 0 < z

namespace Staged
variable {z : 𝓡} (hf : Staged R z f)
include hf

lemma at_scale {w} (hw : w ∈ uIcc 1 z) : Here (dilated w f) R := by
  have bounds : ‖w‖ ≤ max 1 ‖z‖ ∧ ‖w‖⁻¹ ≤ max 1 ‖z‖⁻¹ := by
    have hz := hf.pos
    rcases mem_uIcc.mp hw with h | h
    · have lo := norm_mono zero_le_one h.1
      have hi := norm_mono (zero_le_one.trans h.1) h.2
      constructor <;> trop [lo, hi]
    · have lo := norm_mono hz.le h.1
      have hi := norm_mono (hz.le.trans h.1) h.2
      constructor <;> trop [lo, hi, norm_pos_iff.mpr hz.ne']
  refine ⟨hf.base.ni.clm _,
    (fun _ hx _ hy => (hf.base.tests hx hy).map _), fun x hx => ?_⟩
  have hn := hf.base.bound x hx
  have hs := hf.reach x hx
  rw [plane_split_norm] at hn
  rw [dilated]
  rw [norm_dilate] at hs ⊢
  trop [hs, hn, bounds]

lemma pier : Here (dilated z f) R := hf.at_scale right_mem_uIcc

end Staged

/-- Screen with free inner workspace. -/
structure Room (R : ℝ) extends Screen where
  limit : R ≤ wi 0.5
  core {x} : ‖x‖ ≤ R → mask.on x

namespace Staged

variable {z : 𝓡} (hf : Staged R z f) (s : Room R)
include hf

lemma thru {a b : 𝓡} (ha : 0 < a) (hb : 0 < b)
    (hu : uIcc a b ⊆ uIcc 1 z) :
    Freight (s.cut (saddle a b)) (dilated a f) (dilated b f) := by
  have h t := hf.at_scale (hu (slider_mem ha hb t))
  refine ⟨fun t => dilated (slider a b t) f,
    ⟨?_, fun t _ => (h t).tests, fun t _ x hx => ((h t).bound x hx).trans s.limit, ?_⟩,
    fun _ _ => by simp only [slider_left ha b le_rfl],
    fun _ _ => by simp only [slider_right a hb le_rfl]⟩
  · have hs := (regular_slider a b).after (S := I ×ˢ cargo) (.fst .id)
    have hn := hf.base.ni.liftRight (s := I)
    unfold uncurry dilated
    simp only [dilate_smul]
    exact (((hs.inv (fun _ _ => (slider_pos ha hb _).ne')).ni.smul (hn.clm planeL)).add
      ((hs.pow 2).ni.smul ((hn.clm last).clm vertical)))
  · intro x hx t _
    rw [s.cut_on (s.core ((h t).bound x hx))]
    exact (saddle_deriv ha hb _ t).hasDerivWithinAt

lemma forward : Freight (s.cut (saddle 1 z)) f (dilated z f) := by
  simpa only [dilated_one] using hf.thru s zero_lt_one hf.pos Subset.rfl

lemma backward : Freight (s.cut (saddle z 1)) (dilated z f) f := by
  simpa only [dilated_one] using hf.thru s hf.pos zero_lt_one (uIcc_comm z 1).subset

end Staged

namespace Room

lemma ball {r : ℝ} (hr : 0 < r) (hw : widthJet ≤ r)
    (hR : R < r) (hh : r ≤ wi 0.5) :
    ∃ s : Room R, ∀ x, ¬s.mask.off x → ‖x‖ ≤ r := by
  obtain ⟨m, ha, hb⟩ := Mask.ball hr hw
  exact ⟨⟨⟨m, (fun x hx => hb x (hh.trans_lt hx))⟩, hR.le.trans hh,
    fun {x} hx => ha x (hx.trans_lt hR)⟩, fun x hn => le_of_not_gt fun hx => hn (hb x hx)⟩

/-- Amplify the specified actuator by a fixed saddle before/after. -/
def amplify (s : Room R) (z : 𝓡) (v : Wind) :=
  run (s.cut (saddle 1 z)) (run (s.cut v) (s.cut (saddle z 1)))

variable (s : Room R) {z : 𝓡}

lemma saddle_device [FarApart] (a b) : Device (fun _ => s.cut (saddle a b)) :=
  fixed (s.constant (saddle_budget ..))

lemma amplify_device [FarApart] (z) {F : Console} (hf : Device (fun k => s.cut (F k))) :
    Device (fun k => s.amplify z (F k)) :=
  (s.saddle_device ..).link (hf.link (s.saddle_device ..))

lemma amplify_local {U : Set AsymptoticVector3} (h : ∀ x, ¬s.mask.off x → x ∈ U) :
    LocalTo U (s.amplify z v) :=
  (s.cut_local h).link ((s.cut_local h).link (s.cut_local h))

lemma amplify_freight (hf : Staged R z f) (hg : Staged R z g)
    (hv : ∀ x ∈ cargo, ∀ t ∈ I,
      v t (lerp (dilate z (f x)) (dilate z (g x)) t) = dilate z (g x - f x)) :
    Freight (s.amplify z v) f g := by
  refine (hf.forward s).link (Pass.link (straight hf.pier hg.pier s.limit ?_) (hg.backward s))
  intro x hx t ht
  rw [lerp, s.cut_on (s.core (seg_box (hf.pier.bound x hx) (hg.pier.bound x hx) ht))]
  exact (hv x hx t ht).trans (map_sub ..)

end Room

end HarmonicTransfer.TwoRegionControl.Align

end

end

end OAI.MathematicalPhysics.NavierStokes
