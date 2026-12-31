module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiSolverPrelim
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacCabinet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopResponseAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi

open scoped Names

open_stabilization_methods

/-!
# Solving a cusp-matching period problem by renewal

See Hc4, Hg2. We use:
* the matching equation for all times, in a space selected by the cusp
  and high regularity;
* the reset-modified wave equation and power estimates;
* the lower regularity tame bound on the nonlinear source.

For boxes, regularity bounds for the high remainder pay a spatial loss
per axis. But after bootstrapping at the lower level we have a smoothing
map on trial fields, even in boxes.
-/

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

namespace Transfer
open scoped SmoothBranching.FilterAll

variable {θ : Turf}

/-! ## What we will need from the linear reset theory -/

def cost (s n : ℕ) : ℝ := (s : ℝ) + n * 2 + 1

abbrev fuel (s n : ℕ) : Gauge Field := Ha.shopI.force (cost s n) univ

structure LevelRange (θ : Turf) (s n : ℕ) : Prop where
  lo : θ.crown ≤ s
  hi : cost s n ≤ roof θ

/-- Smoothing term of the reset. -/
def blur (p : Props) (τ : Take θ) : Field →ₗ[ℝ] Field :=
  (p.drum τ).portrait (τ.mach p) Ha.shopI

def Models (p : Props) (τ : Take θ) (f u : Field) : Prop :=
  ∀ t, EqOn (τ.push p u t) (f t) Ha.shopI.out

structure Tidy (u : Field) : Prop where
  smooth : u.Class 2 univ
  canon : Canon u

structure Facility (b : Budget) (B : Hy Box) (p : Hy Props) (τ : HC (Take θ)) : Prop where
  quiet : Ev (B.At (Quiet p τ))
  portrait (d : ℝ) {r : Hy ℝ} {v : HC Field} :
    v ≲g[b, (Wave 20 univ).box B] r →
    blur p τ v ≲g[b, (Ha.shopI.force d univ).box B] r
  solve {s n : ℕ} {r : Hy ℝ} {f : HC Field} :
    LevelRange θ s n → Ev (B.dim ≤ n) →
    f ≲g[b, (fuel s n).box B] r →
    ∃ u : HC Field, Ev (B.At (Tidy u ∧ Models p τ f u)) ∧
      u ≲g[b, (Wave s univ).box B] r

/-! ## Mixed high and low estimates -/

section

variable {p : Props} {τ : Take θ} {k : ℕ} {f S v g w : Field}

theorem Tidy.add (h : Tidy S) (i : Tidy w) : Tidy (S + w) :=
  ⟨h.smooth.add i.smooth, h.canon.add_class i.canon
    (h.smooth.of_le (by decide)) (i.smooth.of_le (by decide))⟩

/-- Solve for `w` by applying the high inverse with source equivalent to
`f - τ.push p S`. -/
def fixup (p : Props) (τ : Take θ) (S v g : Field) : Field :=
  τ.push p (v - S) - g

theorem fixup_eq :
    (τ.mach p).op (v - S) - g - blur p τ (v - S) = fixup p τ S v g :=
  sub_right_comm ..

theorem resolves (e : ∀ t, EqOn ((τ.push p v - g) t) (f t) Ha.shopI.out)
    (hw : Models p τ (fixup p τ S v g) w) :
    Models p τ f (S + w) := by
  intro t x hx
  rw [map_add]
  change τ.push p S t x + τ.push p w t x = _
  rw [hw t hx, ← e t hx, fixup, map_sub]
  exact (add_sub_assoc _ _ _).symm.trans
    (congrArg (· - g t x) (add_sub_cancel _ _))

theorem landed [Cusp.Engine] [RegAPI] [TaylorAPI] {u : Field}
    (a : Admits p τ) (l : Level θ k) (model : Models p τ f u) (tu : Tidy u)
    (hf : (Good θ k univ).mem f)
    (hw : (Wave (mins θ k) univ).mem u) (plus : (Plus θ k univ).mem u)
    (high : (Wave θ.crown univ).mem (u - S)) :
    Landed p τ k f S u :=
  ⟨tu.smooth, tu.canon, hw, plus, high, fun t =>
    ki_of_out (model t)
      ((a.correct.push_smooth (plus_low a.valid l plus)).space (mem_univ _)).continuous
      ((l.good_class a.valid hf).space (mem_univ _)).continuous⟩

end

section

variable [Cusp.Engine] {b : Budget} {B : Hy Box} {p : Hy Props} {τ : HC (Take θ)}
  {s n k : ℕ} {f S v g : HC Field} {r : Hy ℝ}

theorem transfer [RegAPI] [TaylorAPI] [MessageAPI]
    (a : Stack b B p τ) (facility : Facility b B p τ)
    (level : Level θ k) (L : LevelRange θ s n) (dim : Ev (B.dim ≤ n))
    (hf : f ≲g[b, (Good θ k univ).box B] r) (ts : Ev (B.At (Tidy S)))
    (hs : S ≲g[b, (Wave (mins θ k) univ).box B] r)
    (hv : v ≲g[b, (Wave 20 univ).box B] r)
    (e : Ev (B.At (∀ t, EqOn ((τ.push p v - g) t) (f t) Ha.shopI.out)))
    (fire : (τ.mach p).op (v - S) - g ≲g[b, (fuel s n).box B] r) :
    ∃ u : HC Field, Ev (B.At (Landed p τ k f S u)) ∧
      u ≲g[b, (Plus θ k univ).box B] r ∧
      u - S ≲g[b, (Wave s univ).box B] r := by
  have low := hs.fit_wave_le (level.mins_lower a.valid)
  have fup : fixup p τ S v g ≲g[b, (fuel s n).box B] r :=
    ((forceOK.box B).sub fire (facility.portrait _ ((waveOK.box B).sub hv low))).box_congr
      (.of_forall (fun _ => fixup_eq))
  obtain ⟨w,tw,hw⟩ := facility.solve L dim fup
  have cr : (θ.crown : ℝ) ≤ s := Nat.cast_le.mpr L.lo
  let u : HC Field := S + w
  have high : u - S ≲g[b, (Wave s univ).box B] r :=
    hw.box_congr (.of_forall (fun _ => (add_sub_cancel_left ..).symm))
  have wave : u ≲g[b, (Wave (mins θ k) univ).box B] r :=
    (waveOK.box B).add hs (hw.fit_wave_le ((level.mins_le a.valid).trans cr))
  have clean : Ev (B.At (Tidy u)) :=
    filter_all _i => fun _ i => ((¡ts) i).add ((¡tw) i).1
  have model : Ev (B.At (Models p τ f u)) :=
    filter_all _i => fun _ i => resolves ((¡e) i) ((¡tw) i).2
  have plus : u ≲g[b, (Plus θ k univ).box B] r :=
    MessageAPI.boot a.toPulseBoard level
      (filter_all _i => fun _ i => ⟨((¡clean) i).smooth, ((¡clean) i).canon.2⟩)
      model wave hf
  refine ⟨u, ?_, plus, high⟩
  exact filter_all _i => fun _ i =>
    landed ((¡(a.admits)) i) level ((¡model) i) ((¡clean) i)
      ((¡(hf.fit_box_mem)) i) ((¡(wave.fit_box_mem)) i)
      ((¡(plus.fit_box_mem)) i) ((¡((high.fit_wave_le cr).fit_box_mem)) i)

end

def Available [Cusp.Engine] : Prop :=
  ∀ {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props} {τ : HC (Take θ)},
    Stack b B p τ → Facility b B p τ

theorem lift [Cusp.Engine] [RegAPI] [TaylorAPI] [MessageAPI] [StackAPI]
    (ops : Available) : LiftAPI where
  unique h c :=
    have q := (ops h.stack).quiet
    have t := ev_at.mp q ∅ (.of_forall id)
    have ok := ev_const.mp t
    ok c
  shift h l fit := fit.shift_fit h l
  lands := by
    intro θ p τ k f S v g r a l hf ts hs hv e fire
    have L : LevelRange θ θ.crown 0 := ⟨le_rfl, by unfold cost; turf_pay a.valid⟩
    have small : cost θ.crown 0 ≤ (θ.crown : ℝ) + 20 := by unfold cost; turf_pay a.valid
    obtain ⟨u,land,plus,_⟩ := transfer a.stack (ops a.stack) l L (.of_forall le_rfl)
      (hf.const_box WS_evValid _)
      (filter_all _i => fun _ _ => ⟨(¡ts).1,(¡ts).2⟩)
      (hs.const_box waveOK _) (hv.const_box waveOK _)
      (filter_all _i => fun _ _ => ¡e)
      ((fire.const_box forceOK _).fit_force_le small)
    exact ⟨_, ev_at.mp land ∅ (.of_forall id), plus.vertex (.of_forall id)⟩

/-! ## Nonlinear period fitting -/

section

variable [Cusp.Engine] {b : Budget} {B : Hy Box} {p : Hy Props} {τ : HC (Take θ)}
  {f : HC Field}

theorem cash_out [TaylorAPI] (a : Stack b B p τ) :
    Ev (B.At (∀ t, EqOn
      ((τ.push p τ.u - (τ.cF p - f)) t)
      ((τ.message p + f) t)
      Ha.shopI.out)) := by
  filter_upwards [a.admits] with _ h _ i t x hx
  change τ.push p τ.u t x - (_ - _) = τ.message p t x + _
  rw [(h i).correct.message_out t hx]
  exact sub_sub_eq_add_sub .. |>.trans (add_sub_right_comm ..)

theorem trial_wave [RegAPI] (a : Stack b B p τ) :
    τ.u ≲g[b, (Wave 20 univ).box B] 1 :=
  a.low.fit_box_wave
    (filter_all _i => fun _ i => ((¡(a.smooth)) i).of_le (by decide))
    (.of_forall .univ)
    (by turf_pay a.valid)

omit [Cusp.Engine] in
theorem spend_per (c : Charged b B τ f) :
    Ev (B.At (f.Per univ)) :=
  filter_all _i => fun _ i => ((¡(c.good)) i).per

theorem spend_good [RegAPI] (a : Stack b B p τ) (c : Charged b B τ f) :
    f ≲g[b, (Good θ θ.xhi univ).box B] 1 :=
  c.size.fit_box_ws (spend_per c) (by turf_pay a.valid)

theorem spend_force [RegAPI] (a : Stack b B p τ) (c : Charged b B τ f) :
    f ≲g[b, (fuel θ.crown θ.B).box B] 1 :=
  have cont : Ev (B.At (ContinuousOn f univ)) :=
    filter_all _i => fun _ i =>
      class_cont (Level.good_class (Or.inr rfl) a.valid ((¡((spend_good a c).fit_box_mem)) i))
  have source : f ≲g[b, (WS (cost θ.crown θ.B - 1) 0 univ).box B] 1 :=
    c.size.fit_box_ws (spend_per c) (by unfold cost; turf_pay a.valid)
  source.fit_box_force cont le_rfl

variable [LiftAPI]

theorem epsilon_choice {p : Props} {τ : Take θ} {w f : Field}
    (a : Admits p τ) (fit : Landed p τ θ.xhi (τ.message p + f) τ.cusp w) :
    w = phi p τ f :=
  fit.unique (Classical.epsilon_spec ⟨_,fit⟩) a (Or.inr rfl)

theorem to_phi (a : Stack b B p τ) {w : HC Field}
    (fit : Ev (B.At (Landed p τ θ.xhi (τ.message p + f) τ.cusp w))) :
    Ev (B.At (w = phi p τ f)) :=
  filter_all _i => fun _ i =>
    epsilon_choice ((¡(a.admits)) i) ((¡fit) i)

omit [LiftAPI] in
theorem fire_eq {p : Props} {τ : Take θ} {f : Field} :
    (((τ.mach p).op τ.u - τ.cF p) - (τ.mach p).op τ.cusp) + f =
      (τ.mach p).op (τ.u - τ.cusp) - (τ.cF p - f) := by
  rw [map_sub, sub_right_comm, sub_sub_eq_add_sub, add_sub_right_comm]

variable [RegAPI] [MessageAPI] [TaylorAPI] [ResidueAPI]

theorem broadcast (ops : Available) (a : Stack b B p τ) (c : Charged b B τ f)
    {s : ℕ} (L : LevelRange θ s θ.B)
    (forced : f ≲g[b, (fuel s θ.B).box B] 1) :
    Ev (B.At (Landed p τ θ.xhi (τ.message p + f) τ.cusp (phi p τ f))) ∧
      phi p τ f ≲g[b, (Plus θ θ.xhi univ).box B] 1 ∧
      phi p τ f - τ.cusp ≲g[b, (Wave s univ).box B] 1 := by
  have good := (WS_evValid.box B).add (MessageAPI.send_message a.toPulseBoard) (spend_good a c)
  obtain ⟨shine, cusp⟩ := ResidueAPI.stationary a
  have tidy : Ev (B.At (Tidy τ.cusp)) :=
    filter_all _i => fun _ i => let h := (¡(shine.regular)) i; ⟨h.1, h.2⟩
  have wave : τ.cusp ≲g[b, (Wave (mins θ θ.xhi) univ).box B] 1 :=
    (shine.level θ.B a.dim).fit_wave_le (by turf_pay a.valid)
  have fire : (τ.mach p).op (τ.u - τ.cusp) - (τ.cF p - f) ≲g[b, (fuel s θ.B).box B] 1 :=
    have raw := (forceOK.box B).sub (ResidueAPI.norm a.toCloth) cusp
    have le := L.hi.trans (le_add_of_nonneg_right zero_le_one)
    ((forceOK.box B).add (raw.fit_force_le le) forced).box_congr (.of_forall fun _ => fire_eq)
  obtain ⟨w,fit,plus,high⟩ := transfer a (ops a) (Or.inr rfl) L a.dim good tidy wave
    (trial_wave a) (cash_out a) fire
  have e := to_phi a fit
  refine ⟨?_, plus.box_congr e, high.box_congr
    (filter_all _i => fun _ i => congrArg (· - τ.cusp) ((¡e) i))⟩
  filter_upwards [fit,e] with _ fit e _ i
  change Landed p τ θ.xhi (τ.message p + f) τ.cusp (phi p τ f)
  rw [← e i]
  exact fit i

theorem main_box (ops : Available) (a : Stack b B p τ) (c : Charged b B τ f) :
    Ev (B.At (Landed p τ θ.xhi (τ.message p + f) τ.cusp (phi p τ f))) ∧
      phi p τ f ≲g[b, (Plus θ θ.xhi univ).box B] 1 ∧
      phi p τ f - τ.cusp ≲g[b, (Wave θ.crown univ).box B] 1 :=
  broadcast ops a c ⟨le_rfl, by unfold cost; turf_pay a.valid⟩ (spend_force a c)

end

/-! ## Solutions, including with zero force -/

section

variable [Cusp.Engine] [RegAPI] [TaylorAPI] [LiftAPI]

theorem played {p : Props} {τ : Take θ} {f : Field}
    (a : Admits p τ) (h : τ.Playing f) :
    phi p τ f = τ.u := by
  symm
  apply epsilon_choice a
  have smooth := low_class a.valid a.low
  refine ⟨smooth, h.canon, ?_, iso_ws h.sound h.per (by turf_pay a.valid), h.crown, fun t x hx => ?_⟩
  · obtain ⟨_,g⟩ := iso_ws h.sound h.per (s := mins θ θ.xhi) (j := 1) (by turf_pay a.valid)
    exact ⟨_,ws_wave g (smooth.of_le (by decide)) .univ ⟨le_rfl,le_rfl⟩⟩
  · change _ = τ.message p t x + f t x
    rw [a.correct.message t hx, ← h.eqn t hx]
    exact (sub_add_cancel ..).symm

variable [MessageAPI] [ResidueAPI] [StackAPI]

theorem made {p : Props} {τ : Take θ} {f : Field}
    (ops : Available) (a : Admits p τ) (c : Charge θ τ.P f) :
    Landed p τ θ.xhi (τ.message p + f) τ.cusp (phi p τ f) :=
  ev_const.mp (ev_at.mp (main_box ops a.stack c.fixed).1 ∅ (.of_forall id))

theorem value [Cusp.EmitAPI] {p : Props} {τ : Take θ} {f : Field}
    (ops : Available) (a : Admits p τ) (c : Charge θ τ.P f) :
    Reception p τ f (phi p τ f) := by
  have h := made ops a c
  refine ⟨h, ?_, fun t x hx =>
    (h.fit t hx).trans (congrArg (· + f t x) (a.correct.message t hx))⟩
  have g := LiftAPI.shift a (Or.inr rfl) h
  rw [show (fun t => (τ.message p + f) (t+τ.P)) = _ from
        funext (a.correct.message_periodic.add c.periodic),
      show (fun t => τ.cusp (t+τ.P)) = _ from funext (periodic_cusp a.basic)] at g
  exact congrFun (g.unique h a (Or.inr rfl))

theorem root [Cusp.EmitAPI] {p : Props} {τ : Take θ} {f : Field}
    (ops : Available) (a : Admits p τ) (c : Charge θ τ.P f)
    (h : phi p τ f = τ.u) (t : ℝ) :
    EqOn (τ.F t) (f t) Ha.ki := by
  intro x hx
  have e := (value ops a c).eqn t hx
  rw [h] at e
  exact add_left_cancel ((sub_add_cancel (τ.push p τ.u t x) (τ.F t x)).trans e)

section

variable {b : Budget} {B : Hy Box} {p : Hy Props} {τ : HC (Take θ)}
  {f : HC Field} (ops : Available) (a : Stack b B p τ)

include ops a

theorem light [Cusp.EmitAPI] (c : Charged b B τ f) (dim : Ev (B.dim ≤ 16))
    (e : Ev (B.At (phi p τ f = τ.u))) :
    τ.image ≲g[b, (Take.brightness θ).box B] 1 :=
  ResidueAPI.light a dim
    (filter_all _i => fun _ i =>
      root ops ((¡(a.admits)) i) ((¡(c.good)) i) ((¡e) i))
    (spend_per c) (c.size.box_iso_of_le (by turf_pay a.valid))
    ((main_box ops a c).2.2.box_congr
      (filter_all _i => fun _ i => congrArg (· - τ.cusp) ((¡e) i)))

theorem lit [Cusp.EmitAPI] (c : Charged b B τ f) (dim : Ev (B.dim ≤ 16))
    (h : Ev (B.At (τ.Playing f))) :
    τ.image ≲g[b, (Take.brightness θ).box B] 1 :=
  light ops a c dim (filter_all _i => fun _ i =>
    played ((¡(a.admits)) i) ((¡h) i))

omit [StackAPI] in
theorem high (h : Ev (B.At τ.On)) :
    τ.rem ≲g[b, (Wave ((θ.S : ℝ) + 80000 * θ.B) univ).box B] 1 := by
  have L : LevelRange θ (θ.S + 80000 * θ.B) θ.B :=
    ⟨by turf_pay a.valid, by unfold cost; turf_pay a.valid⟩
  have g := (broadcast ops a Charged.none L ((forceOK.box B).zero)).2.2
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at g
  exact g.box_congr (filter_all _i => fun _ i =>
    congrArg (· - τ.cusp) (played ((¡(a.admits)) i) ((¡h) i)))

end

theorem fixed [Cusp.EmitAPI] {p : Props} {τ : Take θ} {f : Field}
    (ops : Available) (a : Admits p τ) (c : Charge θ τ.P f) :
    phi p τ f = τ.u ↔ τ.Playing f := by
  refine ⟨fun h => ?_, played a⟩
  have v := light ops a.stack c.fixed (.of_forall (Nat.zero_le _))
    (.of_forall (fun _ => h))
  obtain ⟨_,iso,pitch,crown⟩ := v.of_const_box.fit_mem
  exact ⟨a.basic, root ops a c h, ⟨_,Iso_of_le iso (by turf_pay a.valid)⟩, ⟨_,pitch⟩, ⟨_,crown⟩⟩

theorem golden [Cusp.EmitAPI] {p : Props} {τ : Take θ}
    (ops : Available) (chk : Check p τ) (h : τ.On) : τ.Golden := by
  have a := admissible chk h
  have v := lit ops a.stack Charged.none (.of_forall (Nat.zero_le _))
    (.of_forall (fun _ => h))
  obtain ⟨_,iso,_⟩ := v.of_const_box.fit_mem
  exact ⟨h, ⟨_,iso⟩,
    (high ops a.stack (.of_forall (fun _ => h))).of_const_box.fit_mem⟩

/-- Continuity by putting neighboring trials on an edge. -/
theorem continuity {p : Props} {τ : Take θ} {σ : Hy (Take θ)} {C : ℝ}
    (ops : Available) (a : Admits p τ) (n : Neighbor τ σ)
    (chk : Ev (CheckB p σ C))
    (tape : Ev (σ.tape = τ.tape)) (k : σ.k⁻¹ - τ.k⁻¹ ≺₀ 1) :
    phi p σ 0 - phi p τ 0 ≺₀g[Plus θ θ.xhi univ] 1 := by
  obtain ⟨_,r,base⟩ := a.stack.tape
  have f := a.wide n chk k r base.of_const_box
    (inkOK.zero.congr (tape.mono fun e => (sub_eq_zero.mpr e).symm))
  obtain ⟨_,t,g⟩ := ((eventually_bud _).and f).exists
  exact (main_box ops g Charged.none).2.1.sub_bud WS_evValid t

theorem main [Cusp.EmitAPI] (ops : Available) : PhiAPI where
  value := value ops
  unique a _ h := epsilon_choice a h
  fixed := fixed ops
  golden := golden ops
  box a c := (main_box ops a c).2
  box_light a := lit ops a
  box_high := high ops
  continuity := continuity ops

end

/-! ## Providing the facilities -/

open Branching.Ha SmoothBranching.Ha

def lip (θ : Turf) : ℝ := θ.S + (50 : ℝ)

theorem lip_floor : 20 ≤ lip θ := by
  exact le_trans (by norm_num : (20 : ℝ) ≤ 50) (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem lip_check (v : θ.Valid) : checkLevel θ (lip θ) :=
  Or.inr ⟨θ.S + 50, ⟨Nat.le_add_right .., by turf_pay v⟩, by unfold lip; turf_pay v⟩

theorem quiet [Cusp.Engine] [ResponseAPI] [RegAPI] [TaylorAPI]
    {p : Props} {τ : Take θ}
    (a : Admits p τ)
    (go : (p.drum τ).Open (τ.mach p) shopI)
    (stop : (p.drum τ).Stops (τ.mach p) shopI (lip θ)) :
    Quiet p τ := by
  intro w c low wave e
  apply go.unique lip_floor stop _ (.zero)
  exact ⟨wave, c.2, low_class a.valid low, fun t =>
    out_of_ki (e t) (a.correct.push_per low t trivial) (fun _ _ => rfl)⟩

section
open scoped SmoothBranching.Ultra.UPar

variable {s n : ℕ}

theorem lip_span (v : θ.Valid) (L : LevelRange θ s n) :
    lip θ ≤ s :=
  (show lip θ ≤ θ.crown from by unfold lip; turf_pay v).trans (Nat.cast_le.mpr L.lo)

theorem span_cost : (s : ℝ) ≤ cost s n - 0.01 := by
  unfold cost
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem paid (v : θ.Valid) (L : LevelRange θ s n) (i : ℕ) (hi : i ≤ n) :
    checkLevel θ (cost s i) := by
  have lo := lip_span v L
  have hi' := L.hi
  unfold lip at lo
  unfold cost roof at hi'
  refine Or.inr ⟨s + i * 2 + 1, ⟨?_,?_⟩, by unfold cost; turf_pay v⟩
  · upar at v.tower [lo]
  · upar at v.tower [hi',hi]

variable [Cusp.Engine] {b : Budget} {B : Hy Box} {p : Hy Props} {τ : HC (Take θ)}

theorem ensemble [CabinetAPI] (a : Stack b B p τ) :
    ∃ D : Hy Drum, Ev (B.At (D = p.drum τ)) ∧ Drum.Ensemble b B D (τ.mach p) shopI := by
  let D : Hy Drum := p.drum (vertex ∅ τ)
  obtain ⟨P, pos, period⟩ := a.period
  have dur : Ev (D.period = P) := ev_at.mp period ∅ (.of_forall (by simp))
  have e : Ev (B.At (D = p.drum τ)) := by
    filter_upwards [period, dur] with _ h g _ i
    exact congrArg (fun r => { (D : Drum) with period := r }) (g.trans (h i).symm)
  refine ⟨D, e, ?_, a.cabinet.sync⟩
  intro S hs
  have m := a.mild hs
  have go : Ev (D.Open ((vertex S τ).mach p) shopI) := by
    filter_upwards [m.operates, ev_at.mp e S hs] with _ h he
    rwa [he]
  refine ⟨go, m.gentle, m.stencil, m.scale, ⟨P,dur⟩, (a.report S hs).plan_para
    (go.mono fun h => h.ready.mono (subset_univ _)) (go.mono fun h => h.good.period)
    ((Bound.const (P-0)).congr (dur.mono fun h => congrArg (· - 0) h.symm) (.of_forall rfl))⟩

variable {D : Hy Drum} (a : Stack b B p τ) (e : Ev (B.At (D = p.drum τ)))
include a e

theorem chill {j : ℝ} (hj : checkLevel θ j) {S : Hy (Finset ℕ)} (hs : Ev (S ⊆ B.axes)) :
    Drum.Chill b D ((vertex S τ).mach p) shopI j (j - 0.01) := by
  obtain ⟨α, neg, C, bound, h⟩ := a.chill hs hj
  refine ⟨α, neg, C, bound, ?_⟩
  filter_upwards [h, ev_at.mp e S hs] with _ g he
  rwa [he]

theorem stops : Ev (B.At (D.Stops (τ.mach p) shopI (lip θ))) :=
  ev_at.mpr fun _ hs => (chill a e (lip_check a.valid) hs).stops

variable [ResponseAPI] (band : Drum.Ensemble b B D (τ.mach p) shopI)
include band

theorem solve (L : LevelRange θ s n) (dim : Ev (B.dim ≤ n)) {r : Hy ℝ} {f : HC Field}
    (hf : f ≲g[b, (fuel s n).box B] r) :
    ∃ u : HC Field, Ev (B.At (Tidy u ∧ Models p τ f u)) ∧
      u ≲g[b, (Wave s univ).box B] r := by
  have lo := lip_span a.valid L
  have hi := lo.trans (span_cost (n := n))
  let u : HC Field := D.respond (τ.mach p) shopI (lip θ) f
  have sol : Ev (B.At (D.Response (τ.mach p) shopI (lip θ) f u)) :=
    ev_at.mpr fun S hs =>
      (band.mild S hs).respond lip_floor (hi.trans (by turf_pay a.valid))
        ((chill a e (paid a.valid L n le_rfl) hs).weaken le_rfl hi)
        (hf.vertex hs).mem
  refine ⟨u, ?_, band.wave dim lip_floor (lip_floor.trans lo) zero_le_one
    (by unfold cost; turf_pay a.valid) (stops a e) ?_ sol hf⟩
  · filter_upwards [sol,e] with _ h g _ i
    have h' := h i
    rw [g i] at h'
    obtain ⟨_,w⟩ := h'.wave
    exact ⟨⟨h'.smooth,WS_per (Wave_iff.mp w).2.1,h'.fits⟩,h'.eqn⟩
  · intro S hs i hi
    exact (chill a e (paid a.valid L i hi) hs).weaken
      (by unfold cost; turf_pay a.valid) (by unfold cost; turf_pay a.valid)

theorem facility [RegAPI] [TaylorAPI] : Facility b B p τ where
  quiet := by
    filter_upwards [a.admits, e, band.operates, stops a e] with _ g h go stop _ i
    apply quiet (g i)
    · rw [← h i]
      exact go i
    · rw [← h i]
      exact stop i
  portrait d _ v hv := by
    have r := band.portrait a.dim (.of_forall Drum.block_univ) hv d
    apply r.box_congr
    filter_upwards [e] with _ h _ i
    exact congrArg (fun d' : Drum => d'.portrait (τ.mach p) shopI v) (h i)
  solve L dim hf := solve a e band L dim hf

end

theorem available [Cusp.Engine] [CabinetAPI] [ResponseAPI] [RegAPI] [TaylorAPI] :
    Available := by
  intro _ _ _ _ _ a
  obtain ⟨_, e, band⟩ := ensemble a
  exact facility a e band

end Transfer

variable [Cusp.Engine] [CabinetAPI] [Ha.ResponseAPI] [RegAPI] [TaylorAPI] [MessageAPI] [StackAPI]

public theorem provideLiftAPI : LiftAPI :=
  Transfer.lift Transfer.available

public theorem providePhiAPI [Cusp.EmitAPI] [LiftAPI] [ResidueAPI] : PhiAPI :=
  Transfer.main Transfer.available

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Phi.provideLiftAPI Stabilization.Branching.Stab.Phi.providePhiAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi
