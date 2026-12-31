module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker.ExecVerifyTemplate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecBlockSearch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecTwin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyListen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyAccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationPack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSimple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationParams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary

/-!
# Running the search

Assuming the verification theorem (`TemplateAPI`) and executability
of the decoder and score, solve the ticket field problem, including
impulses. Low output precision uses verification at a single cutoff in
each problem (about the model base divided by the index). The search
itself is at high precision; in particular we provide it with an
approximate tilt. All this works uniformly: choose Advice by overspill,
getting a catalog standard at ticket level; the prior neighborhoods
will be small even on YY scales. High output precision (for coherence,
in Full mode) uses magnification.

* `DecoderAPI` (provided below): evaluate raw template trials (lookup model of
  block arrays).
* `ScoreAPI`: compute scores if we know how to evaluate the raw
  trials and have the priors.
* `solve`: conclusion (the `Solved` predicate captures feasible
  evaluation of both station and impulse solution).

Settings and output:

* Computability of feed parameters and arbitrary trial recipes (given
  feasible coefficient controls), using the finite expansion of the
  recipes in advice.
* Delivery of the ticket outputs from `solve`; in particular the tape
  belongs exactly to the span of the advice pages, with recoverable
  coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow

section
open scoped Ultra.UPar

open Ultra Param Feas CPU Set Filter
open scoped FastInstances Weyl.Fast

lemma turfYY : Std YY turf := std_turf.mono (by decide)

lemma turfTL : Std TicketLvl turf := turfYY.mono (by decide)

/-! ## Cutoff and costs -/

section
variable [Session] {U : Work}

/-- Search cutoff near the base. -/
def dial : Vars (Dial turf) := ⟨model.base / model.index⟩

namespace dial

omit [Session] in
private lemma aux (i : ℕ) (h : 4 ≤ i) :
    let n := 2 ^ i / i
    i ≤ n ∧ 2 ^ i ≤ (n+1)^2 ∧ n * i ≤ 2 ^ i := by
  have a : i*i ≤ 2^i := by
    induction i, h using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ]
      nlinarith
  have hi : 0 < i := by omega
  have b := (Nat.le_div_iff_mul_le hi).mpr a
  refine ⟨b, ?_,Nat.div_mul_le_self ..⟩
  rw [sq]
  exact ((Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_succ_self _)).le.trans
    (Nat.mul_le_mul_left _ (b.trans (Nat.le_succ _)))

section
variable [Point]

lemma bounds :
    Ev (model.index ≤ dial.n ∧ model.base ≤ (dial.n+1)^2 ∧ dial.n * model.index ≤ model.base) :=
  (Across.ev (model.late _ (.const 4))).mono fun h => aux _ h.le

lemma late {m : Hy ℕ} (hm : Std TicketLvl m) : Ev (m ≤ dial.n) :=
  filter_all _ => (¡(Across.ev (model.late _ hm))).le.trans (¡bounds).1

lemma fits {d : Hy ℕ} (hd : Std TicketLvl d) :
    Ev ((2 * dial.n + 1)^5 * d ≤ model.base ^ 5) := by
  filter_upwards [bounds, late (.const 1), Across.ev (model.late _ (hd.map (fun k => 3*(k+1))))]
    with _ hb hn hk
  have e : (2*dial.n+1)*(d+1) ≤ model.base :=
    calc
      _ ≤ (3*dial.n)*(d+1) := Nat.mul_le_mul_right _ (by omega)
      _ = dial.n*(3*(d+1)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hk.le).trans hb.2.2
  have i := Nat.pow_le_pow_left e 5
  rw [mul_pow] at i
  exact (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))).trans i

lemma moderate : ↑dial.n ≐[(plan .high).poly] 1 := by
  have e : Ev (1 ≤ (dial.n : ℝ) ∧ (dial.n : ℝ) ≤ model.base) :=
    (late (.const 1)).mono fun h => ⟨by exact_mod_cast h,
      Nat.cast_le.mpr (Nat.div_le_self ..)⟩
  ugrow [e, (plan .high).same_base]

lemma tick_same : dial.tick ≐[(plan .high).poly] 1 := by
  have i : Ev (1 ≤ (dial.n:ℝ)+1) := .of_forall (by simp)
  have e : (dial.n:ℝ) + 1 ≐[(plan .high).poly] 1 := by ugrow [moderate,i]
  have h : ((dial.n:ℝ)+1)^(digits turf) ≐[(plan .high).poly] 1 := by
    simpa only [Real.rpow_natCast, one_pow] using
      e.rpow (plan .high).powers (turfYY.map (fun t => (digits t : ℝ)))
        (i.mono fun h => one_pos.trans_le h) (.of_forall one_pos)
  unfold Dial.tick
  ugrow [h]

lemma fee_same (a : ℝ) : dial.fee a ≐[(plan .high).poly] 1 := by
  simpa only [Dial.fee, Real.one_rpow] using tick_same.rpow (plan .high).powers (.const a)
    (.of_forall dial.tick_pos) (.of_forall one_pos)

lemma tiny : dial.floorCost ≺[(plan .low).poly] 1 := by
  rw [(plan .low).strict_one]
  intro m hm
  have h : Ev ((2:ℝ)*m ≤ digits turf * tail turf) := by
    have i := (hm.map (fun m => (4:ℝ)*m*100000*100000)).lt_giant_real (l := 1500) (show ReaderLvl < _ from by decide)
    filter_upwards [i,turf_valid] with _ hi hv
    change _ < (turf.B : ℝ) at hi
    have e : (turf.S:ℝ) ≤ (digits turf:ℝ) * 200000 := by upar at hv.tower
    rw [tail, ← mul_div_assoc, le_div_iff₀ (by upar at hv.tower)]
    nlinarith [mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α := ℝ) (digits turf)),
      mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) m)]
  filter_upwards [bounds,h,(plan .low).huge.pos] with _ hb he hp
  rw [abs_of_pos (dial.pos _), Dial.fee, Dial.tick, Real.inv_rpow
    (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  refine inv_anti₀ (pow_pos hp _) ?_
  have i : ((plan .low).base : ℝ) ≤ (dial.n+1:ℝ)^2 := by exact_mod_cast hb.2.1
  refine (pow_le_pow_left₀ hp.le i m).trans ?_
  rw [←pow_mul, ←Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le (by simp) he

end

lemma safe : Safe model U dial.n := .div .base .index

lemma comp : Comp (plan .high) U (dial.n : Var ℝ) :=
  (ExactRat.nat safe).feasible (plan .high) fun _ => moderate.1

lemma comp_tick : Comp (plan .high) U dial.tick := by
  have q : ExactRat model U dial.tick := by
    unfold Dial.tick
    exact (((ExactRat.nat safe).add .one).pow (turfTL.map digits)).inv
  refine ExactRat.feasible _ q fun _ => tick_same.1

lemma probe : Comp (plan .high) U dial.probe := by
  unfold Dial.probe Dial.fee
  simpa only [Real.rpow_ofNat] using comp_tick.pow 100

lemma weight : Comp (plan .high) U (dial.fee (-170)) := by
  have h : Comp (plan .high) U (dial.fee 170) := by
    simpa only [Dial.fee,Real.rpow_ofNat] using comp_tick.pow 170
  simpa only [Dial.neg] using h.inv (fun _ => (fee_same _).2)

end dial
end

/-! ## Execution interfaces -/

variable [Studio]

abbrev call (q : Req) [UIdx] : Call := (Studio.issue, q)

abbrev Table := ∀ θ : Turf, Catalog θ

section
variable [Session]

/-- Key accessibility at high precision, including after a refinement. -/
def Read (W : Work) (a : Vars (Keys (Labels press))) : Prop :=
  ∀ ⦃U⦄, U ⊒[model] W → ∀ (i : Var ℤ) (k : Var Codec.Wave),
    Comp (plan .high) U (i : Var ℝ) →
    (∀ j, Comp (plan .high) U (k j : Var ℝ)) →
    Comp (plan .high) U (fun l => a l i k)

/-- Small high-precision tilt. -/
structure TiltCost (W : Work) (η : Var Tilt) : Prop where
  read (i : Hy Hb.TiltKey) : Comp (plan .high) W (η i)
  tiny (i : Hy Hb.TiltKey) : ∀ [Point], Active W → η i ≺[Budget.level YY] 1

omit [Studio] in
lemma TiltCost.mono {U W : Work} {η : Var Tilt} (h : TiltCost W η)
    (r : U ⊒[model] W) : TiltCost U η :=
  ⟨fun i => (h.read i).mono r, fun i _ a => h.tiny i (a.up r)⟩

def Admits (l : Hy Pulse) : Prop :=
  (∃ (m : Hy Weyl.Mono) (i j : Hy (Fin 2)), Ev ((l:Pulse) = Pulse.tape m i j ∧ m.depth ≤ turf.B)) ∨
  (model.Full ∧ ∃ (f : Hy Field) (H : Hy ℝ), Std YY H ∧
    Ev ((l:Pulse) = Pulse.force f ∧ LocalForce turf f H))

omit [Studio] in
lemma Admits.budget {l : Hy Pulse} (h : Admits l) :
    ∃ H : Hy ℝ, Std YY H ∧ Ev (l.good turf H) := by
  rcases h with ⟨m,i,j,h⟩ | ⟨_,f,H,ht,h⟩
  · exact ⟨0, .const _, h.mono (fun z => Eq.mpr (congrArg (Pulse.good turf 0) z.1) z.2)⟩
  · exact ⟨H, ht, h.mono (fun z => Eq.mpr (congrArg (Pulse.good turf H) z.1) z.2)⟩

end

omit [Studio] in
def Trial.west {θ : Turf} {p : Press θ} (t : ℝ) (y : V 3) :
    Trial p →ₗ[ℝ] Sample θ × Sample θ :=
  ((tap t y).comp Trial.base).prod ((tap t y).comp Trial.kick)

/-- Unrestricted access, including outside chambers. -/
structure Access [Session] (W : Work) (x : Vars (Trial press)) : Prop where
  ctrl : Comp (plan .high) W x.ctrl
  west ⦃U⦄ (r : U ⊒[model] W) (t : Var ℝ) (y : Var (V 3))
      (ct : Comp (plan .high) U t) (cy : Comp (plan .high) U y) :
    Comp (plan .high) U (x.west t y)
  v ⦃U⦄ (r : U ⊒[model] W) (t : Var ℝ) (y : Var (V 3))
      (ct : Comp (plan .high) U t) (cy : Comp (plan .high) U y) :
    Comp (plan .high) U (x.v t y)

class DecoderAPI : Prop where
  decode [Session] {W : Work} (g : Hy Table) (std : Std TicketLvl g)
      (a : Vars (Keys (Labels press))) (r : Read W a) (h : Here W (holds a 1)) :
    Access W ((g turf).raw dial a)

variable [Cal.Device] [Cal.Program]

/-- Hypotheses to compute the test score: non-canonical field access and
ordinary priors with a small radius. -/
structure Probe [Cusp.Engine] [Session] (W : Work)
    (q : Var Req) (l : Hy Pulse) (η : Var Tilt) (x : Vars (Trial press)) : Prop
    extends Access W x where
  req : Req.Feasible .low W q
  pulse : Admits l
  tilt : TiltCost W η
  ready : ∃ C r : Hy ℝ, Std YY C ∧ r ≺[Budget.level YY] 1 ∧
    Here W (x.Ready (call q) l dial C r)

class ScoreAPI [Cusp.Engine] : Prop where
  eval [Session] {W : Work} {q : Var Req} {l : Hy Pulse} {η : Var Tilt} {x : Vars (Trial press)}
      (h : Probe W q l η x) :
    Comp (plan .high) W (x.canon.score (call q) l dial η)

/-! ## Advice -/

variable [s₀ : Session] {W : Work} {q : Var Req}
local notation "Low" => plan Precision.low
local notation "High" => plan Precision.high
section

private lemma smallSurrogate (h : Req.Feasible .low W q) :
    ∃ (η : Var Tilt) (Δ : Var ℝ),
      Here W (Surrogate press (call q) η Δ) ∧ TiltCost W η ∧ Neglig Low W Δ := by
  classical
  let I : Hy Type := Option press.base.cmd.job.tilts
  let f : [UIdx] → I → Hb.TiltKey := fun o => o.elim default (fun i => i)
  let T : Vars (I → ℝ) := fun o => q.tilt (f o)
  have c : Comp Low W T := Comp.pi fun i => h.tilt (f i)
  obtain ⟨y,cy,e⟩ := c.promote
  let key (k : Hb.TiltKey) : [UIdx] → I := if m : k ∈ press.base.cmd.job.tilts
    then some ⟨k,m⟩ else none
  let η : Var Tilt := fun k => y (key k)
  refine ⟨η, _, ?_, ⟨fun i => cy.app (key i), ?_⟩, e⟩
  · exact here_all by
      refine ⟨norm_nonneg _, fun i hi => ?_⟩
      simp only [η,key,dite_eq_left hi]
      rw [abs_sub_comm]
      exact norm_le_pi_norm (T - y : I → ℝ) (some ⟨i,hi⟩)
  intro i _ a
  have cost : Budget.level YY ≤ (Low).poly :=
    (Budget.level_mono YY_le_TicketLvl).trans (Low).stage_le_poly
  have tiny := (h.tiny a).tilt (f (key i))
  have test : Ev (|q.tilt (f (key i)) - η i| ≤ ‖T - y‖) :=
    .of_forall (norm_le_pi_norm (T - y : I → ℝ) (key i))
  ugrow [cost,tiny,test,e.strict a]

variable [Cusp.Engine] [Tracks]

private def radius (n : ℕ) : ℝ := (n+1 : ℝ)⁻¹
private abbrev Advice := ℝ × (ℕ → Table × ℕ)

private def Sound {θ : Turf} (p : Press θ) (H : ℝ) (a : Advice) :=
  0 < a.1 ∧ ∀ n, ∀ᶠ w in p.roll,
    Validated p ((a.2 n).1 θ) (a.2 n).2 H a.1 (radius n) w

omit [Studio] [Cal.Device] [Cal.Program] [Session] in
private lemma advice {θ : Turf} {p : Press θ} (h : Verified p) (H : ℝ) :
    ∃ a, Sound p H a := by
  classical
  let c (E : Type) [Coords E] : Cart E :=
    ⟨⟨fun _ _ => 0, fun _ => by simp [Function.support]⟩,1,by simp⟩
  let m (t : Turf) : Media t := ⟨c _, c _, c _⟩
  let table : Table := fun t => ⟨m t, m t, c _, 0⟩
  obtain ⟨C,hC,e⟩ := h H
  choose g N h using fun n => e (radius n) (by unfold radius; positivity)
  refine ⟨(C,fun n => (Function.update table θ (g n),N n)),hC, fun n => ?_⟩
  simp only [Function.update_self]
  exact h n

variable [TemplateAPI] [Bench] [Scope] [Venue] [Display] [Stock] [Master]

omit [Session] [Cusp.Engine] [Tracks] [TemplateAPI] in
lemma press_std {E : Type*} (f : ∀ θ : Turf, Press θ → E) :
    Std YY (f turf press) :=
  turfYY.map₂ Master.std_machine (fun t m => f t (m t))

private lemma obtain_catalog (h : Req.Feasible .low W q) {H : Hy ℝ} (s : Std YY H) :
    ∃ (C r : Hy ℝ) (g : Hy Table) (N : Hy ℕ), Std YY C ∧ r ≺[Budget.level YY] 1 ∧
      Std TicketLvl g ∧ Std TicketLvl N ∧
      Here W (Validated press (g turf) N H C r (call q)) := by
  have sa : Std YY (Sound press H) :=
    (press_std (fun _ p => Sound p)).app s
  obtain ⟨a,st,hs⟩ := sa.ev_exists.mp (TemplateAPI.verified.mono fun i => advice i _)
  let pr : Hy (ℕ → Call → Prop) := fun n =>
    Validated press ((a.2 n).1 turf) (a.2 n).2 H a.1 (radius n)
  have sp : Std YY pr := ((press_std (fun t p (a : Advice) H n =>
    Validated p ((a.2 n).1 t) (a.2 n).2 H a.1 (radius n))).app st).app s
  have i (n : Hy ℕ) (sn : Std YY n) : Here W (pr n (call q)) :=
    .of fun x => (Master.tiny (h.tiny x)).ev (sp.app sn) (hs.mono fun t => t.2 _)
  obtain ⟨n, sn, big, v⟩ := std_overspill (fun n => ∀ [Query inferInstance],
    W.active → pr n (call q)) i
  have e : Std TicketLvl (a.2 n) :=
    ((st.map Prod.snd).mono YY_le_TicketLvl).app (sn.mono (by decide))
  refine ⟨a.1,radius n,_,_,st.map Prod.fst,?_,e.map Prod.fst,e.map Prod.snd,v⟩
  have hv : Huge YY (↑n + 1) :=
    (huge_natCast_iff.mpr big).mono (.of_forall (le_add_of_nonneg_right zero_le_one))
  unfold radius
  ugrow [hv.one_strict, Budget.level_le_subpow YY (↑n + 1), hv.pos]

private lemma configure (h : Req.Feasible .low W q) {l : Hy Pulse} (k : Admits l) :
    ∃ (C r : Hy ℝ) (g : Hy Table) (η : Var Tilt) (err : Var ℝ), Std YY C ∧
      r ≺[Budget.level YY] 1 ∧ Std TicketLvl g ∧ TiltCost W η ∧ Neglig Low W err ∧
      Here W (Specs press (g turf) C r (call q) l dial η err) := by
  obtain ⟨H,s,ok⟩ := k.budget
  obtain ⟨C,r,g,N,sC,t,sg,sN,v⟩ := obtain_catalog h s
  obtain ⟨η,Δ,u,w,n⟩ := smallSurrogate h
  refine ⟨C,r,g,η,dial.floorCost + Δ,sC,t,sg,w,
    .of fun a => (by ugrow [dial.tiny,n.strict a]), .of ?_⟩
  intro _ a
  have i : (N:ℝ)+1 ≐[(Low).poly] 1 := by
    have e : Ev (1 ≤ (↑N:ℝ)+1) := .of_forall (by simp)
    ugrow [e, (sN.map (fun m => (↑m:ℝ)+1)).level_bound,(Low).stage_le_poly]
  have e : Ev (Δ ≤ ((N:ℝ)+1)⁻¹) := by
    have p : Ev (0 < (↑N:ℝ)+1) := .of_forall (by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
    ugrow [p,i,n.strict a]
  exact filter_all _ => (¡(v.ev a)) _ _ _ _ ¡ok ¡(dial.late sN) ¡(u.ev a) ¡e

end

section

omit [Cal.Device] [Cal.Program]

/-! ## Extracting outputs from approximate minimization -/

structure Solved (p : Precision) (W : Work) (x : Vars (Trial press)) : Prop where
  ctrl : Comp (plan p) W x.ctrl
  west (t : Var ℝ) (y : Var (V 3))
      (ct : Comp (plan p) W t) (cy : Comp (plan p) W y)
      (hy : Here W (y ∈ Ha.ki)) :
    Comp (plan p) W (x.west t y)
  v (t : Var ℝ) (y : Var (V 3))
      (ct : Comp (plan p) W t) (cy : Comp (plan p) W y)
      (hy : Here W (y ∈ Ha.ke press.base.cap)) :
    Comp (plan p) W (x.v t y)

omit [Studio] in
/-- Use a computed approximation at high precision as a low precision result. -/
lemma comp_low {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    {x y : Vars E} (cx : Comp High W x) {C : Hy ℝ} {δ : Var ℝ} (s : Std TicketLvl C)
    (e : Neglig Low W δ)
    (b : Here W (‖x‖ ≤ C ∧ ‖x-y‖ ≤ δ)) :
    Comp Low W y := by
  refine (cx.demote .low ?_).close ?_
  · intro _ a
    ugrow [b.ev a, s.level_bound.mono (Low).stage_le_poly]
  · intro _ a
    rw [show (fun [UIdx] => ‖y - x‖) = (fun [UIdx] => ‖x - y‖) by
      funext; exact norm_sub_rev ..]
    ugrow [b.ev a,e.strict a]

omit [Studio] in
private lemma via_eval {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    {x : Var Point4} {y : Vars E} {C : Hy ℝ} {δ : Var ℝ}
    (s : Std TicketLvl C) (e : Neglig Low W δ)
    (f : Vars (Point4 → E)) (cx : Comp Low W x)
    (comp : ∀ z : Var Point4, Comp High W z → Comp High W (f z))
    (ok : Here W (‖f x - y‖ ≤ δ ∧ ∀ z, ‖f z‖ ≤ C ∧ ‖f z - f x‖ ≤ C * ‖z-x‖)) :
    Comp Low W y := by
  obtain ⟨z,cz,ne⟩ := cx.promote
  refine comp_low (comp z cz) s (δ := C * ‖x-z‖ + δ)
    (.of fun a => by ugrow [s.level_bound.mono (Low).stage_le_poly, e.strict a, ne.strict a]) ?_
  exact here_all by
    refine ⟨((¿ok).2 z).1, (norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans ?_⟩
    exact add_le_add (by rw [norm_sub_rev x]; exact ((¿ok).2 z).2) (¿ok).1

private lemma Access.recover [Cusp.Engine] {x y : Vars (Trial press)} (c : Access W x)
    {C r : Hy ℝ} {δ : Var ℝ} {l : Hy Pulse}
    (s : Std TicketLvl C) (e : Neglig Low W δ)
    (u : Here W (x.Ready (call q) l dial C r))
    (v : Here W (readGauge (x.canon - y) δ)) :
    Solved .low W y := by
  have k : Ev (1 ≤ bar turf 790) := turf_valid.mono fun hv => by upar at hv.tower
  constructor
  · exact comp_low c.ctrl s e (here_all ⟨(¿u).raw.bound.1.1,(¿v).1.1⟩)
  · intro t a ct ca ha
    refine via_eval s e (fun z => x.west z.1 z.2) (ct.pair ca)
      (fun _ cz => c.west .rfl _ _ cz.fst cz.snd) ?_
    exact here_all by
      have b := (¿u).raw.bound.2
      constructor
      · rw [show x.west t a = x.canon.west t a from Prod.ext
          ((¿u).base t a ¿ha).symm ((¿u).kick t a ¿ha).symm]
        rw [← map_sub, Prod.norm_def]
        exact max_le (strings_tap (¿v).2.1 (mem_univ t) a) (strings_tap (¿v).2.2 (mem_univ t) a)
      · intro z
        rw [Prod.norm_def,Prod.norm_def]
        exact ⟨max_le (strings_tap b.1 (mem_univ _) _) (strings_tap b.2 (mem_univ _) _),
          max_le (tap_lip ¡k b.1 z _) (tap_lip ¡k b.2 z _)⟩
  · intro t a ct ca ha
    refine via_eval s e (fun z => x.v z.1 z.2) (ct.pair ca)
      (fun _ cz => c.v .rfl _ _ cz.fst cz.snd) ?_
    exact here_all by
      have b := (¿u).raw.bound.1.2
      constructor
      · rw [← (¿u).v t ¿ha]
        exact Ground.Iso_eval (¿v).1.2 (mem_univ t) a
      · intro z
        exact ⟨Ground.Iso_eval b (mem_univ _) _, iso_lip ¡k b z _⟩

end

/-! ## The finite search -/

namespace Layout

omit [Cal.Device] [Cal.Program]
section
omit [Studio] [Session]

variable {I : Type} [Finite I]

def tag : I ≃ Fin (Nat.card I) := Finite.equivFin I

def load (b : Blocks 5) : Keys I :=
  fun l i k => b (tag l) (Fin.cons i k)

def save (N : ℕ) (a : Keys I) : Blocks 5 :=
  fun i k => if h : i < Nat.card I ∧ ∀ j, |k j| ≤ (N : ℤ) then
    a (tag.symm ⟨i,h.1⟩) (k 0) (Fin.tail k) else 0

lemma holds_load {b : Blocks 5} {N : ℕ} (h : b.Good (Nat.card I) N) :
    holds (load b : Keys I) 1 := fun _ _ _ => h.1 _ _

lemma good {a : Keys I} (h : holds a 1) (N : ℕ) :
    (save N a).Good (Nat.card I) N := by
  refine ⟨fun i k => ?_, fun _ _ i => dite_eq_right i⟩
  unfold save
  split
  · exact h _ _ _
  · simp

lemma saved {N : ℕ} (a : Keys I) {i : ℤ} {k : Codec.Wave}
    (hi : |i| ≤ N) (hk : k ∈ Codec.box N) (l : I) :
    load (save N a) l i k = a l i k := by
  have ok : ∀ j, |(Fin.cons i k : Fin 5 → ℤ) j| ≤ (N : ℤ) := by
    refine Fin.cases ?_ (fun j => ?_)
    · simpa using hi
    · have h := Finset.mem_Icc.mp hk
      simpa using abs_le.mpr ⟨h.1 j,h.2 j⟩

  rw [load,save,dite_eq_left ⟨(tag l).isLt,ok⟩]
  simp

variable [Cusp.Engine] [Tracks] {θ : Turf} {p : Press θ}

lemma best {g : Catalog θ} {w : Call} {l : Pulse} {η : Tilt} {d : Dial θ}
    {C r ε δ : ℝ} (s : Specs p g C r w l d η ε) (t : δ ≤ d.fee 400)
    (m : ℝ)
    (h : ∀ a : Blocks 5, a.Good (Nat.card (Labels p)) d.n →
      ∃ b : Blocks 5, b.Good (Nat.card (Labels p)) d.n ∧
        (∀ i k, |a i k - b i k| ≤ δ) ∧
        m ≤ g.score w l d η (load b : Keys (Labels p)) + δ) :
    m ≤ C * ε + δ := by
  obtain ⟨x,hx,u⟩ := s.robust
  obtain ⟨b,hb,c,v⟩ := h _ (good hx _)
  let y : Keys (Labels p) := fun j i k =>
    if |i| ≤ (d.n : ℤ) ∧ k ∈ Codec.box d.n then load b j i k else x j i k
  have e : Keys.Same d (load b) y :=
    fun _ _ _ hi hk => (ite_eq_left ⟨hi,hk⟩).symm
  refine v.trans (add_le_add_left ?_ _)
  rw [Catalog.score, e.raw g]
  refine u y (fun j i k => ?_) (fun j i k => ?_)
  · dsimp only [y]; split
    · exact holds_load hb ..
    · exact hx ..
  · simp only [Pi.sub_apply,y]; split
    · next hk =>
        rw [abs_sub_comm, ← saved x hk.1 hk.2]
        exact (c _ _).trans t
    · simpa using (d.pos _).le

end

lemma read {b : Var (Blocks 5)} (c : BlockAccess High W b)
    (h : Here W (b.Good (Nat.card (Labels press)) dial.n)) :
    Read W (load b) := by
  intro U e i k ci ck
  refine Comp.pi_option (d := 0) fun l => ?_
  let n : Hy ℕ := l.elim (Nat.card (Labels press)) (fun l => (tag l).val)
  refine (c e n (Fin.cons i k) ?_).congr ?_
  · exact Fin.cases (by simpa using ci) (fun j => by simpa using ck j)
  exact here_all by
    dsimp only [n]
    cases l
    · exact (¿(h.mono e)).2 _ _ (fun h => (lt_irrefl _) h.1)
    · rfl

end Layout

variable [Cusp.Engine] [Tracks] [DecoderAPI] [ScoreAPI] [TemplateAPI]
  [Bench] [Scope] [Venue] [Display] [Stock] [Master]

open Layout

private lemma solve_low (h : Req.Feasible .low W q) {l : Hy Pulse} (k : Admits l) :
    Solved .low W (actual press (call q) l) := by
  obtain ⟨C,r,g,η,ε,c,t,sg,p,small,s⟩ := configure h k
  let d : Hy ℕ := Nat.card (Labels press)
  have sd : Std TicketLvl d :=
    (press_std (fun _ x => Nat.card (Labels x))).mono YY_le_TicketLvl
  let f : Var (Blocks 5 → ℝ) := fun b =>
    (g turf).score (call q) l dial η (load b : Keys (Labels press))
  have eval {U : Work} (e : U ⊒[model] W) (b : Var (Blocks 5)) (u : BlockAccess High U b)
      (v : Here U (b.Good d dial.n)) :
      Probe U q l η ((g turf).raw dial (load b)) :=
    let w : Here U (holds (load b : Keys (Labels press)) 1) := here_all holds_load ¿v
    ⟨DecoderAPI.decode g sg _ (read u v) w, h.mono e, k, p.mono e,
      C,r,c,t,here_all (¿(s.mono e)).ready _ ¿w⟩
  obtain ⟨b,δ,cb,ne,ok⟩ := search_blocks (W := W) High sd dial.comp
    (.of fun _ => dial.fits sd) f (fun _ e a u v => ScoreAPI.eval (eval e a u v))
  have good : Here W (b.Good d dial.n) := here_all (¿ok).1
  have hb : Here W (holds (load b : Keys (Labels press)) 1) := here_all holds_load ¿good
  have sc := c.mono YY_le_TicketLvl
  have cheap : Neglig Low W (C * (ε + f b)) := .of (by
    intro _ a
    have i : Ev (δ ≤ dial.fee 400) := by
      have hp : Ev (0 < dial.fee 400) := .of_forall (dial.pos _)
      ugrow [ne.strict a, dial.fee_same 400,hp]
    have hi : Ev (0 ≤ f b ∧ f b ≤ C * ε + δ) :=
      filter_all _ => ⟨Trial.score_nonneg ..,
        best ¡(s.ev a) ¡i _ (¡(ok.ev a)).2⟩
    have le : (Low).poly ≤ (High).poly := Budget.poly_mono Precision.low.max _
    ugrow [sc.level_bound.mono (Low).stage_le_poly, ne.strict a, le, small.strict a, hi])
  exact Access.recover (q := q) (l := l) (r := r)
    (eval .rfl b cb good).toAccess sc cheap
    (here_all (¿s).ready _ ¿hb)
    (here_all (¿s).accuracy _ ¿hb)

/-! ## Full mode -/

omit [Studio] [Cusp.Engine] [Tracks] [DecoderAPI] [ScoreAPI] [TemplateAPI]
    [Bench] [Scope] [Venue] [Display] [Stock] [Master] in
private lemma transfer (h : Req.Feasible .high W q) (L : Magnifier s₀) :
    @Req.Feasible _ _ L.after .low (L.work W) q := by
  have til (i : Hy Hb.TiltKey) := L.transfer (h.tilt i)
  refine @Req.Feasible.mk _ _ L.after _ _ _ (letI := L.after; Precision.low_enabled)
    h.tiny h.positive ?_ ?_ (L.transfer h.h) (L.transfer h.alpha1) (L.transfer h.pin)
    (fun n => L.transfer (h.slip n)) (fun i => ?_)
  · intro _ a
    exact filter_all _ =>
      (¡(h.big a)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr ¡L.base_le.ev) _) (¡(h.positive a)).le)
  · intro _ a
    exact filter_all _ => fun n => by
      have e := (¡(h.wide a)) n
      have pos : 0 ≤ q.slip n := le_of_not_gt fun g => not_le_of_gt (one_pos.trans_le e)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) g.le)
      exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr ¡L.index_le.ev) (by positivity)) pos)
  · have m : ∀ [Point], Active (L.work W) → q.tilt i ≲[L.low.poly] 1 :=
      fun a => ((h.tiny a).tilt i).bound.mono
        ((Budget.level_mono YY_le_TicketLvl).trans L.low.stage_le_poly)
    let := L.after
    exact (til i).demote_real .low m

/-- Execute the solver at either allowed precision. High precision is
recovered by solving magnified instances, in Full mode. -/
theorem solve {p : Precision} (h : Req.Feasible p W q) {l : Hy Pulse} (k : Admits l) :
    Solved p W (actual press (call q) l) := by
  cases p
  · exact solve_low h k
  have fresh (L : Magnifier s₀) :
      letI := L.after
      Solved .low (L.work W) (actual press (call q) l) := by
    have ht := transfer h L
    let := L.after
    apply solve_low ht
    rcases k with m | ⟨_,f⟩
    · exact Or.inl m
    · exact Or.inr ⟨L.full,f⟩
  constructor
  · exact magnify_plain (h.enabled rfl) fun L => (letI := L.after; (fresh L).ctrl)
  · intro t x ct cx hx
    exact magnify (h.enabled rfl) (ct.pair cx) fun L c =>
      (letI := L.after; (fresh L).west _ _ c.fst c.snd hx)
  · intro t x ct cx hx
    exact magnify (h.enabled rfl) (ct.pair cx) fun L c =>
      (letI := L.after; (fresh L).v _ _ c.fst c.snd hx)

end

section

open Ultra Param Feas CPU Set Filter
open scoped FastInstances Weyl.Fast

/-! ## Expansion and advice -/

namespace Album
variable {θ : Turf} (p : Press θ)

abbrev Label := Option (p.desk.B ⊕ Fin p.desk.n)

def len := Nat.card (Label p)

def label (i : ℕ) : Label p :=
  if h : i < len p then (Finite.equivFin _).symm ⟨i,h⟩ else none

def text (k : ℕ) : Label p → Entry
 | none => (p.series k).seed
 | some (.inl i) => (p.series k).rods i
 | some (.inr i) => ((p.series k).wires i,0)

abbrev lyrics (k i : ℕ) := text p k (label p i)

def coeff (x : Ctrl p) : Label p → ℝ
 | none => 1
 | some (.inl i) => x.2 i
 | some (.inr i) => x.1 i

abbrev mix (x : Ctrl p) (i : ℕ) := coeff p x (label p i)

def song (k : ℕ) (x : Ctrl p) : Entry :=
  (p.series k).play x.2 x.1

lemma song_sum (k : ℕ) (x : Ctrl p) :
    song p k x = ∑ i ∈ Finset.range (len p), mix p x i • lyrics p k i := by
  have e (f : Label p → Entry) :
      ∑ i ∈ Finset.range (len p), f (label p i) = ∑ i, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [label,Fin.is_lt,dite_eq_left]
    exact (Finite.equivFin (Label p)).symm.sum_comp f
  rw [e (fun i => coeff p x i • text p k i), Fintype.sum_option, Fintype.sum_sum_type,
    ←add_assoc]
  simp only [coeff,text,one_smul]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,song,Recipe.play,Recipe.blend,
      Recipe.blade_tape]
    rfl
  · simp only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,smul_zero,Finset.sum_const_zero,add_zero,
      song,Recipe.play,Recipe.blend,Recipe.blade,Recipe.columns_apply]

lemma page_sum (k : ℕ) (x : Ctrl p) :
    (song p k x).1 = ∑ i ∈ Finset.range (len p), mix p x i • (lyrics p k i).1 := by
  simp [song_sum, Prod.fst_sum]

lemma finite_lyrics (k : ℕ) : (range (lyrics p k)).Finite :=
  (finite_range (text p k)).subset (by rintro _ ⟨_,rfl⟩; exact mem_range_self _)

lemma mix_le (x : Ctrl p) (i : ℕ) (h : ‖x‖ ≤ 1) : |mix p x i| ≤ 1 := by
  unfold mix
  match label p i with
  | none => exact (abs_one).le
  | some (.inl i) => exact (norm_le_pi_norm x.2 i).trans ((norm_snd_le _).trans h)
  | some (.inr i) => exact (norm_le_pi_norm x.1 i).trans ((norm_fst_le _).trans h)

lemma lyrics_ready {k} (h : (p.series k).Routed p.base) (i : ℕ) :
    (lyrics p k i).Ready p.base.P p.base.east p.base.cmd.job := by
  unfold lyrics
  match label p i with
  | none => exact h.seed
  | some (.inl i) => exact h.rods i
  | some (.inr _) => exact ⟨Ha.Setup.valid_zero, fun _ _ => rfl⟩

lemma lyrics_simple [Page.Alphabet] {k} (h : (p.series k).Simple p.desk.B p.desk.n) (i : ℕ) :
    (lyrics p k i).Simple := by
  unfold lyrics
  match label p i with
  | none => exact h.seed
  | some (.inl i) => exact h.rods i
  | some (.inr i) => exact ⟨h.wires i, fun _ _ => ⟨0,Rat.cast_zero.symm⟩,
      fun _ => ⟨0,Rat.cast_zero.symm⟩⟩

lemma lyrics_tape {k} {f} (h : (p.series k).Tapes p.desk.B p.desk.n f) (i : ℕ) :
    f (lyrics p k i).1 := by
  unfold lyrics
  match label p i with
  | none => exact h.seed
  | some (.inl i) => exact h.rods i
  | some (.inr i) => exact h.wires i

private lemma finite_slots {e : Entry} {P : ℝ} {s : Ha.Setup} {j : Hb.Job}
    (h : e.Ready P s j) (u : s.Periodic P) :
    (range (Function.uncurry e.2.1)).Finite := by
  refine (((s.cells P).finite_toSet.image (Function.uncurry e.2.1)).insert 0).subset ?_
  rintro _ ⟨⟨n,i⟩,rfl⟩
  rcases lt_or_ge i s.na with hi|hi
  · exact .inr ⟨_,Ha.Setup.emod_cell u hi n,congrFun (h.valid.emod n) i⟩
  · exact .inl (h.valid.2 n i hi)

private lemma finite_knobs {e : Entry} {P : ℝ} {s : Ha.Setup} {j : Hb.Job}
    (h : e.Ready P s j) :
    (range e.2.2).Finite := by
  refine ((j.keys.finite_toSet.image e.2.2).insert 0).subset ?_
  rintro _ ⟨i,rfl⟩
  by_cases hi : i ∈ j.keys
  · exact .inr ⟨_,hi,rfl⟩
  · exact .inl (h.off i hi)

/-- Annual calls stay in this region. -/
def Region (w : Call) : Prop :=
  let t := p.shot w.1 w.2
  t.Cast p.base (p.feed w.1 w.2) ∧ ‖(t.delta, t.z)‖ ≤ 1 ∧
  p.base.east.Periodic p.base.P

lemma eventual [DeskService] [Cusp.Engine] (h : p.Packed) :
    ∀ᶠ w in p.roll, Region p w := by
  refine eventually_iff_near.mpr fun w hw => ?_
  have f := h.flow (n := w.1) (q := w.2) hw
  have d : Ev (‖(p.shot w.1 w.2).delta‖ ≤ 1) := by ugrow [f.delta]
  have z : Ev (‖(p.shot w.1 w.2).z‖ ≤ 1) := by ugrow [f.z]
  exact filter_all _ => ⟨¡f.cast, max_le ¡d ¡z, (¡f.variant.cipher).east.periodic⟩

end Album
open Album

lemma origin : (0 : V 3) ∈ Ha.ki := by norm_num [Ha.ki]

private lemma rational {P : Plan} {W : Work} {x : Hy ℝ} (s : Std P.stage x)
    (h : Ev (∃ q : ℚ, (x : ℝ) = q)) : Comp P W x := by
  obtain ⟨q,c,e⟩ := (s.map (fun x (q : ℚ) => x = q)).ev_exists.mp h
  exact (Comp.rat_std c).congr (here_all (¡e).symm)

lemma finite_app {j : ℕ} {I E : Type*} {f : Hy (I → E)} (s : Std j f)
    (h : Ev ((range f).Finite)) (i : Hy I) :
    Std j (f i) :=
  (s.map range).of_mem_finite h (Ev.of_forall (mem_range_self _))

variable [Studio]

abbrev now (q : Req) [UIdx] := press.shot Studio.issue q

abbrev control (q : Req) [UIdx] : Ctrl press := ((now q).delta, (now q).z)

abbrev letter (i : ℕ) [UIdx] := lyrics press Studio.issue i

abbrev input [UIdx] := song press Studio.issue

lemma comp_mix {P : Plan} {W : Work} {x : Vars (Ctrl press)} (c : Comp P W x) (i : Hy ℕ) :
    Comp P W (mix press x i) := by
  let a : [UIdx] → Label press := label press i
  let b : [UIdx] → Option press.desk.B := a.bind Sum.getLeft?
  let d : [UIdx] → Option (Fin press.desk.n) := a.bind Sum.getRight?
  refine (c.snd.app_option b (c.fst.app_option d Comp.one)).congr ?_
  exact here_all by
    change _ = coeff press x a
    dsimp only [b,d]
    rcases a with _ | (_ | _) <;> rfl

@[instance_reducible] def makeReel : Reel where
  prof i := (letter i).1
  len := len press
  mix q := mix press (control q)

section
variable [Page.Alphabet] [Ha.Recorder] [MasterSimple]

lemma letter_simple (i : Hy ℕ) : Ev ((letter i).Simple) :=
  MasterSimple.simple.mono fun h => lyrics_simple _ (h _) _
end

variable [Cal.Device] [Cal.Program] [Bench] [Scope] [Venue] [Display] [Stock] [Master]

lemma factory_eq {W} (q : Var Req) :
    Here W (view (factory q) turf = (now q).toConsole) :=
  here_all (¡Master.factory) q

lemma len_std : Std TicketLvl (len press) :=
  (press_std (fun _ => len)).mono YY_le_TicketLvl

lemma letters_std : Std TicketLvl (fun i : ℕ => letter i) :=
  ((press_std (fun _ => lyrics)).mono YY_le_TicketLvl).app Master.std_issue

lemma letter_std (i : Hy ℕ) : Std TicketLvl (letter i) :=
  finite_app letters_std (Ev.of_forall (finite_lyrics ..)) i

lemma comp_entry [Session] {p : Precision} {W : Work}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]
    {x : Vars (Ctrl press)} (c : Comp (plan p) W x)
    (f : Var (Entry →ₗ[ℝ] E)) (h : ∀ i : Hy ℕ, Comp (plan p) W (f (letter i))) :
    Comp (plan p) W (f (input x)) := by
  refine (Comp.sum_range_std len_std (f := fun i => mix press x i • f (letter i))
    (fun i _ => (comp_mix c i).smul (h i))).congr ?_
  exact here_all by
    simp only [input,song_sum,map_sum,map_smul,letter]

section
variable [Page.Alphabet] [Ha.Recorder] [MasterSimple]

lemma comp_page [Page.Copy] [Session] {p : Precision} {W : Work}
    {x : Vars (Ctrl press)} (c : Comp (plan p) W x)
    {y : Var (V 3)} (cy : Comp (plan p) W y) :
    Comp (plan p) W ((input x).1 y) :=
  comp_entry c
    ⟨⟨fun e => e.1 y, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    (fun i => Page.Copy.eval ((letter_simple i).mono fun h => h.tape)
      ((letter_std i).map Prod.fst) cy)
end

/-! ## Feed settings -/

lemma period [Session] {p : Precision} {W : Work} : Comp (plan p) W press.base.P := by
  have c : Comp (plan p) W (Real.log 2) :=
    Comp.log Comp.ofNat (fun _ => by ugrow [])
  have pos : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have d : Comp (plan p) W (press.base.P / Real.log 2) := by
    refine rational ((press_std (fun _ p => p.base.P / Real.log 2)).mono YY_le_TicketLvl) ?_
    exact filter_all _ => ⟨Cal.Device.fw.P, by rw [¡Master.period,
      mul_div_cancel_right₀ _ pos, Rat.cast_natCast]⟩
  exact (d.mul c).congr (here_all div_mul_cancel₀ _ pos)

section
variable [Session] {m : Precision} {W : Work} {q : Var Req}

omit [Studio] [Cal.Device] [Cal.Program] [Bench] [Scope] [Venue] [Display] [Stock] [Master] in
lemma scale (p : Precision) [Point] : Budget.level YY ≤ (plan p).poly :=
  (Budget.level_mono YY_le_TicketLvl).trans (plan p).stage_le_poly

lemma rates [StockParams] (h : Req.Feasible m W q) (p : Precision) :
    Comp (plan p) W (press.feed Studio.issue q).rates := by
  have qp : Comp (plan p) W q.alpha1 := by
    refine h.alpha1.demote_real p ?_
    intro _ a
    have eq : Ev (press.alpha = Cal.Program.script.lim) :=
      Master.center.mono fun h => congrArg Req.alpha1 h
    ugrow [eq,(h.tiny a).alpha1,(press_std (fun _ => Press.alpha)).level_bound,scale p]
  have e : Ev (press.base.rates = Scope.rates generic) :=
    Master.generic.mono fun h => congrArg (fun x => x.rates) h.symm
  have κ : Comp (plan p) W press.base.rates.κ := by
    refine rational ((press_std (fun _ p => p.base.rates.κ)).mono YY_le_TicketLvl) ?_
    exact filter_all _ => ⟨_, by rw [¡e]; exact ¡StockParams.standard.κ⟩
  refine κ.pair ((Comp.pi_fixed ?_).pair ?_)
  · intro i
    fin_cases i
    · exact κ.mul qp
    · have a : Comp (plan p) W (press.base.rates.α 1) := by
        refine rational ((press_std (fun _ p => p.base.rates.α 1)).mono YY_le_TicketLvl) ?_
        exact filter_all _ => by
          rw [¡e]
          obtain ⟨_,_,a,_⟩ := ¡StockParams.rat
          exact ⟨_,a⟩
      change Comp _ _ (press.base.rates.b 1)
      exact (κ.mul a).congr (here_all by beta_reduce; rw [¡e]; exact (¡StockParams.standard.valid).κ_mul_α 1)
  · refine rational ((press_std (fun _ p => p.base.rates.ω)).mono YY_le_TicketLvl) ?_
    exact filter_all _ => by
      rw [¡e]
      obtain ⟨_,_,_,a⟩ := ¡StockParams.rat
      exact ⟨_,a⟩

omit [Bench] [Scope] [Venue] [Display] [Stock] [Master]

omit [Studio] in
lemma scale_h (h : Req.Feasible m W q) (p : Precision) [Point] (a : Active W) :
    q.h ≐[(plan p).poly] 1 := by
  ugrow [(h.tiny a).h, scale p, h.big a, (plan p).same_base]

lemma scale_freq (h : Req.Feasible m W q) (p : Precision) [Point] (a : Active W) :
    (press.feed Studio.issue q).k ≐[(plan p).poly] 1 := by
  simpa only [Press.feed, Real.one_rpow] using
    (scale_h h p a).rpow (plan p).powers (.const (-bStar))
      (h.positive a) (.of_forall one_pos)

lemma freq (h : Req.Feasible m W q) (p : Precision) :
    Comp (plan p) W (press.feed Studio.issue q).k := by
  have b : Comp (plan p) W (-bStar) :=
    rational (.const _) (.of_forall ⟨-(1/10^12), by simp [bStar]⟩)
  exact (h.h.demote_real p (fun a => (scale_h h p a).1)).rpow b
    (.of h.positive) (fun a => (scale_h h p a).2) (fun a => (scale_freq h p a).1)

end

/-! ## Access to impulse solutions -/

variable [Cusp.Engine]

section
variable [Tracks] [TemplateAPI] [DecoderAPI] [ScoreAPI]
section
variable [Session] {p : Precision} {W : Work} {q : Var Req}

private lemma response (h : Req.Feasible p W q) {l : Hy Pulse} (k : Admits l) :
    ResponseExec p W (((view (factory q) turf).response
      (l.drive turf (view (factory q) turf).tape))) := by
  have a := solve h k
  constructor
  · intro t y ct cy hy
    refine (a.west t y ct cy hy).snd.fst.congr ?_
    exact here_all by beta_reduce; rw [¿(factory_eq q)]; rfl
  · intro t ct
    refine (a.west t 0 ct .zero ?_).snd.snd.fst.congr ?_
    · exact here_all origin
    exact here_all by beta_reduce; rw [¿(factory_eq q)]; rfl

end

lemma makeTicketKick : TicketKick where
  pulse h m hm i j := response h (l := Pulse.tape m i j)
    (.inl ⟨m,i,j,hm.mono fun e => ⟨rfl,e⟩⟩)
  force h full f _ hc hf := response h (l := Pulse.force f)
    (.inr ⟨full,f,_,hc,hf.mono fun e => ⟨rfl,e⟩⟩)

private def unitPulse : Pulse :=
  .tape ⟨0,0,fun _ _ => le_rfl⟩ 0 0

private lemma base [Session] {p : Precision} {W : Work} {q : Var Req}
    (h : Req.Feasible p W q) :
    Solved p W (actual press (call q) unitPulse) :=
  solve h (.inl ⟨_,0,0,.of_forall ⟨rfl,by simp [Weyl.Mono.depth]⟩⟩)

lemma comp_control [Session] {p : Precision} {W : Work} {q : Var Req}
    (h : Req.Feasible p W q) :
    Comp (plan p) W (control q) := (base h).ctrl

lemma makeReelExec : @ReelExec _ _ makeReel :=
  letI := makeReel
  ⟨fun h _ _ => comp_mix (comp_control h) _⟩

end

variable [DeskService] [Pressing]

lemma region {q : Hy Req} (h : IsTiny q) : Ev (Region press (call q)) :=
  (Master.tiny h).ev (press_std (fun _ => Region))
    (Pressing.packed.mono fun hp => Album.eventual press hp)

lemma cast [Session] {p : Precision} {W : Work} {q : Var Req}
    (h : Req.Feasible p W q) :
    Here W ((now q).Cast press.base (press.feed Studio.issue q)) :=
  .of fun a => (region (h.tiny a)).mono fun h => h.1

variable [Page.Alphabet] [Ha.Recorder] [MasterSimple]

lemma makeReelOK : @ReelOK _ _ makeReel _ _ _ _ := by
  let := makeReel
  refine ⟨len_std,letters_std.map (fun f i => (f i).1),?_,?_,?_⟩
  · intro i _
    exact filter_all _ => by
      refine ⟨(¡(letter_simple i)).tape,?_,?_⟩
      · obtain ⟨R,r,t⟩ := (¡Pressing.packed).footprint
        exact ⟨R,r,lyrics_tape _ (t _) _⟩
      · obtain ⟨B,b,t⟩ := ((¡MasterSimple.simple) Studio.issue).band
        exact ⟨B,b,lyrics_tape _ t _⟩
  · intro q late
    exact filter_all _ =>
      calc
        _ = (now q).tape :=
          congrArg (fun t => t.tape) ((¡Master.factory) q)
        _ = (input (control q)).1 := (¡(region late.tiny)).1.tape
        _ = _ := page_sum ..
  · intro q i late _
    have a : Ev (|Reel.mix q i| ≤ 1) :=
      filter_all _ => mix_le _ _ _ (¡(region late.tiny)).2.1
    ugrow [a]

omit [Cal.Device] [Cal.Program] [Bench] [Scope] [Venue] [Display] [Stock] [Master]
  [Page.Alphabet] [Ha.Recorder] [MasterSimple] in
lemma letter_ready (i : Hy ℕ) :
    Ev ((letter i).Ready press.base.P press.base.east press.base.cmd.job) :=
  Pressing.packed.mono fun h => lyrics_ready _ (h.routed _) _

section
variable [Session] {p : Precision} {W : Work} {x : Vars (Ctrl press)}

lemma comp_xi (c : Comp (plan p) W x) (n : Hy ℤ) (j : Hy ℕ) :
    Comp (plan p) W ((input x).2.1 n j) := by
  refine comp_entry c
    ⟨⟨fun e => e.2.1 n j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (fun i => ?_)
  refine rational (finite_app ((letter_std i).map (fun e => Function.uncurry e.2.1))
      ?_ (n,j)) ((letter_simple i).mono fun h => h.slots n j)
  exact filter_all _ =>
    finite_slots ¡(letter_ready i) (¡(region tiny_baseReq)).2.2

lemma comp_knobs (c : Comp (plan p) W x) (k : Hy Hb.Knob) :
    Comp (plan p) W ((input x).2.2 k) :=
  comp_entry c
    ⟨⟨fun e => e.2.2 k, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (fun i =>
      rational (finite_app ((letter_std i).map (fun e => e.2.2))
          ((letter_ready i).mono fun h => finite_knobs h) k)
        ((letter_simple i).mono fun h => h.knobs k))

end

variable [Tracks] [TemplateAPI] [DecoderAPI] [ScoreAPI]

lemma makeListen : Listen where
  slots {_ _ _ q} h {t} ct :=
    ((base h).west t 0 ct .zero (here_all origin)).fst.snd.fst.congr
      (here_all congrArg (fun s => s.slots t) (¿(factory_eq q)).symm)
  knobs {_ _ _ q} h i :=
    (comp_knobs (comp_control h) i).congr (here_all by
      change (input (control q)).2.2 i = (view (factory q) turf).cmd.knobs i
      rw [¿(factory_eq q)]
      exact congrFun (¿(cast h)).knobs.symm i)

lemma makeTicketAccess [Page.Copy] [StockParams] : TicketAccess where
  u {_ _ _ q} h {t x} ct cx hx :=
    ((base h).west t x ct cx hx).fst.fst.congr
      (here_all congrArg (fun s => s.u t x) (¿(factory_eq q)).symm)
  v {_ _ _ q} h {t x} ct cx hx := by
    refine ((base h).v t x ct cx ?_).congr
      (here_all congrArg (fun s => s.v t x) (¿(factory_eq q)).symm)
    exact here_all by
      beta_reduce
      rw [← (¿(cast h)).cap, ← ¿(factory_eq q)]
      exact (¿hx)
  rates {_ _ _ q} h :=
    (rates h _).congr
      (here_all (¿(cast h)).rates.symm.trans (congrArg (fun s => s.rates) (¿(factory_eq q)).symm))
  tape {_ _ _ q} h {x} cx :=
    (comp_page (comp_control h) cx).congr (here_all by
      change (input (control q)).1 x = (view (factory q) turf).tape x
      rw [¿(factory_eq q), (¿(cast h)).tape]
      rfl)
  xi {_ _ _ q} h n i :=
    (comp_xi (comp_control h) n i).congr (here_all by
      change (input (control q)).2.1 n i = (view (factory q) turf).xi n i
      rw [¿(factory_eq q), (¿(cast h)).xi]
      rfl)
  k {_ _ _ q} h :=
    (freq h _).congr
      (here_all (¿(cast h)).k.symm.trans (congrArg (fun s => s.k) (¿(factory_eq q)).symm))
  k_high {_ _ _ q} h :=
    (freq h _).congr
      (here_all (¿(cast h)).k.symm.trans (congrArg (fun s => s.k) (¿(factory_eq q)).symm))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Checker.makeTicketAccess
  SmoothBranching.Stab.Checker.makeListen SmoothBranching.Stab.Checker.makeTicketKick
  SmoothBranching.Stab.Checker.makeReel SmoothBranching.Stab.Checker.makeReelOK SmoothBranching.Stab.Checker.makeReelExec

/-!
## Reading fields from search arrays

Feasible evaluation of raw trial fields everywhere, from random-access
arrays in the ticket search. This part is independent of verification and
of the score test. Ultimately just fixed-dimensional Fourier sums, with
finite panel interpolation and sparse advice.
-/

section
namespace Decode

open Ultra Param Feas CPU Codec
open scoped FastInstances

/-! ## Box sums -/

open Finset

abbrev VecZ (d : ℕ) := Fin d → ℤ
def grid (d n : ℕ) : Finset (VecZ d) := Icc (fun _ => -n) (fun _ => n)

lemma grid_zero (n : ℕ) : grid 0 n = {0} := by
  ext k
  simp [grid,Subsingleton.elim k 0]

lemma more (d n : ℕ) (f : VecZ (d+1) → ℂ) :
    ∑ i ∈ Icc (-(n:ℤ)) n, ∑ k ∈ grid d n, f (Fin.cons i k) =
      ∑ k ∈ grid (d+1) n, f k := by
  rw [← sum_product _ _ (fun z => f (Fin.cons z.1 z.2))]
  apply sum_bij (fun z _ => Fin.cons z.1 z.2)
  · rintro ⟨i,k⟩ h
    obtain ⟨hi,hk⟩ := mem_product.mp h
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    obtain ⟨c,e⟩ := mem_Icc.mp hk
    refine mem_Icc.mpr ⟨?_,?_⟩ <;> intro j <;> cases j using Fin.cases
    · simpa using a
    · simpa using c _
    · simpa using b
    · simpa using e _
  · intro _ _ _ _ h
    exact Prod.ext (by simpa using congrFun h 0) (by simpa using congrArg Fin.tail h)
  · intro k hk
    obtain ⟨a,b⟩ := mem_Icc.mp hk
    exact ⟨(k 0,Fin.tail k), mem_product.mpr ⟨mem_Icc.mpr ⟨a _,b _⟩,
      mem_Icc.mpr ⟨fun _ => a _, fun _ => b _⟩⟩, Fin.cons_self_tail k⟩
  · exact fun _ _ => rfl

variable [Session] {W : Work}
local notation "H" => plan Precision.high

def Cost {d : ℕ} (U : Work) (k : Var (VecZ d)) :=
  ∀ j, Comp H U (k j : Var ℝ)

/-- Sums in fixed dimension. -/
lemma box_sum {d : ℕ} (f : Var (VecZ d → ℂ))
    (h : ∀ ⦃U⦄, U ⊒[model] W → ∀ k : Var (VecZ d), Cost U k → Comp H U (f k)) :
    Comp H W (∑ k ∈ grid d dial.n, f k) := by
  induction d generalizing W with
  | zero =>
    simp only [grid_zero,sum_singleton]
    exact h .rfl 0 (fun j => Fin.elim0 j)
  | succ d ih =>
    simp only [←more]
    have c : Comp H W (↑(↑dial.n : ℤ) : Var ℝ) := by simpa using dial.comp (U := W)
    refine Comp.sum_int_Icc (by simpa using c.neg) c _ fun U e i ci _ =>
      ih _ (fun _ b k ck => h (b.trans e) (Fin.cons i k) ?_)
    intro j
    cases j using Fin.cases
    · simpa using ci.mono b
    · simpa using ck _

lemma Cost.eq {d : ℕ} {k l : Var (VecZ d)} (ck : Cost W k) (cl : Cost W l) :
    Feas.Flag model W ((k : VecZ d) = l) := by
  have u (s : Finset (Fin d)) : Feas.Flag model W (∀ j ∈ s, k j = l j) := by
    induction s using Finset.induction_on with
    | empty => exact .of_here (here_all by simp)
    | @insert j s _ h =>
      exact (((ck j).int_exact.eq (cl j).int_exact).and h).congr (here_all by simp)
  exact (u Finset.univ).congr (here_all by simp [funext_iff])

/-! ## Bias lookup -/

lemma ink {f : Hy (Wave → ℚ × ℚ)} (s : Std TicketLvl f)
    (hf : Ev ((Function.support f).Finite)) {k : Var Wave} (c : Cost W k) :
    Comp H W (Panel.ink (f k)) := by
  have sx := s.map (fun f (t : Finset Wave) => (t : Set Wave) = Function.support f)
  obtain ⟨t,st,e⟩ := sx.ev_exists.mp (hf.mono fun h => ⟨_,h.coe_toFinset⟩)
  refine (Comp.sum_fixed_type t (st.map Finset.card)
    (fun l => if k = l then Panel.ink (f l) else 0) ?_).congr ?_
  · intro l hl
    have sl := (st.map (fun t => (t : Set Wave))).of_mem_finite
      (Ev.of_forall t.finite_toSet) hl
    have cl : Cost W l := fun j => Comp.int_std (sl.map (· j))
    exact Comp.ite (c.eq cl) (.complex (.rat_std ((s.app sl).map Prod.fst))
      (.rat_std ((s.app sl).map Prod.snd))) .zero
  exact here_all by
    beta_reduce
    rw [sum_ite_eq]
    split
    · rfl
    · next h =>
        have he : f k = 0 := by
          by_contra ne
          exact h (show k ∈ (t : Set Wave) from by rw [¡e]; exact ne)
        rw [he,Panel.ink_zero]

/-! ## Array synthesis on the unit cylinder -/

lemma angle {k : Var Wave} (ck : Cost W k) {z : Var (V 4)} (cz : Comp H W z) :
    Comp H W (Micro.osc k z) := by
  have d : Comp H W (Micro.freq k) :=
    Comp.pi_fixed fun i => (Comp.ofNat.mul Comp.real_pi).mul (ck i)
  exact (d.dot cz).exp_I.congr (here_all congrArg Complex.exp (mul_comm _ _))

lemma gain {p q : Hy ℕ} (sp : Std YY p) (sq : Std YY q)
    {k : Var Wave} (ck : Cost W k) :
    Comp H W (Arrays.cost p q k)⁻¹ := by
  have v : Comp H W (fun i : Fin 3 => (k i.succ : ℝ)) :=
    Comp.pi_fixed fun i => ck i.succ
  refine (((Comp.one.max v.norm).pow_std sq).max
    ((Comp.one.max (ck 0).abs).pow_std sp)).inv ?_
  intro _ _
  change 1 ≲[(H).poly] Arrays.cost p q k
  have j : Ev (1 ≤ Arrays.cost p q k) :=
    Ev.of_forall (le_max_of_le_left (one_le_pow₀ (le_max_left ..)))
  ugrow [j]

variable {t : Var ℝ} {x : Var (V 3)}

section
variable {I : Hy Type} [∀ [UIdx], Fintype I] {p q : Hy ℕ}

lemma synth (sp : Std YY p) (sq : Std YY q)
    (ct : Comp H W t) (cx : Comp H W x)
    (a : Vars (I → Wave → ℂ))
    (h : ∀ ⦃U⦄, U ⊒[model] W → ∀ k : Var Wave, Cost U k → Comp H U (fun l => a l k)) :
    Comp H W (Arrays.play p q dial.n a t x) := by
  have z : Comp H W (tx t x) := Comp.pi_fixed (Fin.cases
    (by simpa only [tx_zero] using ct) (fun i => by simpa only [tx_succ] using cx.app i))
  refine Comp.pi_option (d := 0) fun l => ?_
  refine (box_sum (fun k => Micro.osc k (tx t x) * ((Arrays.cost p q k)⁻¹ •
    l.elim 0 (fun j => a j k))) (fun _ e k ck =>
      (angle ck (z.mono e)).mul_complex ((gain sp sq ck).smul
        ((h e k ck).app_option l .zero)))).re.congr ?_
  exact here_all by
    beta_reduce
    cases l
    · simp
    · exact (Arrays.play_apply ..).symm

open Codec.Panel

/-! ## Rendering between panels -/

def Inked (W : Work) (a : Vars (Tape I)) :=
  ∀ ⦃U⦄, U ⊒[model] W → ∀ (i : Var ℤ) (k : Var Wave), Comp H U (i : Var ℝ) →
    Cost U k → Comp H U (fun l => a i l k)

variable {a : Vars (Tape I)}

lemma tile (h : Inked W a)
    (sp : Std YY p) (sq : Std YY q) (M : Hy Panel.Mode) (s : Comp H W M.span⁻¹)
    (ct : Comp H W t) (cx : Comp H W x)
    {i : Var ℤ} (ci : Comp H W (i : Var ℝ)) :
    Comp H W (M.tile p q dial.n i a t x) := by
  have b : Feas.Flag model W (|i| ≤ dial.n) :=
    (((ci.natAbs).safe.run).le dial.safe.run).congr
      (here_all by beta_reduce; rw [← Int.ofNat_le, Int.natCast_natAbs])
  have step := synth sp sq (ct.mul s) cx (a i) (fun _ e k => h e i k (ci.mono e))
  refine (Comp.ite (P := H) b step .zero).congr ?_
  exact here_all by
    beta_reduce
    split
    · rw [tile_in ‹_›]
      rfl
    · rw [tile_out ‹_›]
      rfl

def mode (b : Bool) (P : ℝ) := if b then Mode.run else Mode.loop P

lemma render (h : Inked W a)
    (sp : Std YY p) (sq : Std YY q) {P : Hy ℝ} (s : Comp H W (P : ℝ)⁻¹)
    (ct : Comp H W t) (cx : Comp H W x) (b : Bool) :
    Comp H W ((mode b P).render p q dial.n a t x) := by
  cases b
  · exact tile h sp sq (mode false P) s ct cx (i := 0)
      (by simpa using Comp.zero (P := H) (W := W) (E := ℝ))
  have st : Comp H W (8 : ℝ)⁻¹ := Comp.ofNat.inv (fun _ => by ugrow [])
  obtain ⟨i,ci,e⟩ := (ct.sub Comp.one.div_two).round_int (3/4) (by norm_num)
  have ci' : Comp H W (↑(i + 1) : Var ℝ) := by simpa using ci.add Comp.one
  have u := tile h sp sq .run st ct cx ci
  have v := tile h sp sq .run st ct cx ci'
  have shade : Comp H W (shade (t-i)) :=
    ((Comp.ofNat.mul (ct.sub ci)).sub Comp.one.div_two).smoothTransition
  refine (u.add (shade.smul (v.sub u))).congr ?_
  exact here_all by
    change _ = join (fun j => Mode.run.tile p q dial.n j a) t x
    rw [join_link (i := i)]
    · rfl
    · constructor <;> linarith only [abs_lt.mp ¿e]

end

/-! ## Wiring -/

def Accesses {I : Hy Type} [∀ [UIdx], Finite I] (W : Work) (a : Vars (Keys I)) :=
  ∀ ⦃U⦄, U ⊒[model] W → ∀ (i : Var ℤ) (k : Var Wave), Comp H U (i : Var ℝ) →
    Cost U k → Comp H U (fun l => a l i k)

namespace Accesses
variable {I J : Hy Type} [∀ [UIdx], Finite I] [∀ [UIdx], Finite J]

lemma mono {a : Vars (Keys I)} (h : Accesses W a) {V} (e : V ⊒[model] W) :
    Accesses V a := fun _ d => h (d.trans e)

lemma along {a : Vars (Keys I)} (h : Accesses W a)
    (f : [UIdx] → J → I) :
    Accesses W (fun l => a (f l)) := by
  intro U e i k ci ck
  refine Comp.pi_option (d := 0) fun l =>
    ((h e i k ci ck).app_option (l.map f) .zero).congr ?_
  exact here_all by beta_reduce; cases l <;> rfl

variable {a : Vars (Keys (I ⊕ J))}

lemma left (h : Accesses W a) : Accesses W a.left := h.along Sum.inl
lemma right (h : Accesses W a) : Accesses W a.right := h.along Sum.inr

lemma origin {b : Vars (Keys I)} (h : Accesses W b) :
    Comp H W (fun l => b l 0 0) := by
  have z : Comp H W (↑(0 : ℤ) : Var ℝ) := Comp.int_std (.const 0)
  exact h .rfl 0 0 z (fun _ => z)

end Accesses

/-- Advice, erased to a type not depending on this year's turf. -/
def priceTag {E : Type} [Coords E] (c : Cart E) :
    ℚ × Set (Wave → ℚ × ℚ) :=
  (c.gain, Set.range (fun o : Option (Coords.Index E) => o.elim 0 c.bias.table))

section
variable {E : Hy Type} [∀ [UIdx], Coords E]
  {a : Vars (Keys (Lines E))} {c : [UIdx] → Cart E}
  [∀ [UIdx], Fintype (Coords.Index E)]

lemma inked (h : Accesses W a) (s : Std TicketLvl (priceTag c)) : Inked W (c.send a) := by
  intro U e i k ci ck
  refine Comp.pi_option (d := 0) fun l => ?_
  let f : Hy (Wave → ℚ × ℚ) := l.elim 0 c.bias.table
  have sf : Std TicketLvl f :=
    (s.map Prod.snd).of_mem_finite (Ev.of_forall (Set.finite_range _))
      (Ev.of_forall ⟨l,rfl⟩)
  have fin : Ev ((Function.support f).Finite) := .of_forall (by
    intro; unfold f; cases l
    · simp
    · exact c.bias.fin _)
  let r (b : Bool) : Var ℝ := (l.map (fun j => (j,b))).elim 0 (fun j => a j i k)
  have cr (b) : Comp H U (r b) := (h e i k ci ck).app_option _ .zero
  let v : Var ℂ := ⟨r false,r true⟩
  have cp : Comp H U v := Comp.complex (cr false) (cr true)
  refine ((ink sf fin ck).add ((Comp.rat_std (s.map Prod.fst)).smul cp)).congr ?_
  exact here_all by
    dsimp only [v,r,f]; cases l
    · change Panel.ink 0 + (_ : ℝ) • (0 : ℂ) = 0
      rw [Panel.ink_zero,smul_zero,add_zero]
    · rfl

variable [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], CoordSpace E]
omit [∀ [UIdx], Fintype (Coords.Index E)]

lemma cell (h : Accesses W a) (s : Std TicketLvl (priceTag c))
    (b plus : Bool) {P : Hy ℝ} (fp : Comp H W (P:ℝ)⁻¹)
    (ct : Comp H W t) (cx : Comp H W x) :
    Comp H W (Cell.render ⟨mode b P, plus⟩ dial c a t x) := by
  let : ∀ [UIdx], Fintype (Coords.Index E) := Fintype.ofFinite _
  have g := render (inked h s) (turfYY.map Cell.depth)
    (turfYY.map (fun t => (⟨.run,plus⟩ : Cell t).width)) fp ct cx b
  refine Comp.of_coord fun i => (g.app_option i .zero).congr ?_
  exact here_all by
    simp only [coord0,Cell.render_get]; rfl

end

lemma media {a : Vars (Keys (Channels turf))} {m : Hy (∀ θ, Media θ)} (h : Accesses W a)
    (s : Std TicketLvl m) (b : Bool)
    {P : Hy ℝ} (fp : Comp H W (P:ℝ)⁻¹) (ct : Comp H W t) (cx : Comp H W x) :
    Comp H W (tap t x ((m turf).decode (mode b P) dial a)) :=
  (cell h.left (s.map₂ turfTL (fun m t => priceTag (m t).u)) b false fp ct cx).pair
    ((cell h.right.left (s.map₂ turfTL (fun m t => priceTag (m t).q)) b false fp ct .zero).pair
      (cell h.right.right (s.map₂ turfTL (fun m t => priceTag (m t).y)) b true fp ct cx))

lemma reciprocal {P : Hy ℝ} (s : Std YY P) (c : Comp H W P) :
    Comp H W (P : ℝ)⁻¹ := by
  by_cases h : Ev ((P:ℝ) = 0)
  · exact Comp.zero.congr (here_all by simp [¡h])
  have n : Ev ((P:ℝ) ≠ 0) := by exact ev_not.mpr h
  refine c.inv ?_
  intro _ _
  ugrow [n,scale .high,(s.map (·⁻¹)).level_bound]

variable [Studio] [Cal.Device] [Cal.Program] [Bench] [Scope] [Venue] [Display] [Stock] [Master]

lemma access (g : Hy Table) (s : Std TicketLvl g) {a : Vars (Keys (Labels press))}
    (h : Accesses W a) :
    Access W ((g turf).raw dial a) := by
  have fp := reciprocal (press_std (fun _ p => p.base.P)) (period (W := W))
  constructor
  · have z : Comp H W (unroll press a.left.left) :=
      h.left.left.left.origin.pair h.left.left.right.origin
    exact (Comp.rat_std (s.map₂ turfTL (fun m t => (m t).dial))).smul z
  · intro U e _ _ ct cx
    exact (media ((h.mono e).right.left) (s.map (fun m t => (m t).base))
      false (fp.mono e) ct cx).pair
      (media ((h.mono e).right.right) (s.map (fun m t => (m t).kick)) true (fp.mono e) ct cx)
  · intro U e _ _ ct cx
    exact cell (h.mono e).left.right (s.map₂ turfTL (fun m t => priceTag (m t).v))
      false false (fp.mono e) ct cx

omit [Session] in
lemma makeDecoderAPI : DecoderAPI where
  decode g s _ h _ := access g s h

end Decode
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Checker.Decode.makeDecoderAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker
