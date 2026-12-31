module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearTransfer.Machine


open OAI.Analysis.AsymptoticField GaugeSpace
open OAI.Analysis.VectorCalculus
open scoped RibbonResponse OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ShearTransfer
open Analysis.AsymptoticField FirstVariation Set
open scoped FastCol

variable [Scale]

/-!
## The compensated bracket

Choose an origin in clock space. Write Sf(z)=(z-origin) f(z).
Then

    induce(f,g) = (S²g)' P(Df) - 2 (Sg)' P(D Sf) + g' P(D S²f)

(programs evaluated at the clock). We shall use the compensating
program given by the same formula with P replaced by reference
integral over the whole interval. This section expands the
compensated bracket into the three pairs of terms.
-/

section

/-- Weight the pairing by squared distance.
Here S stands for multiplication by (coordinate − origin);
`q` will play the role of a bilinear pairing. -/
def beat {F A : Type} [Sub A] (S : F → F) (q : F → F → A) (f g : F) :=
  (q f (S (S g)) - q (S f) (S g)) - (q (S f) (S g) - q (S (S f)) g)

/-- Univariate program. -/
abbrev Seqn := 𝓡 → 𝓡

/-- Multiply by (coordinate − origin). -/
def overtone (o : 𝓡) (f : Seqn) : Seqn := fun z => (z - o) * f z

section

variable {f g : Seqn} (hf : Regular f) (o : 𝓡)
include hf

lemma regular_over : Regular (overtone o f) :=
  (RegularOn.id.sub (RegularOn.const o)).mul hf

lemma deriv_over :
    deriv (overtone o f) = fun z => f z + overtone o (deriv f) z := by
  funext z
  exact ((((hasDerivAt_id' z).sub_const o).mul (Asymptotic.RegOn.diffAt hf z).hasDerivAt).congr_deriv
    (by rw [one_mul]; rfl)).deriv

variable [RibbonResponse.Blade] (T : RibbonResponse.Ribbon)

private lemma value_mod (s) {t} (ht : t ∈ RibbonResponse.tape) :
    Value (fun z => f (probe (RibbonResponse.ev s t T) z))
      (RibbonResponse.ev s t (modulate f T)) := by
  rw [ev_modulate hf s ht]
  exact (Value.probe _).swing (Asymptotic.RegOn.diffAt hf _)

private lemma mod_eq {x} (v : ∀ s, ∀ t ∈ RibbonResponse.tape,
    Value (fun z => f (probe (RibbonResponse.ev s t T) z)) (RibbonResponse.ev s t x)) :
    modulate f T = x :=
  RibbonResponse.ribbon_ext fun s t ht => (value_mod hf T s ht).unique (v s t ht) .rfl

private lemma mod_sub (hg : Regular g) :
    modulate (f - g) T = modulate f T - modulate g T := by
  refine mod_eq (hf.sub hg) T ?_
  intro s t ht
  rw [RibbonResponse.ev_sub]
  exact (value_mod hf T s ht).sub (value_mod hg T s ht)

private lemma mod_over :
    modulate (overtone o f) T = (T - RibbonResponse.note o) * modulate f T := by
  refine mod_eq (regular_over hf o) T ?_
  intro s t ht
  rw [RibbonResponse.ev_mul, RibbonResponse.ev_sub, RibbonResponse.ev_note]
  exact ((Value.probe _).sub (.const o)).mul (value_mod hf T s ht)

private lemma mod_deriv_over :
    modulate (deriv (overtone o f)) T =
      modulate f T + (T - RibbonResponse.note o) * modulate (deriv f) T := by
  refine mod_eq (Asymptotic.RegOn.derive (regular_over hf o)) T ?_
  intro s t ht
  rw [deriv_over hf, RibbonResponse.ev_add, ← mod_over (Asymptotic.RegOn.derive hf)]
  exact (value_mod hf T s ht).add (value_mod (regular_over (Asymptotic.RegOn.derive hf) o) T s ht)

end

variable [RibbonResponse.Blade]

/-- Full nominal integral of D times program at clock. -/
def mass (c : Scene) (f : Seqn) :=
  intervalIntegral RibbonResponse.Blade.a RibbonResponse.Blade.b (fun t => (c.g t).D * f (c.clock t))

def tab (c : Scene) (f g : Seqn) : Seqn := fun z => mass c f * deriv g z

/-- Single program to compensate the bracket at reference. -/
def compensation (c : Scene) (o : 𝓡) :=
  beat (overtone o) (tab c)

private lemma regular_tab (c : Scene) (f) {g} (hg : Regular g) : Regular (tab c f g) :=
  (RegularOn.const _).mul (Asymptotic.RegOn.derive hg)

private lemma mod_tab (c : Scene) (T : RibbonResponse.Ribbon) (f) {g} (hg : Regular g) :
    modulate (tab c f g) T =
      RibbonResponse.note (mass c f) * modulate (deriv g) T := by
  refine mod_eq (regular_tab c f hg) T ?_
  intro s t ht
  rw [RibbonResponse.ev_mul, RibbonResponse.ev_note]
  exact (Value.const _).mul (value_mod (Asymptotic.RegOn.derive hg) T s ht)

lemma mod_compensation (c : Scene) (o : 𝓡) (T : RibbonResponse.Ribbon) (f) {g} (hg : Regular g) :
    modulate (compensation c o f g) T =
      beat (overtone o) (fun f g =>
        RibbonResponse.note (mass c f) * modulate (deriv g) T) f g := by
  have h₁ := regular_over hg o
  have h₂ := regular_over h₁ o
  have a := regular_tab c f h₂
  have b := regular_tab c (overtone o f) h₁
  have d := regular_tab c (overtone o (overtone o f)) hg
  have diff {f g : Seqn} (hf : Regular f) (hg : Regular g) : Regular (f - g) := hf.sub hg
  rw [compensation, beat, beat, mod_sub (diff a b) T (diff b d), mod_sub a T b, mod_sub b T d,
    mod_tab c T _ hg, mod_tab c T _ h₁, mod_tab c T _ h₂]

/-- D times program at clock. -/
def seed (D T : RibbonResponse.Ribbon) (f : Seqn) := D * modulate f T

def dyad (D T : RibbonResponse.Ribbon) (f g : Seqn) :=
    modulate (deriv g) T * RibbonResponse.pump (seed D T f)

/-- Antisymmetrize and subtract tab, all evaluated at clock. -/
def feed (c : Scene) (D T : RibbonResponse.Ribbon) (f g : Seqn) :=
  modulate (deriv g) T * (RibbonResponse.pump (seed D T f) -
    RibbonResponse.note (mass c f)) - dyad D T g f

/-- One separated term in the transmission. -/
def thread (c : Scene) (D : RibbonResponse.Ribbon) (x : Phase) (f g : Seqn) :=
  flow x (2 * D * feed c D (RibbonResponse.pump x.1) f g)

/-- The compensated direction, assembled by beating threads. -/
def steering (c : Scene) (o : 𝓡) (D : RibbonResponse.Ribbon) (f g : Seqn) (x : Phase) :=
  beat (overtone o) (thread c D x) f g

lemma seed_over {f : Seqn} (h : Regular f) (o) (D T : RibbonResponse.Ribbon) :
    seed D T (overtone o f) = (T - RibbonResponse.note o) * seed D T f := by
  rw [seed, mod_over h, mul_left_comm]; rfl

lemma split_induce {f g : Seqn} (hf : Regular f)
    (hg : Regular g) (o : 𝓡) (D T : RibbonResponse.Ribbon) :
    induce D (T - RibbonResponse.note o) (modulate f T) (modulate g T) (modulate (deriv g) T) =
      beat (overtone o) (dyad D T) f g := by
  unfold beat dyad
  rw [seed_over (regular_over hf o), seed_over hf,
    mod_deriv_over (regular_over hg o), mod_over hg, mod_deriv_over hg]
  unfold induce m₂ m₁ seed
  generalize T - RibbonResponse.note o = z
  ring

/-- Steering = bracket minus field of compensation program. -/
lemma splice (c : Scene) (o : 𝓡) (D : RibbonResponse.Ribbon)
    {f g : Seqn} (hf : Regular f) (hg : Regular g) (x : Phase) :
    HasBracket (play D f) (play D g) x
      (steering c o D f g x + play D (compensation c o f g) x) := by
  have hz : Clock (RibbonResponse.pump x.1 - RibbonResponse.note o) x.1 := (pump_clock x.1).shift o
  have trans {a b : Phase} (h : HasBracket (play D f) (play D g) x a)
      (e : a = b) : HasBracket (play D f) (play D g) x b := e ▸ h
  refine trans (X_bracket D hz (line_modulate hf _) (line_modulate hg _)) ?_
  rw [← sub_eq_iff_eq_add, play, X, ← flow_sub, ← mul_sub,
    split_induce hf hg, split_induce hg hf, mod_compensation c o _ _ hg]
  calc
    _ = flow x (2 * D * beat (overtone o) (feed c D (RibbonResponse.pump x.1)) f g) := by
      congr 2
      unfold beat feed dyad
      ring
    _ = _ := by simp only [steering, beat, thread, mul_sub, flow_sub]

end

/-!
## Transmission without crossing

When f is early and g is late, `feed` has only pure variation.
On each side this is waveform pickup times program derivative on the
opposite half. The pickup is
`δ ∫ D f(T)` with the appropriate clock variation convention.
-/

section

open PlaneKinematics

abbrev Film := 𝓡 → Shape
abbrev Test := Film → 𝓡

/-- The closed half-line belonging to a side (left = false). -/
def near (s : Bool) (u t : 𝓡) : Prop := if s then u ≤ t else t ≤ u

variable [RibbonResponse.Blade]

/-- Pure variation with a scaling. -/
def Bare (s : Bool) (k : 𝓡) (x : RibbonResponse.Ribbon) (a : Seqn) :=
  ∀ t ∈ RibbonResponse.tape, x.n s t = 0 ∧ x.v s t = k * a t

/-- Pick program on a given side (`false`: f, `true`: g). -/
def wing (s : Bool) (f g : Seqn) := if s then g else f

omit [RibbonResponse.Blade] in
lemma near.between {s u a b} (ha : near s u a) (hb : near s u b) {t} (ht : t ∈ uIcc a b) :
    near s u t := by
  cases s
  · exact ht.2.trans (max_le ha hb)
  · exact (le_min ha hb).trans ht.1

lemma tape_intervalIntegral_zero {a b} {f : Seqn}
    (ha : a ∈ RibbonResponse.tape) (hb : b ∈ RibbonResponse.tape) (s : Bool)
    {u} (na : near s u a) (nb : near s u b)
    (hf : ∀ t ∈ RibbonResponse.tape, near s u t → f t = 0) :
    intervalIntegral a b f = 0 := by
  apply intervalIntegral_eq_zero_of_uIcc
  intro t ht
  exact hf t (RibbonResponse.subtape ha hb ht) (na.between nb ht)

lemma near_tip (s) {u} (hu : u ∈ RibbonResponse.tape) : near s u (RibbonResponse.tip s) := by
  cases s
  · exact hu.1
  · exact hu.2

/-- Nominal shape history. -/
def still (D : RibbonResponse.Ribbon) (x : Phase) (s : Bool) : Film :=
  fun t => ((x.1.n s t, x.2.n s t), D.n s t)

/-- Shape variation history. -/
def testVar (D : RibbonResponse.Ribbon) (x : Phase) (s : Bool) : Film :=
  fun t => ((x.1.v s t, x.2.v s t), D.v s t)

lemma ni_still (D x s) : NearlyInternalOn (still D x s) RibbonResponse.tape :=
  ((x.1.n_ni s).prod (x.2.n_ni s)).prod (D.n_ni s)

lemma ni_var (D x s) : NearlyInternalOn (testVar D x s) RibbonResponse.tape :=
  ((x.1.v_ni s).prod (x.2.v_ni s)).prod (D.v_ni s)

def dSeed (c : Scene) (s : Bool) (f : Seqn) (v : Film) (t : 𝓡) :=
  (v t).D * f (c.clock t) +
    (c.g t).D * (deriv f (c.clock t) * Shape.clock v (RibbonResponse.tip s) t)

/-- The pickup: vary the full integral for `mass`. -/
def pick (c : Scene) (s : Bool) (f : Seqn) : Test :=
  fun v => intervalIntegral RibbonResponse.Blade.a RibbonResponse.Blade.b (dSeed c s f v)

open scoped Topology
open Filter

/-- Program vanishes on a neighborhood of opposite half. -/
def Band (c : Scene) (s : Bool) (u : 𝓡) (f : Seqn) :=
  ∀ t ∈ RibbonResponse.tape, near (!s) u t → f =ᶠ[𝓝 (c.clock t)] fun _ => 0

variable {c : Scene} {D : RibbonResponse.Ribbon} {x : Phase} {u : 𝓡} {s : Bool} {f g : Seqn}

lemma Band.derive (h : Band c s u f) : Band c s u (deriv f) := by
  intro t ht n
  exact (h t ht n).deriv.trans (Eventually.of_forall fun _ => deriv_const _ _)

lemma Band.over (h : Band c s u f) (o : 𝓡) : Band c s u (overtone o f) := by
  intro t ht n
  exact (h t ht n).mono fun _ e => by rw [overtone, e, mul_zero]

lemma Band.ev_off (h : Band c s u f) (hf : Regular f) (hx : c.Ref x)
    (b : Bool) {t} (ht : t ∈ RibbonResponse.tape) (n : near (!s) u t) :
    RibbonResponse.ev b t (modulate f (RibbonResponse.pump x.1)) = 0 := by
  refine stereo_ext ?_ ?_
  · change RibbonResponse.Ribbon.n .. = _
    rw [n_modulate hf b ht, hx.clock b ht]
    exact (h t ht n).eq_of_nhds
  · change RibbonResponse.Ribbon.v .. = _
    rw [v_modulate hf b ht, hx.clock b ht, (h.derive t ht n).eq_of_nhds, zero_mul, var_zero]

lemma mass_eq (hf : Regular f) (hd : c.Axis D) (hx : c.Ref x) (b : Bool) :
    intervalIntegral RibbonResponse.Blade.a RibbonResponse.Blade.b
      ((seed D (RibbonResponse.pump x.1) f).n b) = mass c f := by
  refine intervalIntegral_congr (fun t ht => ?_)
  have k := RibbonResponse.subtape RibbonResponse.tape_left RibbonResponse.tape_right ht
  rw [seed, RibbonResponse.Ribbon.n_mul, hd b t k, n_modulate hf b k, hx.clock b k]

/-- Pickup is the jump across the tape of the primitive's variation. -/
lemma pick_eq (hf : Regular f) (hd : c.Axis D) (hx : c.Ref x) (b : Bool) :
    let y := RibbonResponse.pump (seed D (RibbonResponse.pump x.1) f)
    pick c b f (testVar D x b) = y.v b RibbonResponse.Blade.b - y.v b RibbonResponse.Blade.a := by
  dsimp only
  rw [RibbonResponse.pump_v b RibbonResponse.tape_left, RibbonResponse.pump_v b
    RibbonResponse.tape_right, ← (RibbonResponse.Ribbon.v_ni _ _).intervalIntegral_adjacent
    ordConnected_Icc (RibbonResponse.tip_mem _) RibbonResponse.tape_left
      RibbonResponse.tape_right, add_sub_cancel_left]
  symm
  refine intervalIntegral_congr (fun t ht => ?_)
  have k := RibbonResponse.subtape RibbonResponse.tape_left RibbonResponse.tape_right ht
  rw [seed, RibbonResponse.Ribbon.v_mul, hd b t k, n_modulate hf b k, v_modulate hf b k,
    RibbonResponse.pump_v b k x.1, hx.clock b k]
  rfl

private lemma intervalIntegral_off {a r t : 𝓡} (ha : a ∈ RibbonResponse.tape)
    (hr : r ∈ RibbonResponse.tape) (ht : t ∈ RibbonResponse.tape)
    (nr : near s u r) (nt : near s u t) (hf : NearlyInternalOn f RibbonResponse.tape)
    (z : ∀ t ∈ RibbonResponse.tape, near s u t → f t = 0) :
    intervalIntegral a t f = intervalIntegral a r f := by
  rw [← hf.intervalIntegral_adjacent ordConnected_Icc ha hr ht,
    tape_intervalIntegral_zero hr ht s nr nt z, add_zero]

lemma Band.pump_off (h : Band c s u f) (hf : Regular f) (hx : c.Ref x) (hu : u ∈ RibbonResponse.tape)
    (D : RibbonResponse.Ribbon) (b : Bool) {t} (ht : t ∈ RibbonResponse.tape) (n : near (!s) u t) :
    RibbonResponse.ev b t (RibbonResponse.pump (seed D (RibbonResponse.pump x.1) f)) =
      RibbonResponse.ev b (RibbonResponse.tip (!s))
        (RibbonResponse.pump (seed D (RibbonResponse.pump x.1) f)) := by
  have z (t) (ht : t ∈ RibbonResponse.tape) (n : near (!s) u t) :
      RibbonResponse.ev b t (seed D (RibbonResponse.pump x.1) f) = 0 := by
    rw [seed, RibbonResponse.ev_mul, h.ev_off hf hx b ht n, mul_zero]
  refine stereo_ext ?_ ?_
  · change RibbonResponse.Ribbon.n _ _ _ = RibbonResponse.Ribbon.n _ _ _
    rw [RibbonResponse.pump_n b ht, RibbonResponse.pump_n b (RibbonResponse.tip_mem _)]
    exact intervalIntegral_off RibbonResponse.tape_left
      (RibbonResponse.tip_mem _) ht (near_tip _ hu) n (RibbonResponse.Ribbon.n_ni ..)
      (fun t ht n => congrArg base (z t ht n))
  · change RibbonResponse.Ribbon.v _ _ _ = RibbonResponse.Ribbon.v _ _ _
    rw [RibbonResponse.pump_v b ht, RibbonResponse.pump_v b (RibbonResponse.tip_mem _)]
    exact intervalIntegral_off (RibbonResponse.tip_mem _)
      (RibbonResponse.tip_mem _) ht (near_tip _ hu) n (RibbonResponse.Ribbon.v_ni ..)
      (fun t ht n => congrArg var (z t ht n))

variable (hd : c.Axis D) (hx : c.Ref x) (hf : Regular f) (hg : Regular g)
  (hu : u ∈ RibbonResponse.tape) (early : Band c false u f) (late : Band c true u g)
include hd hx hf hg hu early late

/-- Transmission kernel for one term:
variation = pick here times derivative of opposite program. -/
lemma feed_value (b : Bool) :
    Bare b (pick c b (wing b f g) (testVar D x b)) (feed c D (RibbonResponse.pump x.1) f g)
      (fun t => deriv (wing (!b) f g) (c.clock t)) := by
  intro t ht
  let y := feed c D (RibbonResponse.pump x.1) f g
  change y.n b t = 0 ∧ y.v b t = _
  let G := modulate (deriv g) (RibbonResponse.pump x.1)
  let F := modulate (deriv f) (RibbonResponse.pump x.1)
  let l := RibbonResponse.pump (seed D (RibbonResponse.pump x.1) f)
  let r := RibbonResponse.pump (seed D (RibbonResponse.pump x.1) g)
  have ln : l.n b RibbonResponse.Blade.b = mass c f :=
    (RibbonResponse.pump_n b RibbonResponse.tape_right _).trans (mass_eq hf hd hx b)
  have rn : r.n b RibbonResponse.Blade.a = 0 := RibbonResponse.pump_n_left ..
  -- In the interaction terms, the primitives can be taken at endpoints.
  have e : RibbonResponse.ev b t y =
      RibbonResponse.ev b t G * (RibbonResponse.ev b RibbonResponse.Blade.b l -
        algebraMap 𝓡 RibbonResponse.Duet (mass c f)) -
        RibbonResponse.ev b t F * RibbonResponse.ev b RibbonResponse.Blade.a r := by
    change RibbonResponse.ev b t (G * (l - _) - F * r) = _
    rw [RibbonResponse.ev_sub, RibbonResponse.ev_mul,
      RibbonResponse.ev_sub, RibbonResponse.ev_mul, RibbonResponse.ev_note]
    rcases le_total t u with n | n
    · have z : RibbonResponse.ev b t G = 0 := late.derive.ev_off
        (Asymptotic.RegOn.derive hg) hx b ht n
      have a : RibbonResponse.ev b t r =
        RibbonResponse.ev b RibbonResponse.Blade.a r := late.pump_off hg hx hu D b ht n
      rw [z, a, zero_mul, zero_mul]
    · have z : RibbonResponse.ev b t F = 0 := early.derive.ev_off
        (Asymptotic.RegOn.derive hf) hx b ht n
      have a : RibbonResponse.ev b t l = RibbonResponse.ev b RibbonResponse.Blade.b l :=
        early.pump_off hf hx hu D b ht n
      rw [z, a, zero_mul, zero_mul]
  have fv : F.n b t = deriv f (c.clock t) := by
    rw [← hx.clock b ht]; exact n_modulate (Asymptotic.RegOn.derive hf) b ht _
  have gv : G.n b t = deriv g (c.clock t) := by
    rw [← hx.clock b ht]; exact n_modulate (Asymptotic.RegOn.derive hg) b ht _
  unfold RibbonResponse.Ribbon.n at ln rn fv gv
  -- The compensation cancels nominal values and hence all
  -- terms involving variations of F,G.
  simp only [RibbonResponse.Ribbon.n, RibbonResponse.Ribbon.v,
    e, base_sub, base_mul, var_mul, var_sub,
    RibbonResponse.base_in, RibbonResponse.var_in, ln,
      rn, fv, gv, sub_self, sub_zero, mul_zero, zero_add,
    true_and]
  have l₀ : l.v b (RibbonResponse.tip b) = 0 := RibbonResponse.pump_v_tip ..
  have r₀ : r.v b (RibbonResponse.tip b) = 0 := RibbonResponse.pump_v_tip ..
  change _ * l.v _ _ - _ * r.v _ _ = _
  have lf : pick c b f (testVar D x b) = l.v b RibbonResponse.Blade.b -
    l.v b RibbonResponse.Blade.a := pick_eq hf hd hx b
  have rg : pick c b g (testVar D x b) = r.v b RibbonResponse.Blade.b -
    r.v b RibbonResponse.Blade.a := pick_eq hg hd hx b
  cases b <;>
    simp [RibbonResponse.tip] at l₀ r₀ <;>
    simp [wing, lf, rg, l₀, r₀, mul_comm]

end

/-!
## Pure variations through the flow

One term of the compensated bracket on side s makes a pure
variation, the pulse of one program times the pickup of the
other. Here all waveforms are read on a scene.
-/

section
variable [RibbonResponse.Blade]
open PlaneKinematics

def current (c : Scene) (f : Seqn) (t : 𝓡) :=
  2 * (c.g t).D * deriv f (c.clock t)

def rate (c : Scene) (s : Bool) (f : Seqn) (t : 𝓡) :=
  (c.g t).Q * intervalIntegral (RibbonResponse.tip s) t (current c f)

/-- Pulse variation: response to a pure signal. -/
def pulse (c : Scene) (s : Bool) (f : Seqn) : Film := fun t =>
  let h := intervalIntegral (RibbonResponse.tip s) t (rate c s f)
  (((c.g t).Q * h,
    (c.g t).η * h - intervalIntegral (RibbonResponse.tip s) t (fun z => (c.g z).η * rate c s f z)), 0)

variable {f : Seqn}

lemma ni_current (hf : Regular f) (c : Scene) : NearlyInternalOn (current c f) RibbonResponse.tape :=
  ((NearlyInternalOn.const _).mul c.ni.snd).mul ((Asymptotic.RegOn.derive hf).ni.after c.ni_clock)

lemma ni_rate (hf : Regular f) (c : Scene) (s) : NearlyInternalOn (rate c s f) RibbonResponse.tape :=
  c.ni.fst.fst.mul (RibbonResponse.tape_intervalIntegral_ni
    (ni_current hf c) (RibbonResponse.tip_mem s))

lemma ni_pulse (hf : Regular f) (c : Scene) (s) :
    NearlyInternalOn (pulse c s f) RibbonResponse.tape :=
  let h := ni_rate hf c s
  let a := RibbonResponse.tape_intervalIntegral_ni h (RibbonResponse.tip_mem s)
  ((c.ni.fst.fst.mul a).prod ((c.ni.fst.snd.mul a).sub
    (RibbonResponse.tape_intervalIntegral_ni (c.ni.fst.snd.mul h) (RibbonResponse.tip_mem s)))).prod
      (NearlyInternalOn.const _)

lemma pulse_off {c : Scene} {s : Bool} {u} (h : Band c (!s) u f)
    (hu : u ∈ RibbonResponse.tape) {t} (ht : t ∈ RibbonResponse.tape) (n : near s u t) :
    pulse c s f t = 0 := by
  have ns := near_tip s hu
  have a (t) (ht : t ∈ RibbonResponse.tape) (n : near s u t) : current c f t = 0 := by
    rw [current, (h.derive t ht (by simpa using n)).eq_of_nhds, mul_zero]
  have b (t) (ht : t ∈ RibbonResponse.tape) (n : near s u t) : rate c s f t = 0 := by
    rw [rate, tape_intervalIntegral_zero (RibbonResponse.tip_mem s) ht s ns n a, mul_zero]
  have e (t) (ht : t ∈ RibbonResponse.tape) (n : near s u t) : (c.g t).η * rate c s f t = 0 := by
    rw [b t ht n, mul_zero]
  dsimp only [pulse]
  rw [tape_intervalIntegral_zero (RibbonResponse.tip_mem s) ht s ns n b,
    tape_intervalIntegral_zero (RibbonResponse.tip_mem s) ht s ns n
      (f := fun t => (c.g t).η * rate c s f t) e,
    mul_zero, mul_zero, sub_zero]
  rfl

lemma tape_intervalIntegral_mul {f g : Seqn} {k : 𝓡} (hg : NearlyInternalOn g RibbonResponse.tape)
    (e : ∀ t ∈ RibbonResponse.tape, f t = k * g t)
    (s) {t} (ht : t ∈ RibbonResponse.tape) : intervalIntegral
      (RibbonResponse.tip s) t f = k * intervalIntegral (RibbonResponse.tip s) t g :=
  let m := RibbonResponse.subtape (RibbonResponse.tip_mem s) ht
  (intervalIntegral_congr (fun _ hu => e _ (m hu))).trans (intervalIntegral_const_mul (hg.mono m) k)

namespace Bare

variable {s : Bool} {k : 𝓡} {x y : RibbonResponse.Ribbon} {a b : Seqn}

lemma sub (hx : Bare s k x a) (hy : Bare s k y b) :
    Bare s k (x - y) (fun t => a t - b t) := by
  intro t ht
  simp [(hx t ht).1, (hx t ht).2, (hy t ht).1, (hy t ht).2, mul_sub]

lemma mul (hx : Bare s k x a) (hy : ∀ t ∈ RibbonResponse.tape, y.n s t = b t) :
    Bare s k (y * x) (fun t => b t * a t) := by
  intro t ht
  simp [(hx t ht).1, (hx t ht).2, hy t ht, mul_left_comm]

lemma pump (hx : Bare s k x a) (ha : NearlyInternalOn a RibbonResponse.tape) :
    Bare s k (RibbonResponse.pump x) (fun t => intervalIntegral (RibbonResponse.tip s) t a) := by
  intro t ht
  rw [RibbonResponse.pump_n s ht, RibbonResponse.pump_v s ht]
  exact ⟨intervalIntegral_eq_zero_of_uIcc
    (fun _ h => (hx _ (RibbonResponse.subtape RibbonResponse.tape_left ht h)).1),
    tape_intervalIntegral_mul ha (fun _ h => (hx _ h).2) s ht⟩

end Bare

/-- Phase change gives a pure pulse variation. -/
structure Sounds (c : Scene) (s : Bool) (k : 𝓡) (f : Seqn) (y : Phase) : Prop where
  tune : Regular f
  q : Bare s k y.1 (fun t => (pulse c s f t).Q)
  e : Bare s k y.2 (fun t => (pulse c s f t).η)

variable {c : Scene} {s : Bool} {k : 𝓡} {D : RibbonResponse.Ribbon} {x y : Phase}

lemma Sounds.line (h : Sounds c s k f y) (z : 𝓡) :
    EqOn (testVar D (x + z • y) s)
      (testVar D x s + (z * k) • pulse c s f) RibbonResponse.tape := by
  intro t ht
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change RibbonResponse.Ribbon.v (x.1 + z • y.1) s t = x.1.v s t + (z * k) * (pulse c s f t).Q
    rw [RibbonResponse.Ribbon.v_add, RibbonResponse.Ribbon.v_smul, (h.q t ht).2, mul_assoc]
  · change RibbonResponse.Ribbon.v (x.2 + z • y.2) s t = x.2.v s t + (z * k) * (pulse c s f t).η
    rw [RibbonResponse.Ribbon.v_add, RibbonResponse.Ribbon.v_smul, (h.e t ht).2, mul_assoc]
  · change D.v s t = D.v s t + (z * k) * 0
    rw [mul_zero, add_zero]

lemma sounds_flow (hf : Regular f) (hd : c.Axis D) (hx : c.Ref x) {I : RibbonResponse.Ribbon}
    (h : Bare s k I (fun t => deriv f (c.clock t))) :
    Sounds c s k f (flow x (2 * D * I)) := by
  have b (t) (ht : t ∈ RibbonResponse.tape) : (2 * D).n s t = 2 * (c.g t).D := by
    rw [two_mul, RibbonResponse.Ribbon.n_add, hd s t ht, two_mul]
  have i : Bare s k (2 * D * I) (current c f) :=
    h.mul (b := fun t => 2 * (c.g t).D) b
  have j : Bare s k (x.1 * RibbonResponse.pump (2 * D * I)) (rate c s f) :=
    (i.pump (ni_current hf c)).mul (b := fun t => (c.g t).Q) (hx.q s)
  have nj := ni_rate hf c s
  have l := j.pump nj
  have m := j.mul (b := fun t => (c.g t).η) (hx.e s)
  exact ⟨hf,
    l.mul (b := fun t => (c.g t).Q) (hx.q s),
    (l.mul (b := fun t => (c.g t).η) (hx.e s)).sub
      (m.pump (c.ni.fst.snd.mul nj))⟩

/-- Thread produces the predicted pulses on both sides. -/
lemma sounds_thread {g : Seqn} (hd : c.Axis D) (hx : c.Ref x)
    (hf : Regular f) (hg : Regular g)
    {u} (hu : u ∈ RibbonResponse.tape) (early : Band c false u f) (late : Band c true u g) (s) :
    Sounds c s (pick c s (wing s f g) (testVar D x s))
      (wing (!s) f g) (thread c D x f g) := by
  have t : Regular (wing (!s) f g) := by cases s; exact hg; exact hf
  exact sounds_flow t hd hx (feed_value hd hx hf hg hu early late s)

end

/-!
## Response of a thread

We differentiate a response along a transmission vector. At
reference the response is assumed to split into an active
test on one side and a passive test on the other. The passive
test will be unchanged along the line of variation; the
active one's differential is given by pulse detection.
-/

section
variable [RibbonResponse.Blade]

/-- Linear and local (to the whole tape). -/
def Meter (l : Test) :=
  ∀ ⦃v w y⦄, NearlyInternalOn v RibbonResponse.tape →
    NearlyInternalOn w RibbonResponse.tape → ∀ k : 𝓡,
    EqOn y (w + k • v) RibbonResponse.tape → l y = l w + k * l v

lemma Meter.smul {l : Test} (h : Meter l) {v y} (hv : NearlyInternalOn v RibbonResponse.tape) (k : 𝓡)
    (e : EqOn y (k • v) RibbonResponse.tape) : l y = k * l v := by
  have n : NearlyInternalOn (0 : Film) RibbonResponse.tape := .const _
  have z : l 0 = 0 := by
    simpa using h (y := 0) n n 1 (by intro; simp)
  simpa only [z, zero_add] using h hv n k (y := y) (by simpa using e)

/-- Uses only data on its own side of the cut. -/
def Passive (s : Bool) (u : 𝓡) (l : Test) :=
  ∀ ⦃v w⦄, (∀ t ∈ RibbonResponse.tape, near s u t → v t = w t) → l v = l w

/-- A response, splitting into two factors at reference. -/
structure Split (c : Scene) (s : Bool) (l r : Test)
    (D : RibbonResponse.Ribbon) (F : Phase → 𝓡) : Prop where
  good : Responds c.room F
  eq {x} : c.Ref x → F x = l (testVar D x s) * r (testVar D x (!s))

/-- Meter reading on a pulse. -/
def detect (c : Scene) (s : Bool) (l : Test) (f : Seqn) := l (pulse c s f)

variable {c : Scene} {D : RibbonResponse.Ribbon} {x y : Phase} {u a b : 𝓡} {s : Bool} {l r : Test}
  {F : Phase → 𝓡} {f g : Seqn}

lemma Split.swap (h : Split c s l r D F) : Split c (!s) r l D F where
  good := h.good
  eq hx := by rw [h.eq hx, Bool.not_not, mul_comm]

lemma Passive.pick (h : Band c s u f) (hu : u ∈ RibbonResponse.tape) : Passive s u (pick c s f) := by
  intro v w e
  unfold ShearTransfer.pick
  refine intervalIntegral_congr (fun t ht => ?_)
  have k := RibbonResponse.subtape RibbonResponse.tape_left RibbonResponse.tape_right ht
  by_cases n : near s u t
  · have clock : PlaneKinematics.Shape.clock v (RibbonResponse.tip s) t =
      PlaneKinematics.Shape.clock w (RibbonResponse.tip s) t := by
      refine intervalIntegral_congr (fun z hz => congrArg PlaneKinematics.Shape.Q
        (e z (RibbonResponse.subtape (RibbonResponse.tip_mem _) k hz) ?_))
      exact (near_tip s hu).between n hz
    rw [dSeed, dSeed, clock, e t k n]
  · have m : near (!s) u t := by
      cases s
      · exact (lt_of_not_ge n).le
      · exact (lt_of_not_ge n).le
    rw [dSeed, dSeed, (h t k m).eq_of_nhds, (h.derive t k m).eq_of_nhds]
    simp only [mul_zero, zero_mul]

lemma Sounds.active (h : Sounds c s a f y) (hl : Meter l) (z : 𝓡) :
    l (testVar D (x + z • y) s) = l (testVar D x s) + z * (a * detect c s l f) := by
  rw [← mul_assoc]
  exact hl (ni_pulse h.tune c s) (ni_var ..) (z * a) (h.line z)

lemma Sounds.passive (h : Sounds c s a f y) (hl : Passive s u l)
    (hu : u ∈ RibbonResponse.tape) (hf : Band c (!s) u f) (z : 𝓡) :
    l (testVar D (x + z • y) s) = l (testVar D x s) := by
  refine hl (fun t ht n => ?_)
  rw [h.line z ht, Pi.add_apply, Pi.smul_apply, pulse_off hf hu ht n, smul_zero, add_zero]

private lemma factor (h : DifferentiableAt 𝓡 F x) (a b m : 𝓡)
    (e : ∀ z : 𝓡, F (x + z • y) = (a + z * b) * m) :
    fderiv 𝓡 F x y = b * m := by
  have d : HasDerivAt (fun z : 𝓡 => F (x + z • y)) (fderiv 𝓡 F x y) 0 :=
    h.hasFDerivAt.hasLineDerivAt y
  refine d.unique ?_
  simp only [e]
  exact (hasDerivAt_add_smul _ a b).mul_const m

/-- In a thread, one factor changes and the other is passive. -/
lemma Split.thread_deriv (h : Split c s l r D F)
    (hl : Meter l) (hr : Passive (!s) u r)
    (hd : c.Axis D) (hx : c.Ref x) (hu : u ∈ RibbonResponse.tape)
    (hf : Regular f) (hg : Regular g)
    (early : Band c false u f) (late : Band c true u g) :
    fderiv 𝓡 F x (thread c D x f g) =
      pick c s (wing s f g) (testVar D x s) * detect c s l (wing (!s) f g) *
      r (testVar D x (!s)) := by
  have t := sounds_thread hd hx hf hg hu early late
  refine factor (h.good.diff (c.isOpen.mem_nhds hx.close)) (l (testVar D x s)) _ _ ?_
  intro z
  have b : Band c (!!s) u (wing (!!s) f g) := by cases s; exact early; exact late
  have m : c.Ref (x + z • thread c D x f g) :=
    ⟨fun i k hk => by simp [((t i).q k hk).1, hx.q i k hk],
      fun i k hk => by simp [((t i).e k hk).1, hx.e i k hk]⟩
  rw [h.eq m, (t s).active hl, (t (!s)).passive hr hu b]

end

/-! ### Scaling the detection -/

section
open PlaneKinematics
variable [RibbonResponse.Blade] {f g : Seqn} {l : Test} {a : 𝓡}

lemma detect_mul (c : Scene) (s : Bool) (hl : Meter l)
    (hf : Regular f) (a : 𝓡) :
    detect c s l (fun z => a * f z) = a * detect c s l f := by
  let g z := a * f z
  have e (t) (_ : t ∈ RibbonResponse.tape) : current c g t = a * current c f t := by
    unfold current g
    rw [deriv_const_mul _ (Asymptotic.RegOn.diffAt hf _), mul_left_comm]
  have j (t) (ht : t ∈ RibbonResponse.tape) : rate c s g t = a * rate c s f t := by
    unfold rate
    rw [tape_intervalIntegral_mul (ni_current hf _) e s ht, mul_left_comm]
  have k t (ht : t ∈ RibbonResponse.tape) :
    (c.g t).η * rate c s g t = a * ((c.g t).η * rate c s f t) := by
    rw [j t ht, mul_left_comm]
  refine hl.smul (ni_pulse hf ..) a ?_
  intro t ht
  change pulse c s g t = _
  dsimp only [pulse, Pi.smul_apply]
  have n := ni_rate hf c s
  rw [tape_intervalIntegral_mul n j s ht, tape_intervalIntegral_mul (c.ni.fst.snd.mul n) k s ht]
  simp [Shape.η, smul_eq_mul, mul_sub, mul_left_comm a]

lemma detect_scale (c : Scene) (s : Bool) (hl : Meter l)
    (hf : Regular f) (ha : a ≠ 0) (e : ∀ z, f z = a * g z) :
    detect c s l f = a * detect c s l g := by
  rw [show g = fun z => a⁻¹ * f z from funext fun z => by rw [e, inv_mul_cancel_left₀ ha],
    detect_mul _ _ hl hf, mul_inv_cancel_left₀ ha]

end

/-!
## Decoder polynomial

The variation picked up by the compensated bracket can now be
read off. Multiplication of the waveform program by the decoder
polynomial is the only distortion.
-/

section
variable [RibbonResponse.Blade]

/-- Quadratic decoder from three pulse readings. -/
def decoder (c : Scene) (s : Bool) (l : Test) (o : 𝓡) (g : Seqn) (z : 𝓡) :=
  detect c s l g * (z - o)^2 - 2 * detect c s l (overtone o g) * (z - o) +
    detect c s l (overtone o (overtone o g))

section
variable {f g : Seqn}

lemma ni_dSeed (hf : Regular f) (c : Scene) (s) {v : Film}
    (hv : NearlyInternalOn v RibbonResponse.tape) :
    NearlyInternalOn (dSeed c s f v) RibbonResponse.tape :=
  (hv.snd.mul (hf.ni.after c.ni_clock)).add
    (c.ni.snd.mul (((Asymptotic.RegOn.derive hf).ni.after c.ni_clock).mul
      (RibbonResponse.tape_intervalIntegral_ni hv.fst.fst (RibbonResponse.tip_mem s))))

lemma dSeed_span (hf : Regular f) (c : Scene) (s) {v : Film}
    (hv : NearlyInternalOn v RibbonResponse.tape) :
    NearlyInternalOn (ShearTransfer.dSeed c s f v)
      (uIcc RibbonResponse.Blade.a RibbonResponse.Blade.b) :=
  (ni_dSeed hf c s hv).mono
    (RibbonResponse.subtape RibbonResponse.tape_left RibbonResponse.tape_right)

variable (c : Scene) (s : Bool) {v : Film} (hv : NearlyInternalOn v RibbonResponse.tape)
include hv

lemma pick_sub (hf : Regular f) (hg : Regular g) :
    pick c s (f - g) v = pick c s f v - pick c s g v := by
  refine Eq.trans ?_ (intervalIntegral_sub (dSeed_span hf c s hv) (dSeed_span hg c s hv))
  refine intervalIntegral_congr (fun t _ => ?_)
  dsimp only [dSeed]
  rw [Pi.sub_apply, deriv_sub (Asymptotic.RegOn.diffAt hf _) (Asymptotic.RegOn.diffAt hg _)]
  ring

lemma pick_mul (hf : Regular f) (a) :
    pick c s (fun z => a * f z) v = a * pick c s f v := by
  refine Eq.trans ?_ (intervalIntegral_const_mul (dSeed_span hf c s hv) a)
  refine intervalIntegral_congr (fun t _ => ?_)
  dsimp only [dSeed]
  rw [deriv_const_mul _ (Asymptotic.RegOn.diffAt hf _)]
  ring

end

/-- Effective pickup program for one thread. -/
def cue (c : Scene) (s : Bool) (l : Test) (f g : Seqn) : Seqn :=
  fun z => detect c s l (wing (!s) f g) * wing s f g z

lemma cue_beat (c : Scene) (s : Bool) (l : Test) (o : 𝓡) (f g : Seqn) :
    beat (overtone o) (cue c s l) f g =
      fun z => decoder c s l o (wing (!s) f g) z * wing s f g z := by
  funext z
  cases s <;> dsimp [beat, cue, wing, overtone, decoder] <;> ring

variable (o : 𝓡)

variable {c : Scene} {D : RibbonResponse.Ribbon} {x : Phase} {u : 𝓡} {s : Bool} {l r : Test}
  {F : Phase → 𝓡} {f g : Seqn}

/-- Derivative along steering: replace one factor by a pickup.
Pickup program is the original on that side times the decoder
from the signal (program on the opposite side). -/
lemma Split.decode (h : Split c s l r D F)
    (hl : Meter l) (hr : Passive (!s) u r)
    (hd : c.Axis D) (hx : c.Ref x) (hu : u ∈ RibbonResponse.tape)
    (hf : Regular f) (hg : Regular g)
    (early : Band c false u f) (late : Band c true u g) :
    fderiv 𝓡 F x (steering c o D f g x) =
      pick c s (fun z => decoder c s l o (wing (!s) f g) z * wing s f g z)
        (testVar D x s) *
      r (testVar D x (!s)) := by
  let v := testVar D x s
  let other := r (testVar D x (!s))
  -- Match a phase change to an effective pickup program. By
  -- linearity we may do this thread by thread in the beat.
  let Plays (w : Seqn) (y : Phase) :=
    Regular w ∧ fderiv 𝓡 F x y = pick c s w v * other
  have sub {w z y t} (h : Plays w y) (k : Plays z t) : Plays (w - z) (y - t) :=
    ⟨h.1.sub k.1, by rw [map_sub, h.2, k.2, pick_sub c s (ni_var ..) h.1 k.1, sub_mul]⟩
  have go {f g} (hf : Regular f) (hg : Regular g)
      (e : Band c false u f) (d : Band c true u g) :
      Plays (cue c s l f g) (thread c D x f g) := by
    have m : Regular (wing s f g) := by cases s; exact hf; exact hg
    refine ⟨(RegularOn.const _).mul m, ?_⟩
    unfold cue
    rw [h.thread_deriv hl hr hd hx hu hf hg e d, pick_mul c s (ni_var ..) m, mul_comm (pick ..)]
  have a := go hf (regular_over (regular_over hg o) o) early ((late.over o).over o)
  have b := go (regular_over hf o) (regular_over hg o) (early.over o) (late.over o)
  have d := go (regular_over (regular_over hf o) o) hg ((early.over o).over o) late
  have p : Plays (beat (overtone o) (cue c s l) f g) (steering c o D f g x) :=
    sub (sub a b) (sub b d)
  rw [cue_beat] at p
  exact p.2

end

/-!
## One-way channel

Each use of a compensated bracket synthesizes a one-way
channel. In a product response, we replace one factor by pickup
of the prescribed program, leaving the passive factor unchanged.
-/

open PressureLaw

variable [Machine]

abbrev StepPair := Step × Step

/-- Weights for compensated bracket. -/
def code (v w h : Key → 𝓡) : StepPair → 𝓡 :=
  (tensor (ask v) (ask w) - tensor (ask w) (ask v)) -
    tensor pad (ask h)

def hold : StepPair → 𝓡 := tensor pad pad

variable [RibbonResponse.Blade]

def pairAct (D : RibbonResponse.Ribbon) := chain (action D) (action D)

/-- Two-step script to replace one factor by a passive pickup. -/
structure Channel (c : Scene) (s : Bool) (u : 𝓡) (l : Test)
    (goal : Seqn) (w : StepPair → 𝓡) : Prop where
  passive : Passive s u (pick c s goal)
  sends {r D F} : Passive (!s) u r → c.Axis D → Split c s l r D F →
    Varies w ∧ Split c s (pick c s goal) r D (pull (pairAct D) w F)

namespace Ready

variable {c : Scene} (hm : Ready c)
include hm

variable {v w h : Key → 𝓡} {f g : Seqn} {o : 𝓡}

lemma acts2 {D} (hd : c.Axis D) : Acts c.room c.room (pairAct D) :=
  (hm.acts hd).chain (hm.acts hd)

lemma holds2 {D} (hd : c.Axis D) : Holds c.room (pairAct D) hold :=
  (hm.holds hd).twice (hm.acts hd)

lemma steering {D} (hd : c.Axis D)
    (sv : Score c v f) (sw : Score c w g) (sh : Score c h (compensation c o f g)) :
    Realizes c.room (pairAct D) (code v w h) (steering c o D f g) := by
  have ha := hm.acts hd
  have t := (sv.realizes hm hd).comm (sw.realizes hm hd) ha c.isOpen
    (F := fun x => ShearTransfer.steering c o D f g x + play D (compensation c o f g) x)
    (fun _ _ => splice c o D sv.tune sw.tune _)
  exact (t.sub ((sh.realizes hm hd).pad (hm.holds hd) ha) (ha.chain ha)).congr
    (fun _ _ => add_sub_cancel_right ..)

/-- Realize goal pickup if decoder modulation yields the goal program. -/
lemma channel {s u l goal} (hl : Meter l)
    (hu : u ∈ RibbonResponse.tape) (early : Band c false u f) (late : Band c true u g)
    (sv : Score c v f) (sw : Score c w g) (sh : Score c h (compensation c o f g))
    (eq : ∀ z, decoder c s l o (wing (!s) f g) z * wing s f g z = goal z) :
    Channel c s u l goal (code v w h) := by
  have bg : Band c s u goal := by
    have b : Band c s u (wing s f g) := by cases s; exact early; exact late
    intro t ht n
    exact (b t ht n).mono fun z hz => by rw [← eq z, hz, mul_zero]
  refine ⟨Passive.pick bg hu, ?_⟩
  intro r D F hr hd sF
  have t := hm.acts2 hd
  have j := hm.steering hd sv sw sh
  refine ⟨j.varies, t.pull_responds j.varies sF.good, fun {x} hx => ?_⟩
  rw [j.eq sF.good hx.close,
    sF.decode o hl hr hd hx hu sv.tune sw.tune early late,
    funext eq]

end Ready

end PressureFeedback.ShearTransfer

end

end OAI.MathematicalPhysics.NavierStokes
