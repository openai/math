module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Lift.Price
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearTransfer.Channel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Slope

/-!
# One place of the synthesis

At a fixed label, prepare RL scenes (in the two inclinations).
This allows us to state the desired response identities
(`Transcript`; proved abstractly in Physical).

Work out the geometry with this particular choice of keys:
verify the range conditions from Slope and the low condition
for weak slots of scripts.
-/

open OAI.Analysis AsymptoticField AnalyticDisc
open SeparatedParameters
open scoped RibbonResponse NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.KernelSynthesis
open AsymptoticField Set PlaneKinematics PressureLaw
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

open ShearTransfer

variable [p : Params]

/-! ## Scenes -/

/-- One fixed label/position. -/
structure Place where
  c : Chart
  I : Set 𝓡
  stage : Lift.Stage c I
  x : AsymptoticVector3
  hx : x ∈ c.U

namespace Place

variable (P : Place)

abbrev costAxis := cost 800.1

/-- Quiet radius: smaller in the sensor frame to allow
changing to the actuator frame. -/
def quiet (s : Bool) := if s then (cost 800.65)⁻¹ else (cost 800.8)⁻¹

/-- Reading on variations at reference, expressed in flag k. -/
def monitor (k : Fin 2) (l : Hearing) : Test := fun v =>
  l (P.c.shape P.x)
    (fun t => (inclination k).inv.drotate (P.c.g k P.x t) (v t))

/-- Admissibility of hearing at this place. -/
abbrev Hears (l : Hearing) :=
  l.OK P.c.tape (P.c.shape P.x) Oracle.radius

variable [Separated p]

abbrev blade : RibbonResponse.Blade where
  a := P.c.launch
  b := finish
  ab := P.stage.launch_lt.trans_le finish_wide.1
  bd _ := P.stage.small

omit [Separated p] in
theorem ni (k : Fin 2) : NearlyInternalOn (fun t => P.c.lit k (t, P.x)) P.c.tape :=
  (P.stage.regular k).ni.comp (NearlyInternalOn.id.prod (.const P.x))
    fun _ ht => ⟨P.stage.tape_mem ht, P.hx⟩

/-- Shape scene in flag k. -/
def scene (s : Bool) (k : Fin 2) : letI := P.blade; Scene := by
  letI := P.blade
  have pos (t) (ht : t ∈ RibbonResponse.tape) :=
    (P.stage.tri_valid k P.hx ht).shape_pos
  have h := fun t (ht : t ∈ RibbonResponse.tape) => (P.stage.lit k).bound (t, P.x) ⟨ht, P.hx⟩
  simp only [Chart.lit, Prod.norm_def, max_le_iff, norm_inv] at h
  have lo {x : 𝓡} (hx : 0 < x) (hl : ‖x‖⁻¹ ≤ costAxis) : costAxis⁻¹ ≤ ‖x‖ :=
    (inv_le_comm₀ (Real.exp_pos _) (norm_pos_iff.mpr hx.ne')).mpr hl
  exact
    { g := P.c.g k P.x
      ni := (P.ni k).snd.fst
      pos := pos
      H := costAxis
      ε := quiet s
      hH := by tfast
      hε := by cases s <;> tfast
      small := by cases s <;> tfast
      q_hi := fun t ht => (h t ht).2.1.1.1
      q_lo := fun t ht => lo (pos t ht).1 (h t ht).2.2.1
      d_hi := fun t ht => (h t ht).2.1.2
      d_lo := fun t ht => lo (pos t ht).2 (h t ht).2.2.2
      e_hi := fun t ht => (h t ht).2.1.1.2 }

end Place

/-! ## Scripts -/

section

variable [Machine]

abbrev FourSteps := StepPair × StepPair

/-- Triple for one step. -/
def triple (k : Fin 2) (i : Step) : Triple :=
  ⟨k, keyL i.1, keyL i.1 * keyZ i.1, amp i.2⟩

def quad {X : Type} (data : Fin 2 → Step → X) (k j : Fin 2) (i : FourSteps) :=
  ![data k i.1.1, data k i.1.2, data j i.2.1, data j i.2.2]

/-- The four triples: sensor pair, actuator pair. -/
def script (k j : Fin 2) (i : FourSteps) : Script :=
  quad triple k j i

namespace Place
variable (P : Place)

def read (l : Hearing) (s : Bool) (u : 𝓡 → AsymptoticMatrix3) (r : Script) :=
  l (r.shape P.c P.x) (r.test P.c P.x s u)

/-- Product identity and actuator-only variant. -/
def Transcript (l r : Hearing) (k j : Fin 2) (f g : Seqn) (v w : StepPair → 𝓡) : Prop :=
  ∀ ⦃a u⦄, Probe P.c a u → ∀ ⦃b u'⦄, Probe P.c b u' →
    let L i := P.read l false u (script k j i)
    let R i := P.read r true u' (script k j i)
    let p := P.c.pick k P.x false f u
    let q := P.c.pick j P.x true g u'
    pair (tensor v w) (fun i => L i * R i) = p * q ∧
    pair (tensor hold w) R = q

end Place

end

/-! ## Machine parameters -/

open Slope

attribute [local instance] organ

section
variable [Separated p] {I : Type} [Index I]

lemma kick_norm : ‖(kickSize : 𝓡)‖ = (cost 801)⁻¹ := by change ‖gap _‖ = _; tfast

lemma slope (i : Button) : 1 ≤ ‖keyL i‖ ∧ ‖keyL i‖ ≤ swift 1.058 :=
  L_size _ (h_mem i)

lemma triple_ok (k) (i : Step) : (triple k i).OK := by
  refine ⟨(slope i.1).2, ?_, ?_⟩
  · change ‖keyL _ * keyZ _‖ ≤ _
    trop [norm_Z i.1, (slope i.1).2]
  · change ‖kickSize * (Asymptotic.Quad.val rack) _‖ ≤ _
    trop [kick_norm, Asymptotic.Quad.norm_val rack i.2]

lemma triple_list {k : I → Fin 2} (hk : Select k) {u} (h : Change u) :
    Triple.ListOK (fun i => triple (k i) (u i)) :=
  ⟨hk, varL.pull h.fst, (varL.mul varZ).pull h.fst, var_amp.pull h.snd,
    fun _ => triple_ok _ _⟩

lemma Place.fits (P : Place) (k s) :
    letI := P.blade; ShearTransfer.Ready (P.scene s k) := by
  let := P.blade
  refine ⟨fun i => (slope i).2.trans ?_, fun i => (norm_Z i).trans ?_, ?_⟩
  · change _ ≤ costAxis; tfast
  · change _ ≤ costAxis; tfast
  · change _ < quiet s / costAxis^32
    rw [kick_norm]
    cases s <;> tfast

end

/-!
## Track regimes in a place

Verify the central/remote dichotomy for slope synthesis and
check temporal eligibility for the weak kicks.
-/

open Chart Lift

/-- View in one inclination. -/
structure Pod extends Place where
  k : Fin 2

namespace Pod

variable (b : Pod)

abbrev shape := b.c.g b.k b.x
abbrev T := b.c.clock b.k b.x
abbrev anchor := (b.shape (hand 0)).η

abbrev Air := b.c.Air b.k b.x

/-- Which clock programs have eligible support. -/
def OnAir (v : Speed) (f : Seqn) := ∀ z, f z ≠ 0 → b.Air v z

variable [Separated p] {t : 𝓡}

lemma mono : StrictMonoOn b.T b.c.tape := b.stage.clock_mono b.k b.hx

lemma le {u : 𝓡} (ht : t ∈ wide) (hu : u ∈ wide) (l : t ≤ u) : b.T t ≤ b.T u :=
  b.stage.clock_le b.k b.hx ht hu l

lemma cap (ht : t ∈ b.c.tape) : ‖b.T t‖ ≤ high 0.83 :=
  (b.stage.clock_tab b.k t ht).norm b.hx trivial

omit [Separated p] in
lemma late (ht : t ∈ wide) :
    Later (b.shape t) ((b.shape t).η - b.anchor) (b.T t - b.T (hand 0)) :=
  b.stage.latest b.k ht b.hx

omit [Separated p] in
lemma early (ht : t ∈ Icc b.c.launch (hand 12)) :
    Earlier (b.shape t) ((b.shape t).η - b.anchor) (b.T t - b.T (hand 0)) :=
  (b.stage.window b.k _ b.hx).earlier t ht

abbrev sep := H^2 / slow 207.98

/-- Across a dwell of one tick or longer, clocks are separated.
The third estimate lets us compare to hand 0 using bounded
late-time clock displacement. -/
lemma separates (ht : t ∈ b.c.tape) {x y z : 𝓡} (left : t ≤ hand x)
    (right : b.T (hand y) ≤ z)
    (cross : -12 ≤ x ∧ y ≤ 12 ∧ 1 ≤ y - x) :
    b.T t ≤ z ∧ sep ≤ ‖z - b.T t‖ ∧ ‖b.T t - b.T (hand y)‖ ≤ ‖z - b.T t‖ := by
  let a := hand x
  let d := hand y
  have ord := sub_nonneg.mp (zero_le_one.trans cross.2.2)
  have ha := tick_dwell cross.1 (ord.trans cross.2.1)
  have hd := tick_dwell (cross.1.trans ord) cross.2.1
  have gap : margin ≤ d - a := by
    unfold a d; rw [hand_sub]; exact le_mul_of_one_le_left margin_pos.le cross.2.2
  have l := b.mono.monotoneOn ht (b.stage.wide_tape (dwell_wide ha)) left
  have r := b.le (dwell_wide ha) (dwell_wide hd) (hand_mono ord)
  refine ⟨(l.trans r).trans right, ?_, ?_⟩
  · have k := b.stage.clock_dwell b.k _ b.hx _ hd _ ha
    refine le_trans ?_ (k.trans (AsymptoticField.norm_mono (sub_nonneg.mpr r) (sub_le_sub right l)))
    trop [AsymptoticField.norm_mono margin_pos.le gap]
  · rw [norm_sub_rev]
    exact AsymptoticField.norm_mono (sub_nonneg.mpr (l.trans r)) (sub_le_sub_right right _)

/-- A perturbed triple of readings (with height norm exactly preserved). -/
structure View (t z η r : 𝓡) : Prop where
  mem : t ∈ b.c.tape
  clock : ‖z - b.T t‖ ≤ (cost 800.6)⁻¹
  eta : ‖η - (b.shape t).η‖ ≤ (cost 800.6)⁻¹
  height : ‖r‖ = ‖(b.shape t).r‖
  pos : 0 < r
  base : (cost 800.2)⁻¹ ≤ ‖r‖

namespace View

variable {b} {v : Speed} {f : Seqn} {z η r : 𝓡}
variable (h : b.View t z η r)
include h

/-- Echo corrections are all later than the tape; they don't
change the value we're synthesizing. -/
lemma here (hf : b.OnAir v f) : echoes f z = f z := by
  refine Quad.echo_eq fun u hu => ?_
  by_contra nz
  have e : ‖z - δ * u - b.T (hand 0)‖ ≤ length := (hf _ nz).length
  have d : 0 ≤ δ * u := mul_nonneg (cpowN_pos _).le (le_trans (by norm_num) hu.1)
  have l := b.mono.monotoneOn h.mem b.stage.finish_tape h.mem.2
  have i : δ * u ≤ (z - b.T t) + (b.T finish - b.T (hand 0)) -
      (z - δ * u - b.T (hand 0)) := by
    calc
      _ ≤ δ * u + (b.T finish - b.T t) := le_add_of_nonneg_right (sub_nonneg.mpr l)
      _ = _ := by abel
  trop [AsymptoticField.norm_mono d i, e, h.clock, (b.late finish_wide).clock, Quad.norm_sample_eq hu]

lemma off (ht : t ≤ hand (-12)) (hf : b.OnAir v f) : f z = 0 := by
  by_contra nz
  have l : b.T (hand (-11)) ≤ z := (hf _ nz).start
  trop [h.clock, (b.separates h.mem ht l (by norm_num)).2.1]

abbrev safe := H^3 * slow 207.85

lemma near (v : Speed) (hr : ‖(b.shape t).r‖ ≤ safe)
    (hy : ‖(b.shape t).η - b.anchor‖ ≤ safe) :
    Near v b.anchor η r := by
  have n : ‖η - b.anchor‖ ≤ safe := by
    rw [← sub_add_sub_cancel η (b.shape t).η b.anchor]
    trop [hy, h.eta]
  cases v <;> unfold Near ε radius <;> trop [hr, n, h.height]

abbrev far := H^2 * slow 207.9

lemma far_sep (ht : far < ‖b.T t - b.T (hand 0)‖) {u} (hu : b.Air v u) :
    far < ‖z - u‖ := by
  have l : ‖u - b.T (hand 0)‖ ≤ length := hu.length
  rw [← sub_add_sub_cancel z (b.T t) u, ← sub_add_sub_cancel (b.T t) (b.T (hand 0)) u]
  rw [norm_sub_rev] at l
  trop [ht, l, h.clock]

/-- In late times we're in the near regime. In early times (unless
deep), we're near if the clock is within the `far` radius, and
otherwise clock separated; even if the pole is near the real line,
it's far enough from the program. -/
lemma regimes (hf : b.OnAir v f) :
    Near v b.anchor η r ∨ Remote v f b.anchor z η r := by
  rcases le_total (hand (-12)) t with lt | lt
  · have g := b.late ⟨lt, h.mem.2⟩
    exact .inl (h.near v (g.mr.trans (by tfast)) (g.displacement.trans (by tfast)))
  rcases (b.early ⟨h.mem.1, lt.trans (hand_mono (by norm_num))⟩).cases with deep | g
  · refine .inr ⟨h.off lt hf, fun j hj _ _ => lt_of_lt_of_le ?_ (le_max_right ..)⟩
    trop [deep.2, h.height, (L_size v hj).2]
  rcases le_or_gt ‖b.T t - b.T (hand 0)‖ far with small | large
  · exact .inl (h.near v (by trop [g.2.2, small]) (by trop [g.2.2, g.1, small]))
  · refine .inr ⟨h.off lt hf, fun j hj u hu => ?_⟩
    rw [← sub_add_sub_cancel η (b.shape t).η b.anchor]
    trop [h.far_sep large (hf _ hu), (L_size v hj).1, h.eta, g.1, h.height]

lemma range (hf : b.OnAir v f) : Range v f b.anchor z η r where
  time := by trop [h.clock, b.cap h.mem]
  anchor := (b.late hand0_wide).eta.trans_lt (by tfast)
  pos := h.pos
  base := h.base
  here := h.here hf
  cases := h.regimes hf

end View

open scoped Topology

lemma View.eventually {b : Pod} {z η r : 𝓡} (h : b.View t z η r) :
    ∀ᶠ x : 𝓡 × 𝓡 × 𝓡 in 𝓝 (z, η, r), b.View t x.1 x.2.1 x.2.2 := by
  filter_upwards [Metric.ball_mem_nhds _ (show 0 < (cost 800.6)⁻¹ by tfast),
    (isOpen_lt continuous_const continuous_snd.snd).mem_nhds (show 0 < r from h.pos)]
    with x hx hp
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx
  simp only [dist_eq_norm] at hx
  have eq : ‖x.2.2‖ = ‖r‖ := by trop [hx.2.2, h.base]
  refine ⟨h.mem, ?_, ?_, eq.trans h.height, hp, h.base.trans_eq eq.symm⟩
  · rw [← sub_add_sub_cancel x.1 z]; trop [hx.1, h.clock]
  · rw [← sub_add_sub_cancel x.2.1 η]; trop [hx.2.1, h.eta]

lemma view (s) : letI := b.blade; let A := b.scene s b.k
    ∀ {D x}, A.Axis D → A.Close x → ∀ u, t ∈ RibbonResponse.tape →
      b.View t ((RibbonResponse.pump x.1).n u t) (x.2.n u t) ((height D x).n u t) := by
  let := b.blade
  intro A D x hd hx u ht
  have q : A.ε ≤ (cost 800.6)⁻¹ := by
    change Place.quiet s ≤ _
    cases s <;> tfast
  have base : (cost 800.2)⁻¹ ≤ (Place.costAxis^2)⁻¹ := by tfast
  exact ⟨ht, (hx.clock u ht).trans q, (hx.e u _ ht).trans q, hx.rnorm hd u ht,
    hx.rpos hd u t ht, base.trans (hx.rlo hd u ht)⟩

/-- At every quiet history the moment conditions are satisfied on
a neighborhood of the evaluation points, as needed for the RL
response identity. -/
lemma tuned (s) {F : Speed → Seqn} (hf : ∀ v, Ink v (F v)) (ha : ∀ v, b.OnAir v (F v)) :
    letI := b.blade; let A := b.scene s b.k
    ∀ {D x}, A.Axis D → A.Close x →
      TunedAt (coeff F b.anchor) (fun z => F .low z + F .high z) D x := by
  let := b.blade
  intro A D x hd hx u t ht M
  filter_upwards [(b.view s hd hx u ht).eventually] with x hv
  exact chord hf (fun v => hv.range (ha v)) M

/-! ### Weak-slot eligibility -/

/-- Eligibility threshold for a key. -/
def Accepts (d : 𝓡) (i : Button) :=
  speed i = .high → b.T (hand d) ≤ sample b.anchor i

omit [Separated p] in
/-- Threshold 5 automatic for nonzero weight. -/
lemma accepts {F : Speed → Seqn} (hf : ∀ v, b.OnAir v (F v)) {i}
    (hi : coeff F b.anchor i ≠ 0) : b.Accepts 5 i := by
  intro high
  by_contra! early
  have off z (hz : z ≤ sample b.anchor i) : F (speed i) z = 0 := not_ne_iff.mp fun ne =>
    early.not_ge (((hf _ _ ne).high high).trans hz)
  apply hi
  rw [coeff, echoes, Quad.echo_eq, off _ le_rfl, mul_zero]
  intro h hh
  exact off _ (sub_le_self _ (mul_nonneg (cpowN_pos _).le (le_trans (by norm_num) hh.1)))

/-- Threshold 3 suffices for weak-slot eligibility. We must bound
the rate LQ by distance in pitch coordinate to the pole. At low speed (or
when deep) pay with just the height. At high speed there's also
clock separation across two ticks, enough to pay even outside the deep case. -/
lemma low {i} (ha : b.Accepts 3 i) (a : 𝓡) :
    (Triple.mk b.k (keyL i) (keyL i * keyZ i) a).Low b.c b.x := by
  intro t ht
  let l := keyL i
  let u := sample b.anchor i
  let g := b.shape t
  let y := g.η - b.anchor
  have hh := h_mem i
  have nz : l ≠ 0 := keyL_ne i
  have size : ‖l‖ ≤ swift 1.058 := (L_size _ hh).2
  have pitch : g.η + l * b.T t - l * keyZ i = y + l * (b.T t - u) := by
    unfold y u sample l
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ nz]
    abel
  change ‖l * g.Q‖ ≤ slow 207.4 * max ‖g.r‖ ‖g.η + l * b.T t - l * keyZ i‖
  rw [pitch]
  have one := tick_dwell (z := 1) (by norm_num) (by norm_num)
  have ht' : t ∈ b.c.tape := ⟨ht.1, ht.2.trans (dwell_wide one).2⟩
  have q : ‖g.Q‖ = ‖g.r‖ * ‖g.D‖ := by
    have dn : g.D ≠ 0 := (b.stage.tri_valid b.k b.hx ht').shape_pos.2.ne'
    rw [Shape.r, ← norm_mul, div_mul_cancel₀ _ dn]
  have early : Earlier g y (b.T t - b.T (hand 0)) :=
    b.early ⟨ht.1, ht.2.trans one.2⟩
  cases v : speed i with
  | low =>
    have sl : ‖l‖ ≤ H * slow 207.5 := by
      unfold l
      rw [keyL_eq, v]
      unfold L ε
      trop [Quad.norm_sample_eq hh]
    trop [q, sl, early.depth]
  | high =>
    rcases early.cases with deep | small
    · trop [deep.1, q, size]
    have three := tick_dwell (z := 3) (by norm_num) (by norm_num)
    obtain ⟨-, sep, ord⟩ := b.separates ht' ht.2 (show _ ≤ u from ha v) (by norm_num)
    rw [norm_sub_rev u] at sep ord
    have Q : ‖g.Q‖ ≤ slow 207.9 * ‖b.T t - u‖ := by
      refine small.2.1.trans ?_
      rw [← sub_add_sub_cancel (b.T t) (b.T (hand 3)) (b.T (hand 0))]
      trop [ord, sep, (b.late (dwell_wide three)).clock]
    trop [small.1, Q]

end Pod
end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
