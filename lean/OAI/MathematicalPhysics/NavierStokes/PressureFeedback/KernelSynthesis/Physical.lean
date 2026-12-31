module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Place
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearTransfer.Pivot
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriGram

/-!
# Physical scripts

Install a place as the scene for the pivot and response calculus.
There are two flag changes: `swap` between inclined flags for
composing channels, then `undo` to return home just
before hearing. The two flags need not agree.

First synchronize the twelve shear updates with a machine play.
Thus the response of "pivot then listen" after playing is the
physical reading after the script (`play_read`). Composing
channels then gives the transfer.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped RibbonResponse OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.KernelSynthesis
open Analysis.AsymptoticField Set PlaneKinematics ShearTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise PressureLaw.Quick

variable [Scale] [p : Params]

namespace Physical
open Place ShearTransfer.Scene

/-! ## Flags -/

/-- Work at a fixed place, installing its blade. -/
class Focus where
  here : Place

export Focus (here)

def undo (k : Fin 2) := (inclination k).inv

lemma undo_det (k) : (undo k).det = 1 :=
  ((inclination k).inv_det).trans (det_incl k)

def swap (k j : Fin 2) := (undo k).compose (inclination j)

lemma swap_rotate {z : Shot} (hz : z.1.Pos) (k j) :
    rotate (swap k j) (rotate (inclination k) z) = rotate (inclination j) z := by
  rw [swap, rotate_compose (undo_det k) (hz.rotate (det_incl k)),
    undo, unrotate (det_incl k) hz]

variable [Separated p] [Focus]

@[reducible] scoped instance : RibbonResponse.Blade := here.blade

abbrev left (k) := here.scene false k
abbrev right (j) := here.scene true j

/-- Home (= untilted) scene with oracle radius. -/
def home : Scene :=
  { left 0 with
    ε := Oracle.radius
    hε := by tfast
    small := by tfast }

lemma home_ref : home.g = here.c.shape here.x :=
  funext (fun _ => congrArg GramTriple.shape (Lift.incline_zero _))

lemma hears_home {l} (hl : here.Hears l) : l.OK RibbonResponse.tape home.g home.ε := by
  rw [home_ref]
  exact hl

omit [Separated p] in
lemma valid {t} (ht : t ∈ here.c.tape) : (here.c.axes (t, here.x)).Valid :=
  here.stage.valid _ ⟨ht, here.hx⟩

omit [Separated p] in
lemma pos {t} (ht : t ∈ here.c.tape) : (here.c.shape here.x t).Pos :=
  (valid ht).shape_pos

lemma scene_rotate (s k) {t} (ht : t ∈ RibbonResponse.tape) :
    (here.scene s k).g t = (inclination k).rotate (here.c.shape here.x t) :=
  (valid ht).rotate_shape _

omit [Focus] in
lemma inclination_norm (k) : ‖inclination k‖ ≤ 1 := by
  fin_cases k <;> simp [inclination, Prod.norm_def]
  all_goals tfast

lemma homeward (j) : (right j).Transition home (undo j) where
  det := undo_det j
  ref t ht := by
    rw [home_ref, scene_rotate true j ht]
    exact Flag.inv_rotate (det_incl j) (pos ht)
  size := by
    refine le_trans ?_ (right j).hH
    unfold undo Flag.inv Flag.x Flag.y
    trop [inclination_norm j]
  budget := rfl
  error := by tfast

lemma across (k j) : (left k).Transition (right j) (swap k j) where
  det := by rw [swap, Flag.compose_det, undo_det, det_incl, one_mul]
  ref t ht := by
    rw [scene_rotate false k ht, scene_rotate true j ht]
    exact congrArg Prod.fst (swap_rotate (z := (_, 0)) (pos ht) k j)
  size := by
    refine le_trans ?_ (left k).hH
    unfold swap undo Flag.compose Flag.inv Flag.mul Flag.x Flag.y
    trop [inclination_norm k, inclination_norm j]
  budget := rfl
  error := by tfast

variable {k j : Fin 2} {D : RibbonResponse.Ribbon} {x : Phase}

/-! ## Choosing both sides' shots -/

abbrev Tests := Bool → 𝓡 → AsymptoticMatrix3

def leadIn (u : Tests) (s : Bool) (t : 𝓡) : Shot :=
  (here.c.shape here.x t, here.c.dshape here.x (u s) t)

def double (u v : 𝓡 → AsymptoticMatrix3) : Tests := fun b => cond b v u

def Input (k : Fin 2) (u : Tests) (D : RibbonResponse.Ribbon) (x : Phase) :=
  ∀ s, ∀ t ∈ RibbonResponse.tape, shot D x s t = rotate (inclination k) (leadIn u s t)

lemma entry {a b u v} (hu : Probe here.c a u) (hv : Probe here.c b v) (k) :
    ∃ D x, Input k (double u v) D x := by
  have a := (here.ni 0).fst.fst
  have n : NearlyInternalOn
    (here.c.shape here.x) RibbonResponse.tape := by rw [← home_ref]; exact home.ni
  have p (s) : NearlyInternalOn (leadIn (double u v) s) RibbonResponse.tape :=
    n.prod (GramTriple.dshape_ni (fun _ ht => valid ht) a (by cases s; exact hu.ni; exact hv.ni))
  exact shot_exists (fun s =>
    Shot.ni_rotate (p s) (fun _ ht => pos ht) (det_incl k))

variable {u : Tests}

abbrev handoff (k j) := turn (left k) (swap k j)

lemma Input.setup (sy : Input k u D x) : (left k).Ref x ∧ (left k).Axis D :=
  ref_axis (fun s t ht => by rw [sy s t ht, scene_rotate false k ht]; rfl)

/-! ## Executing the script -/

section

-- Block-major script index (so stepping within-block is definitional).
def line (n : Fin 4) (i : Fin 3) : Fin 12 :=
  ⟨n * 3 + (i : ℕ), by omega⟩

omit [Separated p] [Focus] in
lemma line_word (r : Script) (n i) :
    r.word (line n i) = (r n).word i := by
  have h : ∀ n i, @Fin.divNat 4 3 (line n i) = n ∧ @Fin.modNat 4 3 (line n i) = i := by decide
  rw [Script.word, (h n i).1, (h n i).2]

/-- Actual shots after a prefix of the script. -/
def film (r : Script) (u : Tests) (s : Bool) (i : Fin 13) (t : 𝓡) : Shot :=
  (Shear.playFrom r.word here.c.launch (here.c.shape here.x) i t,
    Shear.dplayFrom r.word here.c.launch (here.c.tip s) (here.c.shape here.x)
      (here.c.dshape here.x (u s)) i t)

omit [Separated p] in
lemma roll (r u s i) :
    Update s (r.word i).flag (r.word i).amp
      (film r u s i.castSucc) (film r u s i.succ) := by
  intro t
  rw [film, Shear.playFrom_succ, Shear.dplayFrom_succ]
  rfl

/-- Invariant after each triple, and upon pivoting. -/
structure Running (r : Script) (u : Tests) (D : RibbonResponse.Ribbon) (b : Bool) (k : Fin 2)
    (i : Fin 13) (x : Phase) : Prop where
  axis : (here.scene b k).Axis D
  close : (here.scene b k).Close x
  projects (s : Bool) : Projects s (inclination k) D x (film r u s i)

variable {r : Script} {b : Bool}

lemma begin (sy : Input k u D x) (r) : Running r u D false k 0 x :=
  ⟨sy.setup.2, sy.setup.1.close, fun s =>
    ⟨fun _ ht => pos ht, fun _ ht => (sy s _ ht).symm⟩⟩

lemma Running.next [Machine] (fit : ShearTransfer.Ready (here.scene b k)) (i : Step)
    (n) (e : r n = triple k i)
    (h : Running r u D b k (line n 0).castSucc x) :
    Running r u D b k (line n 2).succ (action D i x) := by
  have q := fit.quiet h.axis h.close i
  refine ⟨h.axis, q.close, fun s => ?_⟩
  have step := fun l => roll r u s (line n l)
  simp only [line_word, e] at step
  exact q.triple (det_incl k) (step 0) (step 1) (step 2) (h.projects s)

lemma Running.swap {n} (h : Running r u D false k n x) (j) :
    Running r u D true j n (pivot D (Physical.swap k j) x) := by
  have tr := across k j
  refine ⟨tr.axis h.axis, tr.maps h.axis h.close,
    fun s => ⟨(h.projects s).pos, fun t ht => ?_⟩⟩
  rw [tr.pivot_eq h.axis h.close s ht, ← (h.projects s).sync t ht,
    swap_rotate ((h.projects s).pos t ht)]

variable [Machine]

def play (k j : Fin 2) (D : RibbonResponse.Ribbon) :=
  chain (pairAct D) (fun i => pairAct D i ∘ pivot D (swap k j))

lemma executes (hl : ShearTransfer.Ready (left k)) (hr : ShearTransfer.Ready (right j))
    (sy : Input k u D x) (i : FourSteps) :
    Running (script k j i) u D true j (Fin.last 12) (play k j D i x) :=
  let h := begin sy (script k j i)
  let h := (h.next hl i.1.1 0 rfl).next hl i.1.2 1 rfl
  ((h.swap j).next hr i.2.1 2 rfl).next hr i.2.2 3 rfl

end

/-! ## Pivot then listen -/

variable {l r : Hearing}

abbrev back (j) := turn (right j) (undo j)

lemma near_ref : Hearing.Near RibbonResponse.tape
    (here.c.shape here.x) Oracle.radius (here.c.shape here.x) :=
  home_ref ▸ home.near

lemma ni_back {v : Film} (hv : NearlyInternalOn v RibbonResponse.tape)
    (j) : NearlyInternalOn (back j v) RibbonResponse.tape :=
  Transition.ni_turn (undo_det j) hv

lemma monitor_def (l j v) : here.monitor j l v = l home.g (back j v) := by
  rw [home_ref]; rfl

lemma meter (hl : here.Hears l) (j) : Meter (here.monitor j l) := by
  intro v w y hv hw a eq
  rw [add_comm]
  refine Eq.trans ?_ (hl.linear (ni_back hv j) (ni_back hw j) a)
  refine hl.congr near_ref (fun _ _ => rfl) (fun t ht => ?_)
  rw [eq ht, add_comm w, Pi.add_apply, Pi.smul_apply]
  exact Flag.drotate_linear (undo_det j) ((right j).pos t ht) ..

/-- Pivot from sensor to actuator flag without changing the reading. -/
lemma monitor_congr (hl : here.Hears l) (k j) :
    here.monitor k l = here.monitor j l ∘ handoff k j := by
  funext v
  refine hl.congr near_ref (fun _ _ => rfl) (fun t ht => ?_)
  have pk := (left k).pos t ht
  change (undo k).drotate ((left k).g t) (v t) =
    (inclination j).inv.drotate ((right j).g t) ((swap k j).drotate ((left k).g t) (v t))
  rw [← (across k j).ref t ht, swap,
    Flag.compose_drotate (undo_det k) pk, Flag.compose_rotate (undo_det k) pk,
    Flag.inv_drotate (det_incl j) (pk.rotate (undo_det k))]

/-- Pivot from the actuator flag, then listen. -/
def out (j : Fin 2) (l : Hearing) (D : RibbonResponse.Ribbon) (s : Bool) :=
  answer l D s ∘ pivot D (undo j)

lemma responds (hl : here.Hears l) (hd : (right j).Axis D) (s : Bool) :
    Responds (right j).room (out j l D s) :=
  (homeward j).pre hd (responds_answer (hears_home hl) ((homeward j).axis hd) s)

lemma out_ref (hl : here.Hears l) (hd : (right j).Axis D) (s : Bool) (hx : (right j).Ref x) :
    out j l D s x = here.monitor j l (testVar D x s) := by
  rw [monitor_def]
  refine ((hears_home hl).congr home.near ?_ ?_).symm
  · exact fun _ ht => congrArg Prod.fst ((homeward j).pivot_ref hd hx s ht).symm
  · exact fun _ ht => congrArg Prod.snd ((homeward j).pivot_ref hd hx s ht).symm

/-! ## Identifying the transcript -/

lemma pick_eval {s : Bool} {f} {a b} {v w} (hw : Probe here.c b w)
    (pp : Passive s a (pick (here.scene s k) s f))
    (eq : EqOn v (fun t =>
      (rotate (inclination k) (leadIn (fun _ => w) s t)).2) RibbonResponse.tape) :
    pick (here.scene s k) s f v = here.c.pick k here.x s f w :=
  (pp (w := fun t => (here.c.tri k (t, here.x)).dshape (w t))
    (fun _ ht _ => (eq ht).trans ((valid ht).rotate_dshape (hw.trace _ ht) _).symm)).trans
    (by cases s <;> rfl)

variable [Machine] (hl : ShearTransfer.Ready (left k)) (hr : ShearTransfer.Ready (right j))
include hl hr

/-- For each index the script ends in earshot, and the reading equals
the response to the play. -/
lemma play_read (sy : Input k u D x) (i : FourSteps) (s) {L}
    (hL : here.Hears L) :
    here.read L s (u s) (script k j i) = out j L D s (play k j D i x) := by
  let y := pivot D (undo j) (play k j D i x)
  have p := executes hl hr sy i
  have tr := homeward j
  have eq : EqOn (shot D y s)
    (film (script k j i) u s (Fin.last _)) RibbonResponse.tape := fun t ht => by
    rw [tr.pivot_eq p.axis p.close s ht, ← (p.projects s).sync t ht]
    exact unrotate (det_incl j) ((p.projects s).pos t ht)
  have n := Close.track (tr.maps p.axis p.close) (tr.axis p.axis) s
  symm
  exact (hears_home hL).congr n
    (fun _ ht => congrArg Prod.fst (eq ht)) (fun _ ht => congrArg Prod.snd (eq ht))

variable {a b : 𝓡} {f g : Seqn} {v w : StepPair → 𝓡}

/-- Channel composition: use sensor pair in frame k, pivot into
frame j, use actuator pair. On splitting responses the tensor of
weights replaces both readings by pickups. With sensor pair
bypassed, also handles just the actuator response. -/
theorem transcript (L : here.Hears l) (R : here.Hears r)
    (ab : a ≤ b) (off : Passive false b (l (here.c.shape here.x)))
    (sensor : Channel (left k) false a (here.monitor k l) f v)
    (actor : Channel (right j) true b (here.monitor j r) g w) :
    here.Transcript l r k j f g v w := by
  intro _ u hu _ u' hu'
  obtain ⟨D, x, sy⟩ := entry hu hu' k
  dsimp only
  have lEq i : here.read l false u (script k j i) = _ := play_read hl hr sy i false L
  have rEq i : here.read r true u' (script k j i) = _ := play_read hl hr sy i true R
  simp_rw [lEq, rEq]
  -- Also express the RHS in the same coordinates.
  have aPick := pick_eval hu sensor.passive (v := testVar D x false)
    (fun t ht => congrArg Prod.snd (sy _ _ ht))
  obtain ⟨hx, hd⟩ := sy.setup
  have bPick := pick_eval hu' actor.passive (v := handoff k j (testVar D x true))
    (fun t ht => congrArg Prod.snd (show
      rotate (swap k j) ((left k).g t, testVar D x true t) = _ by
        rw [← hx.eq hd true ht]
        change rotate _ (shot D x true t) = _
        rw [sy _ _ ht, swap_rotate (pos ht)]
        rfl))
  rw [← aPick, ← bPick]

  -- Transfer.
  have tr := across k j
  have hd' := tr.axis hd
  have resp := responds R hd' true
  have stage1 := hl.acts2 hd
  have stage2 := tr.pre_act hd (hr.acts2 hd')
  constructor
  · have passive : Passive false b (here.monitor j l) :=
      fun _ _ e => off (fun _ ht n => congrArg _ (e _ ht n))
    have s : Split (right j) false (here.monitor j l) (here.monitor j r) D
        (fun y => out j l D false y * out j r D true y) :=
      ⟨(responds L hd' false).mul resp,
        fun hy => congrArg₂ _ (out_ref L hd' false hy) (out_ref R hd' true hy)⟩
    -- First replace advanced reading, then retarded.
    obtain ⟨hw, h⟩ := actor.sends passive hd' s.swap
    -- The advanced pickup listens late enough to be unaffected by this next step.
    have p : Passive true a (pick (right j) true g ∘ handoff k j) :=
      fun _ _ e => actor.passive (fun _ ht n => congrArg _ (e _ ht (ab.trans n)))
    rw [monitor_congr L k j] at sensor
    obtain ⟨hv, z⟩ := sensor.sends p hd (tr.split hd passive actor.passive h.swap)
    exact (stage1.pull_tensor stage2 hv hw s.good hx.close).trans (z.eq hx)
  · have passive : Passive false b (fun _ => 1) := fun _ _ _ => rfl
    obtain ⟨hw, h⟩ := actor.sends passive hd'
      ⟨resp, fun hy => (out_ref R hd' true hy).trans (mul_one _).symm⟩
    -- Finally bypass the sensor pair (at play level, it's just another weighted sum).
    have z := tr.split hd actor.passive passive h
    have id := hl.holds2 hd
    exact (stage1.pull_tensor stage2 id.varies hw resp hx.close).trans
      ((id.eq z.good hx.close).trans ((z.eq hx).trans (mul_one _)))

end Physical
end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
