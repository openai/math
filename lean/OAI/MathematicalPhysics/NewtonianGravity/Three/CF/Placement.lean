module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Prefix
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Inverse

/-!
# Exterior placement by a nominal prefix

§CF. Change of units at the beginning of the lift, validity, evaluation
by the key. Also rules of composition, symmetry and injectivity
for checking mechanical trips.

Then patch a defect at the end of a nominal prefix (`patch_defect`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter Topology Two Final CE

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

open scoped FastCore

section Composition
variable {i : D.Idx} {a b : Arr D.d} {s t u : Prim D.d} {x y : D.Args}

theorem push_mul (hb : LiftOK i b t u (push i a t x)) (ha : LiftOK i a s t x) :
    push i (b * a) u x = push i b u (push i a t x) :=
  Prod.ext rfl (hb.fullLift_mul ha)

theorem push_inv (ha : LiftOK i a s t x) :
    push i a⁻¹ s (push i a t x) = x :=
  Prod.ext rfl ha.fullLift_inv

theorem push_rel (hx : LiftOK i a s t x) (hy : LiftOK i a s t y) (g : D.Symmetry) :
    g.vargs (push i a t x) = push i a t y ↔ g.vargs x = y := by
  have e : push i a t (g.vargs x) = g.vargs (push i a t x) :=
    Prod.ext rfl (hx.fullLift_symmetry g)
  rw [← e]
  exact ⟨fun h => (push_inv (hx.symmetry g)).symm.trans
    ((congrArg (push i a⁻¹ s) h).trans (push_inv hy)), congrArg _⟩

end Composition

section Packing
variable {b : NBScale D}

theorem q_inj (h : b.Pos) {p q} (e : b.inputs p = b.inputs q) : p.q = q.q :=
  mul_left_cancel₀ h.dq.ne' (congrArg Dim.Inputs.lam e)

theorem args_inj (h : b.Pos) {x y : D.NPhase} (hx : b.Good x.1) (hy : b.Good y.1)
    (e : args b x = args b y) : x = y := by
  simp only [args, Prod.mk.injEq] at e
  have r : b.par x.1 = b.par y.1 :=
    Prod.ext (q_inj h e.1) (congrArg Prod.snd e.1 :)
  exact Prod.ext ((hx.pack_base h).symm.trans <| by
    rw [r, e.2.1]; exact hy.pack_base h) e.2.2

theorem args_rel (h : b.Pos) {x y : D.NPhase} (hx : b.Good x.1) (hy : b.Good y.1)
    {g : D.Symmetry} (hg : g.Diag) :
    g.vargs (args b x) = args b y ↔ y = g.nPhase x := by
  have e : args b (g.nPhase x) = g.vargs (args b x) := by
    rw [Dim.Symmetry.nPhase_apply]
    simp only [args, hx.inputs_nb hg, hx.base_nb hg]
    rfl
  rw [← e, eq_comm]
  exact ⟨args_inj h hy (hx.nb g), congrArg _⟩

/-- Actual field. -/
def initial (b : NBScale D) (p : D.NB) : D.Field := (b.inputs p).1

theorem field_zero (b : NBScale D) (p : D.NB) : field b p 0 = initial b p := by
  unfold field
  rw [sub_zero, one_mul]
  rfl

theorem pre_initial (b : NBScale D) (p : D.NB) :
    pre b p (initial b p) = b.inputs p := rfl

end Packing

namespace Rig

variable (I : Rig E k)

def extend (i : Tick.Row D) (m : Arr D.d) :=
  m * I.units i

/-- Nominal prefix placement. -/
def place (i : Tick.Row D) (m : Arr D.d) (x : D.NPhase) :=
  push I.setup.idx (I.extend i m) (I.lab.g i.1) (args (I.nb i) x)

def atKey (i : Tick.Row D) (m : Arr D.d) (x : D.NPhase) :=
  I.key i m x.1.alpha x.2

abbrev atSlot (i : Tick.Row D) (m : Arr D.d) (x : D.NPhase) (t : ℝ) :=
  visit (I.nb i) x.1 t (I.atKey i m x)

/-- Level regularity and propagation validity. -/
structure Ready (i : Tick.Row D) (m : Arr D.d) (x : D.NPhase) : Prop where
  good : (I.nb i).Good x.1
  reg : m.Reg (I.lab.g i.1) (I.lab.g i.1) (I.level i x.1.alpha x.2)
  adv : ((I.nb i).inputs x.1).AdvanceOK I.setup.idx ((I.nb i).base x.1)
    (clock (I.nb i) x.1 (I.atKey i m x))

abbrev Liftable (i : Tick.Row D) (m : Arr D.d) (x : D.NPhase) :=
  LiftOK I.setup.idx (I.extend i m) (I.prim i) (I.lab.g i.1) (args (I.nb i) x)

variable {I} {i : Tick.Row D} {m : Arr D.d} {x y : D.NPhase}

theorem args_loc (hx : (I.nb i).Good x.1) :
    (args (I.nb i) x).loc I.setup.idx = ((I.nb i).raw x.1.alpha, pairsPC _ x.2) :=
  Prod.ext hx.alpha_raw rfl

private theorem change_units (hx : (I.nb i).Good x.1)
    (h : m.Reg (I.lab.g i.1) (I.lab.g i.1) (I.level i x.1.alpha x.2)) :
    let z := (args (I.nb i) x).loc I.setup.idx
    (I.extend i m).Reg (I.prim i) (I.lab.g i.1) z ∧
    readout (I.lab.g i.1) (I.extend i m) z = I.atKey i m x := by
  rw [args_loc hx]
  intro z
  have hh : k.h i.1 ≠ 0 := (grain_pos _ _).ne'
  have hg : (I.lab.g i.1).Good z.1 := h.source
  have hu : (I.units i).Reg (I.prim i) (I.lab.g i.1) z := unit_reg hh hg
  have e : (I.units i).eval z = I.level i x.1.alpha x.2 := unit_eval _ hh z
  rw [← e] at h
  refine ⟨h.mul hu, ?_⟩
  unfold readout extend
  rw [f_mul, Arr.K_mul, h.yaw_mul hu, e]
  have huK := unit_K (I.lab.s i.1) (k.h i.1) z
  have huY := unit_yaw (x := z) (s := I.lab.s i.1) hh
    hg.2.differentiableAt (I.lab.g i.1)
  unfold Rig.units
  rw [huK, huY]
  exact Prod.ext (zero_add _).symm rfl

private theorem clock_eq (hx : (I.nb i).Good x.1)
    (h : m.Reg (I.lab.g i.1) (I.lab.g i.1) (I.level i x.1.alpha x.2)) :
    (I.extend i m).clock (I.lab.g i.1) ((args (I.nb i) x).loc I.setup.idx) =
      clock (I.nb i) x.1 (I.atKey i m x) := by
  rw [← (change_units hx h).2, args_loc hx]
  rfl

theorem ready_of_lift (hx : (I.nb i).Good x.1)
    (hr : m.Reg (I.lab.g i.1) (I.lab.g i.1) (I.level i x.1.alpha x.2))
    (h : I.Liftable i m x) :
    I.Ready i m x :=
  ⟨hx, hr, by rw [← clock_eq hx hr]; exact h.adv⟩

namespace Ready

theorem lift (h : I.Ready i m x) : I.Liftable i m x :=
  ⟨(change_units h.good h.reg).1, by rw [clock_eq h.good h.reg]; exact h.adv⟩

theorem probe_eq (h : I.Ready i m x) :
    probe (I.nb i) x.1 (initial (I.nb i) x.1) (I.atKey i m x) = I.place i m x := by
  unfold place push fullLift
  rw [clock_eq h.good h.reg, ← (change_units h.good h.reg).2]
  rfl

theorem at_zero (h : I.Ready i m x) : I.atSlot i m x 0 = I.place i m x := by
  unfold atSlot visit
  rw [field_zero, h.probe_eq]

theorem loc (h : I.Ready i m x) :
    (I.place i m x).loc I.setup.idx = m.eval (I.level i x.1.alpha x.2) := by
  unfold place push
  rw [h.lift.loc_fullLift, extend, Arr.eval_mul, args_loc h.good]
  exact congrArg m.eval (unit_eval _ (grain_pos _ _).ne' _)

theorem rel (hx : I.Ready i m x) (hy : I.Ready i m y)
    {g : D.Symmetry} (hg : g.Diag) :
    g.vargs (I.place i m x) = I.place i m y ↔ y = g.nPhase x :=
  (push_rel hx.lift hy.lift _).trans (args_rel (I.nb_pos i) hx.good hy.good hg)

theorem mul (h : I.Ready i m x) {a : Arr D.d}
    (ha : LiftOK I.setup.idx a (I.lab.g i.1) (I.lab.g i.1) (I.place i m x)) :
    I.Ready i (a * m) x ∧
      I.place i (a * m) x = push I.setup.idx a (I.lab.g i.1) (I.place i m x) := by
  have e : I.extend i (a * m) = a * I.extend i m := mul_assoc ..
  have hr := ha.reg
  rw [h.loc] at hr
  constructor
  · apply ready_of_lift h.good (hr.mul h.reg)
    unfold Liftable
    rw [e]
    exact ha.mul h.lift
  · unfold place
    rw [e]
    exact push_mul ha h.lift

end Ready
end Rig

variable {I : Rig E k} {ι X : Type}

/-! ## Testing a placement -/

namespace Test

variable [NormedAddCommGroup X] (T : Test I ι X)

theorem tube_eq : T.tube = T.l ×ˢ 𝓝 T.x := near_const _

variable [NormedSpace ℝ X]

/-- Phase arguments in normalized coordinates. -/
structure Input (y : ι → X → D.NPhase) : Prop where
  est : T.Est 1 y
  lands : Lands (fun i => y i T.x) T.l D.phaseDom

-- Common test.
theorem inputs_id (T : Test I ι D.NPhase) (h : T.x ∈ D.phaseDom) :
    T.Input (fun _ x => x) :=
  ⟨est_id T.x, Lands.of_tendsto tendsto_const_nhds h⟩

variable {T}

theorem Based.initial_est {p : ι → X → D.NB} (hp : T.Based p) :
    T.Est (T.w (-0.005)) (fun i x => initial (T.b i) (p i x)) := by
  have := I.strong
  have hz : T.Est (T.w 0.001) (fun _ _ => (0 : ℝ)) :=
    (T.est_const _).mono (by rates T.large)
  simp only [← field_zero]
  exact (hp.field_est hz).mono (by rates T.large)

/-! ## Small advances

Packing after a short advance keeps α unchanged. Thus estimates need
no cost involving inverse fine scales. This works both for nominal
motion and for arbitrarily small defects. -/

variable {p : ι → X → D.NB} {t y : ι → X → ℝ}

theorem Based.actual (hp : T.Based p) :
    T.Ambient (fun i x => (T.b i).inputs (p i x)) (fun i x => (T.b i).base (p i x)) := by
  have ha := hp.ambient hp.initial_est
  simp only [pre_initial] at ha
  exact ha

theorem Based.step {q : ι → ℝ} (hp : T.Based p) (ht : T.Est q t) (hy : T.Est q y)
    (hq : Tendsto q T.l (𝓝 0)) :
    (∀ᶠ z in T.tube, (T.b z.1).AdvanceOK (p z.1 z.2) (t z.1 z.2)) ∧
    T.Est q (fun i x => (T.b i).advance (p i x) (t i x) (y i x) - p i x) := by
  let u i x := (T.b i).inputs (p i x)
  let v i x := (T.b i).base (p i x)
  have ha := hp.actual
  have hw := (Asymptotics.isLittleO_one_iff ℝ).mpr hq
  have ht' : T.Est q (fun i x => (u i x).lam * t i x) :=
    by simpa only [Pi.one_apply, one_mul] using! ha.est.fst.fst.fst.mul ht
  have ok : ∀ᶠ z in T.tube, (T.b z.1).AdvanceOK (p z.1 z.2) (t z.1 z.2) :=
    (hp.good.and (ha.ok ht' hw)).mono fun _ h => ⟨I.nb_pos _, h.1, h.2⟩
  have hd := ha.advance_sub ht' hw hy
  have he := ha.cf_sub (f := fun i x =>
      (u i x, (u i x).advance I.setup.idx (v i x) (t i x) (y i x)))
    (AEst.prodMk (by simp [u]; exact .zero ht.pos) hd) hw
  refine ⟨ok, (((AEst.zero (F := ℝ) ht.pos).prodMk
    ((AEst.zero (F := Alpha) ht.pos).prodMk he.snd)).prodMk hd.snd).congr ?_⟩
  filter_upwards [ok] with z hz
  exact Prod.ext (Prod.ext (sub_self _) (Prod.ext
    (sub_eq_zero.mpr (hz.alpha_advance _))
    (congrArg (fun b => _ - b) (congrArg Prod.snd hz.good.cf_inputs).symm))) rfl

namespace Input
variable {y : ι → X → D.NPhase}

theorem based (h : T.Input y) : T.Based (fun i x => (y i x).1) :=
  ⟨h.est.fst, h.lands.map (fun _ _ => continuousAt_fst) (fun _ h => h.1)⟩

theorem focus (h : T.Input y) :
    T.Focus (fun i x => (y i x).1.alpha) (fun i x => (y i x).2) := by
  have := I.strong
  exact ⟨h.based.alpha, h.est.snd.mono (by rates T.large)⟩

theorem ready (h : T.Input y) {m : ι → Arr D.d}
    (hc : ∀ᶠ i in T.l, I.Controls (T.row i) (m i)) :
    ∀ᶠ z in T.tube, I.Ready (T.row z.1) (m z.1) (y z.1 z.2) := by
  have := I.strong
  have ha := h.based.advance h.based.initial_est
    ((h.focus.slim hc).mono (by rates T.large))
  filter_upwards [T.fst.eventually hc, h.based.good, h.focus.mem, ha] with _ hc hg h ha
  dsimp only at ha
  rw [pre_initial] at ha
  exact ⟨hg, hc.regular _ h, ha⟩

variable {m : ι → Arr D.d} {fwd : Bool} {tag : ι → Lab.Tag E}

theorem query (h : T.Input y) {t : ι → X → ℝ} (ht : T.Est (T.w 0.001) t)
    (hc : ∀ᶠ i in T.l, I.Carries (T.row i) fwd (tag i) (m i)) :
    T.Query fwd tag (fun i x => I.atSlot (T.row i) (m i) (y i x) (t i x)) :=
  h.based.visit_query ht (h.focus.stays hc)

theorem place_query (h : T.Input y)
    (hc : ∀ᶠ i in T.l, I.Carries (T.row i) fwd (tag i) (m i)) :
    T.Query fwd tag (fun i x => I.place (T.row i) (m i) (y i x)) := by
  have := I.strong
  have hq := h.query ((T.est_const 0).mono (by rates T.large)) hc
  have hr := h.ready (hc.mono fun _ h => h.1)
  refine ⟨⟨hq.admits.tends, ?_⟩, hq.env.congr ?_, hq.field.congr ?_, hq.loc.congr ?_⟩
  · obtain ⟨K, hK, hv⟩ := hq.admits.valid
    refine ⟨K, hK, (hr.and hv).mono fun z hz => ?_⟩
    dsimp only [Function.uncurry]
    rw [← hz.1.at_zero]
    exact hz.2
  all_goals filter_upwards [hr] with z hz; rw [hz.at_zero]

end Input
end Test

theorem eventually_ready {l : Filter ι} {row : ι → Tick.Row D}
    (ht : Tendsto row l I.l) {m : ι → Arr D.d}
    (hc : ∀ᶠ i in l, I.Controls (row i) (m i)) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      I.Ready (row z.1) (m z.1) z.2 := by
  refine ADom.eventually_local.mpr fun x hx => ?_
  let T : Test I ι D.NPhase := ⟨l, x, row, ht⟩
  simpa only [Test.tube_eq] using! (T.inputs_id hx).ready hc

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF

/-!
## Bridging defects in a nominal itinerary

§CF. We use the prefixes supplied by the reduced construction
without correcting them in advance. At each step the supplied next prefix
and the extension by the current slot need not agree; the defect is
tiny in all three readouts. We re-pack, using a near-identity patch,
so the placements agree exactly. For quantitative control this uses
one application of `CE.inverse_step` to the next prefix.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter Topology Asymptotics Two Final CE

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

open scoped FastCore

variable {ι X : Type} {I : Rig E k}

-- Reduced coordinate of an exact match.
private def repair {d : ℕ} (a b : Arr d) (x : Loc d) : Loc d :=
  b⁻¹.eval (a.eval x)

namespace Rig
variable (I) (i : Tick.Row D) (a b : Arr D.d)

/-- Size condition on the defect. -/
def Close : Prop :=
  ABound (Tick.radius k i.1)
    (fun x => readout (I.lab.g i.1) b x - readout (I.lab.g i.1) a x)
    (I.origin i) (scaleL i.1 ^ (-k.hi 28000))

private def gap (x : Loc D.d) :=
  I.readKey i a x - I.readKey i b (repair a b x)

private def shift (y : D.NPhase) :=
  I.gap i a b (I.level i y.1.alpha y.2)

private def adj (y : D.NPhase) :=
  clock (I.nb i) y.1 (I.shift i a b y)

private def patch (y : D.NPhase) : D.NPhase :=
  ((I.nb i).advance y.1 (I.adj i a b y) (I.shift i a b y).2.2,
   (pairsPC _).symm ((k.h i.1)⁻¹ • (repair a b (I.level i y.1.alpha y.2)).2))

private theorem patch_sub (y : D.NPhase) :
    (patch I i a b y).2 - y.2 =
      let x := I.level i y.1.alpha y.2
      (pairsPC _).symm ((k.h i.1)⁻¹ • (repair a b x - x).2) := by
  have hh : k.h i.1 ≠ 0 := (grain_pos _ _).ne'
  simp only [patch, level, Prod.snd_sub, smul_sub, map_sub, inv_smul_smul₀ hh,
    LinearIsometryEquiv.symm_apply_apply]

private abbrev Feasible (y : D.NPhase) :=
  (I.nb i).AdvanceOK y.1 (I.adj i a b y)

variable {I i a b}

private theorem place_base {y : D.NPhase} (ha : I.Ready i a y) :
    (I.place i a y).2.1 = ((I.nb i).inputs y.1).advance I.setup.idx ((I.nb i).base y.1)
      (clock (I.nb i) y.1 (I.atKey i a y)) (I.atKey i a y).2.2 := by
  rw [← ha.probe_eq]
  rfl

private theorem match_place {y : D.NPhase} (hf : Feasible I i a b y)
    (ha : I.Ready i a y) (hb : I.Ready i b (patch I i a b y)) :
    I.place i a y = I.place i b (patch I i a b y) := by
  let y' := patch I i a b y
  have e₁ : y'.1.alpha = y.1.alpha := hf.alpha_advance _
  have e₂ : (I.nb i).inputs y'.1 = (I.nb i).inputs y.1 := hf.inputs_advance _
  have e₃ : (I.nb i).base y'.1 = ((I.nb i).inputs y.1).advance I.setup.idx
      ((I.nb i).base y.1) (I.adj i a b y) (I.shift i a b y).2.2 := hf.base_advance _
  have r : I.level i y'.1.alpha y'.2 = repair a b (I.level i y.1.alpha y.2) := by
    rw [e₁]
    refine Prod.ext rfl ?_
    have hh : k.h i.1 ≠ 0 := (grain_pos _ _).ne'
    simp only [y', patch, level, LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hh]
  have keys : I.atKey i a y = I.shift i a b y + I.atKey i b y' := by
    unfold atKey key shift gap
    rw [r, sub_add_cancel]
  have clk : clock (I.nb i) y.1 (I.atKey i a y) =
      I.adj i a b y + clock (I.nb i) y'.1 (I.atKey i b y') := by
    have hj : (I.nb i).j y'.1 = (I.nb i).j y.1 :=
      congrArg (fun t => ((I.nb i).raw t).1) e₁
    rw [keys]
    simp only [adj, clock, hj, Prod.fst_add, Prod.snd_add, mul_add]
    exact add_add_add_comm ..
  change I.Ready i b y' at hb
  change I.place i a y = I.place i b y'
  refine Prod.ext e₂.symm (Prod.ext ?_ ?_)
  · rw [place_base ha, place_base hb, clk, keys, e₂, e₃]
    have h := hb.adv
    rw [e₂, e₃] at h
    exact (hf.valid.advance_add h _ :)
  · have e : (I.place i a y).loc I.setup.idx = (I.place i b y').loc I.setup.idx := by
      rw [ha.loc, hb.loc, r, repair, Arr.eval_eval_inv]
    exact (pairsPC _).injective (congrArg Prod.snd e :)

end Rig

namespace Test

variable (T : Test I ι X)
  {a b : ι → Arr D.d} (hc : ∀ᶠ i in T.l, I.Controls (T.row i) (b i))
  (he : ∀ᶠ i in T.l, I.Close (T.row i) (a i) (b i))

include he

private theorem read_defect :
    T.Lev (T.W (-k.hi 28000)) (fun i x =>
      readout (I.lab.g (T.n i)) (a i) x - readout (I.lab.g (T.n i)) (b i) x) := by
  unfold Rig.Close at he
  simpa only [neg_sub] using! (T.from_bound he).neg

include hc

private theorem repair_defect :
    T.Lev (T.W (-k.hi 27900)) (fun i x => repair (a i) (b i) x - x) := by
  have := I.strong
  have hp : ∀ᶠ z in near T.l T.origin T.range,
      (b z.1).Reg (I.lab.g (T.n z.1)) (I.lab.g (T.n z.1)) z.2 := by
    filter_upwards [tendsto_fst_near.eventually hc, near_ball one_pos] with z hc hz
    rw [one_mul] at hz
    exact hc.regular _ hz
  have hd : T.Lev (T.W (-k.hi 28000)) (fun i x => (a i).eval x - (b i).eval x) := by
    simp only [Arr.eval, Prod.mk_sub_mk, sub_self]
    exact (AEst.zero T.range_pos).prodMk ((T.read_defect he).fst :)
  have h := (inverse_step (x := fun _ x => x) (y := T.origin) (t := fun i => (a i).eval)
    (g := fun i => I.lab.g (T.n i)) (by rates T.large) (by rates T.large)
    hp (T.read_lev hc).mov (AMov.id T.range_pos) hd).1
  exact h.mono (by rates T.large)

private theorem gap_est :
    T.Lev (T.W (-k.hi 27800)) (fun i => I.gap (T.row i) (a i) (b i)) := by
  have := I.strong
  have hs : T.Lev (T.W (-k.hi 27800)) (fun i x =>
      I.readKey (T.row i) (a i) x - I.readKey (T.row i) (b i) x) := by
    simp only [Rig.readKey, add_sub_add_left_eq_sub]
    exact (T.read_defect he).mono (by rates T.large)
  have hz : T.Lev (T.W (-k.hi 27800)) (fun i x =>
      I.readKey (T.row i) (b i) (repair (a i) (b i) x) -
      I.readKey (T.row i) (b i) x) :=
    ((T.readKey_lev hc).mov.comp_sub (a := fun i => repair (a i) (b i))
      (b := fun _ x => x) (x := T.origin)
      (AMov.id T.range_pos) (T.repair_defect hc he) (by rates T.large)).mono (by rates T.large)
  simpa only [sub_sub_sub_cancel_right] using! hs.sub hz

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem small_patch {y : ι → X → D.NPhase} (hy : T.Input y) :
    (∀ᶠ z in T.tube, I.Feasible (T.row z.1) (a z.1) (b z.1) (y z.1 z.2)) ∧
    T.Est (T.W (-k.hi 27700))
      (fun i x => I.patch (T.row i) (a i) (b i) (y i x) - y i x) := by
  have := I.strong
  have hs : T.Est (T.W (-k.hi 27700)) (fun i x => I.shift (T.row i) (a i) (b i) (y i x)) :=
    (hy.focus.comp (T.gap_est hc he)).mono (by rates T.large)
  have ht : T.Est (T.W (-k.hi 27700)) (fun i x => I.adj (T.row i) (a i) (b i) (y i x)) :=
    hs.snd.fst.add ((hy.based.cf_est.fst.fst.mul hs.snd.snd).mono (by rates T.large))
  obtain ⟨hv, hp⟩ := hy.based.step ht hs.snd.snd (by rates T.large)
  have hz : T.Est (T.W (-k.hi 27700))
      (fun i x => (I.patch (T.row i) (a i) (b i) (y i x)).2 - (y i x).2) := by
    simp only [Rig.patch_sub]
    have hd := (hy.focus.comp (T.repair_defect hc he)).snd
    exact ((((est_index (fun i => (k.h (T.n i))⁻¹)).smul hd).clm
      (pairsPC D.d).symm.toContinuousLinearEquiv.toContinuousLinearMap).mono
        (v := T.W (-k.hi 27700)) (by rates T.large) :)
  exact ⟨hv, (hp.prodMk hz :)⟩

end Test

/-- Exact recovery across a defect. The patch costs only a tiny analytic
error in normalized coordinates. -/
theorem patch_defect {row : ι → Tick.Row D} {l : Filter ι}
    (ht : Tendsto row l I.l)
    {a b : ι → Arr D.d}
    (hc : ∀ᶠ i in l, I.Controls (row i) (b i))
    (he : ∀ᶠ i in l, I.Close (row i) (a i) (b i)) :
    ∃ f : LGEnd l D.phaseDom,
      LMap.Near (fun i => scaleL (row i).1 ^ (-k.hi 27700)) f 1 ∧
      ∀ᶠ z in (ADom.local l D.phaseDom).filter,
        I.Ready (row z.1) (a z.1) z.2 →
          I.place (row z.1) (a z.1) z.2 = I.place (row z.1) (b z.1) (f.rep z.1 z.2) := by
  let T (x : D.NPhase) : Test I ι D.NPhase := ⟨l, x, row, ht⟩
  have := I.strong
  have hs (x : D.NPhase) (hx : x ∈ D.phaseDom) :=
    (T x).small_patch hc he ((T x).inputs_id hx)
  have hv : ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      I.Feasible (row z.1) (a z.1) (b z.1) z.2 := by
    refine ADom.eventually_local.mpr fun x hx => ?_
    simpa only [Test.tube_eq] using! (hs x hx).1
  obtain ⟨f, hf, hn⟩ := LMap.exists_near (LMap.one_rep (S := D.phaseDom) (l := l))
    (ψ := fun i => I.patch (row i) (a i) (b i))
    (ε := fun i => scaleL (row i).1 ^ (-k.hi 27700))
    (fun x hx => (hs x hx).2) (by rates (I.large.comp ht))
  refine ⟨f, hn, ?_⟩
  filter_upwards [hv, (hf.into_iff.mp f.into).eventually (eventually_ready ht hc),
    f.rep_ok.eventually hf] with z hv hb eq ha
  rw [eq]
  exact Rig.match_place hv ha hb

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
