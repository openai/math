module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.Projection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PassWired
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ModelSense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Shine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonColors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.DriverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Msg
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ModelRuntime
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI

/-!
# Launching the melody

Compiler part VII. Construct the input to the wire run
(`Reel.light`) from quartic gate data. See Cn.

For a tuple of incoming scalar channels, feed transverse polynomials
through the quartet driver. We have to do two polynomial substitutions:
re-express the transverse coordinates in terms of spacetime variables;
then express spacetime in terms of four label coordinates for the moment
integrals. At each step our scale improves, giving easy estimates.

Here we assemble the actual compiler: wire `record` with inputs
made from clean data at a single emitting event. We integrate the
tuning and principal calculation (`Spec.Shine`) with our leading
coefficient result from `Model.Test`. Main outputs are the
`Cabinet` itself, `CabinetOK`, and `CabinetSense` for dark wires.
There will remain the executability proof (how to calculate its
coefficients with high accuracy), and the agreement with physical
operations via gate and lens estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF

set_option autoImplicit false

@[expose] public section
noncomputable section
section
open scoped FilterAll Ultra.UPar

open Ultra Cal Param Code Stab EAlg Split
open scoped FastInstances

/-! ## Extracting time powers and tags

The patch variables fed into a tagged polynomial will be

* time tuple `U/T` (with the slightly-wide scale `T`);
* envelope derivatives, with carriers, at these four times.
  Equivalently signed voice times the appropriate powers of i.

Reindex the coefficients by strikes; absorb the powers of i in them.
-/

def counts (b : Multiset (Fin 4)) : Counts := fun i => b.count i

open Setup (signed)

def rotateTags (j : Counts) := ∏ i, signed i (Complex.I ^ j i)

/-- Compute time-power coefficient by an explicit linear formula. -/
def pickTag (d : ℕ) (p : Tagged.P (Fin 4)) (b : Multiset (Fin 4)) (j : Counts) : ℂ :=
  (∑ t ∈ Taylor.through (Fin 4) d,
    Taylor.dual d b t • p (Taylor.node t) (Tagged.basis j)) * (Taylor.fact b : ℂ)⁻¹

/-- Coefficients to use at strike indices. -/
def peg (cap : ℕ) (p : Tagged.P (Fin 4)) (z : Strike) : ℂ :=
  ∑ b ∈ Taylor.through (Fin 4) (cap-1),
    if counts b = z.1 then pickTag (cap-1) p b z.2 * rotateTags z.2 else 0

def bright (s : Setup) (W : ℝ) (U : V 4) : Tagged.Tags :=
  fun i j => signed i (Complex.I^j * voice s W i j (U i))

section
variable {p : Tagged.P (Fin 4)} {cap : ℕ} (hp : Tagged.Shape (cap-1) Finset.univ p)
include hp

lemma pickTag_eq (b j) : pickTag (cap-1) p b j = Tagged.coeff p b j := by
  rw [Tagged.coeff, (hp.poly _).coeff_eq_sum]; rfl

lemma peg_zero : peg cap p 0 = p 0 (Tagged.basis 0) := by
  rw [peg, Finset.sum_eq_single_of_mem 0 (by simp)]
  · have e : counts 0 = 0 := by ext; simp [counts]
    simp [e, pickTag_eq hp, rotateTags, Tagged.coeff]
  · intro b _ hb
    exact ite_eq_right fun e => hb (Multiset.ext.mpr fun i => by simpa [counts] using congrFun e i)

lemma peg_sum (hc : 0 < cap) (s : Setup) (T W : ℝ) (U : V 4) :
    (∑ z ∈ strikeBox cap, peg cap p z * pluck s T W z U) =
      p (T⁻¹ • U) (bright s W U) := by
  simp only [strikeBox, Finset.sum_product]
  rw [Finset.sum_comm, (hp.mono (Nat.sub_le cap 1)).expand_tags]
  simp only [Tagged.box, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [peg, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, (hp.poly (Tagged.basis j)).eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_ite_eq_of_mem]
  · rw [pickTag_eq hp, Tagged.coeff, pluck_eq, Complex.real_smul]
    simp [Taylor.mon, Taylor.powMon_eq_prod, rotateTags, counts, bright, Finset.prod_mul_distrib,
      div_eq_inv_mul]
    ac_rfl
  simp only [Fintype.mem_piFinset, Finset.mem_range]
  exact fun i => lt_of_le_of_lt ((b.count_le_card i).trans (Taylor.mem_through.mp hb)) (by omega)

end

lemma mon_zero (x : Mono) : Taylor.powMon x 0 = if x = 0 then 1 else 0 := by
  induction x using Multiset.induction_on <;> simp

namespace Key

open Quad

section Leaf
/-- Discard the writing-only variables. -/
def spaceVars (z : V 4) : Vars → ℝ
  | .x i => z i
  | _ => 0

/-- Side coordinates on arms are just selected spatial coordinates
after centering. -/
def Axial [Bench] [Colors] : Hy ((Hb.Arm → Fin 2 → Fin 3) → Prop) :=
  fun o => ∀ s a i x,
    (Colors.face s (.arm a) i).side (sp (Colors.face s (.arm a) i).center + x) =
      fun j => x (o a j)

def axes [Bench] [Colors] : Hy (Hb.Arm → Fin 2 → Fin 3) :=
  Classical.epsilon Axial

variable [Built] [Device] [UIdx] (k : Key)

def hIn := k.frame.hIn
def spread := k.hIn ^ (1.5*σ0)

/-- Factors from changing Fourier normalizations and gate amplitudes. -/
def gain := (k.hIn/k.h)^(4*Param.a+2) * (2*Real.pi)^3

/-- Switch to reader normalization of the emitter. -/
def tuned (m : Fld) := (k.h/k.hIn) • m

variable [Bench] [Stock] [Colors] [Annual]

def paper := Colors.hinge (ticket (cal.label k.i)) k.w.src k.i

def brush (i : Fin 4) (z : V 4) : V 3 :=
  tx (z 0) fun j => sp z (axes (.into ⟨k.w.src, i⟩) j)

def shadeAt (i : Fin 4) (v : Vars → ℝ) : V 3 :=
  (k.hIn^σ0)⁻¹ • k.brush i (k.spread • fun j => v (.x j))

def leaf (b : Input) (i : Fin 4) : Cell :=
  fun j v t =>
    if (b i).1 = j then mon (b i).2 (k.shadeAt i v) * t i 0 else 0

def inside (u : V 4) : Vars → ℝ :=
  spaceVars (k.spread⁻¹ • Taylor.cut order k.paper.offset (k.T • u))

/-- Gain and jacobian multiplied by the required spatial moment. -/
def back (x : Mono) (u : V 4) : ℝ :=
  k.gain * Taylor.cut order k.paper.jac (k.T • u) *
    Taylor.powMon x (Paths.transverse (Taylor.cut order k.paper.patch (k.T • u)))

variable [Driver] (m : Fld) (b : Input)

def spark : Cell :=
  drive k.w.src k.i k.hIn 0 (k.tuned m) (k.leaf b)

def lyric (x : Mono) (j : SymIx) : Tagged.P (Fin 4) :=
  fun u t => k.back x u • k.spark m b j (k.inside u) t

/-- Reel gate coefficient. -/
def light (x : Mono) (z : Strike) : Ten ℂ :=
  fun j => peg strikeCap (k.lyric m b x j) z

end Leaf

section Degrees
open Taylor (IsPoly)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d n : ℕ}

lemma poly_tx {x : (ι → ℝ) → ℝ} {f : (ι → ℝ) → V n} (hx : IsPoly d x) (hf : IsPoly d f) :
    IsPoly d (fun y => tx (x y) (f y)) :=
  .pi (Fin.cases hx fun i => hf.apply i)

lemma poly_sp {f : (ι → ℝ) → V (n+1)} (hf : IsPoly d f) :
    IsPoly d (fun y => sp (f y)) :=
  .pi (fun i => hf.apply i.succ)

lemma poly_vars {x : (ι → ℝ) → V 4} (hx : IsPoly d x) :
    IsPoly d (fun y => spaceVars (x y)) := by
  apply IsPoly.pi
  intro i; cases i
  · exact hx.apply _
  all_goals exact .zero

lemma scaled_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι → ℝ) → E) (d : ℕ) (c : ℝ) :
    IsPoly d (fun y => Taylor.cut d f (c • y)) :=
  (Taylor.isPoly_cut.comp (IsPoly.id.const_smul c)).mono (by simp)

variable [Built] [Device] [UIdx] [Bench] [Stock] [Colors] [Annual] (k : Key)

omit [Stock] [Annual] in
lemma shade_poly (i) : IsPoly 1 (k.shadeAt i) := by
  have p : IsPoly 1 (fun v : Vars → ℝ => k.spread • fun j => v (.x j)) :=
    (IsPoly.pi fun _ => .proj _).const_smul _
  exact (poly_tx (p.apply 0) (.pi fun _ => (poly_sp p).apply _)).const_smul _

lemma inside_poly : IsPoly order k.inside :=
  poly_vars ((scaled_cut ..).const_smul _)

lemma back_poly (x) : IsPoly (order + x.card * order) (k.back x) := by
  have p := scaled_cut k.paper.patch order k.T
  exact ((scaled_cut ..).const_smul _).mul ((IsPoly.powMon x).comp
    (poly_tx (p.apply _) (poly_sp (poly_sp p))))

omit [Stock] [Annual] in
lemma leaf_zero (b i) :
    (k.leaf b i).eval 0 (Tagged.basis 0) = Shine.key (b i) := by
  have h : k.shadeAt i 0 = 0 := by
    rw [shadeAt, show (fun j => (0 : Vars → ℝ) (.x j)) = 0 from rfl, smul_zero,
      show k.brush i 0 = tx 0 0 from rfl, tx_zero_zero, smul_zero]
  funext j
  by_cases e : (b i).2 = 0 <;>
    simp [Cell.eval, leaf, h, Tagged.basis, mon, mon_zero, Shine.key, e, Pi.single_apply, eq_comm]

omit [Stock] [Annual] in
lemma leaf_shape (b i j) :
    Tagged.Shape ((b i).2.card * 1 + 1) {i} (k.leaf b i j) := by
  unfold leaf
  by_cases e : (b i).1 = j
  · simp only [e, ↓reduceIte]
    rw [← Finset.empty_union {i}]
    refine (Tagged.Shape.of_poly ?_).mul (.tag ..) (by simp)
    exact ((IsPoly.powMon _).comp (k.shade_poly i)).clm Complex.ofRealCLM
  · simp only [ite_eq_right e]
    exact .zero

lemma lyric_shape [Driver] {m b j} (hs : Tagged.Shape d Finset.univ (k.spark m b j)) (x) :
    Tagged.Shape (order + x.card * order + max d (d*order)) Finset.univ (k.lyric m b x j) := by
  unfold lyric; simp only [Complex.real_smul]
  have z := Tagged.Shape.of_poly ((k.back_poly x).clm Complex.ofRealCLM)
  rw [← Finset.empty_union Finset.univ]
  exact z.mul (hs.comp k.inside_poly) (by simp)

end Degrees
end Key

/-! ## Taylor on marked patches -/

open Ultra.Budget (level)

/-- Regular centered function on a halo. -/
def Fine {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (V n → E)) :=
  ∀ ⦃x : Hy (V n)⦄, ‖x‖ ≺[level YY] 1 → JetAt (level YY) (J-1) 1 f x

section Fine
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : Hy (V n → E)} {x : Hy (V n)}

lemma fine (hf : OnPatch YY 0 (JetAt (level YY) J 1 f)) : Fine f :=
  fun _ hx => (hf.halo (by simpa only [sub_zero])).of_le (.of_forall (Nat.sub_le ..))

variable [Scale] [Fact Scale.Ok]

/-- We can work at least as wide as the Journey's gate aperture. -/
@[upar_def] def nearσ : Hy ℝ := 0.4 * σ0

omit [NormedSpace ℝ E] in
lemma halo {x : Hy E} (hx : Cost nearσ x) : ‖x‖ ≺[level YY] 1 :=
  fun e => hx.strict (.const one_pos) (by upar) (by upar) (.const _) (e.mono level_le_sub)

lemma Fine.eval (hf : Fine f) (hx : Cost nearσ x) : Cost 0 (f x) :=
  .of_one ((hf (halo hx)).val.mono level_le_sub)

variable {a : Hy ℝ}

lemma Fine.rest (hf : Fine f) (hx : Cost a x) (ha : Ev (nearσ ≤ a))
    {k : Hy ℕ} (hk : Ev (k+1 ≤ J-1)) (sk : Std YY k) :
    Cost (a*((k+1 : ℕ):ℝ)) (f x - Taylor.cut k f x) := by
  apply Cost.of_bound
  have b := Feas.cut_bound (b := sub) (x := x) (f := f) (n := k) (R := 1) (by
    intro t h
    have z : Cost 0 t := (Cost.const (1:ℝ)).of_le (h.mono fun h => by simpa [abs_of_nonneg h.1] using h.2)
    have p := hf (halo (z.smul_left (hx.mono ha)))
    exact ⟨(p.of_le hk).cd, (p.iter hk).mono level_le_sub⟩)
  simp only [one_mul] at b
  exact b.trans (hx.norm.pow (sk.map Nat.succ)).real

lemma Fine.displace (hf : Fine f) (hx : Cost a x) (ha : Ev (nearσ ≤ a)) :
    Cost a (f x - f 0) := by
  simpa using hf.rest hx ha (k := 0) (by upar) (.const _)

lemma Fine.error (hf : Fine f) (hx : Cost nearσ x) :
    Cost (200*A) (f x - Taylor.cut order f x) :=
  (hf.rest hx (.of_forall le_rfl) (by upar) std_order).mono (by upar)

lemma Fine.cut (hf : Fine f) (hx : Cost nearσ x) :
    Cost 0 (Taylor.cut order f x) :=
  (hf.eval hx).of_diff ((hf.error hx).symm.mono (by upar))

lemma Fine.cut_d (hf : Fine f) (hz : Ev (f 0 = 0)) (hx : Cost a x) (ha : Ev (nearσ ≤ a))
    (h : Ev (a ≤ 200*A)) : Cost a (Taylor.cut order f x) :=
  ((Cost.of_zero hz).of_diff (hf.displace hx ha)).of_diff ((hf.error (hx.mono ha)).symm.mono h)

omit [Fact Scale.Ok] in
lemma tx_cost {t : Hy ℝ} (ht : Cost a t) (hx : Cost a x) : Cost a (tx t x) :=
  vec (Fin.cases ht fun i => coord hx i)

omit [Fact Scale.Ok] in
lemma sp_cost {y : Hy (V (n+1))} (hy : Cost a y) : Cost a (sp y) :=
  vec fun i => coord hy i.succ

omit [Fact Scale.Ok] in
lemma transverse_cost {y : Hy (V 4)} (hy : Cost a y) : Cost a (Paths.transverse y) :=
  tx_cost (coord hy 0) (sp_cost (sp_cost hy))

end Fine

namespace Key

lemma axes_ok [Bench] [Colors] [Stock] [Built] [Device] [Program] [ColorsOK] :
    Ev (Axial axes) := by
  obtain ⟨o, e⟩ := ColorsOK.axes
  exact e.mono fun h => Classical.epsilon_spec (show ∃ o, Axial o from ⟨o, h⟩)

variable [Device] [Annual] [UIdx]

def rc (k : Key) := actual (cal.label k.i)
omit [Device] [Annual] in
def out (k : Key) := k.w.src.nextY k.y

end Key

section License
open scoped Ultra.Grow

variable [Device] [Built] [Schedule] [Program] [Annual] [Scale]

/-- A key in use. -/
structure Licensed (k : Hy Key) : Prop extends Gearing k where
  send : Send k.w k.i k.y
  emitter : Ev (k.w.src ∈ circuit.emitters)
  bank : Ev (k.w.src.bank = Calendar.bank k.y)
  outBank : Ev (k.w.src.outBank = Calendar.bank k.out)
  inside : Trial.On k.rc k.y
  outside : Trial.On k.rc k.out

lemma license [DeviceOK] [BuiltOK] [WireOK] [WriterMap] [ScheduleOK] [AnnualOK]
    {k : Hy Key} (h : Send k.w k.i k.y) : Licensed k := by
  have alive : AliveCycle k.i := h.emits.alive
  have act : Ev (cal.active k.out k.i) := (h.emits.powered (by simp; ugrow [])).right
  exact ⟨gearing (h.mem.mono fun v => layout.mem_paths.mpr v) h.emits.year,
    h, h.emits.mem, h.emits.bank, h.emits.outBank, alive.on h.emits.active, alive.on act⟩

namespace Licensed

variable {k : Hy Key} (l : Licensed k)
include l

lemma alive : AliveCycle k.i := l.send.emits.alive

lemma gate : Ev (k.w.src ∈ circuit.gates) :=
  l.emitter.mono fun h => (Finset.mem_filter.mp h).1

lemma wave : Ev (gateH k.w.src k.i = k.hIn) :=
  filter_all _ => (congrArg _ ¡l.bank).trans ¡l.inside.wave

lemma target : Ev (k.rc.wave k.w.src.outBank = k.h) :=
  filter_all _ => (congrArg _ ¡l.outBank).trans ¡l.outside.wave

open Quad

lemma run : Run k.w.src k.i k.hIn 0 :=
  ⟨l.gate, l.alive, l.input.pos, by simpa [Key.hIn] using l.input.same, (Cost.zero.bound)⟩

variable [Bench] [Stock] [Colors] [ColorsOK]

lemma logic : Hinge.Logic k.paper :=
  ((ColorsOK.good l.inside.live.tiny).at_cycle _).logic l.emitter

lemma offset : Fine k.paper.offset := fine l.logic.offset
lemma patch : Fine k.paper.patch := fine l.logic.patch
lemma jac : Fine k.paper.jac :=
  fun _ hx => l.logic.jac.halo (by simpa only [sub_zero])

lemma gamma : Ev (Shine.gamma k.rc k.w.src = k.gain * k.paper.jac 0) := by
  have wi : Ev (k.rc.wave k.w.src.bank = k.hIn) := l.wave
  have e := ColorsOK.hinge_echo (ticket (cal.label k.i)) k.w.src k.i
  filter_upwards [wi, l.target, e] with _ wi wo e
  rw [Key.paper, e, Hinge.jac_echo, Shine.gamma, wi, wo]
  rfl

lemma inside_zero : Ev (k.inside 0 = 0) := by
  filter_upwards [l.logic.offset_zero] with _ e
  simp [Key.inside, e]
  ext i; cases i <;> rfl

lemma back_zero : Ev (∀ x, k.back x 0 = if x = 0 then Shine.gamma k.rc k.w.src else 0) := by
  filter_upwards [l.logic.patch_zero, l.gamma] with _ e g
  intro x
  simp [Key.back, e, Paths.transverse, g, mon_zero]

end Licensed
end License

/-! ## On-stage costs -/

namespace Gearing
variable [Device] [Built] [Scale] [Fact Scale.Ok]
variable {k : Hy Key} (g : Gearing k)
include g

lemma spread : ExactCost (1.5*σ0) k.spread :=
  raised g.input (by upar)

lemma gain : Cost 0 k.gain :=
  (((g.input.div g.h).rpow (by upar)).cost.mono (by upar)).mul_left (Cost.const _)

lemma tune : Cost 0 (k.h/k.hIn) :=
  (g.h.div g.input).cost.mono (by upar)

lemma tuned {m : Hy Fld} {a : Hy ℝ} (h : ReadCost a m) : ReadCost a (k.tuned m) :=
  h.smul_unit g.tune.real_one

lemma tuned_arc {f : Hy (ℝ → Fld)} (h : ReadArc f) :
    ReadArc (fun t => k.tuned (f t)) :=
  ⟨APoly.smul (APoly.const _) h.1, fun t ht => g.tuned (h.2 t ht)⟩

variable [Bench] [Colors]
open Quad

lemma shadeAt (i) {v : Hy (Vars → ℝ)} (hv : Cost 0 v) : Cost 0 (k.shadeAt i v) := by
  have s : Cost (1.5*σ0) (k.spread • fun j => v (.x j)) :=
    g.spread.cost.smul_right (vec fun j => coord hv _)
  have r : ExactCost σ0 (k.hIn^σ0) := raised g.input (by upar)
  exact (r.inv.cost.smul (tx_cost (coord s 0) (vec fun j => coord (sp_cost s) _))).mono (by upar)

lemma leaf {b : Hy Input} (hb : Ev (b ∈ inputs)) (i : Fin 4) :
    Cell.Quality {i} 0 (k.leaf b i) := by
  intro j
  have sb := std_inputs.of_mem_fs hb
  refine ⟨⟨order * 1 + 1, by unfold driverLvl; upar, hb.mono (fun e =>
    (k.leaf_shape b i j).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _
      ((mem_channels _).mp ((mem_inputs _).mp e i))) _))⟩, ?_⟩
  intro v t hv ht
  apply Cost.bound
  by_cases e : Ev ((b i).1 = j)
  · exact ((mon_cost (by ustd [sb]) (g.shadeAt i (Cost.of_one hv))).mul_left
      (Cost.of_one (ht i 0 (.const _)))).of_eq (e.mono fun z => ite_eq_left z)
  exact Cost.of_zero ((ev_not.mpr e).mono fun z => ite_eq_right z)

end Gearing

open Quad
section
variable [Scale] [Fact Scale.Ok]

omit [Fact Scale.Ok] in
lemma vars_cost {u : Hy (V 4)} {a : Hy ℝ} (hu : Cost a u) : Cost a (Key.spaceVars u) := by
  apply vec
  intro i; cases i
  · exact coord hu _
  all_goals exact Cost.zero

omit [Fact Scale.Ok] in
lemma pow_cost {x : Hy Mono} (sx : Std YY x) {u : Hy (V 3)} (hu : Cost 0 u) :
    Cost 0 (Taylor.powMon x u) :=
  (mon_cost sx hu).of_norm_eq (.of_forall (Complex.norm_real _).symm)

omit [Fact Scale.Ok] in
lemma eval_unit {c : Hy Cell} (hc : Cell.Quality Finset.univ 0 c)
    {v : Hy (Vars → ℝ)} (hv : Cost 0 v) {t : Hy Tagged.Tags} (ht : UnitTags t) :
    Cost 0 (c.eval v t) :=
  vec fun j => .of_bound ((hc j).2 hv.bound_one ht)

omit [Fact Scale.Ok] in
lemma unit_basis (b : Hy Counts) : UnitTags (Tagged.basis b) :=
  fun _ _ _ => Cost.bound_one ((Cost.const (1:ℝ)).of_le (.of_forall (by
    intro; simp only [Tagged.basis]; split <;> simp)))

namespace Licensed
variable [Device] [Built] [Schedule] [Program] [Annual] [Bench] [Stock] [Colors]
variable {k : Hy Key} (l : Licensed k)
include l

lemma inner [ColorsOK] {u : Hy (V 4)} (hu : Cost 0 u) : Cost 0 (k.inside u) :=
  vars_cost ((l.spread.inv.cost.smul
    (l.offset.cut_d l.logic.offset_zero (l.T.cost.smul_right hu) (by upar) (by upar))).mono
      (by upar))

lemma back [ColorsOK] {u : Hy (V 4)} (hu : Cost 0 u) {x : Hy Mono} (sx : Std YY x) :
    Cost 0 (k.back x u) := by
  have t := (l.T.cost.smul_right hu).mono (b := nearσ) (by upar)
  exact (l.gain.mul_left (l.jac.cut t)).mul_left (pow_cost sx (transverse_cost (l.patch.cut t)))

variable [Scope] [Driver] [DriverOK]
variable {m : Hy Fld} (hm : ReadCost 0 m) {b : Hy Input} (hb : Ev (b ∈ inputs))
include hm hb

lemma spark : Cell.Quality Finset.univ 0 (k.spark m b) := by
  simpa only [Key.spark, Finset.sum_const_zero] using
    (DriverOK.result l.run).quality (l.tuned hm) (.const _) (l.leaf hb)

lemma sheet {x : Hy Mono} (hx : Ev (x ∈ k.plan.xs)) (j : SymIx) :
    Ev (Tagged.Shape (strikeCap-1) Finset.univ (k.lyric m b x j)) := by
  obtain ⟨d, sd, e⟩ := (l.spark hm hb j).1
  have deg : Ev (order + order * order + max d (d * order) ≤ strikeCap-1) := by
    have ss : Std driverLvl (order + order * order + max d (d * order)) := by
      ustd [sd, show Std driverLvl order from by unfold driverLvl; upar]
    exact (ss.lt_giant (l := 1243) (by decide)).mono Nat.le_pred_of_lt
  filter_upwards [e, deg, hx] with _ h hd hx
  exact (k.lyric_shape h x).mono ((Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (k.mem_xs.mp hx)) _) _).trans hd)

omit hm in
lemma light_poly (x : Hy Mono) (z : Hy Strike) (j : Hy SymIx) :
    ReadPoly (fun m => k.light m b x z j) := by
  intro m h
  have e : APoly (fun t => k.spark (m t) b) :=
    (DriverOK.result l.run).arc (l.tuned_arc h) (APoly.const _) (fun _ _ i j => (l.leaf hb i j).1)
  unfold Key.light peg
  refine APoly.sum fun s _ => ?_
  by_cases d : Ev (counts s = z.1)
  case neg => exact (APoly.const 0).congr fun _ _ => (ev_not.mpr d).mono fun w => (ite_eq_right w).symm
  refine APoly.congr (f := fun t => pickTag (strikeCap - 1) (k.lyric (m t) b x j)
    s z.2 * rotateTags z.2) ?_ fun _ _ => d.mono fun w => (ite_eq_left w).symm
  unfold pickTag Key.lyric
  refine ((APoly.sum ?_).mul (APoly.const _)).mul (APoly.const _)
  exact fun u _ => (APoly.const _).smul ((APoly.const _).smul (((e.apply j).apply _).apply _))

variable [ColorsOK]

lemma light {x : Hy Mono} (hx : Ev (x ∈ k.plan.xs)) {z : Hy Strike} (sz : Std YY z)
    (j : SymIx) : Cost 0 (k.light m b x z j) := by
  have sc : Std YY (strikeCap-1) := by upar
  have st := sc.map (Taylor.through (Fin 4))
  apply Cost.sum st
  intro t ht
  have sb := st.of_mem_fs ht
  by_cases e : Ev (counts t = z.1)
  case neg => exact Cost.of_zero ((ev_not.mpr e).mono fun ne => ite_eq_right ne)
  refine Cost.of_eq ?_ (e.mono fun h => ite_eq_left h)
  refine Cost.mul_left (Cost.mul_left (Cost.sum st ?_) (Cost.std (by ustd [sb])))
    (Cost.std (by ustd [sz]))
  intro u hu
  have su := st.of_mem_fs hu
  have v := Cost.std (su.map Taylor.node)
  have s := coord (eval_unit (l.spark hm hb) (l.inner v) (unit_basis z.2)) j
  exact (Cost.std (by ustd [sc, sb, su])).smul_left ((l.back v (l.xs hx)).smul_left s)

lemma light_first {x : Hy Mono} (hx : Ev (x ∈ k.plan.xs)) (j : SymIx) :
    Cost (0.8*ι) (k.light m b x 0 j - (if x = 0 then Shine.first k.rc k.w.src b else 0) j) := by
  have e : Cost (0.8*ι) ((k.spark m b).eval 0 (Tagged.basis 0) -
      kick (ticket (cal.label k.i)) k.w.src (fun i => (k.leaf b i).eval 0 (Tagged.basis 0))) :=
    (Cost.of_bound ((DriverOK.result l.run).leading (l.tuned hm)
      (.const _) (l.leaf hb) 0 _ ((Cost.zero (a := 0)).bound_one) (unit_basis 0))).mono (by
        simp only [Finset.sum_const_zero]; upar)
  refine ((l.back Cost.zero (l.xs hx)).smul_left (coord e j)).of_eq ?_
  filter_upwards [l.sheet hm hb hx j, l.inside_zero, l.back_zero] with _ hp h g
  rw [Key.light, peg_zero hp, Key.lyric, h, g, Pi.sub_apply, smul_sub]
  simp only [Key.leaf_zero]
  split
  · simp only [Shine.first, Pi.smul_apply, Complex.coe_smul]; rfl
  · simp

end Licensed

end

/-! ## Recording a wire

Here is the actual compiler `record`; it installs
as a Cabinet. It uses clean passage and quartet data, from the
single ticket at emission. Frame years are known at this stage;
later, to verify executability we only have to compute on enabled
senders.
-/

lemma coil_eq (N T W g x b o i j) :
    coil N T W g x b o i j = (T : ℂ)^o.1 * (W : ℂ)^o.2 *
      (Split.coeff N 1 x b o.1 o.2 * g (key x b o.1 o.2) i j) := by
  simp [coil, Split.coeff, ite_mul]

lemma coil_size [Built] {k : Hy Key} {x b : Hy Mono} {o : Hy Orders}
    (hx : Ev (x ∈ k.plan.xs)) (hb : Ev (b ∈ k.plan.xs)) (ho : Ev (o ∈ k.plan.coils)) :
    Ev ((key x b o.1 o.2).card ≤ Pass.inkDepth) := by
  have s : Ev (4*order ≤ Pass.inkDepth) := by upar
  filter_upwards [hx, hb, ho, s] with _ t r m s
  have := k.mem_xs.mp t
  have := k.mem_xs.mp r
  have : o ∈ square order := m
  simp [square] at this
  rw [key, Multiset.card_add, Multiset.card_replicate, card_slot]
  omega

abbrev Alt := Fin 2 → Bool

def keyFor (w : Wire) (i : ℤ) (y : ℕ) (a : Alt) : Key := ⟨i, y, ⟨w, a⟩⟩

def restrict [UIdx] (m : Table) : Table :=
  fun c b p => if c ∈ channels ∧ b ∈ inputs ∧ p ∈ powers order then m c b p else 0

open Pass
variable [Built] [Device]

namespace Key

variable [Bench] [Stock] [Colors] [Annual] [Driver] [Ink] [UIdx] (k : Key)

def clean (m : Fld) (b : Input) : Reel where
  light := k.light m b
  tilt := Shine.tilt k.path k.i
  row := Shine.row k.path k.i k.y m

variable [Pulp]

def write (m : Fld) : Table :=
  fun c b => k.issue (k.recipe (k.clean m b)) c

end Key

section Recorder
variable [Bench] [Stock] [Colors] [Annual] [Driver] [Ink] [Pulp]

def record : Hy (Wire → ℤ → ℕ → Fld → Table) :=
  fun w i y m => restrict (∑ a : Alt, (keyFor w i y a).write m)

variable [Schedule]

@[instance_reducible] def makeCabinet : Cabinet where
  instr i w := record w i ((emit w.src i).getD 0)

class Installed [Cabinet] : Prop where
  records [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} :
    Send w i y → Ev (instr i w = record w i y)

theorem installed : letI := makeCabinet; Installed := by
  let := makeCabinet
  constructor
  intro _ w i y h
  change Ev (record w i ((emit w.src i).getD 0) = _)
  exact h.emits.eq.mono fun e => by rw [e]; rfl

end Recorder

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Spec.NF.makeCabinet SmoothBranching.CPU.Spec.NF.installed

section Licensed
variable [Program] [Schedule] [Annual] [Scale]
namespace Licensed
variable {k : Hy Key} (l : Licensed k)
include l

lemma node (n : Hy ℕ) : Ev ((layout.node k.w n).bank = Calendar.bank k.out) :=
  filter_all _ => by
    have c := (¡l.valid).layout_ok
    rw [c.node_bank ¡l.send.mem, ← c.bank ¡l.send.mem, ¡l.outBank]

lemma span {n : Hy ℕ} (hn : Ev (n ≤ k.last)) : InkSlot k.rc (layout.span k.path n) := by
  refine ⟨?_, l.outside.live, ?_⟩
  · filter_upwards [l.valid, hn] with _ v h
    exact v.layout_ok.span_ok v.paths (k.len ▸ Nat.lt_succ_of_le h)
  · filter_upwards [l.outside.Q, l.node n] with _ q e
    change k.rc.Q ((layout.span k.path n).node layout.toCircuit).bank = 0
    rw [Circuit.span_node, e, q]

lemma link {n : Hy ℕ} (hn : Ev (n < k.last)) : Ev (layout.link k.path n ∈ layout.links) :=
  filter_all _ => (¡l.valid).valid_link ¡hn

lemma clear : Ev (∀ n ∈ k.train, Shine.tilt k.path k.i n = 0) := by
  filter_upwards [l.valid, l.outside.live.links] with _ v h
  intro n m
  obtain ⟨j, e⟩ := Key.Valid.train_mask m
  by_contra ne
  have t := (h _ (v.valid_link ((v.train_bounds m).2.trans v.mark_lt))).role ne
  rw [e] at t
  exact t

end Licensed

variable [Fact Scale.Ok] [Bench] [Stock] [Scope] [Colors] [ColorsOK]
variable [Driver] [DriverOK] [Ink] [InkOK]

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise in
lemma Licensed.loaded [Shapes] [Pilot] [Paint] [Pulp] [ShineOK]
    {k : Hy Key} (l : Licensed k) {m : Hy Fld} (hm : ReadCost 0 m)
    {b : Hy Input} (hb : Ev (b ∈ inputs)) :
    Loaded k (k.clean m b) where
  toGearing := l.toGearing
  tilt hn := l.outside.live.tilt (l.link hn)
  clear := l.clear
  fee e := .of_bound (ShineOK.darkMass (p := k.path) l.send e)
  row {n s} hn hs i j :=
    (Cost.of_one ((l.span hn).unit _ _ ((hs.and (by upar)).mono fun e => e.1.trans e.2) m hm)).of_norm_le
      (.of_forall (Matrix.norm_entry_le_entrywise_sup_norm _))
  gate hx hs i := l.light hm hb hx (l.strikes hs) i

/-! ## Polynomial dependence on the reader -/

open Pattern

variable [Pulp]

omit [ColorsOK]
lemma Licensed.test {k : Hy Key} (l : Licensed k) {b : Hy Input} (hb : Ev (b ∈ inputs))
    {m : Hy (ℝ → Fld)} (hm : ReadArc m) (v : Hy ℝ) :
    Test (fun f : Hy Probe => APoly (fun t => f (k.recipe (k.clean (m t) b)) v)) k.plan k.last where
  congr h e := h.congr (fun _ _ => e.mono fun z => congrFun (congrFun z _) _)
  neg h := h.neg
  sum _ h := by
    simp only [Finset.sum_apply]
    exact APoly.sum (fun i hi => h i (hi.mono Finset.mem_range.mp))
  prod s h := by
    simp only [Finset.prod_apply]
    exact APoly.prod (by simpa) (fun i hi => h i (hi.mono Finset.mem_range.mp))
  arg := APoly.const _
  weight _ a := by cases a <;> exact APoly.const _
  gate _ _ i := l.light_poly hb _ _ i m hm
  coil {n _ _ _} hn hx hy ho i j := by
    simp only [Key.recipe, Key.clean, coil_eq]
    have r := (l.span hn).poly (Shine.roundAt k.w k.i k.y n) _ (coil_size hx hy ho) m hm
    exact (APoly.const _).mul ((APoly.const _).mul ((r.apply i).apply j))
  layer _ _ _ _ _ _ _ := by
    simp only [Pattern.layer, Key.recipe, Key.film, Key.raw, Key.clean]
    exact APoly.const _

lemma Licensed.write_poly {k : Hy Key} (l : Licensed k)
    {c : Hy Chan} (hc : Ev (c ∈ channels)) {b : Hy Input} (hb : Ev (b ∈ inputs))
    {p : Hy Powers} (hp : Std YY p) :
    ReadPoly (fun m => k.write m c b p) := by
  intro m hm
  have s := l.state (n := k.last) (.of_forall le_rfl) (x := c.2)
    (hc.mono fun h => k.mem_xs.mpr ((mem_channels _).mp h)) c.1
  unfold Key.write Key.issue
  refine (APoly.const _).smul ((APoly.const _).smul ?_)
  exact (APoly.pi (fun v => s.value (l.test hb hm v) hp false)).prodMk
    (APoly.pi (fun v => s.value (l.test hb hm v) hp true))

end Licensed

/-! ## Tuning heard on the full wire -/

variable [Annual] [Bench] [Stock] [Colors] [Driver] [Ink] [Pulp]

section Tune
variable [UIdx]

def Key.lead [Scope] (k : Key) (m : Fld) (b : Input) :=
  k.response (k.clean m b) (Shine.first k.rc k.w.src b)

set_option backward.isDefEq.respectTransparency.types false in
lemma chain (k : Key) (m : Fld) (b : Input) :
    k.chain (k.clean m b) = Shine.step k.path k.i k.y m := by
  have e : k.joint (k.clean m b) = Shine.joint k.path k.i k.y m := by
    simp only [Key.joint, Key.firstMoment, Key.clean, Shine.joint, Key.mark, Key.dark]
    split <;> rfl
  funext n
  simp only [Key.chain, e]
  rfl

lemma hear [Scope] (w i y m b) :
    ∑ a, (keyFor w i y a).lead m b = Shine.response w i y m b := by
  have h (f x n) : Pattern.push f x n = Shine.feed f x n := by
    induction n <;> simp [Pattern.push, Shine.feed, *]
  simp only [Key.lead, Key.response, chain, h]
  rfl

end Tune

variable [Schedule] [Cabinet] [Installed]

lemma recorded [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ}
    (s : Send w i y) {c : Hy Chan} (hc : Ev (c ∈ channels))
    {b : Hy Input} (hb : Ev (b ∈ inputs)) {p : Hy Powers} (hp : Ev (p ∈ powers order))
    (m : Hy Fld) :
    Ev (instr i w m c b p = ∑ a, (keyFor w i y a).write m c b p) := by
  filter_upwards [Installed.records s, hc, hb, hp] with _ e c b p
  rw [e, record, restrict, ite_eq_left ⟨c, b, p⟩]
  simp only [Finset.sum_apply]

variable [Program] [WriterMap] [Scope]
variable [DeviceOK] [BuiltOK] [WireOK] [ScheduleOK] [AnnualOK] [DriverOK] [InkOK]

lemma poly [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} (s : Send w i y) :
    ReadPoly (instr i w) := by
  intro m hm
  have : Fact Scale.Ok := ⟨s.emits.alive.ok⟩
  refine APoly.pi fun c => APoly.pi fun b => APoly.pi fun p => ?_
  by_cases h : Ev (c ∈ channels ∧ b ∈ inputs ∧ p ∈ powers order)
  · exact (APoly.sum (s := Finset.univ)
      (f := fun a t => (keyFor w i y a).write (m t) c b p) (fun a _ =>
      (license (k := keyFor w i y a) s).write_poly h.left h.right.left
        (std_powers.of_mem_fs h.right.right) m hm)).congr fun t _ =>
          (recorded s h.left h.right.left h.right.right (m t)).mono Eq.symm
  exact (APoly.const 0).congr (fun _ _ => filter_all _ => by
    dsimp only
    rw [¡(Installed.records s)]
    exact (ite_eq_right ¡(ev_not.mpr h)).symm)

variable [ColorsOK] [Paint] [Pilot] [Shapes] [ShineOK] [PulpOK] [SpecTheory]

lemma charged [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} (s : Send w i y)
    {m : Hy Fld} (hm : ReadCost 0 m) {d : Hy ℝ}
    (fee : ∀ a : Hy Alt, Cost d (keyFor w i y a).tax) :
    TableOK (trainK w.dst) d (instr i w m) := by
  have : Fact Scale.Ok := ⟨s.emits.alive.ok⟩
  intro c hc b hb p hp
  refine Shell.congr ?_ ((recorded s hc hb hp m).mono Eq.symm)
  refine Shell.sum (Cost.const _).real_one fun a _ => ?_
  exact (((license s).loaded hm hb).full hc (std_powers.of_mem_fs hp) (fee a)).mono (by upar)

variable [ShapesOK] [PilotOK]

lemma trimmed [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} (s : Send w i y)
    {m : Hy Fld} (hm : ReadCost 0 m) {d e : Hy ℝ}
    (fee : ∀ a : Hy Alt, Cost d (keyFor w i y a).tax) (he : Ev (e ≤ 0.8*ι+d))
    (z : Hy ℂ)
    (hearOK : ∀ b : Hy Input, Cost e (Shine.response w i y m b - z • Shine.control w i y b)) :
    TableOK (trainK w.dst) e (instr i w m - z • lead i (arrive w i y) w) := by
  have : Fact Scale.Ok := ⟨s.emits.alive.ok⟩
  intro c hc b hb p hp
  have g : Shell (trainK w.dst) e (∑ a, ((keyFor w i y a).write m c b p -
      if c.2 = 0 ∧ p = 0 then (keyFor w i y a).lead m b c.1 • train w.dst else 0)) := by
    refine Shell.sum (Cost.const _).real_one (fun a _ => ?_)
    have l := license (k := keyFor w i y a) s
    exact ((l.loaded hm hb).principal hc (std_powers.of_mem_fs hp)
      (fun hx j => l.light_first hm hb hx j) (fee a)).mono he
  simp only [Finset.sum_sub_distrib] at g
  simp only [Pi.sub_apply, Pi.smul_apply, lead]
  by_cases t : Ev (c.2 = 0 ∧ p = 0)
  swap
  · refine g.congr ?_
    filter_upwards [recorded s hc hb hp m, ev_not.mpr t, PilotOK.tag_supp] with _ eq h v
    simp only [eq, ite_eq_right h, Finset.sum_const_zero]
    split
    · rename_i ep
      have h' : tag (arrive w i y) w.dst c = 0 := by
        by_contra ne; exact h ⟨v _ _ _ ne, ep⟩
      simp [h']
    simp
  have tr := train_shell (t := w.dst) (filter_all _ => (¡BuiltOK.valid).dst ¡s.mem)
  have bnd := tr.smul (coord (hearOK b) c.1).bound
  simp only [zero_add] at bnd
  refine (g.add bnd).congr ?_
  filter_upwards [recorded s hc hb hp m, t] with _ eq t
  simp only [eq, ite_eq_left t, ite_eq_left t.2]
  rw [←Finset.sum_smul, ← hear, Pi.sub_apply, Finset.sum_apply]
  simp only [Shine.control, Pi.smul_apply, tagVec, ←t.1, Prod.mk.eta,
    sub_smul, smul_eq_mul, smul_smul, mul_assoc]
  abel

theorem cabinetOK : CabinetOK where
  poly s := poly s
  unit _ _ _ _ s {_} hm := by
    have : Fact Scale.Ok := ⟨s.emits.alive.ok⟩
    exact charged s hm fun _ => (license s).tax
  dark _ _ _ _ s t {_} hm := by
    have : Fact Scale.Ok := ⟨s.emits.alive.ok⟩
    exact charged s hm fun _ => (license s).taxDark t
  ordinary s t := by
    have : Fact Scale.Ok := ⟨s.emits.alive.ok⟩
    simpa only [one_smul] using
      trimmed s ReadCost.zero (fun _ => (license s).tax) (e := 0.8*ι) (by upar) 1
        (by simp only [one_smul]; exact ShineOK.ordinary s t)

theorem cabinetSense : CabinetSense where
  sense _ _ _ _ s t {_} hm := by
    have : Fact Scale.Ok := ⟨s.emits.alive.ok⟩
    exact trimmed s (hm.mono Fact.out (by upar)) (fun _ => (license s).taxDark t)
      (by upar) (Shine.factor ..) (ShineOK.dark s t hm)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Spec.NF.cabinetOK SmoothBranching.CPU.Spec.NF.cabinetSense

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF
