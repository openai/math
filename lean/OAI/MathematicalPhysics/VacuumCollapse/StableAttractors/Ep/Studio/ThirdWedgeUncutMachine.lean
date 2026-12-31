module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutEra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Law
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthEngineRegForms
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPrelude

/-!
# Reduced equation, constraint wave and vacuum recovery

For the constraint `Law.C` and reduced equation `Law.F`, bundle:

* estimates and stability on rough fields (continuing `Era`),
* the differential maps rough fields to rough fields,
* on actual variations it really computes the derivative.

This is `Machine`; also gives additivity of the differential (by
testing on panels). We only follow the recipe for the operator once.

Then consider the first-order operators through which the constraint wave
`Law.cF` factors (including FIR terms); show it too respects the estimates,
and trace how to reduce vacuum to vanishing of the constraint within
this calculus of rough fields. See `Court.bianchi` and `Court.vacuum`.

One subtlety is that some representative choices, including that of the
global host, are defined to have the right *germ* -- not to be globally
the same as the expression whose derivative we are taking. We implement
all differentiation at a collection of germs, always including the read
patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

public section
noncomputable section

open ER Function Filter Topology Tone
open scoped Accelerate FastAdditive

/-! ## Speech: certificate of a derivative on an actual plot -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Velocity field: derivative in the first parameter. -/
@[expose] def pulse (g : X 2 → X 4 → E) (x : X 4) := pd (0 : Fin 2) (fun q => g q x) 0

section

/-- A plotted field is `C^(k+1)` and has the given base value and
derivative, as germs. -/
structure Speaks (k : ℕ) (x : X 4) (g : X 2 → X 4 → E) (a b : X 4 → E) : Prop where
  cat : CAt (k + 1) (uncurry g) (0, x)
  base : g 0 =ᶠ[𝓝 x] a
  vel : pulse g =ᶠ[𝓝 x] b

namespace Speaks

variable {k : ℕ} {x : X 4} {g : X 2 → X 4 → E} {a b : X 4 → E}

theorem fixed (h : CAt (k + 1) a x) : Speaks k x (fun _ => a) a 0 where
  cat := CAt.chain (f := Prod.snd) (g := a) (x := (0, x)) h contDiffAt_snd
  base := .rfl
  vel := Eventually.of_forall fun _ => pd_const ..

theorem partialD (h : Speaks (k + 1) x g a b) (i : Fin 4) :
    Speaks k x (fun q => pd i (g q)) (pd i a) (pd i b) where
  cat := h.cat.pd_snd i (by rw [Nat.cast_add, Nat.cast_one])
  base := pd_congr_ev i h.base
  vel := by
    refine EventuallyEq.trans ?_ (pd_congr_ev i h.vel)
    have c := h.cat.lower (l := 2) (by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
      exact le_add_self)
    filter_upwards [continuousAt_const.prodMk_nhds continuousAt_id (c.ev (by decide))] with y hy
    exact pd_interchange _ hy _ _

variable (h : Speaks k x g a b)
include h

theorem lower {l : ℕ} (hl : l ≤ k) : Speaks l x g a b :=
  ⟨h.cat.lower (by gcongr), h.base, h.vel⟩

theorem congr {b' : X 4 → E} (e : b =ᶠ[𝓝 x] b') : Speaks k x g a b' :=
  ⟨h.cat, h.base, h.vel.trans e⟩

theorem localDiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun q => g q y) 0 :=
  Snap.ev_diff (h.cat.lower le_add_self)

theorem add {f : X 2 → X 4 → E} {u v : X 4 → E} (s : Speaks k x f u v) :
    Speaks k x (g+f) (a+u) (b+v) where
  cat := h.cat.add s.cat
  base := h.base.add s.base
  vel := by
    filter_upwards [h.vel, s.vel, h.localDiff, s.localDiff] with y e e' d d'
    exact (pd_add _ d d').trans (congr($e + $e'))

theorem compose {f : E → F} (hf : CAt (k + 1) f (a x)) :
    Speaks k x (fun q y => f (g q y)) (fun y => f (a y)) (fun y => fderiv ℝ f (a y) (b y)) := by
  rw [← h.base.self_of_nhds] at hf
  refine ⟨hf.chain (f := uncurry g) (x := (0, x)) h.cat, ?_, ?_⟩
  · filter_upwards [h.base] with y e; exact congrArg f e
  filter_upwards [h.localDiff, h.base, h.vel,
    h.cat.right.continuousAt ((hf.lower le_add_self).ev (by decide))] with y d e v fy
  rw [← e, ← v]
  exact pd_chain _ fy.diff1 d

theorem clm (L : E →L[ℝ] F) :
    Speaks k x (fun q y => L (g q y)) (fun y => L (a y)) (fun y => L (b y)) := by
  simpa only [ContinuousLinearMap.fderiv] using h.compose (f := L) L.contDiff.contDiffAt

end Speaks

/-- The read patch allows us to pass speech through an FIR reader,
by its exact parameters property. -/
theorem speaks_reader {ι : Type} [Fintype ι] {P : ℝ} {W : Set (X 4)}
    {L : (X 4 → ι → ℝ) → X 4 → F} {x : X 4} {g : X 2 → X 4 → ι → ℝ} {a b : X 4 → ι → ℝ} {k : ℕ}
    (hL : ExactFIR P W L) (r : ReadParam P W L)
    (h : ∀ y ∈ W, Speaks k y g a b) :
    Speaks k x (L ∘ g) (L a) (L b) where
  cat := r.cAt (fun y hy => (h _ hy.1).cat)
  base := hL.germ_congr fun _ hy => (h _ hy.1).base.self_of_nhds
  vel := by
    refine EventuallyEq.trans ?_ (hL.germ_congr fun _ hy => (h _ hy.1).vel.self_of_nhds)
    exact continuousAt_const.prodMk_nhds continuousAt_id
      (r.pds (p := 0) (x := x) (u := g) [(0 : Fin 2)] fun _ hy =>
        (h _ hy.1).cat.lower le_add_self)

end

/-! ## Machines -/

abbrev Block (E : Type) := ℋ (TenF → X 4 → E)

@[expose] def Speech (D : Paper) (k : ℕ) (g : ℋ (X 2 → X 4 → E)) (a b : ℋ (X 4 → E)) : Prop :=
  ∀ ⦃x : ℋ (X 4)⦄, D x → Ev (Speaks k x g a b)

variable [Epoch]

theorem Court.valid {D : Paper} {n : ℕ∞} {p : ℋ TenF} {x : ℋ (X 4)}
    (h : Court D n p) (m : D x) : Ev (∀ᶠ y in 𝓝 x, Temporal (tensor p y)) := by
  evt [h.temp m, (h.bound m).uc.continuous] with t c
  exact c.eventually (temporal_eventually t)

/-- Output order `n+k`, reducing to `n` for zero `k`. -/
@[expose] def level (n : ℕ∞) (k : ℕ) := if k = 0 then n else n + k

omit [Epoch] in
theorem level_eq (n : ℕ∞) (k : ℕ) : level n k = n + k := by
  cases k with
  | zero => simp [level]
  | succ => rfl

/-- Certificate for an operator `A` on metrics, at metric `p`, with
tangent map `U` (inputs and outputs are whole fields). Tracks a second
metric `q` for comparison.

* Ink estimates (`n+2` derivatives in → `n+k` out):
  * `base`: gray, agreeing modulo white for the two metrics.
  * `push`: tangent map respects time-weighted gray & white.
* `plot`: takes a plotted metric (base `p`) to a plot with velocity
  given by applying `U` to the input velocity.

`k` is the remaining differentiability allowance: we start at 2 and
can spend one per spatial derivative (in any spacetime coordinate). -/
structure Machine (D : Paper) (p q : ℋ TenF) (n : ℕ∞) (k : ℕ) (A U : Block E) : Prop where
  base : DuoInk gray D (level n k) 1 (A p) (A q)
  push {c : Tone} {w : ℋ (ℝ → ℝ)} {h : ℋ TenF} :
    K.g.StepEnv w → Ink c D (n+2) w h → Ink c D (level n k) w (U h)
  plot {g : ℋ (X 2 → TenF)} {h : ℋ TenF} :
    Speech D 2 g p h → Speech D k (A ∘ g) (A p) (U h)

namespace Machine
open scoped EvRW

variable {D : Paper} {p q : ℋ TenF} {n : ℕ∞} {k : ℕ} {A U V : Block E}

theorem source (b : Courts D (n + 2) p q) : Machine D p q n 2 id id where
  base := b.pair
  push _ h := h
  plot s := s

theorem fixed {a : ℋ (X 4 → E)} (H : Ink gray D ⊤ 1 a) :
    Machine D p q n k (fun _ => a) 0 where
  base := H.twin.lower le_top
  push _ _ := Ink.zero
  plot _ _ m := by
    evt [H.uc m (k+1) le_top] with h
    exact Speaks.fixed (by simpa using h)

theorem zero : Machine D p q n k (0 : Block E) 0 :=
  fixed Ink.zero

section

variable (r : Machine D p q n k A U)
include r

theorem lower {l : ℕ} (h : l ≤ k) : Machine D p q n l A U where
  base := r.base.lower (by simp only [level_eq]; gcongr)
  push a i := (r.push a i).lower (by simp only [level_eq]; gcongr)
  plot s _ m := (r.plot s m).mono fun t => t.lower h

theorem clm (L : E →L[ℝ] F) :
    Machine D p q n k (fun h y => L (A h y)) (fun h y => L (U h y)) where
  base := r.base.clm L
  push a i := (r.push a i).clm L
  plot s _ m := (r.plot s m).mono fun t => t.clm L

theorem add {B : Block E} (t : Machine D p q n k B V) : Machine D p q n k (A+B) (U+V) where
  base := r.base.add t.base
  push a i := (r.push a i).add (t.push a i)
  plot s _ m := by
    evt [r.plot s m, t.plot s m] with u v
    exact u.add v

theorem sub {B : Block E} (t : Machine D p q n k B V) : Machine D p q n k (A-B) (U-V) := by
  simp only [sub_eq_add_neg]
  exact r.add (t.clm (-ContinuousLinearMap.id ℝ E))

end

theorem pi {ι : Type} [Fintype ι] {B V : Block (ι → E)}
    (h : ∀ i : ι, Machine D p q n k (fun g y => B g y i) (fun g y => V g y i)) :
    Machine D p q n k B V := by
  classical
  have partSum (s : Finset ι) :
      Machine D p q n k (fun g y => ∑ i ∈ s, Pi.single i (B g y i))
        (fun g y => ∑ i ∈ s, Pi.single i (V g y i)) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact zero
    | @insert i _ hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((h i).clm (ContinuousLinearMap.single ℝ (fun _ => E) i)).add ih
  have eqn (f : ι → E) : ∑ i, Pi.single i (f i) = f := by
    funext i
    simp [Pi.single_apply]
  simpa only [eqn] using partSum Finset.univ

theorem part (r : Machine D p q n (k+1) A U) (i : Fin 4) :
    Machine D p q n k (fun g => pd i (A g)) (fun g => pd i (U g)) where
  base := (r.base.grad (by simp [level_eq, add_assoc])).clm (ContinuousLinearMap.proj i)
  push a h := ((r.push a h).grad (by simp [level_eq, add_assoc])).clm (ContinuousLinearMap.proj i)
  plot s _ m := (r.plot s m).mono fun t => t.partialD i

theorem slot {ι : Type} [Fintype ι] {B V : Block (ι → E)}
    (r : Machine D p q n k B V) (i : ι) :
    Machine D p q n k (fun g y => B g y i) (fun g y => V g y i) :=
  r.clm (ContinuousLinearMap.proj i)

theorem reader {ι : Type} [Fintype ι] {B V : Block (ι → ℝ)}
    {L : ℋ ((X 4 → ι → ℝ) → X 4 → F)}
    (r : Machine D p q n k B V) (s : Lab D)
    (h : ER.Reader K Δ readPatch L) :
    Machine D p q n k (L ∘ B) (L ∘ V) where
  base := (r.base.letter s one_step h.toFIR).lower le_top
  push a i := ((r.push a i).letter s a h.toFIR).lower le_top
  plot {g f} i _ _ := by
    have e : Ev (∀ x ∈ readPatch, Speaks k x (B ∘ g) (B p) (V f)) := s.patch_ev (r.plot i)
    evt [h.exact, h.param_exact, e] with a b e
    exact speaks_reader a b e

/-- Act on a machine for the input bundle by a regular function of the
inputs, with given derivative formula. It's enough for the formula to hold
at good jets, because we'll have good jets as germs on `D`. -/
theorem pointwise [FiniteDimensional ℝ F]
    {s : ℋ (TenF → Frozen)} {U : Block (Inp ℝ)} {op : Inp ℝ → F}
    (r : Machine D p q n 0 (fun v => (s v).input v) U)
    (b : Courts D n p q)
    (g : Inp.VReg op) (T : Inp ℝ → Inp ℝ → F)
    (dt : ∀ {j : Inp ℝ}, j.Good → ∀ v, fderiv ℝ op j v = T j v) :
    Machine D p q n 0 (fun v y => op ((s v).input v y))
      (fun v y => T ((s p).input p y) (U v y)) := by
  let A : Block (Inp ℝ) := fun v => (s v).input v
  have safe {x : ℋ (X 4)} (m : D x) : Ev (∀ᶠ y in 𝓝 x, (A p y).Good) := by
    evt [b.lhs.valid m] with t
    filter_upwards [t] with y hy
    exact Inp.good_of_temporal hy
  have eqn (v : ℋ TenF) {x : ℋ (X 4)} (m : D x) :
      Ev ((fun y => fderiv ℝ op (A p y) (U v y)) =ᶠ[𝓝 x]
        (fun y => T (A p y) (U v y))) := by
    evt [safe m] with t
    filter_upwards [t] with y hy; exact dt hy _
  refine ⟨b.eval r.base g, ?_, ?_⟩
  · intro c w h a i
    refine (Ink.eval (b.lhs.eval r.base.lhs g.fderiv) (r.push a i)).congr ?_
    exact fun _ m => (eqn h m).mono fun e => e.symm
  · intro f h t x m
    evt [r.plot t m, safe m, eqn h m] with t b e
    exact (t.compose ((g.cAt b.self_of_nhds).lower le_top)).congr e

theorem dead (e : Ev (A = 0)) (e' : Ev (U = 0)) : Machine D p q n k A U := by
  evrw [e, e']
  exact zero

/-! ### Compiling the equation -/

variable (s : Lab D) (b : Courts D (n+2) p q)

include b in
/-- Bundle all slots of the input. -/
theorem input {φ r : ℋ (TenF → Frozen)}
    (ha : Machine D p q n 1 (fun f => (φ f).a) (fun f => (r f).a))
    (hl : Machine D p q n 0 (fun f => (φ f).lam) (fun f => (r f).lam))
    (hf : Machine D p q n 0 (fun f => (φ f).f) (fun f => (r f).f)) :
    Machine D p q n 0 (fun f => (φ f).input f) (fun f => (r f).input f) := by
  have m := source b
  refine pi ?_
  intro t
  cases t with
  | g i => exact (m.lower (Nat.zero_le _)).slot i
  | p k i => exact ((m.part k).lower (Nat.zero_le _)).slot i
  | q k l i => exact ((m.part l).part k).slot i
  | data d =>
    cases d with
    | a i => exact (ha.lower (Nat.zero_le _)).slot i
    | da k i => exact (ha.part k).slot i
    | lam => exact hl
    | f i => exact hf.slot i

include s

theorem pre_lam :
    Machine D p q n 0 (fun f => (rule.pre f).lam) (fun f => (rule.varPre p f).lam) := by
  apply dead
  · evt [s.off_lam] with t; exact funext t
  · evt [s.off_lam] with t
    funext f y
    simp [Law.varPre, t]

theorem pre_f :
    Machine D p q n 0 (fun f => (rule.pre f).f) (fun f => (rule.varPre p f).f) :=
  dead (by evt [s.off_f] with t; exact funext t) s.cap

include b

theorem pre_a :
    Machine D p q n 1 (fun f => (rule.pre f).a) (fun f => (rule.varPre p f).a) := by
  have read := ((source b).lower (show 1 ≤ 2 by decide)).reader s s.ia
  simpa only [zero_add] using! (fixed s.base_ink).add read

theorem premotion : Machine D p q n 0 (fun f => (rule.pre f).input f)
    (fun f => (rule.varPre p f).input f) :=
  input (φ := rule.pre) (r := rule.varPre p) b (pre_a s b) (pre_lam s) (pre_f s)

/-- Compile `rule.C` (tangent map `rule.linC p`). -/
theorem constraint : Machine D p q n 0 rule.C (rule.linC p) :=
  (premotion s b).pointwise (b.lower le_self_add)
    Inp.vreg_localC (fun j => j.linC j.u) (fun h => Inp.fderiv_localC h.1)

theorem motion : Machine D p q n 0 (fun f => (rule.freeze f).input f)
    (fun f => (rule.varFreeze p f).input f) :=
  input (φ := rule.freeze) (r := rule.varFreeze p) b (pre_a s b) (pre_lam s)
    ((pre_f s).sub ((constraint s b).reader s s.ic))

/-- Compile `rule.F` (tangent map `rule.linF p`). -/
theorem red : Machine D p q n 0 rule.F (rule.linF p) :=
  (motion s b).pointwise (b.lower le_self_add)
    Inp.vreg_localF (fun j => j.linF j.u j.r) Inp.fderiv_localF

end Machine

/-! ## Additivity via affine plots -/

omit [Epoch] in
theorem pulse_joint {x : X 4} {g : X 2 → X 4 → E}
    (h : CAt 1 (uncurry g) (0, x)) : pulse g =ᶠ[𝓝 x] Snap.joint 0 g 0 :=
  (Snap.ev_diff h).mono fun _ a => a.lineDeriv_eq_fderiv.symm

omit [Epoch] in
theorem pulse_panel {V : Type} [AddCommGroup V] [Module ℝ V] {A : V → X 4 → E}
    {p d e : V} {x : X 4}
    (h : CAt 1 (uncurry (A ∘ panel p d e)) (0, x)) :
    pulse (A ∘ panel p d e) =ᶠ[𝓝 x] changeAt A p d := by
  refine (pulse_joint h).trans (Eventually.of_forall fun y => ?_)
  simpa only [axis_pi, panel_zero, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), one_smul, zero_smul, add_zero]
    using! (panel_chain (x := p) (d := d) (e := e) (fun t => A t y) 0 (axis _ 0)).symm

omit [Epoch] in
theorem speaks_panel {x : X 4} {p d e : TenF}
    (a : CAt 3 p x) (b : CAt 3 d x) (c : CAt 3 e x) :
    Speaks 2 x (panel p d e) p d := by
  have h : CAt 3 (uncurry (id ∘ panel p d e)) (0, x) := by
    change CAt 3 (fun y : X 2 × X 4 =>
      p y.2 + (y.1 0 • d y.2 + y.1 1 • e y.2)) (0, x)
    have lift {f : TenF} (h : CAt 3 f x) : CAt 3 (f ∘ Prod.snd) ((0 : X 2), x) :=
      h.chain (f := Prod.snd) contDiffAt_snd
    have scale (i : Fin 2) : CAt 3 (fun y : X 2 × X 4 => y.1 i) (0, x) := by
      unfold CAt; fun_prop
    exact (lift a).add (((scale 0).smul (lift b)).add ((scale 1).smul (lift c)))
  refine ⟨h, by simp, (pulse_panel (h.lower (by decide))).trans (Eventually.of_forall fun y => ?_)⟩
  change deriv (fun t : ℝ => p y + t • d y) 0 = d y
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (d y)).const_add (p y)).deriv

/-- The derivative represented by the machine is additive on sufficiently
regular inputs. Test on a panel spanned by the directions. -/
theorem Machine.plus {D : Paper} {p q d e : ℋ TenF} {A U : Block E}
    {n : ℕ∞} {k : ℕ} {x : ℋ (X 4)} (m : Machine D p q n k A U)
    (a : ∀ z : ℋ (X 4), D z → Ev (CAt 3 p z))
    (b : ∀ z : ℋ (X 4), D z → Ev (CAt 3 d z))
    (c : ∀ z : ℋ (X 4), D z → Ev (CAt 3 e z)) (hx : D x) :
    Ev (U (d+e) x = U d x + U e x) := by
  have diff (v w : ℋ TenF) (r : ∀ z : ℋ (X 4), D z → Ev (CAt 3 v z))
      (t : ∀ z : ℋ (X 4), D z → Ev (CAt 3 w z)) :
      Ev (DifferentiableAt ℝ (fun y => A (panel p v w y) x) 0 ∧
        U v x = changeAt A p v x) := by
    have h : Speech D 2 (panel p v w) p v := by
      intro z hz
      evt [a z hz, r z hz, t z hz] with g i j
      exact speaks_panel g i j
    evt [m.plot h hx] with s
    exact ⟨s.localDiff.self_of_nhds,
      (s.vel.symm.trans (pulse_panel (s.cat.lower le_add_self))).eq_of_nhds⟩
  have both (z : ℋ (X 4)) (hz : D z) : Ev (CAt 3 (d+e) z) := by
    evt [b z hz, c z hz] with i j; exact i.add j
  evt [diff d e b c, diff e d c b, diff (d+e) e both c] with i j k
  rw [k.2, i.2, j.2]
  exact panel_add _ i.1

end

/-! ## Consequences for equations including the constraint wave -/

private theorem B_formula (s : Law) (p : TenF) (f : VecF) :
    s.B p f = (fun x => Inp.bForm ((s.freeze p).input p x) (f x, grad4 f x)) + s.ic f := by
  simp only [Inp.bForm_apply]
  rfl

variable [Epoch]
variable {D : Paper} {n : ℕ∞} {w : ℋ (ℝ → ℝ)} {x : ℋ (X 4)}
  {p q : ℋ TenF} {f g : ℋ VecF} {c : Tone}

theorem Courts.eval_freeze {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {op : Inp ℝ → F}
    (h : Courts D (n+2) p q) (s : Lab D) (r : Inp.VReg op) :
    DuoInk gray D n 1 (fun y => op ((rule.freeze p).input p y))
      (fun y => op ((rule.freeze q).input q y)) :=
  (h.lower le_self_add).eval (Machine.motion s h).base r

theorem Courts.constraint (h : Courts D (n+2) p q) (s : Lab D) :
    DuoInk gray D n 1 (rule.C p) (rule.C q) :=
  (Machine.constraint s h).base

theorem Courts.acc (h : Courts D (n+2) p q) (s : Lab D) :
    DuoInk gray D n 1 (rule.F p) (rule.F q) :=
  (Machine.red s h).base

/-- Divergence factor (including normalization). -/
@[expose] def drain : ℋ (TenF → TenF → VecF) :=
  fun p a x => - Inp.divForm ((rule.freeze p).input p x) (a x, grad4 a x)

theorem drain_eq [Cur] (p a : TenF) (x : X 4) :
    drain p a x = (-2 * normalizer (p x)) • (rule.freeze p).div p a x := by
  simp only [drain, Inp.divForm_apply, neg_mul, neg_smul]
  rfl

theorem Courts.drain_ink {a b : ℋ TenF} (h : Courts D (n+2) p q) (s : Lab D)
    (i : DuoInk c D (n+1) w a b) :
    DuoInk c D n w (drain p a) (drain q b) :=
  ((h.eval_freeze s Inp.vreg_divForm).eval
    ((i.lower le_self_add).prodMk (i.grad le_rfl))).neg

theorem Courts.layer (h : Courts D (n+2) p q) (s : Lab D) (hw : K.g.StepEnv w)
    (i : DuoInk c D (n+1) w f g) :
    DuoInk c D n w (rule.B p f) (rule.B q g) := by
  simp only [B_formula]
  exact ((h.eval_freeze s Inp.vreg_bForm).eval
    ((i.lower le_self_add).prodMk (i.grad le_rfl))).add
      ((i.letter s hw s.ic.toFIR).lower le_top)

theorem Court.drain_germ (h : Court D n p) (s : Lab D) (l : 2 ≤ n) (m : D x)
    (i : Ev (CAt 2 f x)) :
    Ev (rule.cF p f =ᶠ[𝓝 x] drain p (rule.B p f)) := by
  evt [h.valid m, (h.bound m).uc 2 l, s.pre_uc p m 1 le_top, i, s.ic.exact]
    with v a b i d
  filter_upwards [v, a.ev_nat, b.ev_nat, i.ev_nat] with y w a b j
  rw [drain_eq]
  exact rule.cF_eq a w.lorentz.det b j (CAt.lower (d.cd _).contDiffAt le_top)

/-- The constraint wave preserves rough estimates and stability:
factor as `drain` composed with `B`, each costing one input derivative. -/
theorem Courts.cF (h : Courts D (n+3) p q) (s : Lab D) (hw : K.g.StepEnv w)
    (i : DuoInk c D (n+2) w f g) :
    DuoInk c D n w (rule.cF p f) (rule.cF q g) := by
  have h' : Courts D ((n+1)+2) p q := by rw [add_assoc]; exact h
  have i' : DuoInk c D ((n+1)+1) w f g := by rw [add_assoc]; exact i
  have l : 2 ≤ n+3 := (by decide : (2 : ℕ∞) ≤ 3).trans le_add_self
  exact ((h.lower (by gcongr; decide)).drain_ink s (h'.layer s hw i')).congr
    (fun _ m => h.lhs.drain_germ s l m (i.lhs.uc m 2 le_add_self))
    (fun _ m => h.rhs.drain_germ s l m (i.rhs.uc m 2 le_add_self))

theorem Court.cF (h : Court D (n+3) p) (s : Lab D) (hw : K.g.StepEnv w)
    (i : Ink c D (n+2) w f) : Ink c D n w (rule.cF p f) :=
  (h.twin.cF s hw i.twin).lhs

/-! ## Additivity on regular inputs -/

theorem linear_drain [Cur] (p a b t : TenF) (x : X 4)
    (ha : CAt 1 a x) (hb : CAt 1 b x) (e : t =ᶠ[𝓝 x] a+b) :
    drain p t x = drain p a x + drain p b x := by
  have d : grad4 t x = grad4 (a+b) x := funext fun i => pd_congr i e
  unfold drain
  rw [d, e.eq_of_nhds, grad4_add ha hb, Pi.add_apply, ← neg_add, ← map_add]
  rfl

/-- Wave operator (`cF`) additive on rough fields, by the same factorization. -/
theorem Court.cadd (h : Court D (1+2) p) (s : Lab D) (hw : K.g.StepEnv w)
    (a : Ink gray D (1+1) w f) (b : Ink gray D (1+1) w g) (m : D x) :
    Ev (rule.cF p (f+g) x = rule.cF p f x + rule.cF p g x) := by
  have layer : Ev (rule.B p (f+g) =ᶠ[𝓝 x] rule.B p f + rule.B p g) := by
    have e := letter_add s.ic.toFIR (a.patch_cts s) (b.patch_cts s)
    evt [e, a.uc m 1 (by decide), b.uc m 1 (by decide)] with e a b
    filter_upwards [a.ev_nat, b.ev_nat] with y c d
    simp only [B_formula, e, Pi.add_apply, grad4_add c d]
    rw [add_add_add_comm _ (rule.ic f y), ← map_add]
    rfl
  have c {u : ℋ VecF} (i : Ink gray D (1+1) w u) :=
    h.drain_germ s (by decide) m (i.uc m 2 le_rfl)
  evt [c a, c b, c (a.add b), layer, (h.twin.layer s hw a.twin).lhs.uc m 1 le_rfl,
    (h.twin.layer s hw b.twin).lhs.uc m 1 le_rfl] with l r z e u v
  rw [l.eq_of_nhds, r.eq_of_nhds, z.eq_of_nhds]
  exact linear_drain _ _ _ _ _ u v e

/-! ## Recovering vacuum -/

/-- The potential setting physical scale (relative to a reference `y`). -/
@[expose] def pot (y x : X 4) := y 0 - x 0

omit [Epoch] in
theorem pot_reg (y x : X 4) (m : ℕ∞) : CAt m (pot y) x := by
  unfold pot CAt; fun_prop

omit [Epoch] in
private theorem ric_eq {s : Frozen} {p : TenF} {x : X 4}
    (h : CAt 2 p x) (t : Temporal (tensor p x)) (b : CAt 1 s.a x) (y : X 4)
    (e : Raw.z ∘ s.a = grad4 (pot y)) :
    ric (Gate.physical (tensor p) y) x =
      unpack (Inp.revForm (s.input p x) (s.ein p x)) := by
  have phys : Gate.physical (tensor p) y = tensor (physical (pot y) p) := by
    funext w
    unfold Gate.physical tensor physical pot
    rw [unpack_smul]
  have z : Inp.revForm (s.input p x) (s.ein p x) =
      Raw.ricPhys (p x) (invTen (p x)) (grad4 p x) (hes4 p x)
        (s.input p x).z (s.input p x).dz := by
    rw [Inp.revForm_apply]
    exact (invTen_isInv_temporal t).rev_rev _
  obtain ⟨f, g⟩ := Frozen.z_dz (g := p) b (.of_eq e)
  rw [phys, z, f, g, unpack_ricPhys h t.lorentz.det (pot_reg y x 2)]

/-- The settings give the correct scale-gradient slot for `pot`. -/
theorem scale_law [Climate] :
    Ev (∀ p y, Raw.z ∘ (rule.freeze p).a = grad4 (pot y)) := by
  evt [Climate.valid] with g
  intro p y
  obtain ⟨_, _, d⟩ := g.bg.setup.inner.channels
  funext x
  rw [Function.comp_apply]
  unfold rule Background.law
  rw [d.rep_a g.bg.setup.inner.scale, g.bg.setup.ell]
  change grad4 (fun x => -x 0) x = _
  have e : pot y = (fun _ => y 0) + (fun x => -x 0) :=
    funext fun _ => sub_eq_add_neg ..
  rw [e, grad4_add contDiffAt_const (by unfold CAt; fun_prop)]
  have z : grad4 (fun _ => y 0) x = 0 := by funext; simp [grad4, pd]
  rw [z, zero_add]

theorem Court.stress (h : Court D (n+2) p) (s : Lab D)
    (a : Ink white D n 1 (rule.F p)) :
    Ink white D n 1 (rule.stress p) := by
  apply ((h.twin.eval_freeze s Inp.vreg_unaccelForm).lhs.eval a).congr
  intro x m
  evt [h.valid m] with t
  filter_upwards [t] with y t
  exact ((rule.freeze p).unaccelForm_F t).symm

/-- Once the reduced equation is white (to first order), the constraint
solves its wave modulo negligible error. Bianchi reduces this to draining the
stress. -/
theorem Court.bianchi [Climate] (h : Court D (1+2) p) (s : Lab D)
    (a : Ink white D 1 1 (rule.F p)) (m : D x) :
    Ghost 1 (rule.cF p (rule.C p) x) := by
  have n := (h.twin.lower (show 0+2 ≤ 1+2 by decide)).drain_ink s (h.stress s a).twin
  refine (n.lhs.ghost m).congr ?_
  evt [h.temp m, (h.bound m).uc 3 le_rfl, s.pre_uc p m 2 le_top,
    scale_law, s.off_lam, s.off_f, s.ic.exact] with v p' c e l f i
  have z := Law.bianchi (s := rule) (Λ := 0) p' c (pot_reg 0 x 3)
    (.of_eq (e p 0)) (by simp [l]) v.lorentz.det (CAt.lower (i.cd _).contDiffAt le_top)
  rw [z, drain_eq, Frozen.div_eq (congrFun (e p 0) x), f, add_zero]

/-- Vacuum accuracy from accuracy in the reduced equation and the constraint.
To see physical Ricci is negligible: reduce to Einstein by trace reversal,
then follow the identity `Law.stress_eq`. -/
theorem Court.vacuum [Climate] (h : Court D (n+2) p) (s : Lab D)
    (a : Ink white D n 1 (rule.F p)) (b : Ink white D (n+1) 1 (rule.C p))
    (m : D x) : UVacuum p x n := by
  refine ⟨a.dry m, (b.lower le_self_add).dry m, fun y => ?_⟩
  have d := (h.stress s a).sub (h.twin.layer s one_step b.twin).lhs
  have i := ((h.twin.eval_freeze s Inp.vreg_revForm).lhs.eval d).clm unpackCLM
  apply (i.dry m).congr
  evt [h.valid m, (h.bound m).uc 2 le_add_self, s.pre_uc p m 1 le_top,
    scale_law, s.off_lam, s.off_f] with v p' c e l f
  filter_upwards [v, p'.ev_nat, c.ev_nat] with z v p' c
  rw [Pi.sub_apply, Law.stress_eq p' v.lorentz.det c, l, f]
  simp only [Pi.zero_apply, zero_smul, add_zero, sub_zero, add_sub_cancel_right]
  exact ric_eq (s := rule.freeze p) p' v c y (e p y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
