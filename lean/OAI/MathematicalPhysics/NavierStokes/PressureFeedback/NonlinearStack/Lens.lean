module

import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Regular
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SymbolAlgebra.Definition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SymbolAlgebra.A.Evaluate
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Param

/-!
# Normalization calculus, symbol creation and translation
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Calculus across the normalization lens -/

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer

variable [Scale] {I : Type} [Fintype I]

namespace World

variable (w : World I)

theorem zero_mem_dirs : 0 ∈ w.dirs := by simp [dirs, cap, Real.exp_nonneg]

/-- Lens on directions. -/
def aim : Pt I →L[𝓡] Pt I :=
  .prodMap (.id ..) (ContinuousLinearMap.mul 𝓡 _ (w.dx, w.da))

theorem aim_apply (v) : w.aim v = (v.1, w.cap v.2) := rfl

def back : Pt I →L[𝓡] Pt I :=
  World.aim { w with dx := w.dx⁻¹, da := w.da⁻¹ }

theorem here_eq : w.here = fun p => w.aim p - (w.start, 0) := by
  ext p; all_goals simp [here, aim_apply]

theorem there_eq : w.there = fun p => w.back p + (w.start, 0) := by
  ext p; all_goals simp [there, back, aim_apply, cap]

theorem regular_here : Regular w.here := by
  rw [here_eq]
  exact (RegularOn.id.clm _).sub (.const _)

theorem regular_there : Regular w.there := by
  rw [there_eq]
  exact (RegularOn.id.clm _).add (.const _)

variable {w}
theorem here_add (w : World I) (p v) : w.here (p + v) = w.here p + w.aim v := by
  rw [here_eq]; simp; abel

theorem aim_et (w : World I) : w.aim et = et := by
  simp [aim_apply, et, cap]

theorem aim_ex (w : World I) (j) : w.aim (ex j) = w.dx j • ex j := by
  simp [aim_apply, ex, cap]
  funext i; by_cases hi : i = j <;> simp [asymptoticUnitVec, hi]

theorem aim_ea [DecidableEq I] (w : World I) (k) : w.aim (ea k) = w.da k • ea k := by
  simp [aim_apply, cap, ea]
  funext i; by_cases hi : i = k <;> simp [hi]

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] {f : Pt I → Y} {p : Pt I}

omit [Fintype I] in
private theorem OK.ni_time (h : w.OK) (hf : NearlyInternalOn f w.S) (hp : p ∈ w.S) :
    NearlyInternalOn (fun t => f (t, p.2)) (uIcc w.start p.1) :=
  hf.comp (NearlyInternalOn.id.prod (.const _)) fun _ ht =>
    ⟨h.ord.uIcc_subset h.start hp.1 ht, hp.2⟩

theorem ni_angle [DecidableEq I] (hf : NearlyInternalOn f w.S) (hp : p ∈ w.S) (k) :
    NearlyInternal (fun t : 𝓡 => f (p + t • ea k)) :=
  hf.comp (by fun_prop) (fun _ _ => by simpa [ea] using hp)

end

namespace OK
variable (h : w.OK)
include h

theorem aim_mem (v) : w.aim v ∈ w.box.dirs ↔ v ∈ w.dirs := by
  simp [aim_apply, Dom.dirs, h.box_b, h.box_bt, dirs]

theorem aim_back (v) : w.aim (w.back v) = v := by
  simp [aim_apply, back, cap, h.dx_inv, h.da_inv]

theorem here_map (p) : PositiveOrderJetBound w.dirs w.here p w.box.dirs := by
  rw [here_eq]
  exact (PositiveOrderJetBound.of_clm w.aim w.box.zero_mem_dirs
    (fun v => (h.aim_mem v).mpr)).sub_const _

theorem there_map (p) : PositiveOrderJetBound w.box.dirs w.there p w.dirs := by
  rw [there_eq]
  exact PositiveOrderJetBound.affine _ _ w.zero_mem_dirs fun v hv =>
    (h.aim_mem _).mp (by rw [h.aim_back]; exact hv)

variable [DecidableEq I]

theorem here_add_ea (p) (k : I) :
    w.here (p + ea k) = w.here p + w.box.per k • ea k := by
  rw [here_add, aim_ea, h.box_per]

theorem there_add_per (p) (k : I) :
    w.there (p + w.box.per k • ea k) = w.there p + ea k := by
  rw [← h.there_here (w.there p + _), h.here_add_ea, h.here_there]

theorem boxed {f : Pt I → 𝓡} (hf : w.Nice f) : SymbolAlgebra.Nice w.box (f ∘ w.there) where
  reg := hf.reg.comp (w.regular_there.mono (subset_univ _)) fun _ => h.there_mem.mpr
  periodic k p hp := by
    simp only [Function.comp_apply, h.there_add_per]
    exact hf.loops k _ (h.there_mem.mpr hp)
  jet := by
    obtain ⟨C, hC⟩ := hf.jet
    exact ⟨C, fun p hp => (hC _ (h.there_mem.mpr hp)).comp (h.there_map _)⟩

theorem write_apply {f : Pt I → 𝓡} (hf : w.Nice f) {p} (hp : p ∈ w.S) :
    w.write f (w.here p) = f p := by
  rw [write, dite_eq_left (h.boxed hf), A.of_apply _ (h.here_mem.mpr hp)]
  simp [h.there_here]

theorem reg (a : w.Sym) : RegularOn (fun p => a (w.here p)) w.S :=
  a.reg.comp (w.regular_here.mono (subset_univ _)) fun _ => h.here_mem.mpr

theorem loops (a : w.Sym) : w.Loops (fun p => a (w.here p)) := by
  intro k p hp
  dsimp only
  rw [h.here_add_ea]; exact a.periodic _ (h.here_mem.mpr hp)

theorem jet (a : w.Sym) {p} (hp : p ∈ w.S) :
    JetBound w.dirs (fun q => a (w.here q)) p ‖a‖ :=
  (a.jet (h.here_mem.mpr hp)).comp (h.here_map p)

theorem nice (a : w.Sym) : w.Nice (fun p => a (w.here p)) :=
  ⟨h.reg a, h.loops a, _, fun _ => h.jet a⟩

theorem deriv (a : w.Sym) (v) {p} (hp : p ∈ w.S) :
    A.deriv (w.aim v) a (w.here p) = dirDerivWithin univ v (fun q => a (w.here q)) p := by
  rw [A.deriv_apply _ _ (h.here_mem.mpr hp)]
  have hh : HasRegularDerivAlongAt p v w.here (w.aim v) := by
    rw [here_eq]
    exact ((HasRegularDerivAlongAt.id.clm _).sub (.const _)).of_eq (sub_zero _)
  have ha := a.reg.regAt (w.box.isOpen_S.mem_nhds (h.here_mem.mpr hp))
  exact (hh.after a ha).eqn.symm

theorem dt (a : w.Sym) {p} (hp : p ∈ w.S) :
    A.dt a (w.here p) = dirDerivWithin univ et (fun q => a (w.here q)) p := by
  rw [← h.deriv a _ hp, aim_et]; rfl

theorem dxLabel (j) (a : w.Sym) {p} (hp : p ∈ w.S) :
    w.dxLabel j a (w.here p) = dirDerivWithin univ (ex j) (fun q => a (w.here q)) p := by
  rw [← h.deriv a _ hp, aim_ex]
  change w.dx j * A.dx j a _ = _
  simp [A.dx_apply j a (h.here_mem.mpr hp), A.deriv_apply _ a (h.here_mem.mpr hp), dirDerivWithin]

theorem daAngle (j) (a : w.Sym) {p} (hp : p ∈ w.S) :
    w.daAngle j a (w.here p) = dirDerivWithin univ (ea j) (fun q => a (w.here q)) p := by
  rw [← h.deriv a _ hp, aim_ea]
  change w.da j * A.da j a _ = _
  simp [A.da_apply j a (h.here_mem.mpr hp), A.deriv_apply _ a (h.here_mem.mpr hp), dirDerivWithin]

theorem da_line {p} (hp : p ∈ w.S) (k : I) (a : w.Sym) :
    HasDerivAt (fun t : 𝓡 => a (w.here (p + t • ea k))) (w.daAngle k a (w.here p)) 0 := by
  rw [h.daAngle _ _ hp]
  exact hasDerivAt_dirDerivWithin_line ((h.reg a).regAt (h.open_S.mem_nhds hp)).diff _

theorem da_path {k} {p : 𝓡 → Pt I} {z} (hp : p z ∈ w.S) (d : HasDerivAt p (ea k) z) (a : w.Sym) :
    HasDerivAt (fun t => a (w.here (p t))) (w.daAngle k a (w.here (p z))) z := by
  rw [h.daAngle _ _ hp]
  exact hasDerivAt_dirDerivWithin_comp (f := p) ((h.reg a).regAt (h.open_S.mem_nhds hp)).diff d

theorem initial (a : w.Sym) {p} (hp : p ∈ w.S) :
    A.start a (w.here p) = a (w.here (w.start, p.2)) := by
  rw [A.start_apply a (h.here_mem.mpr hp)]
  simp [here]

theorem prim (a : w.Sym) {p} (hp : p ∈ w.S) :
    A.prim a (w.here p) = intervalIntegral w.start p.1 (fun t => a (w.here (t, p.2))) := by
  rw [A.prim_apply a (h.here_mem.mpr hp)]
  have ha := h.ni_time (h.reg a).ni hp
  have hh := intervalIntegral_affine (a := 0) (b := p.1 - w.start) (c := w.start) (d := 1)
    (f := fun t => a (w.here (t, p.2))) (by simpa using ha)
  simpa [here] using hh

theorem here_shift (k) (p) (t : 𝓡) :
    w.here (p + t • ea k) = w.here p + (t * w.box.per k) • ea k := by
  rw [here_add, map_smul, aim_ea, h.box_per, smul_smul]

theorem avg (k) (a : w.Sym) {p} (hp : p ∈ w.S) :
    A.avg k a (w.here p) = intervalIntegral 0 1 (fun t => a (w.here (p + t • ea k))) := by
  rw [A.avg_apply k a (h.here_mem.mpr hp)]
  simp_rw [h.here_shift]

theorem anti (k) (a : w.Sym) {p} (hp : p ∈ w.S) :
    w.anti k a (w.here p) =
      intervalIntegral 0 1 (fun t => (t - 1 / 2) * a (w.here (p + t • ea k))) := by
  change (w.da k)⁻¹ * A.anti k a _ = _
  rw [A.anti_apply k a (h.here_mem.mpr hp)]
  simp_rw [h.here_shift, h.box_per]
  rw [inv_mul_cancel_left₀ (h.da k).ne']

end OK

variable [DecidableEq I]

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [ModelVectorSpace E E₀]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.lattice_eq
    {f : (I → 𝓡) → E} (h : NearlyInternal f) (hl : ∀ θ k, f (θ + Pi.single k 1) = f θ)
    {u v} (hu : ∀ k, u k - v k ∈ cInt) : f u = f v := by
  have step (θ k) : f (θ + (u k - v k) • (Pi.single k 1 : I → 𝓡)) = f θ := by
    have hn : NearlyInternal (fun t : 𝓡 => f (θ + t • (Pi.single k 1 : I → 𝓡))) :=
      h.comp (by fun_prop) (fun _ _ => trivial)
    simpa using periodic_cInt hn
      (fun t => by simp [add_smul, ← add_assoc, hl]) (P := 1) (hu k) 0
  suffices aux : ∀ s : Finset I, f (fun k => if k ∈ s then u k else v k) = f v by
    simpa using aux Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    rw [← ih]
    refine Eq.trans (congrArg f ?_) (step _ k)
    funext j
    by_cases hj : j = k <;> simp [hj, hk]

theorem Loops.lattice {f : Pt I → E} (hf : w.Loops f) (hr : NearlyInternalOn f w.S)
    {t} (ht : t ∈ w.U) {x} (hx : x ∈ w.W) {a b}
    (hab : ∀ k, a k - b k ∈ cInt) : f (t, x, a) = f (t, x, b) :=
  Banner.lattice_eq
    (f := fun z => f (t, x, z))
    (hr.comp ((NearlyInternalOn.const t).prod ((NearlyInternalOn.const x).prod .id))
      (fun _ _ => ⟨ht, hx, trivial⟩))
    (fun z k => by simpa [ea] using hf k (t, x, z) ⟨ht, hx, trivial⟩)
    hab

end

/-! ## Calculus of world fields before writing -/

namespace Nice

variable {X F : Type} {X₀ F₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  {f g : Pt I → X}

theorem congr (e : w.OK) (hf : w.Nice f) (h : EqOn g f w.S) : w.Nice g where
  reg := hf.reg.congr h
  loops k p hp := (h (by simpa [ea] using hp : p + ea k ∈ w.S)).trans
    ((hf.loops k p hp).trans (h hp).symm)
  jet :=
    have ⟨C, j⟩ := hf.jet
    ⟨C, fun p hp => (j p hp).congr (Filter.eventuallyEq_of_mem (e.open_S.mem_nhds hp) h)⟩

theorem const (x : X) : w.Nice (fun _ => x) :=
  ⟨RegularOn.const _, fun _ _ _ => rfl, _, fun _ _ => JetBound.const _⟩

theorem prod {g : Pt I → F} (hf : w.Nice f) (hg : w.Nice g) :
    w.Nice (fun p => (f p, g p)) where
  reg := hf.reg.prod hg.reg
  loops k p hp := Prod.ext (hf.loops k p hp) (hg.loops k p hp)
  jet :=
    have ⟨_, h⟩ := hf.jet
    have ⟨_, j⟩ := hg.jet
    ⟨_, fun p hp => (h p hp).prod (j p hp)⟩

theorem fst {f : Pt I → X × F} (hf : w.Nice f) : w.Nice (fun p => (f p).1) where
  reg := hf.reg.fst
  loops k p hp := congrArg _ (hf.loops k p hp)
  jet := have ⟨_, h⟩ := hf.jet; ⟨_, fun p hp => (h p hp).fst⟩

theorem snd {f : Pt I → X × F} (hf : w.Nice f) : w.Nice (fun p => (f p).2) where
  reg := hf.reg.snd
  loops k p hp := congrArg _ (hf.loops k p hp)
  jet := have ⟨_, h⟩ := hf.jet; ⟨_, fun p hp => (h p hp).snd⟩

theorem pi {J : Type} [Fintype J] {f : Pt I → J → X}
    (h : ∀ j, w.Nice (fun p => f p j)) : w.Nice f where
  reg := RegularOn.pi fun j => (h j).reg
  loops k p hp := funext fun j => (h j).loops k p hp
  jet := by
    choose C hc using fun j => (h j).jet
    obtain ⟨m, hm⟩ := (finite_range C).bddAbove
    exact ⟨max 0 m, fun p hp => JetBound.pi (le_max_left ..) fun j =>
      (hc j p hp).mono ((hm (mem_range_self j)).trans (le_max_right ..))⟩

variable [ModelVectorSpace X X₀]

theorem add (hf : w.Nice f) (hg : w.Nice g) : w.Nice (fun p => f p + g p) where
  reg := hf.reg.add hg.reg
  loops k p hp := congrArg₂ (· + ·) (hf.loops k p hp) (hg.loops k p hp)
  jet :=
    have ⟨_, h⟩ := hf.jet
    have ⟨_, j⟩ := hg.jet
    ⟨_, fun p hp => (h p hp).add (j p hp)⟩

theorem neg (hf : w.Nice f) : w.Nice (fun p => -f p) where
  reg := hf.reg.neg
  loops k p hp := congrArg _ (hf.loops k p hp)
  jet := have ⟨_, h⟩ := hf.jet; ⟨_, fun p hp => (h p hp).neg⟩

theorem sub (hf : w.Nice f) (hg : w.Nice g) : w.Nice (fun p => f p - g p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {J : Type} {f : Pt I → J → X} (s : Finset J)
    (h : ∀ i, w.Nice (fun p => f p i)) :
    w.Nice (fun p => ∑ i ∈ s, f p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (w := w) (0 : X)
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

theorem smul {a : Pt I → 𝓡} (ha : w.Nice a) (hf : w.Nice f) :
    w.Nice (fun p => a p • f p) where
  reg := ha.reg.smul hf.reg
  loops k p hp := congrArg₂ (· • ·) (ha.loops k p hp) (hf.loops k p hp)
  jet :=
    have ⟨_, h⟩ := ha.jet
    have ⟨_, j⟩ := hf.jet
    ⟨_, fun p hp => (h p hp).smul (j p hp)⟩

/-- Sample a field at a fixed time. -/
theorem freeze (hf : w.Nice f) {t} (ht : t ∈ w.U) :
    w.Nice (fun p => f (t, p.2)) := by
  have hp : MapsTo (fun p => (t, p.2)) w.S w.S := fun _ h => ⟨ht, h.2⟩
  refine ⟨hf.reg.comp ((RegularOn.const _).prod RegularOn.id.snd) hp, ?_, ?_⟩
  · intro i p h
    simpa [ea] using hf.loops i _ (hp h)
  · obtain ⟨C, g⟩ := hf.jet
    refine ⟨C, fun p h => (g _ (hp h)).comp (f := fun p : Pt I => (t, p.2)) ?_⟩
    let D := {r : 𝓡 | ‖r‖ ≤ Real.exp (-w.bt)} ×ˢ {y | ‖w.cap y‖ ≤ 1}
    have hz : 0 ∈ D := w.zero_mem_dirs
    have id := PositiveOrderJetBound.id (x := p) hz Subset.rfl
    exact (PositiveOrderJetBound.const t hz.1).prod id.snd

theorem mul {K : Type} [RCLike K] {f g : Pt I → Col K}
    (hf : w.Nice f) (hg : w.Nice g) : w.Nice (fun p => f p * g p) where
  reg := hf.reg.mul hg.reg
  loops k p hp := congrArg₂ (· * ·) (hf.loops k p hp) (hg.loops k p hp)
  jet :=
    have ⟨_, h⟩ := hf.jet
    have ⟨_, j⟩ := hg.jet
    ⟨_, fun p hp => (h p hp).mul (j p hp)⟩

theorem clm [FiniteDimensional 𝓡 X] [ModelVectorSpace F F₀] (hf : w.Nice f) (L : X →L[𝓡] F) :
    w.Nice (fun p => L (f p)) where
  reg := hf.reg.clm L
  loops k p hp := congrArg L (hf.loops k p hp)
  jet := have ⟨_, h⟩ := hf.jet; ⟨_, fun p hp => (h p hp).clm L⟩

theorem ofReal {r : Pt I → 𝓡} (hr : w.Nice r) : w.Nice (fun p => (r p : 𝓒)) :=
  hr.clm cOfRealCLM

end Nice

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {J : Type} [Fintype J]

theorem Nice.apply {f : Pt I → J → E} (hf : w.Nice f) (j : J) :
    w.Nice (fun p => f p j) where
  reg := hf.reg.apply j
  loops k p hp := congrFun (hf.loops k p hp) j
  jet := let ⟨_, h⟩ := hf.jet; ⟨_, fun p hp => (h p hp).apply j⟩

end

open scoped Matrix.Norms.Elementwise

theorem Nice.entry {f : Pt I → AsymptoticMatrix3} (hf : w.Nice f) (i j) :
    w.Nice (fun p => f p i j) :=
  let h : w.Nice (f : Pt I → Fin 3 → AsymptoticVector3) := hf
  (h.apply i).apply j

namespace OK
variable (h : w.OK)
include h

/-! ## Componentwise lifts -/

section
variable (u : Vec w.Sym) {p : Pt I}

theorem reg_vec : RegularOn (fun q => A.vec (w.here q) u) w.S :=
  (A.reg_vec u).comp (w.regular_here.mono (subset_univ _)) fun _ => h.here_mem.mpr

theorem loops_vec : w.Loops (fun q => A.vec (w.here q) u) :=
  fun k q hq => funext fun i => h.loops (u i) k q hq

theorem writeV_apply {f : Pt I → AsymptoticVector3} (hf : w.Nice f) (hp : p ∈ w.S) :
    A.vec (w.here p) (w.writeV f) = f p :=
  funext fun i => h.write_apply (hf.apply i) hp

theorem jet_vec (hp : p ∈ w.S) : JetBound w.dirs (fun q => A.vec (w.here q) u) p ‖u‖ :=
  (A.jet_vec u (h.here_mem.mpr hp)).comp (h.here_map _)

theorem nice_vec : w.Nice (fun q => A.vec (w.here q) u) :=
  ⟨h.reg_vec u, h.loops_vec u, _, fun _ => h.jet_vec u⟩

theorem dt_vec (hp : p ∈ w.S) :
    A.vec (w.here p) ((A.dt) ∘ u) =
      dirDerivWithin univ et (fun q => A.vec (w.here q) u) p :=
  funext fun i => (h.dt (u i) hp).trans <|
    (h.jet_vec u hp).reg.cdr.dirDerivWithin_apply i _

theorem initial_vec (hp : p ∈ w.S) :
    A.vec (w.here p) ((A.start) ∘ u) =
      A.vec (w.here (w.start, p.2)) u :=
  funext fun i => h.initial (u i) hp

theorem prim_vec (hp : p ∈ w.S) :
    A.vec (w.here p) ((A.prim) ∘ u) =
      intervalIntegral w.start p.1 (fun t => A.vec (w.here (t, p.2)) u) :=
  funext fun i => (h.prim (u i) hp).trans <|
    intervalIntegral_eval (h.ni_time (h.reg_vec u).ni hp) i

theorem avg_vec (k) (hp : p ∈ w.S) :
    A.vec (w.here p) ((A.avg k) ∘ u) =
      intervalIntegral 0 1 (fun t => A.vec (w.here (p + t • ea k)) u) :=
  funext fun i => (h.avg k (u i) hp).trans <|
    intervalIntegral_eval ((ni_angle (h.reg_vec u).ni hp k).mono (subset_univ _)) i

end

section
variable (u : Mat3 w.Sym) {p : Pt I}

theorem reg_mat : RegularOn (fun q => A.mat (w.here q) u) w.S :=
  (A.reg_mat u).comp (w.regular_here.mono (subset_univ _)) fun _ => h.here_mem.mpr

theorem loops_mat : w.Loops (fun q => A.mat (w.here q) u) :=
  fun k q hq => Matrix.ext fun i j => h.loops (u i j) k q hq

theorem writeM_apply {f : Pt I → AsymptoticMatrix3} (hf : w.Nice f) (hp : p ∈ w.S) :
    A.mat (w.here p) (w.writeM f) = f p :=
  Matrix.ext fun i j => h.write_apply (hf.entry i j) hp

theorem jet_mat (hp : p ∈ w.S) : JetBound w.dirs (fun q => A.mat (w.here q) u) p ‖u‖ :=
  (A.jet_mat u (h.here_mem.mpr hp)).comp (h.here_map _)

theorem nice_mat : w.Nice (fun q => A.mat (w.here q) u) :=
  ⟨h.reg_mat u, h.loops_mat u, _, fun _ => h.jet_mat u⟩

theorem dt_mat (hp : p ∈ w.S) :
    A.mat (w.here p) (u.map (A.dt)) =
      dirDerivWithin univ et (fun q => A.mat (w.here q) u) p :=
  Matrix.ext fun i j => (h.dt (u i j) hp).trans <|
    (h.jet_mat u hp).reg.cdr.dirDerivWithin_entry i j _

theorem initial_mat (hp : p ∈ w.S) :
    A.mat (w.here p) (u.map (A.start)) =
      A.mat (w.here (w.start, p.2)) u :=
  Matrix.ext fun i j => h.initial (u i j) hp

theorem prim_mat (hp : p ∈ w.S) :
    A.mat (w.here p) (u.map (A.prim)) =
      intervalIntegral w.start p.1 (fun t => A.mat (w.here (t, p.2)) u) :=
  Matrix.ext fun i j => (h.prim (u i j) hp).trans <|
    intervalIntegral_lm (h.ni_time (h.reg_mat u).ni hp)
      (Matrix.entryLinearMap 𝓡 𝓡 i j)

theorem avg_mat (k) (hp : p ∈ w.S) :
    A.mat (w.here p) (u.map (A.avg k)) =
      intervalIntegral 0 1 (fun t => A.mat (w.here (p + t • ea k)) u) :=
  Matrix.ext fun i j => (h.avg k (u i j) hp).trans <|
    intervalIntegral_lm ((ni_angle (h.reg_mat u).ni hp k).mono (subset_univ _))
      (Matrix.entryLinearMap 𝓡 𝓡 i j)

end

end OK
end World

/-! ## Angle translations -/

namespace World

variable [DecidableEq I] (w : World I)

theorem shiftNice (a : I → 𝓡) (f : w.Sym) :
    SymbolAlgebra.Nice w.box (fun p => f (p + (0, 0, w.da * a))) where
  reg := f.reg.comp (RegularOn.id.add (.const _)) (by intro p hp; simpa using hp)
  periodic k p hp := by
    rw [add_right_comm]
    exact f.periodic k (by simpa using hp)
  jet := ⟨_, fun p hp => (f.jet (p := p + (0, 0, w.da * a)) (by simpa using hp)).comp
    (f := fun q => q + (0, 0, w.da * a))
    ((PositiveOrderJetBound.id w.box.zero_mem_dirs subset_rfl).add_const _)⟩

/-- Translate angles by a constant vector, in natural units. -/
def shift (a : I → 𝓡) : w.Sym →ₐ[𝓡] w.Sym where
  toFun f := A.of (w.shiftNice a f)
  map_zero' := A.ext fun _ hp => A.of_apply _ hp
  map_add' f g := A.ext fun _ hp => by simp only [A.add_apply, A.of_apply _ hp]
  map_one' := A.ext fun _ hp => A.of_apply _ hp
  map_mul' f g := A.ext fun _ hp => by simp only [A.mul_apply, A.of_apply _ hp]
  commutes' r := A.ext fun _ hp => A.of_apply _ hp

theorem shift_box (a : I → 𝓡) (f : w.Sym) {p} (hp : p ∈ w.box.S) :
    w.shift a f p = f (p + (0, 0, w.da * a)) := A.of_apply (w.shiftNice _ _) hp

theorem OK.shift_apply {w : World I} (h : w.OK) (a : I → 𝓡) (f : w.Sym)
    {p} (hp : p ∈ w.S) :
    w.shift a f (w.here p) = f (w.here (p.1, p.2.1, p.2.2 + a)) := by
  rw [shift_box _ _ _ (h.here_mem.mpr hp)]
  simp [here, cap, mul_add]

@[simp] theorem shift_zero (f : w.Sym) : w.shift 0 f = f :=
  A.ext fun _ hp => by simp [Prod.mk_zero_zero, shift_box _ _ _ hp]

theorem shift_shift (a b : I → 𝓡) (f : w.Sym) :
    w.shift a (w.shift b f) = w.shift (a + b) f :=
  A.ext fun _ hp => by
    rw [shift_box _ _ _ hp, shift_box _ _ _ (by simpa using hp), shift_box _ _ _ hp, add_assoc]
    simp [mul_add]

@[simp] theorem norm_shift (a : I → 𝓡) (f : w.Sym) :
    ‖w.shift a f‖ = ‖f‖ := by
  have le (a) (f : w.Sym) : ‖w.shift a f‖ ≤ ‖f‖ :=
    A.norm_le_iff.mpr fun _ hp => by rw [shift_box _ _ _ hp]; exact f.norm_apply_le _
  exact (le _ _).antisymm (by simpa [shift_shift] using le (-a) (w.shift a f))

@[fun_prop] theorem continuous_shift (a : I → 𝓡) : Continuous (w.shift a) :=
  (isometry_iff_dist_eq.mpr fun _ _ => by
    rw [dist_eq_norm, ← map_sub, norm_shift, dist_eq_norm]).continuous

theorem shift_deriv (a : I → 𝓡) (v) (f : w.Sym) :
    w.shift a (A.deriv v f) = A.deriv v (w.shift a f) := by
  refine A.ext fun p hp => ?_
  rw [shift_box _ _ _ hp, A.deriv_apply _ _ (by simpa using hp), A.deriv_apply _ _ hp]
  have h : (w.shift a f : Pt I → 𝓡) =ᶠ[nhds p] fun q => f (q + (0, 0, w.da * a)) :=
    Filter.eventually_of_mem (w.box.isOpen_S.mem_nhds hp) fun _ => w.shift_box _ _
  rw [dirDerivWithin_congr_near h, dirDerivWithin_comp_add_right]

theorem shift_dt (a : I → 𝓡) (f : w.Sym) :
    w.shift a (A.dt f) = A.dt (w.shift a f) :=
  w.shift_deriv _ _ _

theorem shift_daAngle (a : I → 𝓡) (k) (f : w.Sym) :
    w.shift a (w.daAngle k f) = w.daAngle k (w.shift a f) := by
  change w.shift a (w.da k • A.deriv (ea k) f) = w.da k • A.deriv (ea k) _
  rw [map_smul, shift_deriv]

theorem shift_start (a : I → 𝓡) (f : w.Sym) :
    w.shift a (A.start f) = A.start (w.shift a f) := by
  refine A.ext fun p hp => ?_
  rw [shift_box _ _ _ hp, A.start_apply _ (by simpa using hp), A.start_apply _ hp]
  rw [shift_box _ _ _ (p := (0, p.2)) ⟨w.box.U₀, hp.2⟩]
  simp

theorem shift_prim (a : I → 𝓡) (f : w.Sym) :
    w.shift a (A.prim f) = A.prim (w.shift a f) := by
  refine A.ext fun p hp => ?_
  rw [shift_box _ _ _ hp, A.prim_apply _ (by simpa using hp), A.prim_apply _ hp]
  simp only [Prod.fst_add, add_zero]
  refine intervalIntegral_congr fun t ht => ?_
  rw [shift_box _ _ _ (p := (t, p.2)) ⟨w.box.uIcc w.box.U₀ hp.1 ht, hp.2⟩]
  simp

theorem shift_avg (a : I → 𝓡) (k) (f : w.Sym) :
    w.shift a (A.avg k f) = A.avg k (w.shift a f) := by
  refine A.ext fun p hp => ?_
  rw [shift_box _ _ _ hp, A.avg_apply _ _ (by simpa using hp), A.avg_apply _ _ hp]
  refine intervalIntegral_congr fun t _ => ?_
  rw [shift_box _ _ _ (w.box.add_ea_mem hp k _), add_right_comm]

theorem shift_anti (a : I → 𝓡) (k) (f : w.Sym) :
    w.shift a (w.anti k f) = w.anti k (w.shift a f) := by
  change w.shift a ((w.da k)⁻¹ • A.anti k f) = (w.da k)⁻¹ • A.anti k _
  rw [map_smul]
  congr 1
  refine A.ext fun p hp => ?_
  rw [shift_box _ _ _ hp, A.anti_apply _ _ (by simpa using hp), A.anti_apply _ _ hp]
  congr 1
  refine intervalIntegral_congr fun t _ => ?_
  rw [shift_box _ _ _ (w.box.add_ea_mem hp k _), add_right_comm]

end World

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
