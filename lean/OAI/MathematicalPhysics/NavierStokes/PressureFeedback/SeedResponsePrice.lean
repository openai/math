module

public import OAI.Tactic.TinyLinarith.SmallLinearGoals
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Listen

/-!
# Meters for wave interaction estimates

`Pocket n w x`: at weight w in log norm, we have x using n additional
units of error budget. The budgets only track small powers of data
costs above the estimate at weight w. We don't optimize these numbers;
any modest numerical number of units (not growing with parameters)
fits under the final allowance.

This is convenient on the one hand for fast bookkeeping (natural
number computation), on the other hand for thinking as if there
were *no* losses. For instance we can work with variables at
weights w, v and multiply them to produce one at weight w + v; or
if one weight is zero, preserve the other weight exactly.

A reading note (here and in files using this arithmetic):
`(term :)` prevents an expected type such as budget 5 from
propagating to a subexpression with, say, inferred budget 3 + 2.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Stress
open Analysis.AsymptoticField
open Real (exp)

abbrev Weight [Scale] := 𝓡 → (Fin 3 → 𝓡) → ℝ

variable [p : Params]

/-- Budget unit matching the calibration allowance. -/
abbrev ticket : ℝ := p.B 812.91

def toll (n : ℕ) : ℝ := n * ticket

theorem toll_mono : Monotone toll :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (p.B_pos _).le

@[simp] theorem toll_zero : toll 0 = 0 := by simp [toll]

@[simp] theorem toll_one : toll 1 = ticket := by simp [toll]

theorem toll_add (m n) : toll (m + n) = toll m + toll n := by simp [toll, add_mul]

variable {E F G : Type}

def Pocket [Norm E] (n : ℕ) (w : ℝ) (x : E) : Prop :=
  ‖x‖ ≤ exp (toll n + w)

namespace Pocket

variable {v w : ℝ} {m n : ℕ}

section
variable [Norm E] {x : E}

theorem bound (h : Pocket n w x) : ‖x‖ ≤ exp (toll n + w) := h

theorem mono (h : Pocket n w x) (hw : w ≤ v) : Pocket n v x :=
  h.bound.trans (Real.exp_le_exp.mpr (by gcongr))

theorem pad (h : Pocket m w x) (h' : m ≤ n := by decide) : Pocket n w x :=
  h.bound.trans (Real.exp_le_exp.mpr (by gcongr; exact toll_mono h'))

theorem of_exp (h : ‖x‖ ≤ exp w) : Pocket 0 w x :=
  by simpa only [Pocket, toll_zero, zero_add]

theorem of_one (h : ‖x‖ ≤ 1) : Pocket 0 0 x :=
  of_exp (by rwa [Real.exp_zero])

theorem single (h : ‖x‖ ≤ exp ticket) : Pocket 1 0 x :=
  by simpa only [Pocket, toll_one, add_zero]

theorem via [Norm F] {y : F} (h : Pocket n w x) (hle : ‖y‖ ≤ ‖x‖) :
    Pocket n w y := hle.trans h

end

section
variable [NormedAddCommGroup E]

theorem zero : Pocket n w (0 : E) :=
  norm_zero.le.trans (Real.exp_pos _).le

theorem neg {x : E} (h : Pocket n w x) : Pocket n w (-x) := h.via (norm_neg x).le

variable [IsUltrametricDist E]

theorem add_same {x y : E} (h : Pocket n w x) (g : Pocket n w y) :
    Pocket n w (x + y) :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le h g)

theorem add {x y : E} (h : Pocket m w x) (g : Pocket n w y) :
    Pocket (max m n) w (x + y) :=
  (h.pad (le_max_left ..)).add_same (g.pad (le_max_right ..))

theorem sub {x y : E} (h : Pocket m w x) (g : Pocket n w y) :
    Pocket (max m n) w (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end

theorem mul_via [NormedAddCommGroup E] [NormedAddCommGroup F] [Norm G]
    {x : E} {y : F} {z : G}
    (h : Pocket m v x) (g : Pocket n w y) (hxy : ‖z‖ ≤ ‖x‖ * ‖y‖) :
    Pocket (m + n) (v + w) z := by
  rw [Pocket, toll_add, add_add_add_comm, Real.exp_add]
  exact hxy.trans (mul_le_mul h g (norm_nonneg _) (Real.exp_pos _).le)

section
variable [NormedRing E] {x y : E}

theorem mul (h : Pocket m v x) (g : Pocket n w y) : Pocket (m + n) (v + w) (x * y) :=
  h.mul_via g (norm_mul_le ..)

theorem left (h : Pocket m 0 x) (g : Pocket n w y) : Pocket (m + n) w (x * y) :=
  (h.mul g).mono (zero_add w).le

theorem right (h : Pocket m w x) (g : Pocket n 0 y) : Pocket (m + n) w (x * y) :=
  (h.mul g).mono (add_zero w).le

theorem one [NormOneClass E] : Pocket 0 0 (1 : E) := of_one norm_one.le

end

section
variable [NormedField E] [NormedAddCommGroup F] [NormedSpace E F]
  {x : E} {y : F}

theorem smul (h : Pocket m v x) (g : Pocket n w y) : Pocket (m + n) (v + w) (x • y) :=
  h.mul_via g (norm_smul_le ..)

theorem smul_left (h : Pocket m 0 x) (g : Pocket n w y) : Pocket (m + n) w (x • y) :=
  (h.smul g).mono (zero_add w).le

theorem smul_right (h : Pocket m w x) (g : Pocket n 0 y) : Pocket (m + n) w (x • y) :=
  (h.smul g).mono (add_zero w).le

end

section
variable [Norm E] [Norm F]

theorem prod_same {x : E} {y : F} (h : Pocket n w x) (g : Pocket n w y) :
    Pocket n w (x, y) := max_le h g

theorem fst {x : E × F} (h : Pocket n w x) : Pocket n w x.1 :=
  h.via (le_max_left ..)

theorem snd {x : E × F} (h : Pocket n w x) : Pocket n w x.2 :=
  h.via (le_max_right ..)

end

variable [Scale]

theorem complex {x : 𝓡} (h : Pocket n w x) : Pocket n w (x : 𝓒) :=
  h.via (by rw [norm_algebraMap'])

theorem real {x : 𝓒} (h : Pocket n w x) : Pocket n w (cre x) :=
  h.via (norm_cre_le _)

theorem powN (w : ℝ) : Pocket 0 w (cpowN w) :=
  of_exp (norm_cpowN w).le

end Pocket
end PressureFeedback.Stress

/-!
## Tubes

Lift pocket estimates to estimates on whole families.
Using the box amplitude gauge means we can charge primitives, etc.,
and changing weights (e.g. removing a weight to get a norm estimate)
is elementary.

These estimates are also used on bundles of such families, i.e.,
vectors, matrices or states; the bundle gauges are precisely the RD
ones used in the RF response conditions.
-/

namespace PressureFeedback.Stress
open Analysis.AsymptoticField

variable [Scale]

/-- A constant weight. -/
def fix (r : ℝ) : Weight := fun _ _ => r

end PressureFeedback.Stress

namespace PressureFeedback.SymbolAlgebra.A.GoodWeight

open Analysis.AsymptoticField
variable [Scale] {I : Type} {D : Dom I}

theorem fix {r : ℝ} : GoodWeight D (Stress.fix r) :=
  goodWeight_const ..

theorem zero : GoodWeight D 0 := fix (r := 0)

theorem add {v w} (h : GoodWeight D v) (g : GoodWeight D w) :
    GoodWeight D (v + w) where
  bound := by
    obtain ⟨a, ha⟩ := h.bound
    obtain ⟨b, hb⟩ := g.bound
    exact ⟨a + b, fun _ ht _ hx =>
      (abs_add_le ..).trans (add_le_add (ha _ ht _ hx) (hb _ ht _ hx))⟩
  causal t ht x hx s hs :=
    add_le_add (h.causal t ht x hx s hs) (g.causal t ht x hx s hs)
  stable _ ht _ hx _ hs _ hy :=
    congrArg₂ (· + ·) (h.stable _ ht _ hx _ hs _ hy) (g.stable _ ht _ hx _ hs _ hy)

end PressureFeedback.SymbolAlgebra.A.GoodWeight

namespace PressureFeedback.Stress
open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Matrix
open Real (exp)

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {D : Dom I}

/-- A bundle of box entries for gauges. -/
class Bundle {I : outParam Type} [Fintype I] [DecidableEq I]
    (D : outParam (Dom I)) (E : Type) [AddCommGroup E] where
  lift : Gauge (A D) → Gauge E
  step {g h : Gauge (A D)} {p q} :
    (∀ a, g.B a p → h.B a q) → ∀ x, (lift g).B x p → (lift h).B x q

namespace Bundle

instance : Bundle D (A D) := ⟨id, fun r => r⟩

instance : Bundle D (DifferentialLayer.Vec (A D)) :=
  ⟨Gauge.vec, fun r _ h i => r _ (h i)⟩

instance : Bundle D (DifferentialLayer.Mat3 (A D)) :=
  ⟨Gauge.mat3, fun r _ h i j => r _ (h i j)⟩

instance : Bundle D (DifferentialLayer.State (A D)) :=
  ⟨Gauge.state, fun r _ h => ⟨fun i => r _ (h.1 i), r _ h.2⟩⟩

end Bundle

variable [Params] {E : Type} [AddCommGroup E] [Bundle D E]

/-- A pocket bound on each fiber (and component). -/
def Tube (n : ℕ) (w : Weight) (x : E) : Prop :=
  (Bundle.lift (A.amp w)).B x (toll n)

variable {m n : ℕ} {v w : Weight} {r : ℝ}

namespace Tube
variable {x y : E}

theorem gauge (h : Tube n w x) : (Bundle.lift (A.amp w)).B x (toll n) := h

theorem pad (h : Tube m w x) (step : m ≤ n := by decide) : Tube n w x :=
  h.gauge.mono (toll_mono step)

theorem amp (h : Tube n w x) {q}
    (step : ∀ t z, toll n + w t z ≤ q + v t z) :
    (Bundle.lift (A.amp v)).B x q :=
  Bundle.step (fun _ g => Gauge.B.amp_change g (fun _ _ _ _ => step _ _)) x h

theorem lift (h : Tube n w x)
    (step : ∀ t z, w t z ≤ v t z) :
    Tube n v x :=
  h.amp (fun t z => add_le_add le_rfl (step t z))

theorem norm (h : Tube n (fix r) x) {q} (step : toll n + r ≤ q) :
    (Bundle.lift (Gauge.norm (A D))).B x q :=
  Bundle.step (g := A.amp (fix r)) (p := toll n)
    (fun _ g => (A.amp_const_iff.mp g).trans (Real.exp_le_exp.mpr step)) x h

theorem zero : Tube n w (0 : E) := (Bundle.lift _).zero

theorem add (h : Tube m w x) (g : Tube n w y) : Tube (max m n) w (x + y) :=
  (Bundle.lift _).add (h.pad (le_max_left ..)) (g.pad (le_max_right ..))

theorem add_same (h : Tube n w x) (g : Tube n w y) : Tube n w (x + y) :=
  h.gauge.add g

theorem neg (h : Tube n w x) : Tube n w (-x) := h.gauge.neg

theorem sub (h : Tube m w x) (g : Tube n w y) : Tube (max m n) w (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

theorem sum {ι : Type} {f : ι → E} {s : Finset ι}
    (h : ∀ i, Tube n w (f i)) : Tube n w (∑ i ∈ s, f i) :=
  Gauge.sum_bound _ (fun i _ => h i)

variable {a b : A D}

theorem get (h : Tube n w a) {z} (hz : z ∈ D.S) : Pocket n (w z.1 z.2.1) (a z) :=
  h z hz

theorem of_pocket (h : Pocket n r a) : Tube n (fix r) a := A.amp_const_iff.mpr h

theorem const {b : 𝓡} (h : Pocket n r b) : Tube n (fix r) (A.const b : A D) :=
  fun z _ => by rw [A.const_apply]; exact h

theorem one : Tube 0 0 (1 : A D) := fun _ _ => (Pocket.one (E := 𝓡))

theorem box (h : Tube n w a) : (A.amp w).B a (toll n) := h

theorem mul (h : Tube m v a) (g : Tube n w b) : Tube (m + n) (v + w) (a * b) := by
  rw [Tube, toll_add]
  exact Gauge.B.amp_mul h.box g

theorem drop_left (h : Tube n (0 + w) x) : Tube n w x := zero_add w ▸ h

theorem drop_right (h : Tube n (w + 0) x) : Tube n w x := add_zero w ▸ h

theorem swap (h : Tube n (v + w) x) : Tube n (w + v) x := add_comm v w ▸ h

theorem half (h : Tube n w a) : Tube n w ((1 / 2 : ℚ) • a) := by
  intro z hz
  rw [A.rat_smul_apply, Rat.smul_def, norm_mul]
  have half : ‖((1 / 2 : ℚ) : 𝓡)‖ = 1 := by norm_num
  rw [half, one_mul]
  exact h z hz

theorem prim (h : Tube n w a) (hw : A.GoodWeight D w) : Tube n w (A.prim a) :=
  Gauge.B.amp_prim h.box hw

theorem mean (h : Tube n w a) (i) : Tube n w (A.avg i a) :=
  Gauge.B.amp_avg h.box i

variable {V U : DifferentialLayer.Vec (A D)}
  {P Q : DifferentialLayer.Mat3 (A D)} {z : DifferentialLayer.State (A D)}

theorem val (h : Tube n w V) (i) : Tube n w (V i) := h i

theorem row (h : Tube n w P) (i) : Tube n w (P i) := h i

theorem entry (h : Tube n w P) (i j) : Tube n w (P i j) := h i j

theorem tr (h : Tube n w P) : Tube n w Pᵀ := fun i j => h j i

theorem dot (h : Tube m v V) (g : Tube n w U) : Tube (m + n) (v + w) (V ⬝ᵥ U) :=
  sum fun i => (h.val i).mul (g.val i)

theorem act (h : Tube m v P) (g : Tube n w V) : Tube (m + n) (v + w) (P *ᵥ V) :=
  fun i => (h.row i).dot g

theorem mat (h : Tube m v P) (g : Tube n w Q) : Tube (m + n) (v + w) (P * Q) :=
  fun i j => (h.row i).dot (g.tr.row j)

theorem sym (h : Tube m v V) (g : Tube n w U) : Tube (m + n) (v + w) (DifferentialLayer.odot V U) :=
  fun i j => ((h.val i).mul (g.val j)).add_same
    (mul_comm (V j) (U i) ▸ (h.val j).mul (g.val i) : Tube _ _ (U i * V j))

theorem id : Tube 0 0 (1 : DifferentialLayer.Mat3 (A D)) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact one
  · exact zero

theorem single (h : Tube n w a) (i) : Tube n w (Pi.single i a : DifferentialLayer.Vec (A D)) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact h
  · exact zero

theorem pair (h : Tube m w V) (g : Tube n w a) :
    Tube (max m n) w (V, a) :=
  ⟨h.pad (le_max_left ..), g.pad (le_max_right ..)⟩

theorem vel (h : Tube n w z) : Tube n w z.1 := h.1

theorem scalar (h : Tube n w z) : Tube n w z.2 := h.2

theorem smul_vec (h : Tube m v a) (g : Tube n w V) : Tube (m + n) (v + w) (a • V) :=
  fun i => h.mul (g.val i)

theorem smul_mat (h : Tube m v a) (g : Tube n w P) : Tube (m + n) (v + w) (a • P) :=
  fun i => h.smul_vec (g.row i)

theorem smul (h : Tube m v a) (g : Tube n w z) : Tube (m + n) (v + w) (a • z) :=
  ⟨h.smul_vec g.vel, h.mul g.scalar⟩

end Tube
end PressureFeedback.Stress

/-! ## Estimates in the studio -/

namespace PressureFeedback.SeedResponse.Visit
open NonlinearStack Analysis.AsymptoticField Stress
variable [Scale] {I : Type} [DecidableEq I] {s : Seat I} {w : World I}

/-- Weight on the visit. -/
def fee (z : Visit s w) (f : Weight) : ℝ :=
  f (z.t - w.start) (w.dx * z.q.1)

end PressureFeedback.SeedResponse.Visit

namespace PressureFeedback.Stress

open Analysis.AsymptoticField NonlinearStack SymbolAlgebra DifferentialLayer Matrix SeedResponse
open scoped FastCol Matrix.Norms.Elementwise
open Real (exp)

variable [Scale] [Params]

namespace Pocket

variable {a b : ℝ} {m n : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] {v : Fin 3 → E}

omit [Scale]

theorem pi (h : ∀ i, Pocket n a (v i)) : Pocket n a v :=
  (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr h

theorem val (h : Pocket n a v) (i) : Pocket n a (v i) :=
  h.via (norm_le_pi_norm ..)

end

variable {M : AsymptoticMatrix3}

theorem mat (h : ∀ i j, Pocket n a (M i j)) : Pocket n a M :=
  pi (v := fun i => M i) (fun i => pi (h i))

theorem act {u : VecC} (h : Pocket m a M) (g : Pocket n b u) :
    Pocket (m + n) (a + b) (SeedResponse.act M u) :=
  h.mul_via g (norm_mulVec_le_of_le (norm_cMat M).le le_rfl)

theorem half : Pocket 0 0 (2⁻¹ : 𝓡) :=
  of_one (by simp)

theorem gain : Pocket 0 Expo.gain ShearAmplifier.gain := powN _

end Pocket

namespace Tube

variable {I : Type} [Fintype I] [DecidableEq I]
  {w : World I} {s : SeedResponse.Seat I} {n : ℕ} {f : Weight}

variable {a : w.Sym} {u : DifferentialLayer.Vec w.Sym} {M : DifferentialLayer.Mat3 w.Sym}

theorem read (h : Tube n f a) (z : Visit s w) (x) :
    Pocket n (z.fee f) (z.read x a) :=
  h.get (z.world.here_mem.mpr (z.mem x))

theorem readM (h : Tube n f M) (z : Visit s w) (x) :
    Pocket n (z.fee f) (z.readM x M) :=
  Pocket.mat fun i j => (h.entry i j).read z x

theorem visits (l : s.Open w) (h : ∀ z : Visit s w, ∀ x,
    Pocket n (z.fee f) (z.read x a)) : Tube n f a := by
  intro p hp
  obtain ⟨z, x, e⟩ := Visit.visit l (l.world.there_mem.mpr hp)
  rw [← l.world.here_there p, e]
  exact h z x

theorem active (l : s.Open w) (d : s.Dark a)
    (h : ∀ z : Visit s w, z.Live → ∀ x, Pocket n (z.fee f) (z.read x a)) :
    Tube n f a :=
  visits l fun z x => by
    by_cases g : z.Live
    · exact h z g x
    · rw [d z g]; exact Pocket.zero

theorem notes {Z : DifferentialLayer.State w.Sym}
    (l : s.Open w) (d : DifferentialLayer.SPred s.Dark Z)
    (h : ∀ z : Visit s w, z.Live → ∃ v, z.Notes 1 Z v ∧ Pocket n (z.fee f) v) :
    Tube n f Z :=
  ⟨fun i => active l (d.1 i) fun z g x =>
      have ⟨_, b, k⟩ := h z g
      (k.fst.val i).via ((b.1 i).bound x),
   active l d.2 fun z g x =>
      have ⟨_, b, k⟩ := h z g
      k.snd.via (b.2.bound x)⟩

theorem adj (h : Tube n 0 M) : Tube (n + n) 0 M.adjugate := by
  intro i j
  rw [adjugate_entry]
  rw [sub_eq_add_neg]
  apply Tube.add_same
  · exact ((h.entry _ _).mul (h.entry _ _)).drop_left
  · exact ((h.entry _ _).mul (h.entry _ _)).drop_left.neg

theorem primitive (h : Tube n f u) (hf : A.GoodWeight w.box f) :
    Tube n f (A.prim ∘ u) :=
  fun i => (h.val i).prim hf

end Tube
end PressureFeedback.Stress
end

end OAI.MathematicalPhysics.NavierStokes
