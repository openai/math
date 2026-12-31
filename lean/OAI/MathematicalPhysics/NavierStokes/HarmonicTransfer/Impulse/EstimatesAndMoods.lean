module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.UpdateEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.PrimitiveFormOfEquations
public import Mathlib.Analysis.SpecificLimits.Normed
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Tube
import all OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

-- Private `all`: unfold boxLimit to project an iteration on pairs.

/-! # Estimates and moods -/

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
open Analysis.AsymptoticField

/-!
## Two-disc bookkeeping

The impulse solve will be applied in analytic discs of input data and we
also want agreement through the kick with the baseline. Think of a pair of
inputs whose outputs need to agree in this past too. Pursue estimates,
analytic dependence and this relation in a single pass by considering
*pairs* of discs, including constant discs.

A mood of a space of fields here is a closed subalgebra of its pairs.
Later, typical membership means both fields are real, periodic, belong to
certain symbolic classes and agree in the past.
-/

section

open Set Filter Topology
open scoped Pointwise

variable [Scale]

abbrev Probe := 𝓡 × Bool

def DiscEnd (w : 𝓡 → 𝓡) : Prop := Disc w ∧ ∀ z, ‖z‖ < 1 → ‖w z‖ < 1

/-- Closed algebra specifying good fields and a relation on them. -/
structure Mood (E : Type) [NormedRing E] [NormedAlgebra 𝓡 E] where
  alg : Subalgebra 𝓡 (Bool → E)
  closed : IsClosed (alg : Set (Bool → E))

variable {E F : Type} [NormedRing E] [NormedAlgebra 𝓡 E]
  [NormedRing F] [NormedAlgebra 𝓡 F]

/-- Analytic discs, taking values in the algebra with a norm bound `C`. -/
structure Good (m : Mood E) (f : Probe → E) (C : ℝ) : Prop where
  disc : ∀ b, Disc (fun z => f (z, b))
  mem : ∀ {z : 𝓡}, ‖z‖ < 1 → (fun b => f (z, b)) ∈ m.alg
  norm : ∀ {z : 𝓡}, ‖z‖ < 1 → ∀ b, ‖f (z, b)‖ ≤ C

namespace Good

variable {m : Mood E} {f g : Probe → E} {A B : ℝ}

lemma nonneg (hf : Good m f A) : 0 ≤ A :=
  (norm_nonneg _).trans (hf.norm (z := 0) (by simp) false)

lemma mono (hf : Good m f A) (h : A ≤ B) : Good m f B :=
  { hf with norm := fun hz b => (hf.norm hz b).trans h }

lemma reparam (hf : Good m f A) {w} (hw : DiscEnd w) :
    Good m (fun z => f (w z.1, z.2)) A :=
  ⟨fun b => (hf.disc b).compose_open hw.1 hw.2,
    fun hz => hf.mem (hw.2 _ hz), fun hz => hf.norm (hw.2 _ hz)⟩

lemma const (x : E) (hx : (fun _ => x) ∈ m.alg) (hx' : ‖x‖ ≤ A) :
    Good m (fun _ => x) A :=
  ⟨fun _ => .const _, fun _ => hx, fun _ _ => hx'⟩

lemma zero : Good m (fun _ => 0) 0 :=
  const _ m.alg.zero_mem (by simp)

lemma one [NormOneClass E] : Good m (fun _ => 1) 1 :=
  const _ m.alg.one_mem norm_one.le

lemma congr (hf : Good m f A) (h : ∀ z : 𝓡, ‖z‖ < 1 → ∀ b, g (z, b) = f (z, b)) :
    Good m g A where
  disc b := (hf.disc b).congr (fun z hz => (h z hz b).symm)
  mem hz := by simp_rw [h _ hz]; exact hf.mem hz
  norm hz := by simp_rw [h _ hz]; exact hf.norm hz

lemma add [IsUltrametricDist E] (hf : Good m f A) (hg : Good m g B) :
    Good m (fun z => f z + g z) (max A B) :=
  ⟨fun b => (hf.disc b).add (hg.disc b),
    fun hz => m.alg.add_mem (hf.mem hz) (hg.mem hz),
    fun hz b => (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le_max (hf.norm hz b) (hg.norm hz b))⟩

lemma neg (hf : Good m f A) : Good m (fun z => -f z) A :=
  ⟨fun b => (hf.disc b).neg, fun hz => m.alg.neg_mem (hf.mem hz),
    fun hz b => (norm_neg _).trans_le (hf.norm hz b)⟩

lemma sub [IsUltrametricDist E] (hf : Good m f A) (hg : Good m g B) :
    Good m (fun z => f z - g z) (max A B) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul (hf : Good m f A) (hg : Good m g B) :
    Good m (fun z => f z * g z) (A * B) :=
  ⟨fun b => (hf.disc b).mul (hg.disc b),
    fun hz => m.alg.mul_mem (hf.mem hz) (hg.mem hz),
    fun hz b => (norm_mul_le ..).trans (mul_le_mul (hf.norm hz b) (hg.norm hz b)
      (norm_nonneg _) hf.nonneg)⟩

lemma smul (hf : Good m f A) (x : 𝓡) :
    Good m (fun z => x • f z) (‖x‖ * A) :=
  ⟨fun b => (Disc.const x).smul (hf.disc b),
    fun hz => m.alg.toSubmodule.smul_mem _ (hf.mem hz),
    fun hz b => (norm_smul ..).trans_le
      (mul_le_mul_of_nonneg_left (hf.norm hz b) (norm_nonneg _))⟩

variable [IsUltrametricDist E]

lemma of_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {u : ι → Probe → E}
    (hu : ∀ i, Good m (u i) A)
    (h : ∀ {z : 𝓡}, ‖z‖ < 1 → ∀ b, Tendsto (fun i => u i (z, b)) l (𝓝 (f (z, b)))) :
    Good m f A :=
  ⟨fun b => Disc.of_tendsto (fun i => (hu i).disc b) (fun _ hz => h hz b),
    fun hz => m.closed.mem_of_tendsto (tendsto_pi_nhds.mpr (h hz))
      (Eventually.of_forall fun i => (hu i).mem hz),
    fun hz b => le_of_tendsto (h hz b).norm
      (Eventually.of_forall fun i => (hu i).norm hz b)⟩

lemma sum {ι : Type*} (s : Finset ι) {u : ι → Probe → E}
    (hu : ∀ i, Good m (u i) A) (ha : 0 ≤ A) :
    Good m (fun z => ∑ i ∈ s, u i z) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (m := m)).mono ha
  | insert i s hi ih => simpa [hi] using (hu i).add ih

lemma tsum {ι : Type*} [Countable ι] {u : ι → Probe → E}
    (hu : ∀ i, Good m (u i) A)
    (hs : ∀ {z : 𝓡}, ‖z‖ < 1 → ∀ b, Summable (fun i => u i (z, b))) (ha : 0 ≤ A) :
    Good m (fun z => ∑' i, u i z) A :=
  of_limit (l := atTop) (fun s => sum s hu ha) (fun hz b => (hs hz b).hasSum)

end Good

/-- An operator respects moods with cost `C`. -/
structure Works (m : Mood E) (n : Mood F) (L : E → F) (C : ℝ) : Prop where
  map : ∀ {f A}, Good m f A → Good n (fun z => L (f z)) (C * A)

lemma Works.clm {m : Mood E} {n : Mood F}
    {C : ℝ} (L : E →L[𝓡] F)
    (h : ∀ u ∈ m.alg, (fun b => L (u b)) ∈ n.alg)
    (hb : ∀ u ∈ m.alg, ∀ b, ‖L (u b)‖ ≤ C * ‖u b‖) (hc : 0 ≤ C) :
    Works m n L C :=
  ⟨fun hf => ⟨fun b => (hf.disc b).map L,
    fun hz => h _ (hf.mem hz),
    fun hz b => (hb _ (hf.mem hz) b).trans
      (mul_le_mul_of_nonneg_left (hf.norm hz b) hc)⟩⟩

end

/-!
### Paired box solve

Weights on finitely many registers. The hypotheses on an update are
single-pass: applied to good pairs, produce strictly smaller good pairs.
The conclusion refers to the same canonical answer for each single input
(`boxLimit`); by convergence this also rewrites easily at a known zero
solution.
-/

section

open Set Filter Topology
open scoped Pointwise

variable [Scale]

omit [Scale] in
lemma boxLimit_zero {X : Type} [NormedAddCommGroup X]
    {f : X → X} (h : f 0 = 0) : boxLimit f = 0 := by
  apply Tendsto.limUnder_eq
  simp_rw [Function.iterate_fixed h]
  exact tendsto_const_nhds

variable {ι : Type} [Fintype ι] {E : ι → Type}
  [∀ i, NormedRing (E i)] [∀ i, NormedAlgebra 𝓡 (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, CompleteSpace (E i)]

namespace PairSolve

variable (m : ∀ i, Mood (E i)) (r : ι → ℝ)

private def cube : Set (∀ i, Bool → E i) :=
  {u | ∀ i, u i ∈ (Metric.closedBall 0 (r i) ∩ (m i).alg)}

omit [∀ i, CompleteSpace (E i)] in
private lemma isBox (hr : ∀ i, 0 ≤ r i) : IsBox (cube m r) := by
  refine IsBox.pi' (fun i =>
    (IsBox.closedBall (hr i)).inter_closed ?_ (m i).closed)
  exact ⟨(m i).alg.zero_mem, fun _ _ => (m i).alg.add_mem,
    fun _ _ _ => (m i).alg.toSubmodule.smul_mem _⟩

private def wrap (v : Probe → ∀ i, E i) (z : 𝓡) (i : ι) (b : Bool) := v (z, b) i

omit [∀ i, IsUltrametricDist (E i)] [∀ i, CompleteSpace (E i)] in
private lemma iff_wrap (hr : ∀ i, 0 ≤ r i) (v : Probe → ∀ i, E i) :
    (∀ i, Good (m i) (fun p => v p i) (r i)) ↔
      Disc (wrap v) ∧ ∀ z : 𝓡, ‖z‖ < 1 → wrap v z ∈ cube m r := by
  constructor
  · intro h
    exact ⟨Disc.pi (fun i => Disc.pi (h i).disc), fun z hz i =>
      ⟨mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (hr i)).mpr
        ((h i).norm hz)), (h i).mem hz⟩⟩
  · rintro ⟨hd, h⟩ i
    exact ⟨fun b => (hd.apply i).apply b, fun hz => (h _ hz i).2, fun hz =>
      (pi_norm_le_iff_of_nonneg (hr i)).mp (mem_closedBall_zero_iff.mp (h _ hz i).1)⟩

omit [Fintype ι] [∀ i, IsUltrametricDist (E i)] [∀ i, CompleteSpace (E i)] in
private lemma scale {θ : 𝓡} (hθ : θ ≠ 0) :
    cube m (fun i => ‖θ‖ * r i) ⊆ θ • cube m r := by
  intro u hu
  rw [← smul_inv_smul₀ hθ u]
  apply smul_mem_smul_set
  intro i
  refine ⟨mem_closedBall_zero_iff.mpr ?_, (m i).alg.toSubmodule.smul_mem _ (hu i).2⟩
  rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hθ)]
  exact mem_closedBall_zero_iff.mp (hu i).1

/-- A canonical limit inherits goodness of the update and solves
the fixed point equations. The update hypothesis `h` includes the case
of freezing its parameter (`w` constant). -/
theorem solve (hr : ∀ i, 0 ≤ r i) {θ : 𝓡} (hθ : θ ≠ 0) (hlt : ‖θ‖ < 1)
    (F : Probe → (∀ i, E i) → ∀ i, E i)
    (h : ∀ w : 𝓡 → 𝓡, DiscEnd w →
      ∀ v : Probe → ∀ i, E i,
        (∀ i, Good (m i) (fun p => v p i) (r i)) →
        ∀ i, Good (m i) (fun p => F (w p.1, p.2) (v p) i) (‖θ‖ * r i)) :
    (∀ i, Good (m i) (fun p => boxLimit (F p) i) (r i)) ∧
    ∀ p : Probe, ‖p.1‖ < 1 → F p (boxLimit (F p)) = boxLimit (F p) := by
  let S := {z : 𝓡 | ‖z‖ < 1}
  let B := cube m r
  let proj (b : Bool) (y : ∀ i, Bool → E i) i := y i b
  let T (z : 𝓡) y i b := F (z, b) (proj b y) i
  have hb := isBox m r hr
  have step (u : 𝓡 → _) (du : Disc u) (mu : ∀ x, ‖x‖ < 1 → u x ∈ S ×ˢ B) :
      Disc (Function.uncurry T ∘ u) ∧ ∀ x, ‖x‖ < 1 → Function.uncurry T (u x) ∈ θ • B := by
    have hd := h (fun x => (u x).1) ⟨du.fst, fun x hx => (mu x hx).1⟩
      (fun p => proj p.2 (u p.1).2)
      ((iff_wrap m r hr _).mpr ⟨du.snd, fun x hx => (mu x hx).2⟩)
    obtain ⟨d, e⟩ := (iff_wrap m _ (fun i => mul_nonneg (norm_nonneg θ) (hr i)) _).mp hd
    exact ⟨d, fun x hx => scale m r hθ (e x hx)⟩
  obtain ⟨rig, spec⟩ := hb.boxLimit_spec (s := S) T (fun u du mu => (step u du mu).1) hlt
    (fun z hz y hy => (step _ (.const (z, y)) (fun _ _ => ⟨hz, hy⟩)).2 0 (by simp))
  -- Iteration from zero projects to iteration for each field of the pair.
  have eq {z} (hz : z ∈ S) (b) : boxLimit (F (z, b)) = proj b (boxLimit (T z)) := by
    apply Tendsto.limUnder_eq
    have semi : Function.Semiconj (proj b) (T z) (F (z, b)) := fun _ => rfl
    have cont : Continuous (proj b) := by unfold proj; fun_prop
    apply ((cont.tendsto _).comp ((spec z hz).2.2 0 hb.zero)).congr
    exact fun n => semi.iterate_right n 0
  constructor
  · have e z (hz : z ∈ S) : wrap (fun p => boxLimit (F p)) z = boxLimit (T z) :=
      funext fun i => funext fun b => congrFun (eq hz b) i
    exact (iff_wrap m r hr _).mpr
      ⟨(rig Disc.id (fun _ hz => hz)).congr (fun z hz => (e z hz).symm),
        fun z hz => (e z hz).symm ▸ hb.smul_subset hlt.le (spec z hz).1⟩
  · rintro ⟨z, b⟩ hz
    rw [eq hz b]
    exact congrArg (proj b) (spec z hz).2.1

end PairSolve

end

/-!
## Two rows of estimates

Good pairs mean estimates with analytic dependence. Some terms in the
impulse update need estimates for their time derivatives too, hence a row of
values and one of time derivatives. Simple combinators to keep derivations
short.
-/

open FiberEquations
section

variable [Scale]

variable {A B : Space} {m : Mood A} {f g : Probe → A} {c d : ℝ}

lemma Good.sq (h : Good m f c) : Good m (fun p => (f p) ^ 2) (c * c) := by
  simp only [pow_two]
  exact h.mul h

lemma Good.pow (h : Good m f c) (n : ℕ) : Good m (fun p => (f p) ^ n) (c ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Good.one (m := m))
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma Good.frac (h : Good m f c) (n : ℕ) (hn : n ≠ 0) :
    Good m (fun p => (n : 𝓒)⁻¹ • f p) c := by
  have := h.smul ((n : 𝓡)⁻¹)
  rw [norm_inv, norm_natCast_col hn, inv_one, one_mul] at this
  simp only [← IsScalarTower.algebraMap_smul 𝓒 (R := 𝓡), map_inv₀, map_natCast] at this
  exact this

lemma Good.half (h : Good m f c) : Good m (fun p => (2 : 𝓒)⁻¹ • f p) c := by
  simpa using h.frac 2 (by decide)

lemma approx_unit {x y : A} (h : ‖1 - x * y‖ < 1) : IsUnit x :=
  (IsUnit.mul_iff.mp (show IsUnit (x * y) from by simpa using isUnit_one_sub_of_norm_lt_one h)).1

lemma Good.inverse {e : Probe → A}
    (ha : Good m g 1) (he : Good m e c) (hc : c < 1) (hh : ∀ p, e p = 1 - f p * g p) :
    Good m (fun p => Ring.inverse (f p)) 1 := by
  have hs {z : 𝓡} (hz : ‖z‖ < 1) b :=
    summable_geometric_of_norm_lt_one ((he.norm hz b).trans_lt hc)
  have h := ha.mul (Good.tsum
    (fun n => (he.pow n).mono (pow_le_one₀ he.nonneg hc.le)) (@hs) zero_le_one)
  rw [mul_one] at h
  refine h.congr (fun z hz b => ?_)
  have hu : IsUnit (f (z, b)) :=
    approx_unit ((hh (z, b)) ▸ ((he.norm hz b).trans_lt hc))
  apply hu.mul_right_inj.mp
  rw [Ring.mul_inverse_cancel _ hu, ← mul_assoc, ← sub_sub_cancel (1 : A) (f _ * _), ← hh]
  exact (hs hz b).one_sub_mul_tsum_pow.symm

/-- Mood with derivative. -/
structure Watch (A : Space) (t : A →L[𝓒] A) where
  m : Mood A
  dt_mul : ∀ f g, t (f * g) = t f * g + f * t g

variable {t : A →L[𝓒] A} {u : B →L[𝓒] B}
  {w : Watch A t} {v : Watch B u} {e k : ℝ}

lemma Watch.dt_one (w : Watch A t) : t 1 = 0 := by
  simpa using (w.dt_mul 1 1).symm

/-- Track the field with cost c and its time derivative with cost d. -/
structure Jet (w : Watch A t) (f : Probe → A) (c d : ℝ) : Prop where
  val : Good w.m f c
  dt : Good w.m (fun p => t (f p)) d

/-- Operator also working for jets. -/
structure Moves (w : Watch A t) (v : Watch B u) (L : A → B) (c : ℝ) : Prop
    extends Works w.m v.m L c where
  comm : ∀ f, u (L f) = L (t f)

namespace Jet

lemma map (hf : Jet w f c d) {L : A → B} (h : Moves w v L k) :
    Jet v (fun p => L (f p)) (k * c) (k * d) :=
  ⟨h.map hf.val, by simp only [h.comm]; exact h.map hf.dt⟩

lemma mono (hf : Jet w f c d) (h : c ≤ e) (h' : d ≤ k) : Jet w f e k :=
  ⟨hf.val.mono h, hf.dt.mono h'⟩

lemma zero : Jet w (fun _ => 0) 0 0 :=
  ⟨.zero, by simp only [map_zero]; exact .zero⟩

lemma one : Jet w (fun _ => 1) 1 0 :=
  ⟨.one, by simp only [w.dt_one]; exact .zero⟩

lemma add (hf : Jet w f c d) (hg : Jet w g e k) :
    Jet w (fun p => f p + g p) (max c e) (max d k) :=
  ⟨hf.val.add hg.val, by simp only [map_add]; exact hf.dt.add hg.dt⟩

lemma sub (hf : Jet w f c d) (hg : Jet w g e k) :
    Jet w (fun p => f p - g p) (max c e) (max d k) :=
  ⟨hf.val.sub hg.val, by simp only [map_sub]; exact hf.dt.sub hg.dt⟩

lemma mul (hf : Jet w f c d) (hg : Jet w g e k) :
    Jet w (fun p => f p * g p) (c * e) (max (d * e) (c * k)) :=
  ⟨hf.val.mul hg.val, by simp only [w.dt_mul]
                         exact (hf.dt.mul hg.val).add (hf.val.mul hg.dt)⟩

lemma sq (hf : Jet w f c d) : Jet w (fun p => (f p) ^ 2) (c * c) (d * c) := by
  simpa only [pow_two, mul_comm c d, max_self] using hf.mul hf

lemma inverse (hf : Jet w f c d) {r : Probe → A}
    (ha : Good w.m g 1) (he : Good w.m r e) (hc : e < 1) (hh : ∀ p, r p = 1 - f p * g p) :
    Jet w (fun p => Ring.inverse (f p)) 1 d := by
  have h := ha.inverse he hc hh
  refine ⟨h, ?_⟩

  have k := (h.mul (hf.dt.mul h)).neg
  rw [mul_one, one_mul] at k
  refine k.congr (fun z hz b => ?_)
  have hu : IsUnit (f (z, b)) :=
    approx_unit ((hh (z, b)) ▸ ((he.norm hz b).trans_lt hc))
  have ht := w.dt_mul (f (z, b)) (Ring.inverse (f (z, b)))
  rw [Ring.mul_inverse_cancel _ hu, w.dt_one] at ht
  apply hu.mul_right_inj.mp
  rw [mul_neg, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ht.symm)

end Jet

/-- Estimates on selected triples. -/
structure Trio (m : Mood A) (v : Probe → Trip A) (c : ℝ) : Prop where
  r : Good m (fun p => (v p).r) c
  z : Good m (fun p => (v p).z) c
  a : Good m (fun p => (v p).a) c

structure TriJet (w : Watch A t) (v : Probe → Trip A) (c d : ℝ) : Prop where
  r : Jet w (fun p => (v p).r) c d
  z : Jet w (fun p => (v p).z) c d
  a : Jet w (fun p => (v p).a) c d

variable {x y : Probe → Trip A}

lemma Trio.mono (h : Trio m x c) (hc : c ≤ d) : Trio m x d :=
  ⟨h.r.mono hc, h.z.mono hc, h.a.mono hc⟩

lemma TriJet.mono (h : TriJet w x c d) (hc : c ≤ e) (hd : d ≤ k) : TriJet w x e k :=
  ⟨h.r.mono hc hd, h.z.mono hc hd, h.a.mono hc hd⟩

lemma TriJet.val (h : TriJet w x c d) : Trio w.m x c := ⟨h.r.val, h.z.val, h.a.val⟩

lemma TriJet.dt (h : TriJet w x c d) : Trio w.m (fun p => (x p).via t) d :=
  ⟨h.r.dt, h.z.dt, h.a.dt⟩

lemma Trio.add (h : Trio m x c) (h' : Trio m y d) :
    Trio m (fun p => x p + y p) (max c d) :=
  ⟨h.r.add h'.r, h.z.add h'.z, h.a.add h'.a⟩

lemma Trio.sub (h : Trio m x c) (h' : Trio m y d) :
    Trio m (fun p => x p - y p) (max c d) :=
  ⟨h.r.sub h'.r, h.z.sub h'.z, h.a.sub h'.a⟩

lemma TriJet.add (h : TriJet w x c d) (h' : TriJet w y e k) :
    TriJet w (fun p => x p + y p) (max c e) (max d k) :=
  ⟨h.r.add h'.r, h.z.add h'.z, h.a.add h'.a⟩

lemma Trio.via {n : Mood B} (h : Trio m x c) (L : Probe → A → B)
    (hL : ∀ {f}, Good m f c → Good n (fun p => L p (f p)) d) :
    Trio n (fun p => (x p).via (L p)) d :=
  ⟨hL h.r, hL h.z, hL h.a⟩

lemma TriJet.via (h : TriJet w x c d) (L : Probe → A → B)
    (hL : ∀ {f}, Jet w f c d → Jet v (fun p => L p (f p)) e k) :
    TriJet v (fun p => (x p).via (L p)) e k :=
  ⟨hL h.r, hL h.z, hL h.a⟩

lemma Trio.square (h : Trio m x c) : Good m (fun p => (x p).square) (c * c) := by
  simpa only [Trip.square, max_self] using (h.r.sq.add h.z.sq).add h.a.sq

lemma TriJet.square (h : TriJet w x c d) :
    Jet w (fun p => (x p).square) (c * c) (d * c) := by
  simpa only [Trip.square, max_self] using (h.r.sq.add h.z.sq).add h.a.sq

end

/-!
## Background sizes and geometric estimates
-/

section

variable [Scale]

/- Ultranorms for geometry and for trials in the impulse iteration. -/

/-- Height / thickness bound (`mild`: slope bound). -/
def thin := Real.exp (-0.20)
def mild := Real.exp (-0.06)
lemma norm_K_pos : 0 < ‖K‖ := norm_pos_iff.mpr (cpowN_pos _).ne'
def raw := scalePowerNorm 0.002
/-- Typical layer field size. -/
def pocket := scalePowerNorm 0.0022

def low := scalePowerNorm 0.015
/-- Time derivative bound for b. -/
def high := scalePowerNorm 0.045
def large := scalePowerNorm 0.1
def jumpCap := Real.exp (-0.17) * high
def windCap := ‖K‖ * jumpCap

def duration := scalePowerNorm (-0.96)
abbrev gain : 𝓡 := cpowN (-0.01)

/-- Register budget in iteration. -/
def cap : Reg → ℝ
  | .br | .bz | .ba => high
  | .k => large
  | .j | .lx | .la => jumpCap
  | _ => low

variable {A : Space}

structure MetricOK (s : Sheet A) (w : Watch A s.dt) : Prop where
  mul_gi : s.g 0 * s.gi = 1
  ri : Jet w (fun _ => s.ri) 1 0
  gi : Jet w (fun _ => s.gi) 1 0
  ei : Good w.m (fun _ => s.ei) 1
  ex : Jet w (fun _ => s.ex) 1 0
  ez : Jet w (fun _ => s.ez) 1 0
  nr : Jet w (fun _ => s.w.nr) 1 0
  nz : Jet w (fun _ => s.w.nz) 1 0
  dxnr : Jet w (fun _ => s.dx s.w.nr) 1 0
  dxnz : Jet w (fun _ => s.dx s.w.nz) 1 0

structure LowGraph (s : Sheet A) (w : Watch A s.dt) (h : Probe → A) : Prop where
  size : Jet w h thin low
  dx : Jet w (fun p => s.dx (h p)) mild (raw * low)
  da : Jet w (fun p => s.da (h p)) mild (raw * low)

variable {s : Sheet A} {w : Watch A s.dt} {h : Probe → A} {v : Probe → Trip A}

lemma LowGraph.one (H : LowGraph s w h) : Jet w h 1 low :=
  H.size.mono (by tfast) le_rfl

lemma Good.norm_const {m : Mood A} {x : A} {c}
    (h : Good m (fun _ => x) c) : ‖x‖ ≤ c :=
  h.norm (z := 0) (by simp) false

-- Normalized area coefficients.
def Sheet.c₂ (s : Sheet A) := s.ri * s.w.q s.dx
def Sheet.c₃ (s : Sheet A) := s.ri * s.w.c s.dx

namespace MetricOK

variable (M : MetricOK s w)
include M

lemma er (H : Jet w h 1 low) : Jet w (fun p => s.w.er s.dx (h p)) 1 low :=
  (M.ex.add (H.mul M.dxnr)).mono (by tfast) (by tfast)

lemma ezAt (H : Jet w h 1 low) : Jet w (fun p => s.w.ez s.dx (h p)) 1 low :=
  (M.ez.add (H.mul M.dxnz)).mono (by tfast) (by tfast)

lemma c (H : Jet w h 1 low) : Jet w (fun p => s.c (h p)) 1 low :=
  (Jet.one.add ((H.mul M.nr).mul M.ri)).mono (by tfast) (by tfast)

lemma g (H : Jet w h 1 low) : Jet w (fun p => s.g (h p)) 1 low :=
  ((M.nr.mul (M.ezAt H)).sub (M.nz.mul (M.er H))).mono (by tfast) (by tfast)

lemma dc (H : LowGraph s w h) : Jet w (fun p => s.dc (h p)) thin low :=
  ((H.size.mul M.nr).mul M.ri).mono (by tfast) (by tfast)

lemma gSlope : Good w.m (fun _ => s.w.gSlope s.dx) 1 :=
  ((M.nr.val.mul M.dxnz.val).sub (M.nz.val.mul M.dxnr.val)).mono (by simp)

lemma gZero : Good w.m (fun _ => s.g 0) 1 :=
  (M.g (Jet.zero.mono (by tfast) (by tfast))).val

lemma c₂ (hr : s.ri * s.w.R = 1) : Good w.m (fun _ => s.c₂) 1 := by
  simp only [Sheet.c₂, Wall.q, mul_smul_comm, mul_add, ← mul_assoc, hr, one_mul]
  exact (((M.ri.val.mul M.nr.val).mul M.gZero).add M.gSlope).half.mono (by simp)

lemma c₃ : Good w.m (fun _ => s.c₃) 1 := by
  simp only [Sheet.c₃, Wall.c, mul_smul_comm, ← mul_assoc]
  simpa using ((M.ri.val.mul M.nr.val).mul M.gSlope).frac 3 (by decide)

lemma error (H : Jet w h thin low) :
    Good w.m (fun p => 1 - s.sig (h p) * s.gi) thin := by
  have e (x : A) : 1 - s.sig x * s.gi =
      -((s.dc x * s.g x + x * s.w.gSlope s.dx) * s.gi) := by
    have hg : s.g x = s.g 0 + s.w.gSlope s.dx * x := s.w.g_affine ..
    simp only [Sheet.sig, Sheet.c, hg]
    linear_combination -M.mul_gi
  simp only [e]
  have gh := M.g (H.mono (by tfast) le_rfl)
  have dh := (H.val.mul M.nr.val).mul M.ri.val
  exact (((dh.mul gh.val).add (H.val.mul M.gSlope)).mul M.gi.val).neg.mono (by tfast)

lemma inv (H : Jet w h thin low) :
    Jet w (fun p => s.inv (h p)) 1 low := by
  have H' := H.mono (show thin ≤ 1 by tfast) le_rfl
  have hs : Jet w (fun p => s.sig (h p)) 1 low :=
    ((M.c H').mul (M.g H')).mono (by tfast) (by tfast)
  exact hs.inverse M.gi.val (M.error H) (by tfast) (fun _ => rfl)

lemma da (H : LowGraph s w h) :
    Jet w (fun p => s.da' (h p)) mild (raw * low) :=
  (M.ri.mul H.da).mono (by tfast) (by tfast)

lemma fxJet (H : Jet w h 1 low) (V : TriJet w v pocket high) :
    Jet w (fun p => s.fx (h p) (v p)) pocket high :=
  ((M.c H).mul ((M.nr.mul V.z).sub (M.nz.mul V.r))).mono (by tfast) (by tfast)

lemma faJet (H : Jet w h 1 low) (V : TriJet w v pocket high) :
    Jet w (fun p => s.fa (h p) (v p)) pocket high :=
  ((M.g H).mul V.a).mono (by tfast) (by tfast)

lemma fx (H : LowGraph s w h) (V : Trio w.m v pocket) :
    Good w.m (fun p => s.fx (h p) (v p)) pocket :=
  ((M.c H.one).val.mul ((M.nr.val.mul V.z).sub (M.nz.val.mul V.r))).mono (by tfast)

lemma fa (H : LowGraph s w h) (V : Trio w.m v pocket) :
    Good w.m (fun p => s.fa (h p) (v p)) pocket :=
  ((M.g H.one).val.mul V.a).mono (by tfast)

lemma perpJet {c d : ℝ} (V : TriJet w v c d) :
    Jet w (fun p => s.perp (v p)) c d := by
  have h : 0 ≤ d := V.z.dt.nonneg
  simpa only [Sheet.perp, zero_mul, one_mul, max_eq_right h, max_self] using
    (M.ez.mul V.r).sub (M.ex.mul V.z)

lemma perp {c : ℝ} (V : Trio w.m v c) : Good w.m (fun p => s.perp (v p)) c := by
  simpa only [Sheet.perp, one_mul, max_self] using
    (M.ez.val.mul V.r).sub (M.ex.val.mul V.z)

lemma defect (H : LowGraph s w h) (V : TriJet w v pocket high) :
    Jet w (fun p => s.defect (h p) (v p)) pocket (mild * high) := by
  have h₁ := (M.dc H).mul (M.perpJet V)
  have h₂ := ((M.c H.one).mul H.size).mul ((M.dxnz.mul V.r).sub (M.dxnr.mul V.z))
  have h₃ := H.dx.mul (M.fxJet H.one V)
  have h₄ := (M.da H).mul (M.faJet H.one V)
  exact (((h₁.add h₂).sub h₃).sub h₄).mono (by tfast) (by tfast)

lemma flux (H : LowGraph s w h) (V : Trio w.m v pocket) :
    Good w.m (fun p => s.flux (h p) (v p)) pocket := by
  have h₁ := (M.dc H).val.mul (M.perp V)
  have h₂ := ((M.c H.one).val.mul H.size.val).mul
    ((M.dxnz.val.mul V.r).sub (M.dxnr.val.mul V.z))
  have h₃ := H.dx.val.mul (M.fx H V)
  have h₄ := (M.da H).val.mul (M.fa H V)
  exact ((M.perp V).add (((h₁.add h₂).sub h₃).sub h₄)).mono (by tfast)

lemma tan {c : ℝ} (V : Trio w.m v c) : Good w.m (fun p => s.tan (v p)) c := by
  simpa only [Sheet.tan, one_mul, max_self] using
    (M.ex.val.mul V.r).add (M.ez.val.mul V.z)

lemma normal {c : ℝ} (V : Trio w.m v c) : Good w.m (fun p => s.w.normal (v p)) c := by
  simpa only [Wall.normal, one_mul, max_self] using
    (M.nr.val.mul V.r).add (M.nz.val.mul V.z)

lemma slopeX (H : LowGraph s w h) (V : Trio w.m v high) :
    Good w.m (fun p => s.slopeX (h p) (v p)) (mild * high) :=
  ((H.size.val.mul ((M.dxnr.val.mul V.r).add (M.dxnz.val.mul V.z))).add
    (H.dx.val.mul (M.normal V))).mono (by tfast)

lemma slopeA (H : LowGraph s w h) (V : Trio w.m v high) :
    Good w.m (fun p => s.slopeA (h p) (v p)) (mild * high) :=
  (((M.dc H).val.mul V.a).add ((M.da H).val.mul (M.normal V))).mono (by tfast)

lemma resolve {c : ℝ} {x a n : Probe → A} (hx : Good w.m x c)
    (ha : Good w.m a c) (hn : Good w.m n c) :
    Trio w.m (fun p => s.resolve (x p) (a p) (n p)) c :=
  ⟨(M.ei.mul ((M.ex.val.mul hx).add (M.ez.val.mul hn))).mono (by simp),
    (M.ei.mul ((M.ez.val.mul hx).sub (M.ex.val.mul hn))).mono (by simp), ha⟩

end MetricOK

end

/-!
## Estimates for vacuum evaluation and primitives
-/

section

variable [Scale] {B C : Space} {m : Mood B} {n : Mood C}

lemma Works.cheap_comp {A : Space} {w : Mood A} {f : C → B} {g : A → C}
    (hf : Works n m f 1) (hg : Works w n g 1) :
    Works w m (fun x => f (g x)) 1 :=
  ⟨fun h => (hf.map (hg.map h)).mono (one_mul _).le⟩

lemma Good.hasSum {u : ℕ → Probe → B} {v : Probe → B} {r : ℝ}
    (hu : ∀ k, Good m (u k) r)
    (hs : ∀ {z : 𝓡}, ‖z‖ < 1 → ∀ b, HasSum (fun k => u k (z, b)) (v (z, b))) :
    Good m v r :=
  (Good.tsum hu (fun hz b => (hs hz b).summable) (hu 0).nonneg).congr
    (fun _ hz b => (hs hz b).tsum_eq.symm)

/-- Trace and height-derivative costs; hence evaluation and primitive. -/
structure Gust (m : Mood B) (n : Mood C) (t : Tube B C) : Prop where
  tr : Works n m t.tr 1
  dh : Works n n t.dh Column.reach⁻¹

namespace Gust

variable {t : Tube B C} {f : Probe → C} {a : ℝ}
  (h : Gust m n t)
include h

variable {x : Probe → B}

lemma term (hx : Good m x thin) (hf : Good n f a) (k) :
    Good m (fun p => t.term (x p) k (f p)) a := by
  induction k generalizing f a with
  | zero =>
    simp only [t.term_zero]
    exact (h.tr.map hf).mono (one_mul _).le
  | succ k ih =>
    simp only [t.term_succ, t.intTerm_apply]
    refine ((hx.mul (ih (h.dh.map hf))).frac _ (Nat.succ_ne_zero _)).mono ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hf.nonneg (by tfast)

variable [t.Sound]

lemma eval (hx : Good m x thin) (hf : Good n f a) :
    Good m (fun p => t.eval (x p) (f p)) a :=
  Good.hasSum (h.term hx hf)
    (fun hz b => t.hasSum_eval ((hx.norm hz b).trans_lt (by tfast)) _)

lemma prim (hx : Good m x thin) (hf : Good n f a) :
    Good m (fun p => t.prim (x p) (f p)) (thin * a) :=
  Good.hasSum (fun k => show Good m (fun p => t.intTerm (x p) k (f p)) _ from
      (hx.mul (h.term hx hf k)).frac _ (Nat.succ_ne_zero _))
    (fun hz b => t.hasSum_prim ((hx.norm hz b).trans_lt (by tfast)) _)

omit h
variable {D : C →L[𝓒] C} {d : B →L[𝓒] B} {w : Watch B d} {v : Watch C D}

lemma evalJet (h : Gust w.m v.m t) (p : t.Pair D d)
    (hx : Jet w x thin low) (hf : Jet v f pocket windCap) :
    Jet w (fun k => t.eval (x k) (f k)) pocket windCap := by
  refine ⟨h.eval hx.val hf.val, ?_⟩
  exact (((h.eval hx.val hf.dt).add
    (hx.dt.mul (h.eval hx.val (h.dh.map hf.val)))).mono (by tfast)).congr
    (fun _ hz b => p.eval ((hx.val.norm hz b).trans_lt (by tfast)) _)

lemma dt_prim (h : Gust w.m v.m t) (p : t.Pair D d)
    (hx : Jet w x thin low) (hf : Jet v f pocket high) :
    Good w.m (fun k => d (t.prim (x k) (f k))) (thin * high) :=
  (((h.prim hx.val hf.dt).add
    (hx.dt.mul (h.eval hx.val hf.val))).mono (by tfast)).congr
    (fun _ hz b => p.prim ((hx.val.norm hz b).trans_lt (by tfast)) _)

end Gust

end

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
