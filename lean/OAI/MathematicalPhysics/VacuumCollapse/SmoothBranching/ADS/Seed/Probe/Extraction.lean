module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe.Grading
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Extracting a probe from launch geometry

Sufficiency criterion `Fitted` on geometric data for launching
the odd fluence probe. Key free datum is a transported
polarization whose band on scri, after even projection,
has specified intensity near the equator. No parity away
from scri, or along the rays, is needed of the polarization.

For a packet we also pay for amplitude separation and scale
saturation as in `Grading`. Here is the extraction **before**
saturation.

Second part of the file: kinematic geometry to instantiate
`Fitted`, in particular the patch and transport solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe

set_option genInjectivity false
set_option genSizeOf false
set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set CEFE Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE.Wave
open scoped FastTopo

local notation "X" => V 4

section Packet
open scoped FilterAll PolyFamily Ultra.Grow
open Years ADS.Wave Wave.WStable

/-! ## Fit criterion -/

abbrev port (D : Deck) (u : ℝ) (θ : V 3) := D.dock (tx u θ)

def glass (D : Deck) (b : Pattern) (u : ℝ) (θ : V 3) :
    Raw →L[ℝ] Mat 3 3 :=
  lin (fun v => band D b u θ (fun _ => v)) (by unfold band; poly_fam)

def strike {P : Loom} (W : Engine P) (q : X → Pol) (x : X) : Raw :=
  (roll W.w).sym x (parts P.u x) (W.pol x (q x))

structure Flip (P : Loom) : Prop where
  patch : MapsTo turn P.patch P.patch
  off : MapsTo turn P.off P.off
  u {x} : x ∈ P.patch → P.u (turn x) = P.u x
  z {x} : x ∈ P.patch → P.z (turn x) = -P.z x

structure Spot (b : Pattern) (u : ℝ) (θ : V 3) : Prop where
  window : u ∈ window b.U
  unit : rad θ = 1

/-- Optical requirement for the launch. -/
structure Focus (D : Deck) (b : Pattern) (A : ℝ → ℝ)
    (P : Loom) (r : X → Raw) : Prop where
  slab {u θ} : Spot b u θ → port D u θ ∈ slab
  turn {u θ} : Spot b u θ → turn (port D u θ) = port D u (-θ)
  mirror {u θ} (v) : Spot b u θ → glass D b u θ (parityRaw v) = glass D b u (-θ) v
  bounded : ∃ C : ℝ, ∀ ⦃u θ⦄, Spot b u θ → ‖glass D b u θ‖ ≤ C
  latitude {u θ} : Spot b u θ → port D u θ ∈ P.patch → P.z (port D u θ) = θ 2
  intensity : ∃ ε : ℝ, 0 < ε ∧ ∀ u θ, Spot b u θ → |θ 2| ≤ ε →
    port D u θ ∈ P.patch ∧ band D b u θ r = band D b u (-θ) r ∧
      4 * intensity (band D b u θ r) = A u

structure Fitted (D : Deck) (b : Pattern) (A : ℝ → ℝ)
    {P : Loom} (W : Engine P) (q : X → Pol) : Prop where
  through : Through D b.U P
  ret : EqOn D.ret P.u P.patch
  field : EqOn b.W W.w P.patch
  flip : Flip P
  parity : EqOn (twist W.w) W.w P.patch
  room : Room P q
  moves : ∀ x ∈ P.patch, W.adv q x = 0
  focus : Focus D b A P (strike W q)

/-! ## Projecting waves -/

variable [Dial] {P : Loom} {m : Mode} {o : Bool} {a : Hy ℝ}

def Cue.reverse (i : Cue) := {i with t := -i.t}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Shape.flip (f : Flip P) {y : Hy (Sheet E)} (h : Shape P m a (@y)) :
    Shape P m a (fun i x => y i.reverse (turn x)) := by
  induction h with
  | add _ _ p q => exact p.add q
  | congr _ e p =>
    exact p.congr (filter_all _ => fun _ _ hx => (¡e) _ _ (f.patch hx))
  | @single _ _ φ q hf hg hq =>
    have v : Room P (q ∘ turn) :=
      ⟨fun hx => (hq.smooth (f.patch hx)).comp _ cd_turn.contDiffAt,
        fun hx => hq.silent (f.off hx)⟩
    apply (Shape.single φ hf.reflect hg v).congr
    apply Ev.of_forall
    intro _ i x hx
    simp only [atom, weight, Loom.S, Loom.T, Cue.reverse, f.u hx, f.z hx,
      neg_div, ← neg_add, Function.comp_apply]

def project (L : E →L[ℝ] E) (o : Bool) (y : Sheet E) : Sheet E :=
  fun i x => (2 : ℝ)⁻¹ • (y i x + polarity o • L (y i.reverse (turn x)))

lemma Shape.times {y : Hy (Sheet E)} (h : Shape P m a y) (t : ℝ) :
    Shape P m a (t • y) :=
  (h.scale t).mono (by ugrow [Bound.const t])

lemma Shape.project (f : Flip P) {y : Hy (Sheet E)} (h : Shape P m a y)
    (L : E →L[ℝ] E) (o : Bool) :
    Shape P m a (project L o y) :=
  (h.add (((h.flip f).lin L).times _)).times _

lemma project_sub (L : E →L[ℝ] E) (o : Bool) (y z : Sheet E) :
    project L o (y-z) = project L o y - project L o z := by
  funext i x
  simp only [project, Pi.sub_apply, map_sub, smul_sub]
  rw [sub_add_sub_comm, smul_sub]

end

variable [InitialAPI]

abbrev antipode : Raw →L[ℝ] Raw := lin _ linear_parityRaw

lemma parity_project (y : Sheet Raw) (o : Bool) (i : Cue) (x : X) :
    twist (project antipode o y i.reverse) x = polarity o • project antipode o y i x := by
  change antipode _ = _
  have s : i.reverse.reverse = i := by simp [Cue.reverse]
  have p (v) : antipode (antipode v) = v := parity_involutive v
  have r : polarity o * polarity o = 1 := by cases o <;> norm_num [polarity]
  unfold project
  rw [map_smul, map_add, map_smul, s, turn_turn, p]
  rw [smul_comm (polarity o) ((2 : ℝ)⁻¹)]
  congr 1
  rw [smul_add, smul_smul, r, one_smul, add_comm]

variable {D : Deck} {b : Pattern} {A : ℝ → ℝ} {W : Engine P} {q : X → Pol}

lemma Fitted.project (h : Fitted D b A W q)
    {y : Hy (Sheet Raw)} (hy : Shape P (first o) 1 y)
    (hr : Shape P (first o) a (W.image y)) :
    Shape P (first o) a (W.image (project antipode o y)) := by
  apply (hr.project h.flip mirror o).congr
  filter_upwards [hy.smooth] with _ hy
  intro i x hx
  have g := h.flip.patch hx
  have d := (hy i.reverse _ g).diff
  unfold Probe.project Engine.image
  rw [L_act, L_act, L_act, ← ripple_twist (W.smooth_w _ g).diff d,
    ripple_congr (h.parity hx) EventuallyEq.rfl,
    ← ripple_smul (polarity o),
    ← ripple_add (hy i x hx).diff ((diff_twist d).const_smul _),
    ← ripple_smul]
  rfl

/-! ## Ideal leading shape -/

variable [Paint]

def entry (W : Engine P) (q : X → Pol) [UIdx] (o : Bool) : Sheet Raw :=
  fun i x => (Real.cos (P.S i x) * Engine.color o i.p (P.T i x)) • strike W q x

def leading (W : Engine P) (q : X → Pol) [UIdx] (o : Bool) :=
  project antipode o (entry W q o)

omit [Paint] [Dial] in
private lemma faint_antipode (a : Raw) (ha : faint a = 0) : faint (antipode a) = 0 := by
  have e : faint (antipode 0) = 0 := by rw [map_zero, map_zero]
  apply Eq.trans _ e
  apply Prod.ext
  · have h : a.I = (0 : Raw).I := show (faint a).1 = _ from congrArg Prod.fst ha
    exact congrArg (gaugeI parityH) h
  · have h : a.A = (0 : Raw).A := congrArg Prod.snd ha
    exact congrArg (fun g => fun i => gaugeA parityH 0 (pull₁ parityQ g i)) h

lemma faint_leading [UIdx] (o : Bool) (i : Cue) (x : X) :
    faint (leading W q o i x) = 0 := by
  have l (x : X) : faint (strike W q x) = 0 := by
    rw [strike, roll_sym]
    rfl
  have r (x : X) : faint (antipode (strike W q x)) = 0 := faint_antipode _ (l x)
  simp only [leading, project, entry, map_smul, map_add, l, r, smul_zero, add_zero]

structure Line (W : Engine P) (q : X → Pol) (n : ℕ) (o : Bool) (y : Hy (Sheet Raw)) :
    Prop where
  shape : Shape P (first o) 1 y
  correction : Shape P (first o) (P.l/P.r^2) (y - leading W q o)
  residual : Shape P (first o) (P.r^n) (W.image y)
  parity : Ev (∀ i x, twist (y i.reverse) x = polarity o • y i x)

lemma Fitted.line [Request] [Design] [Scene] [PaintOK] [KineticAPI] [LiftAPI] [DivAPI]
    (h : Fitted D b A W q) (c : P.B = costs) (n : ℕ) (o : Bool) :
    ∃ y : Hy (Sheet Raw), Line W q n o y := by
  obtain ⟨v, p, t, s⟩ := W.pulse h.room h.moves c o
  obtain ⟨y, k, r, e⟩ := W.start p t s n
  simp only [map_smul] at r
  change Shape _ _ _ (y - entry W q o) at r
  refine ⟨_, k.project h.flip antipode o, ?_, h.project k e, .of_forall (parity_project y o)⟩
  simpa only [leading, project_sub] using r.project h.flip antipode o

lemma Line.faint {n} {y : Hy (Sheet Raw)} (h : Line W q n o y) :
    Shape P (first o) (P.l/P.r^2) (fun i x => faint (y i x)) := by
  simpa only [Pi.sub_apply, map_sub, faint_leading, sub_zero] using h.correction.lin Probe.faint

def Loom.bind (P : Loom) [UIdx] (y : Bool → Sheet Raw) (z : Sheet Raw) : Packet where
  cosine o := P.write (some 0) (y o)
  sine o := P.write (some (Real.pi/2)) (y o)
  mixed := P.write none z

def ideal (W : Engine P) (q : X → Pol) [UIdx] := P.bind (leading W q) 0

/-! ## The ideal signal -/

omit [Dial] [InitialAPI] [Paint] in
lemma Spot.neg {u θ} (h : Spot b u θ) : Spot b u (-θ) :=
  ⟨h.window, (rad_neg _).trans h.unit⟩

omit [Dial] [InitialAPI] [Paint] in
lemma band_eq (u : ℝ) (θ : V 3) (r : X → Raw) :
    band D b u θ r = glass D b u θ (r (port D u θ)) := by
  -- Non-definitional rewrite for efficiency in compound expressions
  exact Eq.trans rfl rfl

attribute [local irreducible] glass strike

section
variable [UIdx]

omit [InitialAPI] in
private lemma color_neg (p : Param) (odd : Function.Odd (Palette.mix palette p.val)) (t : ℝ) :
    polarity o * Engine.color o p (-t) = Engine.color o p t := by
  cases o
  · exact one_mul _
  · exact (neg_one_mul _).trans (neg_eq_iff_eq_neg.mpr (odd _))

lemma Fitted.front (h : Fitted D b A W q)
    {u θ} (s : Spot b u θ) (hp : port D u θ ∈ P.patch)
    (p : Param) (odd : Function.Odd (Palette.mix palette p.val)) (t : ℝ) (o : Bool) :
    glass D b u θ (P.write (some t) (leading W q o) p (port D u θ)) =
      (Real.cos t * Engine.color o p (θ 2/P.r)) •
        ((2 : ℝ)⁻¹ • (band D b u θ (strike W q) + band D b u (-θ) (strike W q))) := by
  rw [Loom.write, ite_eq_left hp]
  have e (v) : Probe.glass D b u θ (antipode v) = Probe.glass D b u (-θ) v :=
    h.focus.mirror v s
  simp only [Loom.trace, Loom.shift, Option.elim, leading, Probe.project, entry,
    Loom.S, Loom.T, Cue.reverse, h.flip.u hp, h.flip.z hp, h.focus.latitude s hp,
    add_sub_cancel, neg_zero, neg_div, add_zero, map_smul, map_add, e]
  rw [smul_smul (polarity o), mul_left_comm (polarity o), color_neg p odd,
    ← smul_add, smul_comm, h.focus.turn s, ← band_eq, ← band_eq]

omit [Dial] [InitialAPI] [Paint] [UIdx] in
lemma intensity_zero : intensity 0 = 0 := by simp [intensity]

omit [Dial] [InitialAPI] [Paint] [UIdx] in
lemma intensity_smul (t : ℝ) (M : Mat 3 3) :
    intensity (t • M) = t^2 * intensity M := by
  simp only [intensity, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma Fitted.signal_here (h : Fitted D b A W q)
    {u θ} (s : Spot b u θ) (hp : port D u θ ∈ P.patch)
    (p : Param) (odd : Function.Odd (Palette.mix palette p.val)) :
    (ideal W q).signal D b p u θ =
      (1 + Palette.mix palette p.val (θ 2/P.r)) ^ 2 *
        intensity ((2 : ℝ)⁻¹ • (band D b u θ (strike W q) + band D b u (-θ) (strike W q))) := by
  unfold Packet.signal
  rw [band_eq, band_eq]
  simp only [Pi.add_apply, map_add, ideal, Loom.bind, h.front s hp p odd,
    Real.cos_zero, one_mul, Real.cos_pi_div_two, zero_mul, zero_smul, add_zero,
    intensity_zero, ← add_smul, intensity_smul, Engine.color,
    ↓reduceIte, Bool.false_eq_true]

private lemma signal_out {u θ} (hp : port D u θ ∉ P.patch) (p : Param) :
    (ideal W q).signal D b p u θ = 0 := by
  unfold Packet.signal
  rw [band_eq, band_eq]
  simp only [Pi.add_apply, ideal, Loom.bind, Loom.write, ite_eq_right hp, add_zero, map_zero, intensity_zero]

end

omit [Dial] [Paint] [InitialAPI] in
private lemma score (t d a : ℝ) (p : t = 0 ∨ 4*d = a) :
    (1+t)^2*d - (1+ -t)^2*d - a*t = 0 := by
  rcases p with rfl|rfl <;> ring

lemma Fitted.perfect [Request] [Design] [Scene] [PaintOK]
    (h : Fitted D b A W q) (r : Ev (P.r = belt)) :
    Ev (∀ u θ, Spot b u θ → ∀ p, (ideal W q).blur D b A p θ u = 0) := by
  obtain ⟨ε, pos, g⟩ := h.focus.intensity
  filter_upwards [r, odd_mix, mix_support pos] with _ r o m
  intro u θ s p
  unfold Packet.blur
  by_cases hp : port D u θ ∈ P.patch
  · have hn := h.flip.patch hp
    rw [h.focus.turn s] at hn
    rw [h.signal_here s hp p (o _), h.signal_here s.neg hn p (o _),
      neg_neg, add_comm (band D b u (-θ) _), Pi.neg_apply, neg_div, o p.val _, r]
    apply score
    rcases le_or_gt |θ 2| ε with hθ|hθ
    · right
      obtain ⟨_, e, intensity⟩ := g _ _ s hθ
      rw [← e, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact intensity
    exact .inl (m _ _ hθ)
  have hn : port D u (-θ) ∉ P.patch := by
    rw [← h.focus.turn s]
    exact fun e => hp (by simpa only [turn_turn] using h.flip.patch e)
  have far : ε < |θ 2| := lt_of_not_ge (fun e => hp (g _ _ s e).1)
  rw [signal_out hp, signal_out hn, m p.val _ far, mul_zero, sub_zero, sub_zero]

/-! ## Stability of the quadratic readout -/

section
omit [Paint] [Dial] [InitialAPI]
variable {B : Budget} {δ : Hy ℝ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
private lemma add_cost {x y : Hy E} (hx : ‖x‖ ≲[B] δ) (hy : ‖y‖ ≲[B] δ) :
    ‖x+y‖ ≲[B] δ :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le x y))).trans
    (hx.add hy)

private lemma apply_cost {f : Hy (E →L[ℝ] F)} {x : Hy E}
    (hf : ‖f‖ ≲[B] 1) (hx : ‖x‖ ≲[B] δ) : ‖f x‖ ≲[B] δ :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (f.le_opNorm x))).trans
    (by simpa only [one_mul] using hf.mul hx)

def ip : Mat 3 3 →L[ℝ] Mat 3 3 →L[ℝ] ℝ :=
  bi (fun x y => ∑ i, ∑ j, x i j * y i j) (fun _ => by poly_fam) (fun _ => by poly_fam)

lemma identity (x y : Mat 3 3) :
    intensity x - intensity y = ip (x+y) (x-y) := by
  simp only [intensity, ← Finset.sum_sub_distrib, sq_sub_sq]
  rfl

private lemma ip_cost {x y : Hy (Mat 3 3)}
    (d : δ ≲[B] 1) (hx : ‖x‖ ≲[B] 1) (h : ‖x-y‖ ≲[B] δ) :
    intensity x - intensity y ≲[B] δ := by
  have k : ‖y-x‖ ≲[B] 1 := by simpa only [norm_sub_rev] using h.trans d
  have hy : ‖y‖ ≲[B] 1 := by simpa only [sub_add_cancel] using add_cost k hx
  simp only [identity]
  have a := apply_cost (apply_cost (.const ‖ip‖) (add_cost hx hy)) h
  simp only [Real.norm_eq_abs] at a
  ugrow [a]

private lemma glass_cost {x y z w : Hy Raw} {f : Hy (Raw →L[ℝ] Mat 3 3)}
    (d : δ ≲[B] 1) (hf : ‖f‖ ≲[B] 1)
    (hx : ‖x‖ ≲[B] 1) (hy : ‖y‖ ≲[B] 1) (hz : ‖x-z‖ ≲[B] δ) (hw : ‖y-w‖ ≲[B] δ) :
    intensity (f (x+y)) - intensity (f (z+w)) ≲[B] δ := by
  refine ip_cost d (apply_cost hf (add_cost hx hy)) ?_
  simp only [← map_sub, add_sub_add_comm]
  exact apply_cost hf (add_cost hz hw)

end

variable {n : ℕ} {y : Hy (Bool → Sheet Raw)} {z : Hy (Sheet Raw)}

section
variable [Request] [Design] [Scene] [SlabAPI]

omit [Paint] [InitialAPI] in
private lemma here {v : Hy (Sheet Raw)} {δ : Hy ℝ} (t : Traces P δ v)
    (h : Through D b.U P) (c : P.B = costs) (τ)
    (p : Hy Param) {x : Hy X} (hx : Ev (x ∈ slab)) :
    ‖P.write τ v p x‖ ≲[costs] δ := by
  simpa only [add_zero, pow_zero, mul_one] using
    ((t.writes τ).size h c t p x hx 0).val

omit [Request] [Design] [Scene] [SlabAPI] [Paint] [InitialAPI] in
lemma write_sub (P : Loom) (τ) [UIdx] (v w : Sheet Raw) (p : Param) (x : X) :
    P.write τ v p x - P.write τ w p x = P.write τ (v - w) p x := by
  by_cases h : x ∈ P.patch
  · simp only [Loom.write, ite_eq_left h]
    rfl
  simp only [Loom.write, ite_eq_right h, sub_zero]

lemma Fitted.error (h : Fitted D b A W q) (c : P.B = costs)
    (ly : ∀ o, Line W q n o (y o))
    {p : Hy Param} {u : Hy ℝ} {θ : Hy (V 3)} (s : Ev (Spot b u θ)) :
    (P.bind y z).signal D b p u θ - (ideal W q).signal D b p u θ ≲[costs] P.l/P.r^2 := by
  have hf : ‖glass D b u θ‖ ≲[costs] 1 := by
    obtain ⟨C, hC⟩ := h.focus.bounded
    exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (s.mono (fun g => hC g))).trans
      (.const _)
  have δ : P.l/P.r^2 ≲[costs] 1 := by ugrow [P.short, P.pos, P.narrow]
  have hx : Ev (port D u θ ∈ slab) := s.mono (fun g => h.focus.slab g)
  have k (τ) := glass_cost δ hf
    (here (ly false).shape.traces h.through c τ p hx)
    (here (ly true).shape.traces h.through c τ p hx)
    (z := P.write τ (leading W q false) p (port D u θ))
    (w := P.write τ (leading W q true) p (port D u θ))
    (by simp only [write_sub]; exact here (ly false).correction.traces h.through c τ p hx)
    (by simp only [write_sub]; exact here (ly true).correction.traces h.through c τ p hx)
  simp only [Packet.signal, ideal, Loom.bind, band_eq, Pi.add_apply, add_sub_add_comm]
  exact (k (some 0)).add (k (some (Real.pi/2)))

end

/-! ## Extracting the waves -/

omit [InitialAPI] [Paint] in
lemma Traces.congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : Hy (Sheet E)} (t : Traces P a v) (e : Agree P v w) :
    Traces P a w where
  runs τ := filter_all _ => (¡(t.runs τ)).congr
    ((show ∀ᶠ x in 𝓝ˢ P.patch, x ∈ P.patch from P.open_patch.mem_nhdsSet.mpr le_rfl).mono
      fun _ hx _ => (¡e) _ _ hx)
  silent := filter_all _ => fun c x hx =>
    ((¡e) _ _ (P.off_patch hx)).symm.trans ((¡t.silent) c x hx)
  price τ p _ _ hx xn k := by
    apply (t.price τ p hx xn k).congr
    filter_upwards [e, xn (P.open_patch.mem_nhds hx)] with _ e h
    exact (P.open_patch.eventually_mem h).mono fun _ ht => (e _ _ ht).symm

def debit (W : Engine P) (y : Bool → Sheet Raw) (z : Sheet Raw) :=
  W.image z + (fun i x => duet (y false i x) (y true i x))

lemma cross [KineticAPI] [LiftAPI] [DivAPI] (ly : ∀ o, Line W q n o (y o)) :
    ∃ z : Hy (Sheet Raw), Traces P P.l⁻¹ z ∧ Traces P (P.r^n) (debit W y z) := by
  have e := W.cross (ly false).shape (ly true).shape n (ly false).residual (ly true).residual
  obtain ⟨u, hu, tu⟩ := e false
  obtain ⟨v, hv, tv⟩ := e true
  refine ⟨_, hu.traces.add hv.traces, (tu.traces.add tv.traces).congr ?_⟩
  filter_upwards [hu.smooth, hv.smooth] with _ u v
  intro i x hx
  rw [add_add_add_comm]
  simp only [Engine.force, mix_sum, debit, Engine.image, Pi.add_apply,
    Op.add _ (u i x hx).diff (v i x hx).diff]
  exact add_comm ..

lemma Fitted.wave (h : Fitted D b A W q) (l : Line W q n o (y o)) :
    Ev ((P.bind y z).wave D P.l o = P.write none (y o)) := by
  filter_upwards [l.shape.split] with _ s
  funext p x
  by_cases hp : x ∈ P.patch
  · simp only [Packet.wave, Loom.bind, Loom.write, ite_eq_left hp, h.ret hp]
    exact (s x hp p).symm
  simp only [Packet.wave, Loom.bind, Loom.write, ite_eq_right hp, smul_zero, add_zero]

lemma Fitted.writes (h : Fitted D b A W q) (l : Line W q n o (y o)) :
    Writes P none (y o) ((P.bind y z).wave D P.l o) where
  patch := by
    filter_upwards [h.wave (z := z) l, (l.shape.traces.writes none).patch] with _ e t
    rw [e]; exact t
  free := by
    filter_upwards [h.wave (z := z) l, (l.shape.traces.writes none).free] with _ e t
    rw [e]; exact t

lemma Fitted.twists (h : Fitted D b A W q) (l : Line W q n o (y o)) :
    Ev (∀ x p, twist ((P.bind y z).wave D P.l o p) x =
      polarity o • (P.bind y z).wave D P.l o p x) := by
  filter_upwards [h.wave (z := z) l, l.parity] with _ e t
  rw [e]
  intro x p
  change antipode (P.write none (y o) p (turn x)) = _
  by_cases hp : x ∈ P.patch
  · simp only [Loom.write, ite_eq_left hp, ite_eq_left (h.flip.patch hp)]
    let i : Cue := ⟨p, 0, 0⟩
    have r : i.reverse = i := by simp [Cue.reverse, i]
    exact (congrArg (fun j => antipode (y o j (turn x))) r.symm).trans (t i x)
  have hn : turn x ∉ P.patch := fun g => hp (by simpa only [turn_turn] using h.flip.patch g)
  simp only [Loom.write, ite_eq_right hp, ite_eq_right hn, map_zero, smul_zero]

omit [InitialAPI] [Paint] in
lemma Writes.ripple {v : Hy (Sheet Raw)} {w : Hy Family} (g : Writes P none v w)
    (h : Fitted D b A W q) :
    Writes P none (W.image v) (fun p => Probe.ripple b.W (w p)) where
  patch := by
    filter_upwards [g.patch] with _ e
    intro x hx p
    rw [Loom.trace, Engine.image, L_act]
    exact ripple_congr (h.field hx)
      ((P.open_patch.eventually_mem hx).mono fun _ t => e _ t p)
  free := by
    filter_upwards [g.free] with _ e
    intro x hx p
    rw [← ripple_zero (w := b.W) (x := x)]
    exact ripple_congr rfl ((P.open_free.eventually_mem hx).mono fun _ t => e _ t p)

lemma Fitted.debits (h : Fitted D b A W q) (ly : ∀ o, Line W q n o (y o))
    (t : Traces P P.l⁻¹ z) :
    Writes P none (debit W y z) ((P.bind y z).residual D b P.l) := by
  have a := (t.writes none).ripple h
  have d (o) := h.writes (z := z) (ly o)
  constructor
  · filter_upwards [a.patch, (d false).patch, (d true).patch] with _ i j k
    intro x hx p
    rw [Packet.residual, j x hx p, k x hx p, Loom.bind]
    exact congrArg (· + _) (i x hx p)
  · filter_upwards [a.free, (d true).free] with _ i k
    intro x hx p
    rw [Packet.residual, k x hx p, map_zero, add_zero]
    exact i x hx p

lemma Fitted.prepared (h : Fitted D b A W q) (ly : ∀ o, Line W q n o (y o))
    (t : Traces P P.l⁻¹ z) :
    Ev (Packet.Prepared D b.U P.l (P.bind y z)) := by
  have c (τ) : Ev (∀ o, Narrow D b.U (P.write τ (y o))) := eventually_all.mpr fun o =>
    let r := (ly o).shape.traces
    (r.writes τ).narrow h.through r
  have d : Ev (∀ o, Narrow D b.U ((P.bind y z).wave D P.l o)) := eventually_all.mpr fun o =>
    (h.writes (ly o)).narrow h.through (ly o).shape.traces
  filter_upwards [c (some 0), c (some (Real.pi/2)), d, (t.writes none).narrow h.through t,
    h.twists (z := z) (ly false), h.twists (z := z) (ly true)] with _ i j d m e f
  refine ⟨i, j, m, d, .of_forall ?_, .of_forall ?_⟩
  · exact fun x p => (e x p).trans (one_smul ℝ _)
  exact fun x p => (f x p).trans (neg_one_smul ℝ _)

omit [InitialAPI] [Paint] in
lemma Writes.faint {v : Hy (Sheet Raw)} {w : Hy Family} {τ} (g : Writes P τ v w) :
    Writes P τ (fun i x => faint (v i x)) (fun p x => faint (w p x)) where
  patch := filter_all _ => fun _ hx _ => congrArg Probe.faint ((¡g.patch) _ hx _)
  free := filter_all _ => fun _ hx _ =>
    (congrArg Probe.faint ((¡g.free) _ hx _)).trans (map_zero _)

variable [Request] [Design] [Scene] [SlabAPI] [PaintOK] [KineticAPI] [LiftAPI] [DivAPI]

lemma Fitted.draft (h : Fitted D b A W q) (c : P.B = costs)
    (r : ∀ [UIdx], P.r = belt) (n : ℕ) :
    ∃ w : Hy Packet, Draft D b A P.l n w := by
  obtain ⟨e, de⟩ := h.line c n false
  obtain ⟨f, df⟩ := h.line c n true
  let y : Hy (Bool → Sheet Raw) := fun o => if o then f else e
  have ly (o) : Line W q n o (y o) := by
    cases o
    · exact de
    exact df
  obtain ⟨z, t, d⟩ := cross ly
  have write (o) := h.writes (z := z) (ly o)
  have trace (o) := (ly o).shape.traces
  refine ⟨P.bind y z, {
    prepared := h.prepared ly t
    wave := fun o => (write o).size h.through c (trace o)
    mixed := (t.writes none).size h.through c t
    linear := fun o => by
      simp only [← r]
      exact ((write o).ripple h).size h.through c (ly o).residual.traces
    residual := by
      simp only [← r]
      exact (h.debits ly t).size h.through c d
    envelope := ?_
    low := ?_
    blur := ?_
  }⟩
  · intro o i
    have j (τ) := ((trace o).writes (some τ)).size h.through c (trace o)
    simp only [← r]
    cases i
    · exact j 0
    exact j (Real.pi/2)
  · intro o i
    have j (τ) := ((trace o).writes (some τ)).faint.size h.through c (ly o).faint.traces
    simp only [← r]
    cases i
    · exact j 0
    exact j (Real.pi/2)
  intro p θ u s
  have s' : Ev (Spot b u θ) := s.mono fun g => ⟨g.2, g.1⟩
  simp only [← r]
  refine Budget.Bound.trans (.of_abs_le ?_) ((h.error (p := p) (z := z) c ly s').sub
    (h.error (p := p) (z := z) c ly (θ := -θ) (s'.mono fun g => g.neg)))
  filter_upwards [s', h.perfect (.of_forall r)] with _ s g
  have a := g _ _ s p
  unfold Packet.blur at *
  rw [sub_sub_sub_comm, sub_eq_zero.mp a]

end Packet

/-!
# A patch from the slab

Use rays of constant retarded time and direction. We want an
open set

* with exact background and port geometry;
* covering the probe sector on the slab;
* through scri, foliated by uninterrupted intervals in depth.

Here we show the simple radial geometry through the slab for
the relevant retarded times, and make such a patch to support
the packet.
-/

def angle (x : X) := dir (sp x)

def latitude (x : X) := angle x 2

def foot (D : Deck) (x : X) := tx (D.ret x) (angle x)

def pass (p : X) (d : ℝ) := tx (p 0) ((1+d) • sp p)

def trace (D : Deck) (p : X) (d : ℝ) := D.dock (pass p d)

def route (D : Deck) (x : X) := trace D (foot D x)

structure Stage (D : Deck) (b : Pattern) : Prop where
  geo : D.Geometry
  good : D.Good
  basic : Pattern.Basic D b
  wake : Wake b.U b.rect

def times (b : Pattern) := Ioo (4.75*b.U) (5.95*b.U)

def depths := Ioo (-0.01 : ℝ) 0.54

/-- Kinematic region. -/
structure Site (D : Deck) (b : Pattern) (x : X) : Prop extends Stage D b where
  domain : x ∈ D.domain
  time : D.ret x ∈ times b
  depth : D.depth x ∈ depths

structure Foot (b : Pattern) (p : X) : Prop where
  time : p 0 ∈ times b
  unit : R p = 1

structure Stroke (D : Deck) (b : Pattern) (p : X) (d : ℝ) (x : X) :
    Prop extends Site D b x where
  foot : foot D x = p
  coord : D.depth x = d

variable {D : Deck} {b : Pattern} {x y p : X} {d u : ℝ} {θ : V 3}

lemma depths_zero : 0 ∈ depths := ⟨by norm_num, by norm_num⟩

lemma depths_pos (hd : d ∈ depths) : 0 < 1 + d := by linarith only [hd.1]

lemma Stage.pos (s : Stage D b) : 0 < b.U := s.basic.span.1

lemma Stage.small (s : Stage D b) : b.U < 0.001 := by
  linarith only [s.basic.span.2, s.good.delta.2]

lemma Stage.bound (s : Stage D b) (t : u ∈ times b) :
    0 < u ∧ u < 0.01 := by
  constructor <;> linarith only [s.pos, s.small, t.1, t.2]

lemma Stage.window (s : Stage D b) (g : Spot b u θ) :
    Foot b (tx u θ) := by
  constructor
  · simp only [tx_zero]
    exact ⟨by linarith only [s.pos, g.window.1], by linarith only [s.pos, g.window.2]⟩
  · simpa only [R, sp_tx] using g.unit

lemma foot_time : foot D x 0 = D.ret x := tx_zero ..

lemma foot_angle : sp (foot D x) = angle x := sp_tx ..

lemma pass_port : pass (foot D x) (D.depth x) = D.port x := by
  rw [pass, foot_time, foot_angle]
  rfl

lemma trace_zero : trace D p 0 = D.dock p := by
  rw [trace, pass, add_zero, one_smul, tx_sp]

lemma Stroke.time_eq (h : Stroke D b p d x) : D.ret x = p 0 := by
  rw [← h.foot, foot_time]

lemma Stroke.angle_eq (h : Stroke D b p d x) : angle x = sp p := by
  rw [← h.foot, foot_angle]

lemma Stroke.port_eq (h : Stroke D b p d x) : D.port x = pass p d := by
  rw [← h.foot, ← h.coord, pass_port]

namespace Site
variable (h : Site D b x)
include h

lemma here : Stroke D b (foot D x) (D.depth x) x := ⟨h, rfl, rfl⟩

lemma chart : ChartAt D.port D.dock x := h.geo.port h.domain

lemma radius : 0 < R x := h.domain.1

lemma sp_ne : sp x ≠ 0 := rad_pos_iff.mp h.radius

lemma unit : rad (angle x) = 1 := rad_dir h.sp_ne

lemma base : Foot b (foot D x) :=
  ⟨by rw [foot_time]; exact h.time, by rw [R, foot_angle]; exact h.unit⟩

lemma angle_port : angle (D.port x) = angle x := by
  rw [angle, Deck.port, sp_tx, dir_smul (depths_pos h.depth)]
  change dir (angle x) = angle x
  rw [dir, h.unit, inv_one, one_smul]

lemma harbor : D.port x ∈ harbor (10*b.U) := by
  refine ⟨?_, by rw [h.geo.port_v h.domain]; exact h.depth⟩
  rw [Deck.port, tx_zero]
  exact ⟨by linarith only [(h.bound h.time).1], by linarith only [h.time.2, h.pos]⟩

lemma phase : D.phase x = label (D.ret x) := (h.geo.label_ret h.domain.2.1).2.symm

lemma recover : route D x (D.depth x) = x := by
  rw [route, trace, pass_port, h.chart.eq]

lemma cd_time : Smooth D.ret x := contDiffAt_pi.mp h.chart.cd 0

lemma cd_radius : Smooth R x := (contDiffAt_rad h.sp_ne).comp _ contDiff_sp.contDiffAt

lemma cd_angle : Smooth angle x := (contDiffAt_dir h.sp_ne).comp _ contDiff_sp.contDiffAt

lemma cd_z : Smooth latitude x := contDiffAt_pi.mp h.cd_angle 2

lemma cd_depth : Smooth D.depth x :=
  h.geo.cd_omg.contDiffAt.div h.cd_radius h.radius.ne'

lemma cd_foot : Smooth (foot D) x := h.cd_time.tx h.cd_angle

lemma near : ∀ᶠ y in 𝓝 x, Site D b y := by
  filter_upwards [h.geo.open_domain.eventually_mem h.domain,
    h.cd_time.continuousAt.eventually (isOpen_Ioo.eventually_mem h.time),
    h.cd_depth.continuousAt.eventually (isOpen_Ioo.eventually_mem h.depth)] with y a t d
  exact ⟨h.toStage, a, t, d⟩

end Site

lemma Stage.stroke (s : Stage D b) (g : Foot b p) (hd : d ∈ depths) :
    Stroke D b p d (trace D p d) := by
  have unit : rad (sp p) = 1 := g.unit
  have v : Align.v (pass p d) = d := by
    rw [Align.v, pass, sp_tx, rad_smul, unit, abs_of_pos (depths_pos hd), mul_one, add_sub_cancel_left]
  have bar : pass p d ∈ harbor 2 := by
    refine ⟨?_, v.symm ▸ hd⟩
    rw [pass, tx_zero]
    constructor <;> linarith only [(s.bound g.time).1, (s.bound g.time).2]
  let x := trace D p d
  obtain ⟨dom, e⟩ : x ∈ D.domain ∧ D.port x = pass p d := s.geo.dock bar
  have t : D.ret x = p 0 := congrFun e 0
  have r : D.depth x = d := by rw [← s.geo.port_v dom, e, v]
  have h : Site D b x := ⟨s, dom, t.symm ▸ g.time, r.symm ▸ hd⟩
  refine ⟨h, ?_, r⟩
  change foot D x = p
  rw [foot, t, ← h.angle_port, e, angle, pass, sp_tx, dir_smul (depths_pos hd), dir, unit,
    inv_one, one_smul, tx_sp]

lemma Stage.scri (s : Stage D b) (g : Foot b p) : Stroke D b p 0 (D.dock p) :=
  trace_zero ▸ s.stroke g depths_zero

lemma Stage.dock (s : Stage D b) (g : Spot b u θ) :
    Stroke D b (tx u θ) 0 (port D u θ) :=
  s.scri (s.window g)

lemma Site.travel (h : Site D b x) (hd : d ∈ depths) :
    Stroke D b (foot D x) d (route D x d) :=
  h.stroke h.base hd

lemma cd_pass : ContDiff ℝ ∞ (Function.uncurry pass) :=
  (contDiff_pi.mp contDiff_fst 0).tx ((contDiff_const.add contDiff_snd).smul (contDiff_sp.comp contDiff_fst))

lemma Stroke.cd_trace (h : Stroke D b p d x) :
    ContDiffAt ℝ ∞ (Function.uncurry (trace D)) (p, d) :=
  (h.port_eq ▸ h.chart.cd_inv : Smooth D.dock (pass p d)).comp (p, d) cd_pass.contDiffAt

lemma Site.cd_route (h : Site D b x) (hd : d ∈ depths) :
    ContDiffAt ℝ ∞ (Function.uncurry (route D)) (x, d) :=
  (h.travel hd).cd_trace.comp (f := fun y : X × ℝ => (foot D y.1, y.2))
    (x, d) ((h.cd_foot.comp (x, d) contDiffAt_fst).prodMk contDiffAt_snd)

def radial (x : X) := tx 0 (angle x)

def vector (D : Deck) (x : X) := fderiv ℝ D.dock (D.port x) (radial x)

lemma Site.tangent (h : Site D b x) :
    HasDerivAt (route D x) (vector D x) (D.depth x) := by
  unfold vector route trace
  rw [← pass_port]
  have g : Smooth D.dock (pass (foot D x) (D.depth x)) := by rw [pass_port]; exact h.chart.cd_inv
  refine g.diff.hasFDerivAt.comp_hasDerivAt (D.depth x) ?_
  unfold pass radial
  rw [foot_angle]
  refine (hasDerivAt_const _ _).tx ?_
  simpa only [one_smul] using ((hasDerivAt_id' (D.depth x)).const_add 1).smul_const (angle x)

/-! ## Radial geometry of the slab -/

namespace Site
open scoped RealArith
variable (h : Site D b x)

lemma line : D.T x = R x - 2 * D.p x := by unfold Deck.p; ring

lemma p_eq : D.p x = (4 + D.ret x)⁻¹ := by
  rw [Deck.ret, add_sub_cancel, inv_inv]

include h

lemma mul_radius : (D.depth x + 2*D.p x) * R x = 2*(D.p x)^2 := by
  rw [add_mul, Deck.depth, div_mul_cancel₀ _ h.radius.ne', Deck.omg, line]
  ring

lemma den_pos : 0 < D.depth x + 2*D.p x := by
  apply pos_of_mul_pos_left _ h.radius.le
  rw [h.mul_radius]
  exact mul_pos (by norm_num) (sq_pos_of_pos h.domain.2.1)

lemma front (z : D.depth x = 0) : x ∈ slab := by
  have p := h.domain.2.1
  have r : R x = D.p x := by
    apply mul_left_cancel₀ h.den_pos.ne'
    rw [h.mul_radius, z]
    ring
  rw [h.geo.base_slab, line, r]
  have e := h.good.eps.1
  have a : 0 < D.a :=
    inv_pos.mpr (by unfold Deck.cap; linarith only [h.good.delta.2])
  have low : D.p x ≤ √((D.p x)^2+D.a^2) := by
    exact (Real.sqrt_sq p.le).symm.le.trans <|
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := (D.p x)^2) (sq_nonneg D.a))
  have high : √((D.p x)^2+D.ε^2) ≤ D.p x + D.ε := by
    rw [Real.sqrt_le_iff]
    exact ⟨(add_pos p e).le, by rarith [p*e]⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Deck.bottom; rarith [low, a]
  · unfold Deck.top; rarith [high, e]
  rw [p_eq, inv_eq_one_div, div_le_iff₀ (by linarith only [(h.bound h.time).1])]
  linarith only [(h.bound h.time).1]

lemma back (g : Site D b y) (t : D.ret x = D.ret y) (l : D.depth y ≤ D.depth x) :
    R x ≤ R y ∧ D.T x ≤ D.T y ∧
    D.bottom (R y) ≤ D.bottom (R x) ∧ D.top (R y) ≤ D.top (R x) := by
  have p : D.p x = D.p y := by rw [p_eq, p_eq (x := y), t]
  have r : R x ≤ R y := by
    apply le_of_mul_le_mul_left _ h.den_pos
    rw [h.mul_radius, p, ← g.mul_radius]
    exact mul_le_mul_of_nonneg_right (by rarith [l]) g.radius.le
  refine ⟨r, by rw [line, line (x := y), p]; rarith [r], ?_, ?_⟩ <;>
    exact sub_le_sub_left (Real.sqrt_le_sqrt (by gcongr; exact h.radius.le)) _

lemma between {z : X} (g : Site D b y) (k : Site D b z)
    (u : D.ret y = D.ret x) (v : D.ret x = D.ret z)
    (l : D.depth x ≤ D.depth y) (r : D.depth z ≤ D.depth x)
    (s : y ∈ slab) (t : z ∈ slab) : x ∈ slab := by
  rw [h.geo.base_slab] at s t ⊢
  obtain ⟨_, a, b, _⟩ := g.back h u l
  obtain ⟨p, c, _, d⟩ := h.back k v r
  exact ⟨⟨b.trans (s.1.1.trans a), c.trans (t.1.2.trans d)⟩, p.trans t.2⟩

lemma depths_of (hd : d ∈ uIcc 0 (D.depth x)) : d ∈ depths :=
  ordConnected_Ioo.uIcc_subset depths_zero h.depth hd

lemma segment (s : x ∈ slab) (hd : d ∈ uIcc 0 (D.depth x)) :
    route D x d ∈ slab := by
  have g := h.travel (h.depths_of hd)
  have k := h.travel depths_zero
  have u := g.time_eq.trans foot_time
  have v := g.time_eq.trans k.time_eq.symm
  rcases mem_uIcc.mp hd with ⟨a, b⟩|⟨a, b⟩
  · exact g.between h k.toSite u.symm v (by rwa [g.coord]) (by rwa [k.coord, g.coord])
      s (k.front k.coord)
  exact g.between k.toSite h v.symm u (by rwa [k.coord, g.coord]) (by rwa [g.coord])
    (k.front k.coord) s

lemma sector [SlabAPI] (s : x ∈ slab) : x ∈ D.sector (6*b.U) := by
  refine ⟨s, ?_⟩
  rw [h.phase]
  have l := (h.geo.label_ret h.domain.2.1).1
  have r : D.ret x ≤ 6*b.U := by linarith only [h.time.2, h.pos]
  exact SlabAPI.mono_label.monotoneOn l (l.trans_le r) r

end Site

/-! ## Reflection -/

lemma angle_turn : angle (turn x) = -angle x := by rw [angle, sp_turn, dir_neg]; rfl

lemma p_turn : D.p (turn x) = D.p x := by rw [Deck.p, R_turn, Deck.T_turn]; rfl

lemma ret_turn : D.ret (turn x) = D.ret x := by rw [Deck.ret, p_turn]; rfl

lemma depth_turn : D.depth (turn x) = D.depth x := by rw [Deck.depth, Deck.omg_turn, R_turn]; rfl

lemma dock_turn : D.dock (turn x) = turn (D.dock x) := by
  simp only [Deck.dock, Deck.unBase, turn_tx, turn_zero, v_turn, R, sp_tx, tx_zero, sp_turn,
    dir_neg, smul_neg, rad_neg]

lemma port_neg : port D u (-θ) = turn (port D u θ) := by rw [port, ← turn_tx, dock_turn]

lemma route_turn : route D (turn x) d = turn (route D x d) := by
  simp only [route, trace, ← dock_turn, pass, turn_tx, foot_time, foot_angle, angle_turn, ret_turn, smul_neg]

lemma lat_turn : latitude (turn x) = -latitude x := by rw [latitude, angle_turn]; rfl

lemma gate_turn : gate D b.U (turn x) ↔ gate D b.U x := by
  rw [gate, Deck.phase_turn, sp_turn, dir_neg, Pi.neg_apply, abs_neg]
  rfl

/-! ## Choosing the patch -/

/-- Good ambient region before latitude cutoff. -/
structure Region (D : Deck) (b : Pattern) (x : X) : Prop extends Site D b x where
  solves : TrueAt 0 b.W x
  parity : twist b.W x = b.W x
  made : Made b.W (D.rectCap b.rect) x

def field (D : Deck) (b : Pattern) := interior {x | Region D b x ∧ Region D b (turn x)}

structure Point (D : Deck) (b : Pattern) (x : X) : Prop extends Site D b x where
  lat : |latitude x| < 0.4
  inside {d : ℝ} : d ∈ uIcc 0 (D.depth x) → route D x d ∈ field D b

lemma Site.turned (h : Site D b x) : Site D b (turn x) :=
  ⟨h.toStage, by simpa only [Deck.domain, mem_ofPred, R_turn, p_turn, depth_turn] using h.domain,
    by rw [ret_turn]; exact h.time, by rw [depth_turn]; exact h.depth⟩

lemma Site.region [SlabAPI] (h : Site D b x) (s : x ∈ slab) :
    ∀ᶠ y in 𝓝 x, Region D b y := by
  filter_upwards [h.near, h.basic.solves.filter_mono (nhds_le_nhdsSet s),
    h.basic.parity.filter_mono (nhds_le_nhdsSet s),
    h.basic.made.filter_mono (nhds_le_nhdsSet (h.sector s))] with y h v p m
  exact ⟨h, v, p, m⟩

lemma Site.point [SlabAPI] (h : Site D b x) (s : x ∈ slab) (l : |latitude x| < 0.4) :
    Point D b x := by
  refine ⟨h, l, fun hd => mem_interior_iff_mem_nhds.mpr ?_⟩
  have g := (h.travel (h.depths_of hd)).toSite
  have t := h.segment s hd
  exact (g.region t).and
    (cd_turn.continuous.continuousAt.eventually (g.turned.region ((turn_mem_slab _).mpr t)))

namespace Point
variable (h : Point D b x)
include h

lemma region : Region D b x := by
  have g := h.inside right_mem_uIcc
  rw [h.recover] at g
  exact (interior_subset g).1

lemma turned : Point D b (turn x) := by
  refine ⟨h.toSite.turned, by rw [lat_turn, abs_neg]; exact h.lat, ?_⟩
  rw [depth_turn]
  intro d hd
  rw [route_turn]
  apply mem_interior_iff_mem_nhds.mpr
  have t : Tendsto turn (𝓝 (turn (route D x d))) (𝓝 (route D x d)) := by
    simpa only [turn_turn] using (cd_turn.continuous.continuousAt (x := turn (route D x d))).tendsto
  filter_upwards [t (mem_interior_iff_mem_nhds.mp (h.inside hd))] with y g
  exact ⟨turn_turn y ▸ g.2, g.1⟩

lemma route_point (hd : d ∈ uIcc 0 (D.depth x)) :
    Point D b (route D x d) := by
  have g := h.travel (h.depths_of hd)
  refine ⟨g.toSite, by rw [latitude, g.angle_eq, foot_angle]; exact h.lat, ?_⟩
  rw [g.coord]
  intro t ht
  rw [route, g.foot]
  exact h.inside (uIcc_subset_uIcc left_mem_uIcc hd ht)

lemma route_gate (hd : d ∈ uIcc 0 (D.depth x)) :
    gate D b.U (route D x d) ↔ gate D b.U x := by
  have g := h.travel (h.depths_of hd)
  unfold gate
  rw [g.phase, h.phase, g.time_eq, foot_time]
  rw [← angle, g.angle_eq, foot_angle, angle]

lemma near : ∀ᶠ y in 𝓝 x, Point D b y := by
  have v : ∀ᶠ z in 𝓝 x ×ˢ 𝓝ˢ (uIcc 0 (D.depth x)), route D z.1 z.2 ∈ field D b := by
    rw [← nhdsSet_singleton, ← isCompact_singleton.nhdsSet_prod_eq isCompact_uIcc]
    refine eventually_nhdsSet_iff_forall.mpr ?_
    rintro ⟨y, d⟩ ⟨hy, hd⟩
    obtain rfl : y = x := hy
    exact (h.cd_route (h.depths_of hd)).continuousAt.eventually
      (isOpen_interior.eventually_mem (h.inside hd))
  obtain ⟨_, a, p, t, k⟩ := eventually_prod_iff.mp v
  obtain ⟨i, j, e, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((nhds_le_nhdsSet right_mem_uIcc) t)
  filter_upwards [a, h.toSite.near,
    h.cd_z.continuousAt.abs.eventually (gt_mem_nhds h.lat),
    h.cd_depth.continuousAt.eventually (isOpen_Ioo.eventually_mem e)] with y a b l r
  refine ⟨b, l, fun hd => k a ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := D.depth x) hd with g | g
  · exact t.self_of_nhdsSet _ g
  exact sub (ordConnected_Ioo.uIcc_subset e r g)

end Point

lemma Stage.covers [SlabAPI] (s : Stage D b) (hx : x ∈ slab) :
    Point D b x ∨ ∀ᶠ y in 𝓝 x, ¬gate D b.U y := by
  by_cases e : D.phase x ∈ Icc (label (5.3*b.U)) (label (5.7*b.U))
  swap
  · exact .inr ((s.geo.continuous_phase.continuousAt.eventually
      (isClosed_Icc.isOpen_compl.eventually_mem e)).mono fun _ h g => h g.1)
  have l : -4 < 5.3*b.U := by linarith only [s.pos]
  have u : -4 < 5.7*b.U := by linarith only [s.pos]
  have t : 5.7*b.U ≤ D.δ/2 := by linarith only [s.pos, s.basic.span.2]
  have g := s.geo.early ⟨hx, e.2.trans (SlabAPI.mono_label.monotoneOn u (u.trans_le t) t)⟩
  obtain ⟨r, p⟩ := s.geo.label_ret g.domain.2.1
  rw [← p] at e
  have a := (SlabAPI.mono_label.le_iff_le l r).mp e.1
  have bnd := (SlabAPI.mono_label.le_iff_le r u).mp e.2
  have h : Site D b x := by
    refine ⟨s, g.domain, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith only [a, s.pos]
    · linarith only [bnd, s.pos]
    · linarith only [g.depth.1, s.good.eps.2]
    · linarith only [g.depth.2]
  rcases lt_or_ge |latitude x| 0.4 with lat|lat
  · exact .inl (h.point hx lat)
  have z : 0.3 < |latitude x| := by linarith only [lat]
  exact .inr ((h.cd_z.continuousAt.abs.eventually (lt_mem_nhds z)).mono fun _ v g =>
    (not_le_of_gt v) g.2)

lemma open_off : IsOpen {x | Point D b x ∧ ¬gate D b.U x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨h, e⟩
  have ct := h.geo.continuous_phase.continuousAt.prodMk_nhds h.cd_z.continuousAt.abs
  exact h.near.and (ct.eventually
    ((isClosed_Icc.prod isClosed_Iic).isOpen_compl.eventually_mem e))

structure Rate where
  B : Budget
  l : Hy ℝ
  r : Hy ℝ
  pos : Ev (0 < l ∧ 0 < r)
  short : l ≲ r ^ 3
  narrow : r ≲ 1

def loom (D : Deck) (b : Pattern) (m : Rate) : Loom where
  patch := {x | Point D b x}
  open_patch := isOpen_iff_mem_nhds.mpr fun _ => Point.near
  off := {x | Point D b x ∧ ¬gate D b.U x}
  open_off := open_off
  off_patch := fun _ h => h.1
  u := D.ret
  z := latitude
  smooth_u := fun h => (show Point D b _ from h).cd_time
  smooth_z := fun h => (show Point D b _ from h).cd_z
  B := m.B
  l := m.l
  r := m.r
  pos := m.pos
  short := m.short
  narrow := m.narrow

lemma Stage.through [SlabAPI] (s : Stage D b) (m) :
    Through D b.U (loom D b m) where
  slab := by
    intro x hx
    rcases s.covers hx with v|v
    · exact .inl v
    right
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [v] with y hy
    by_cases h : Point D b y
    · exact .inr ⟨h, hy⟩
    exact .inl h
  off _ h g := ⟨h, g⟩

lemma flip_loom (m) : Flip (loom D b m) where
  patch := fun _ => Point.turned
  off := fun _ h => ⟨h.1.turned, fun g => h.2 (gate_turn.mp g)⟩
  u _ := ret_turn
  z _ := lat_turn

/-! ## Linear transport on the patch -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

/-- Solve a linear ODE with a parameter p. Use the smooth dependence
theorem on extended state space. -/
private lemma affine_flow [CompleteSpace E] (f : X × ℝ → (E →L[ℝ] E)) (g : X × ℝ → E) :
    ∃ u : (X × E) × ℝ → E, (∀ p, u (p, 0) = p.2) ∧
      ∀ (p : X) (v : E) (t : ℝ),
      (∀ r ∈ uIcc 0 t, ContDiffAt ℝ ∞ f (p, r) ∧ ContDiffAt ℝ ∞ g (p, r)) →
      ContDiffAt ℝ ∞ u ((p, v), t) ∧
      HasDerivAt (fun r => u ((p, v), r)) (f (p, t) (u ((p, v), t)) + g (p, t)) t ∧
      (v = 0 → (∀ r ∈ uIcc 0 t, g (p, r) = 0) → u ((p, v), t) = 0) := by
  let F := fun z : ℝ × X × E => ((0:X), f (z.2.1, z.1) z.2.2 + g (z.2.1, z.1))
  let P := odeC F
  have ok := odeC_good F
  refine ⟨fun w => (P.flow 0 w.1 w.2).2, fun _ => congrArg Prod.snd (P.flow_self ..), ?_⟩
  intro p v t h
  have cd r (hr : r ∈ uIcc 0 t) (w : E) : ContDiffAt ℝ ∞ F (r, p, w) := by
    have a : ContDiffAt ℝ ∞ (fun z : ℝ × X × E => (z.2.1, z.1)) (r, p, w) :=
      contDiffAt_snd.fst.prodMk contDiffAt_fst
    exact contDiffAt_const.prodMk ((((h r hr).1.comp (r, p, w) a).clm_apply contDiffAt_snd.snd).add
      ((h r hr).2.comp (r, p, w) a))
  have cf : ContinuousOn (fun r => f (p, r)) (uIcc 0 t) :=
    fun r hr => ((h r hr).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have cg : ContinuousOn (fun r => g (p, r)) (uIcc 0 t) :=
    fun r hr => ((h r hr).2.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨z, rfl, hz⟩ := exists_linear_ode isPreconnected_uIcc cf cg left_mem_uIcc v
  have sol : P.Sol (fun r => (p, z r)) (uIcc 0 t) := fun r hr =>
    ⟨(cd r hr (z r)).of_le (show 1 ≤ ∞ by decide), (hasDerivWithinAt_const ..).prodMk (hz r hr)⟩
  have life : P.Lives 0 (p, z 0) t := ⟨_, sol, rfl⟩
  have value r (hr : r ∈ uIcc 0 t) : P.flow 0 (p, z 0) r = (p, z r) :=
    ok.eq_of_sol isPreconnected_uIcc sol left_mem_uIcc hr
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have v : ContDiffAt ℝ ∞ P.flowMap (0, (p, z 0), t) := by
      refine ok.contDiffAt_flowMap life (by decide) (by decide) ?_
      intro r hr
      change ContDiffAt _ _ _ (r, P.flow 0 (p, z 0) r)
      rw [value _ hr]
      exact cd r hr _
    exact (v.comp ((p, z 0), t) (contDiffAt_const.prodMk contDiffAt_id)).snd
  · have k : HasDerivAt (P.flow 0 (p, z 0)) (F (t, P.flow 0 (p, z 0) t)) t :=
      (ok.sol_flow _ _ t life).2.hasDerivAt ((ok.isOpen_life _ _).mem_nhds life)
    rw [value t right_mem_uIcc] at k ⊢
    exact (ContinuousLinearMap.snd ℝ X E).hasFDerivAt.comp_hasDerivAt t k
  · intro zv gg
    rw [value t right_mem_uIcc]
    refine unique_linear_ode (b := fun r => g (p, r)) (δ := fun _ => 0)
      isPreconnected_uIcc cf hz ?_ left_mem_uIcc zv right_mem_uIcc
    intro r hr
    rw [map_zero, gg r hr, add_zero]
    exact hasDerivWithinAt_const ..

end

structure Boundary (D : Deck) (b : Pattern) (q : X → E) : Prop where
  smooth {x : X} : Point D b x → D.depth x = 0 → Smooth q x
  silent {x : X} : Point D b x → D.depth x = 0 → ¬gate D b.U x → q x = 0

lemma Boundary.zero : Boundary D b (0 : X → E) :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ _ => rfl⟩

lemma Boundary.carry [CompleteSpace E] {m : Rate} {q : X → E} (k : Boundary D b q)
    (c : X → ℝ) (hc : ∀ x, Point D b x → Smooth c x ∧ c x ≠ 0)
    (A : X → (E →L[ℝ] E)) (hA : ∀ x, Point D b x → Smooth A x)
    {r : X → E} (hr : Room (loom D b m) r) :
    ∃ v, Room (loom D b m) v ∧
      (∀ x, Point D b x → fderiv ℝ v x ((c x)⁻¹ • vector D x) - A x (v x) = r x) ∧
      (∀ x, Point D b x → D.depth x = 0 → v x = q x) := by
  let f := (fun x => c x • A x) ∘ Function.uncurry (trace D)
  let g := (fun x => c x • r x) ∘ Function.uncurry (trace D)
  obtain ⟨u, base, u_prop⟩ := affine_flow f g
  let start := fun x => q (route D x 0)
  let v := fun x => u ((foot D x, start x), D.depth x)
  have sm {x} (h : Point D b x) (d) (hd : d ∈ uIcc 0 (D.depth x)) :
      ContDiffAt ℝ ∞ f (foot D x, d) ∧ ContDiffAt ℝ ∞ g (foot D x, d) := by
    have a := h.route_point hd
    have e := (h.travel (h.depths_of hd)).cd_trace
    exact ⟨((hc _ a).1.smul (hA _ a)).comp (foot D x, d) e,
      ((hc _ a).1.smul (hr.smooth a)).comp (foot D x, d) e⟩
  have cd {x} (h : Point D b x) : Smooth v x := by
    have a : Smooth start x :=
      (k.smooth (h.route_point left_mem_uIcc) (h.travel depths_zero).coord).comp x
        ((h.cd_route depths_zero).comp (f := fun z => (z, 0)) x (contDiffAt_id.prodMk contDiffAt_const))
    exact (u_prop _ (start x) _ (sm h)).1.comp x ((h.cd_foot.prodMk a).prodMk h.cd_depth)
  refine ⟨v, ⟨fun h => cd h, ?_⟩, ?_, ?_⟩
  · rintro x ⟨h, hg⟩
    refine (u_prop _ (start x) _ (sm h)).2.2 (k.silent
      (h.route_point left_mem_uIcc) (h.travel depths_zero).coord
      (fun p => hg ((h.route_gate left_mem_uIcc).mp p))) ?_
    intro d hd
    change c _ • r (route D x d) = 0
    rw [hr.silent ⟨h.route_point hd, fun p => hg ((h.route_gate hd).mp p)⟩, smul_zero]
  · intro x h
    have a : HasDerivAt (v ∘ route D x) (fderiv ℝ v x (vector D x)) (D.depth x) :=
      HasFDerivAt.comp_hasDerivAt _ (by rw [h.recover]; exact (cd h).diff.hasFDerivAt) h.tangent
    have t := (u_prop _ (start x) _ (sm h)).2.1
    have e : v ∘ route D x =ᶠ[𝓝 (D.depth x)] (fun d => u ((foot D x, start x), d)) := by
      filter_upwards [isOpen_Ioo.eventually_mem h.depth] with d hd
      dsimp only [Function.comp_apply, v, start]
      rw [(h.travel hd).foot, (h.travel hd).coord, route, (h.travel hd).foot, route]
    rw [map_smul, a.unique (t.congr_of_eventuallyEq e)]
    let y := route D x (D.depth x)
    change _ • (c y • A y (v x) + c y • r y) - _ = _
    rw [show y = x from h.recover, ← smul_add, inv_smul_smul₀ (hc x h).2, add_sub_cancel_left]
  intro x h d
  simp only [v, d, base, start]
  rw [← d, h.recover]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe
