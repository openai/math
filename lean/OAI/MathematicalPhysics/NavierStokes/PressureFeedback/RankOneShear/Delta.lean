module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.MorreyProof
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Base

import OAI.Analysis.AsymptoticField.Material

/-!
# Slit bootstrap: the two main applications of the coupling estimate

See `Promote.improve` (base), `Nominal.response_pair` (tangent).
Both use the same straight line geometry and bounded coefficients;
the rest of the bootstrap will arrange control of source and force terms
for these applications.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix FastRow

variable [Scale]

open MovingDomain
open scoped CostScope MatRules VectorCost

variable {w : Window}

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-! ## Splitting the Dirac equation -/

section

/-- Stack a gradient row with a Jacobian, to get a quaternionic gradient. -/
def stack (a : AsymptoticVector3) (M : AsymptoticMatrix3) : QRow := fun i => (a i, M.col i)

/-- Extract vector rows, as a Jacobian. -/
def vmat (g : QRow) : AsymptoticMatrix3 := columns (fun i => (g i).2)

/-- Vector inclusion. -/
def imag (v : AsymptoticVector3) : Quat := (0, v)

/-- Dirac symbol on Jacobians: negative divergence and curl. -/
def dc (M : AsymptoticMatrix3) : Quat := symbol (stack 0 M)

lemma ALin.vmat : ALin vmat :=
  tr.comp (pi (fun i => snd.comp (index i)))

lemma ALin.imag : ALin imag := null.prod ident
lemma Lin.imag : Lin imag := ALin.imag.toLin

lemma ALin.stack : ALin (stack 0) :=
  pi fun i => null.prod (col i)

lemma ALin.dc : ALin dc := symbol.comp stack
lemma Lin.dc : Lin dc := ALin.dc.toLin

lemma vmat_stack (a M) : vmat (stack a M) = M := rfl

lemma mm_stack (a M B) : mm (stack a M) B = stack (Bᵀ *ᵥ a) (M * B) := by
  funext i
  unfold mm plug stack
  apply Prod.ext
  · simp [Prod.fst_sum, Matrix.mulVec, dotProduct]
  · simp [Prod.snd_sum]
    ext
    simp [Matrix.mul_apply, mul_comm]

lemma symbol_stack (a M) :
    symbol (stack a M) = (-M.trace, a + axial M) := by
  unfold symbol spin stack
  apply Prod.ext
  · simp [Prod.fst_sum, Matrix.trace, asymptoticUnitVec]
  · rw [Prod.snd_sum]
    change ∑ i, (a i • _ + _) = _
    rw [Finset.sum_add_distrib, sum_smul_asymptoticUnitVec, ← jacobianWithin_mulVec_id M 0]
    exact congrArg (a + ·) (Material.curl_eq_sum _ _).symm

lemma dc_eq (M) : dc M = (-M.trace, axial M) := by
  rw [dc, symbol_stack, zero_add]

variable {I : Set 𝓡} {f : Sheet3 X} {g : Sheet3 Y}

lemma Smooth.prod (hf : Smooth I f) (hg : Smooth I g) :
    Smooth I (fun t x => (f t x, g t x)) :=
  let ⟨_, ho, hi, rf, rg⟩ := hf.two hg
  ⟨_, ho, hi, rf.prod rg⟩

lemma dt_diff {f' u u' : Sheet3 X} {c : 𝓡} (hf : Smooth I f) (hf' : Smooth I f')
    (h : ∀ {s}, s ∈ I → ∀ x, dt f s x = c • u s x)
    (h' : ∀ {s}, s ∈ I → ∀ x, dt f' s x = c • u' s x) :
    EqOn (dt (f - f')) (c • (u - u')) I := by
  intro s hs
  rw [dt_sub hf hf' hs]
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply, h hs, h' hs, smul_sub]

lemma dt_prod (hf : Smooth I f) (hg : Smooth I g) {t} (ht : t ∈ I) (x) :
    dt (fun s y => (f s y, g s y)) t x = (dt f t x, dt g t x) := by
  rw [dt_dirDerivWithin, dt_dirDerivWithin, dt_dirDerivWithin]
  exact (hf.timeAt ht x).cdr.dirDerivWithin_prod (hg.timeAt ht x).cdr _

lemma grad_pair {a b} (ha : Smooth I a) (hb : Smooth I b) {t} (ht : t ∈ I) (x) :
    grad (fun s y => (a s y, b s y)) t x = stack (grad a t x) (jac b t x) :=
  funext fun _ => (ha.sliceAt ht x).cdr.dirDerivWithin_prod (hb.sliceAt ht x).cdr _

lemma grad_imag {u} (hu : Smooth I u) {t} (ht : t ∈ I) (x) :
    grad (fun s y => imag (u s y)) t x = stack 0 (jac u t x) :=
  (grad_pair (.const 0) hu ht x).trans
    (congrArg (stack · _) (funext fun _ => dirDerivWithin_const ..))

end

/-! ## Straight-path coefficients and defects -/

section

variable {b : Stage}

/-- Straight paths for the Morrey estimate; `G` there includes the time scaling. -/
def pathLines (w : Window) (b : Stage) : Lines where
  Z := (ref w b).Y
  G := w.j • initial b

lemma Window.coeff_j (w : Window) : Coeff (fun _ _ => w.j) :=
  .const _ (by rw [len_real]; exact Arch.of_le (abs_nonneg _) w.j_abs)

lemma Window.coeff_run (w : Window) : Coeff (fun s _ => w.run s) := by
  simpa only [smul_eq_mul, mul_comm _ w.j] using! w.coeff_j.time

/-- Div–curl residual of the base pose. -/
def Pose.source (a : Pose) : Sheet3 Quat :=
  fun s x => dc (a.A s x) - imag (a.W s x)

/-- Vortex equation residual. -/
def Pose.force (a : Pose) (w : Window) : Field3 :=
  dt a.W - w.j • (fun s x => a.A s x *ᵥ a.W s x)

namespace Nominal

variable (h : Nominal w b)
include h

lemma initial_bound {d : ℝ} (hd : 1 < d) (x) :
    len (initial b x) ≤ fixed d := by
  obtain ⟨M, hM, e⟩ := h.initial_shear x
  obtain ⟨d', hd', e'⟩ := exists_between hd
  have s : ‖len (initial b x - M)‖ < 1 := by rw [norm_len]; trop [e]
  rw [← sub_add_cancel (initial b x) M]
  refine (len_add ..).trans ?_
  refine add_le_of_le_sub_left ?_
  refine (hM.len_bound hd').trans ((le_sub_comm).mpr ?_)
  rw [← fixed_sub]
  have ep := sub_pos.mpr e'
  have ef : (0 : 𝓡) < fixed (d - d') := by simpa using fixed_lt.mpr ep
  ctrop (mode := fine) [s, ef, Arch.fixed_right ep.ne']

variable [NearlyInternal.ColKernelTheory]

lemma lines : (pathLines w b).Good where
  smooth := h.straight_moves.Y
  bij _ hs := h.straight_bij hs
  nonsing _ hs := h.straight_nonsing hs
  inverse := h.straight_inverse
  drift := ⟨_, fun _ hs => h.straight_moves.displacement hs⟩
  reg := (RegularOn.const w.j).smul h.initial_regular
  frame s _ x := by
    change (ref w b).F s x = 1 + s • w.j • initial b x
    rw [h.straight_F, smul_smul, mul_comm]
    rfl
  bound _ hd x := by
    change len (w.j • initial b x) ≤ _
    rw [len_smul]
    exact (mul_le_of_le_one_left (len_nn _) w.j_abs).trans (h.initial_bound hd x)
  trace x := by
    change (w.j • initial b x).trace = 0
    rw [Matrix.trace_smul, h.initial_trace, smul_zero]
  flat x := by
    have e : ‖len (w.j • initial b x).adjugate‖ < 1 := by
      rw [norm_len, Matrix.adjugate_smul]
      trop [h.initial_adj x]
    change len (w.j • initial b x).adjugate ≺ₐ 1
    ctrop (mode := fine) [e]

lemma coeff_G : Coeff (ref w b).G :=
  .static h.initial_regular (fun x => Arch.trans
    (Arch.of_le (len_nn _) (h.initial_bound (d := 2) (by norm_num) x)) (Arch.fixed_left _))

lemma coeff_W : Coeff (ref w b).W := ALin.ax.coeff h.coeff_G

lemma coeff_F : Coeff (ref w b).F := by
  rw [show (ref w b).F = _ from funext fun s => funext (h.straight_F s)]
  exact (Coeff.const _ arch_one).add (ABi.smul.coeff w.coeff_run h.coeff_G)

lemma coeff_B : Coeff (ref w b).B := ABi.cof.coeff h.coeff_F h.coeff_F
lemma coeff_A : Coeff (ref w b).A := ABi.mat.coeff h.coeff_G h.coeff_B

variable (p : Cap)

lemma straight_U : Paid p .strong (ref w b).U w.tiny :=
  .static _ _ (h.velocity.smooth.slice w.long_zero) (h.u_size w.long_zero)

/-- Straight pose: A is approximately static G, since G is nearly a shear. -/
lemma offset : Paid p .strong ((ref w b).A - fun _ => initial b) w.shearFee := by
  have hsq := Paid.static p .strong
    (Bi.mat.reg h.initial_regular h.initial_regular) h.initial_sq
  have had : Paid p .strong (fun _ x => (initial b x).adjugate) w.shearFee := by
    refine .static _ _ ?_ h.initial_adj
    simp_rw [← cof_self]
    exact Bi.cof.reg h.initial_regular h.initial_regular
  have hr := w.coeff_run.paid p .strong
  have hrr := Bi.smul.paid hr hr
  refine (((Bi.smul.paid hrr (Bi.mat.paid (.static p _ h.initial_regular h.initial_size) had)).sub
    (Bi.smul.paid hr hsq)).mono (by trop [])).congr (fun s _ => funext fun x => ?_)
  simpa only [sq] using! h.straight_A s x

lemma source : Paid p .strong (ref w b).source w.shearFee := by
  refine (Lin.dc.paid (h.offset p)).congr (fun s _ => funext fun x => ?_)
  change dc _ - _ = dc ((ref w b).A s x - initial b x)
  rw [Lin.dc.sub, dc_eq (initial b x), h.initial_trace, neg_zero]
  rfl

lemma force : Paid p .strong ((ref w b).force w) w.shearFee := by
  have ha := Paid.static p .strong
    (Bi.mulVec.reg h.initial_regular (Lin.ax.reg h.initial_regular)) h.initial_ax
  have hs := Bi.mulVec.paid (h.offset p) (h.coeff_W.paid p .strong)
  refine (((hs.add ha).scale w.j).neg.mono (by trop [])).congr (fun s _ => funext fun x => ?_)
  change dt (ref w b).W s x - _ = -(w.j • (
    ((ref w b).A s x - initial b x) *ᵥ (ref w b).W s x + initial b x *ᵥ (ref w b).W s x))
  rw [Matrix.sub_mulVec, sub_add_cancel, straight_dW, zero_sub]
  rfl

end Nominal

end

/-! ## Price arithmetic for paired fields -/

section

/-- Paired price: right-hand sheet (nominal) and difference. We price expressions
in both poses by building up from priced pairs through algebraic operations. -/
structure Twins (p : Cap) (d : Grade) (f f' : Sheet3 X) (A B : ℝ) : Prop where
  nom : Paid p d f' A
  diff : Paid p d (f - f') B

variable {p : Cap} {d : Grade} {f f' : Sheet3 X} {A B C D : ℝ}

namespace Twins

lemma mono (h : Twins p d f f' A B) (ha : A ≤ C) (hb : B ≤ D) :
    Twins p d f f' C D :=
  ⟨h.nom.mono ha, h.diff.mono hb⟩

lemma weak (h : Twins p d f f' A B) : Twins p .weak f f' A B :=
  ⟨h.nom.weak, h.diff.weak⟩

variable [ModelVectorSpace X X₀]

lemma left (h : Twins p d f f' A B) : Paid p d f (max A B) := by
  simpa only [add_sub_cancel] using h.nom.add h.diff

variable {g g' : Sheet3 X}

lemma congr (h : Twins p d f f' A B) (e : EqOn g f slit) (e' : EqOn g' f' slit) :
    Twins p d g g' A B :=
  ⟨h.nom.congr e', h.diff.congr (fun _ hs => congrArg₂ (· - ·) (e hs) (e' hs))⟩

lemma add (h : Twins p d f f' A B) (k : Twins p d g g' C D) :
    Twins p d (f + g) (f' + g') (max A C) (max B D) :=
  ⟨h.nom.add k.nom, by rw [add_sub_add_comm]; exact h.diff.add k.diff⟩

lemma sub (h : Twins p d f f' A B) (k : Twins p d g g' C D) :
    Twins p d (f - g) (f' - g') (max A C) (max B D) :=
  ⟨h.nom.sub k.nom, by rw [sub_sub_sub_comm]; exact h.diff.sub k.diff⟩

lemma upgrade [FiniteDimensional 𝓡 X] (h : ∀ p, Twins p d f f' A B) (p : Cap) :
    Twins p .strong f f' A B :=
  ⟨Paid.upgrade (fun q => (h q).nom) _, Paid.upgrade (fun q => (h q).diff) _⟩

end Twins

variable [ModelVectorSpace X X₀]

lemma Paid.self (h : Paid p d f A) : Twins p d f f A 0 :=
  ⟨h, by rw [sub_self]; exact zero ..⟩

lemma Paid.single (h : Paid p d f B) : Twins p d f 0 0 B :=
  ⟨zero .., by rw [sub_zero]; exact h⟩

variable [FiniteDimensional 𝓡 X] [ModelVectorSpace Y Y₀]

lemma Lin.twins {L : X → Y} (h : Lin L) (hf : Twins p d f f' A B) :
    Twins p d (fun s x => L (f s x)) (fun s x => L (f' s x)) A B :=
  ⟨h.paid hf.nom, (h.paid hf.diff).congr fun _ _ => funext fun _ => (h.sub ..).symm⟩

variable [FiniteDimensional 𝓡 Y] [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z]

variable {g g' : Sheet3 Y} {b : X → Y → Z}

lemma Bi.twins (h : Bi b) (hf : Twins p .strong f f' A B) (hg : Twins p d g g' C D) :
    Twins p d (fun s x => b (f s x) (g s x)) (fun s x => b (f' s x) (g' s x))
      (A * C) (max (B * max C D) (A * D)) :=
  ⟨h.paid hf.nom hg.nom, ((h.paid hf.diff hg.left).add (h.paid hf.nom hg.diff)).congr
    fun _ _ => funext fun _ => h.diff ..⟩

lemma Bi.twins' (h : Bi b) (hf : Twins p d f f' A B) (hg : Twins p .strong g g' C D) :
    Twins p d (fun s x => b (f s x) (g s x)) (fun s x => b (f' s x) (g' s x))
      (C * A) (max (D * max A B) (C * B)) :=
  h.swap.twins hg hf

variable {R S : ℝ}

lemma Twins.jac {u u' : Field3} (h : Twins p d u u' A B)
    (hu : Band slit S u) (hu' : Band slit R u') (hr : 0 < R) (hs : R ≤ S) :
    Twins p d (jac u) (jac u') (R * A) (S * B) :=
  ⟨h.nom.jac hu' hr, (h.diff.jac (hu.sub (hu'.mono hr hs)) (hr.trans_le hs)).congr
    fun _ ht => (jac_sub h.left.smooth h.nom.smooth ht).symm⟩

lemma Twins.translate {a a'} (h : Twins p d f f' A B) (ha : Twins p .strong a a' C D)
    (hf : Band slit R f) (hf' : Band slit R f')
    (hr : 0 < R) (hs : max C D * R < 1) {y : AsymptoticVector3 → AsymptoticVector3} (hy : Regular y) :
    Twins p d (fun s x => f s (y x + a s x)) (fun s x => f' s (y x + a' s x))
      A (max B (D * (R * A))) := by
  have ha' := ha.nom.mono (le_max_left _ D)
  have sm := h.nom.smooth.pull ((Smooth.static hy).add ha'.smooth)
  refine ⟨⟨sm, fun x => (h.nom.shift (ha'.price x) hf' hr hs).price (y x)⟩,
    (h.left.smooth.pull ((Smooth.static hy).add ha.left.smooth)).sub sm, fun x => ?_⟩
  exact (((h.diff.shift (ha.left.price x) (hf.sub hf') hr hs).add
    (h.nom.shift_sub hf' hr (ha.left.price x) (ha'.price x) hs (ha.diff.price x))).price
      (y x)).congr fun _ _ => (sub_add_sub_cancel ..).symm

end

/-! ## Price comparison of poses -/

section

/-- Price at most one for F, G, W (G weak, rest strong). -/
structure Paced (p : Cap) (a : Pose) : Prop where
  F : Paid p .strong a.F 1
  G : Paid p .weak a.G 1
  W : Paid p .strong a.W 1

/-- Comparing poses: prices of F, G, W discrepancies (G weak, rest strong). -/
structure Delta (p : Cap) (a b : Pose) (M : ℝ) : Prop where
  F : Paid p .strong (a.F - b.F) M
  G : Paid p .weak (a.G - b.G) M
  W : Paid p .strong (a.W - b.W) M

variable {p : Cap} {M N : ℝ} {a b c : Pose}

lemma Nominal.paced [NearlyInternal.ColKernelTheory] {z} (h : Nominal w z) (p : Cap) :
    Paced p (ref w z) :=
  ⟨h.coeff_F.paid .., h.coeff_G.paid .., h.coeff_W.paid ..⟩

lemma Paced.B (h : Paced p a) : Paid p .strong a.B 1 :=
  (Bi.cof.paid h.F h.F).mono (one_mul _).le

lemma Paced.A (h : Paced p a) : Paid p .weak a.A 1 :=
  (Bi.mat.paid' h.G h.B).mono (one_mul _).le

variable [ModelVectorSpace X X₀]

lemma Paid.chain {d : Grade} {f g u : Sheet3 X} (h : Paid p d (f - g) M) (k : Paid p d (g - u) M) :
    Paid p d (f - u) M := by
  rw [← sub_add_sub_cancel f g u]
  exact (h.add k).mono (max_le le_rfl le_rfl)

lemma Paid.of_diff {d : Grade} {f g : Sheet3 X} (h : Paid p d (f - g) M) (k : Paid p d g N)
    (hm : M ≤ N) : Paid p d f N := by
  rw [← sub_add_cancel f g]
  exact (h.add k).mono (max_le hm le_rfl)

namespace Delta

lemma mono (h : Delta p a b M) (hm : M ≤ N) : Delta p a b N :=
  ⟨h.F.mono hm, h.G.mono hm, h.W.mono hm⟩

lemma refl (p : Cap) (a) (hm : 0 ≤ M) : Delta p a a M := by
  constructor <;> rw [sub_self] <;> exact (Paid.zero ..).mono hm

lemma trans (h : Delta p a b M) (k : Delta p b c M) : Delta p a c M :=
  ⟨h.F.chain k.F, h.G.chain k.G, h.W.chain k.W⟩

lemma paced (h : Delta p a b M) (k : Paced p b) (hm : M ≤ 1) : Paced p a :=
  ⟨h.F.of_diff k.F hm, h.G.of_diff k.G hm, h.W.of_diff k.W hm⟩

lemma nonneg (h : Delta p a b M) : 0 ≤ M := h.F.nonneg

lemma B (h : Delta p a b M) (k : Paced p b) (hm : M ≤ 1) :
    Paid p .strong (a.B - b.B) M :=
  (Bi.cof.twins ⟨k.F, h.F⟩ ⟨k.F, h.F⟩).diff.mono (by trop [hm, h.nonneg])

lemma A (h : Delta p a b M) (k : Paced p b) (hm : M ≤ 1) :
    Paid p .weak (a.A - b.A) M :=
  (Bi.mat.twins' ⟨k.G, h.G⟩ ⟨k.B, h.B k hm⟩).diff.mono (by trop [hm, h.nonneg])

end Delta

namespace Ready

variable {E : ℝ} (P : Ready p E)
variable [Form X] [FiniteDimensional 𝓡 X]

lemma congr (he : 0 ≤ E) {f g : Sheet3 X} (hf : P.has f) (eqn : EqOn g f slit) :
    P.has g :=
  P.of_error hf (((Paid.zero ..).mono he).congr
    fun _ hs => sub_eq_zero.mpr (eqn hs))

lemma run (w : Window) {f : Sheet3 X} (hf : P.has f) : P.has (w.j • f) :=
  P.mul ABi.smul w.coeff_j hf

variable [ModelVectorSpace Y Y₀] [Form Y] [FiniteDimensional 𝓡 Y]
variable [ModelVectorSpace Z Z₀] [Form Z] [FiniteDimensional 𝓡 Z]

variable {d d' : Grade} {B : X → Y → Z} {f f' : Sheet3 X} {g : Sheet3 Y}

/-- Multiply by something near a coefficient, absorbing the price product. -/
lemma near (h : ABi B) (hg : P.has g) (k : Paid p d g M)
    (c : Coeff f') (hc : Paid p d' (f - f') N) (e : N * M ≤ E)
    (strong : d' = .strong ∨ d = .strong) :
    P.has (fun s x => B (f s x) (g s x)) := by
  have t : Paid p .weak (fun s x => B ((f - f') s x) (g s x)) (N * M) := by
    rcases strong with rfl | rfl
    · exact (h.toBi.paid hc k).weak
    · exact (h.toBi.paid' hc k).weak
  exact P.of_error (P.mul h c hg) ((t.mono e).congr
    fun _ _ => funext fun _ => (h.toBi.sub_left ..).symm)

end Ready

end

/-! ## Nonlinear estimate for the base equations -/

/-- Hypotheses for comparison improvement around straight motion.

Both poses are near straight within `R⁻¹`, between them discrepancy `R * D`.
Thus quadratic errors cost `D`. Also budget `D` for discrepancies of the
source (in the div–curl equation) and forcing (in the vorticity equation). -/
structure Promote (w : Window) (b : Stage) (p : Cap) (a r : Pose) (D : ℝ) : Prop where
  nom : Nominal w b
  left : Moves w a
  right : Moves w r
  real : Near a r D
  small : w.R * D ≤ w.R⁻¹
  near : Delta p r (ref w b) w.R⁻¹
  coarse : Delta p a r (w.R * D)
  source : Paid p .weak (a.source - r.source) D
  force : Paid p .weak (a.force w - r.force w) D

namespace Promote

variable {b : Stage} {p : Cap} {a r : Pose} {D : ℝ} (h : Promote w b p a r D)
include h

private def pot (a r : Pose) : Sheet3 Quat :=
  fun s x => imag ((a.U - r.U) s x)

private def state (a r : Pose) : Sheet3 (AsymptoticMatrix3 × AsymptoticVector3) :=
  fun s x => ((a.F - r.F) s x, (a.W - r.W) s x)

private lemma stack_grad {s} (hs : s ∈ slit) (x) :
    grad (pot a r) s x = stack 0 ((a.G - r.G) s x) := by
  unfold pot
  rw [grad_imag (h.left.U.sub h.right.U) hs, jac_sub h.left.U h.right.U hs]
  rfl

private lemma recover :
    EqOn (a.G - r.G) (fun s x => vmat (grad (pot a r) s x)) slit :=
  fun _ ht => funext fun _ => (congrArg vmat (h.stack_grad ht _)).symm

private lemma nonneg : 0 ≤ D := h.source.nonneg

private lemma near_left : Delta p a (ref w b) w.R⁻¹ :=
  (h.coarse.mono h.small).trans h.near

private lemma fee : w.R⁻¹ * (w.R * D) ≤ D := by trop [h.nonneg]

private lemma cap : w.R * D ≤ 1 := h.small.trans (by trop [])

variable [NearlyInternal.ColKernelTheory]

private lemma paced : Paced p r := h.near.paced (h.nom.paced p) (by trop [])

section

-- For any ready predicate, show it propagates as required in `Coupled`:
-- starting with ΔF (gives ΔB), then assuming ΔW too (gives source),
-- finally assuming ΔG too (gives time derivative).
variable (P : Ready p D) (hf : P.has (a.F - r.F))
include hf

private lemma adjugate : P.has (a.B - r.B) := by
  have l := P.near ABi.cof.swap hf h.coarse.F h.nom.coeff_F h.near_left.F h.fee (.inl rfl)
  have r' := P.near ABi.cof hf h.coarse.F h.nom.coeff_F h.near.F h.fee (.inl rfl)
  exact P.congr h.nonneg (P.add l r') fun _ _ => funext fun _ => Bi.cof.diff ..

/-- ΔA = ΔG * straight B, modulo the ready predicate on ΔF.
Indeed ΔA = ΔG * left B + right G * ΔB. Pay the first B's deviation from
straight out of budget. Second term follows from predicate on ΔB and G's
proximity to a bounded coefficient. -/
private lemma offset : P.has (a.A - r.A - (a.G - r.G) * (ref w b).B) := by
  have bg := h.coarse.B h.paced h.cap
  have bl := h.near_left.B (h.nom.paced p) (by trop [])
  have x := P.paid ((Bi.mat.paid' h.coarse.G bl).mono ((mul_comm ..).trans_le h.fee))
  have y := P.near ABi.mat (h.adjugate P hf) bg h.nom.coeff_G h.near.G h.fee (.inr rfl)
  refine P.congr h.nonneg (P.add x y) fun s _ => funext fun t => ?_
  simp only [Pose.A, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, sub_mul, mul_sub]
  abel

variable (hw : P.has (a.W - r.W))
include hw

private lemma operator : P.has ((pathLines w b).op (pot a r)) := by
  have x := P.add (P.paid h.source) (P.map ALin.imag hw)
  refine P.congr h.nonneg (P.sub x (P.map ALin.dc (h.offset P hf))) ?_
  intro s hs
  funext t
  rw [Lines.op, h.stack_grad hs, mm_stack, Matrix.mulVec_zero]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pose.source, Lin.dc.sub, Lin.imag.sub]
  change dc ((a.G s t - r.G s t) * (ref w b).B s t) = _
  abel

private lemma d_vortex (hg : P.has (a.G - r.G)) : P.has (dt (a.W - r.W)) := by
  have hA : P.has (a.A - r.A) :=
    sub_add_cancel (a.A - r.A) ((a.G - r.G) * (ref w b).B) ▸
      P.add (h.offset P hf) (P.mul' ABi.mat hg h.nom.coeff_B)
  have x := P.near ABi.mulVec.swap hA (h.coarse.A h.paced h.cap) h.nom.coeff_W
    h.near_left.W h.fee (.inl rfl)
  have y := P.near ABi.mulVec hw h.coarse.W h.nom.coeff_A
    (h.near.A (h.nom.paced p) (by trop [])) h.fee (.inr rfl)
  refine P.congr h.nonneg (P.add (P.paid h.force) (P.run w (P.add x y))) ?_
  intro s hs
  rw [dt_sub h.left.W h.right.W hs]
  funext t
  simp only [Pose.force, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ← Bi.mulVec.diff,
    smul_sub]
  abel

end

private lemma coupled : Coupled (pathLines w b) p (pot a r) (state a r) D := by
  refine ⟨Lin.imag.smooth (h.left.U.sub h.right.U),
    h.coarse.F.smooth.prod h.coarse.W.smooth,
    ⟨_, Lin.imag.small (h.left.tiny.sub h.right.tiny)⟩,
    fun _ hs x => max_le (h.real.F hs x) (h.real.W hs x), fun P st => ?_⟩
  have hf := P.map ALin.fst st
  have hw := P.map ALin.snd st
  refine ⟨h.operator P hf hw, fun hg => ?_⟩
  have k : P.has (a.G - r.G) := P.congr h.nonneg (P.map ALin.vmat hg) h.recover
  refine P.congr h.nonneg (P.prod (P.run w k) (h.d_vortex P hf hw k)) ?_
  intro s hs
  funext t
  unfold state
  rw [dt_prod h.coarse.F.smooth h.coarse.W.smooth hs, dt_diff h.left.F h.right.F h.left.dF
    h.right.dF hs]

/-- Improve price discrepancy `R * D` to `D`. -/
lemma improve : Delta p a r D := by
  obtain ⟨g, s⟩ := h.coupled.estimate h.nom.lines
  exact ⟨Lin.fst.paid s, (ALin.vmat.toLin.paid g).congr h.recover, Lin.snd.paid s⟩

end Promote

/-! ## Linear tangent estimate around the straight shear -/

variable {b : Stage}

/-- Curl of the vector part of the potential (derivatives transformed by `B`). -/
def recoil (B : Sheet3 AsymptoticMatrix3) (u : Sheet3 Quat) : Field3 :=
  fun s x => axial (vmat (mm (grad u s x) (B s x)))

variable (w b) in
/-- Dirac residual of potential/state pair, at straight reference. -/
def mismatch (u : Sheet3 Quat) (q : Field3) : Sheet3 Quat :=
  (pathLines w b).op u - (fun s x => imag (((ref w b).B s x)ᵀ *ᵥ q s x))

variable (w b) in
/-- ODE residual. -/
def forcing (u : Sheet3 Quat) (q : Field3) : Field3 :=
  dt q - w.j • (fun s x =>
    ((ref w b).F s x)ᵀ *ᵥ (recoil (ref w b).B u s x ⨯₃ (ref w b).W s x))

variable {p : Cap} {A A' M D : ℝ}
variable {u u' : Sheet3 Quat} {q q' : Field3}

lemma grad_sub (hu : Smooth slit u) (hu' : Smooth slit u') {s} (hs : s ∈ slit) :
    grad (u - u') s = grad u s - grad u' s :=
  funext fun x => (hu.sliceAt hs x).cgrad_sub (hu'.sliceAt hs x)

lemma mismatch_sub (hu : Smooth slit u) (hu' : Smooth slit u') :
    EqOn (mismatch w b (u - u') (q - q')) (mismatch w b u q - mismatch w b u' q') slit := by
  intro s hs
  funext x
  simp only [mismatch, Lines.op, grad_sub hu hu' hs, Pi.sub_apply,
    Bi.mm.sub_left, Lin.symbol.sub, Matrix.mulVec_sub, Lin.imag.sub]
  exact sub_sub_sub_comm ..

lemma forcing_sub (hu : Smooth slit u) (hu' : Smooth slit u')
    (hq : Smooth slit q) (hq' : Smooth slit q') :
    EqOn (forcing w b (u - u') (q - q')) (forcing w b u q - forcing w b u' q') slit := by
  intro s hs
  funext x
  simp only [forcing, recoil, grad_sub hu hu' hs, dt_sub hq hq' hs, Pi.sub_apply, Pi.smul_apply,
    Bi.mm.sub_left, ALin.vmat.sub, Lin.ax.sub, Bi.cross.sub_left, Matrix.mulVec_sub, smul_sub]
  exact sub_sub_sub_comm ..

namespace Nominal

variable [NearlyInternal.ColKernelTheory] (h : Nominal w b)
include h

lemma response (hu : Smooth slit u) (hq : Smooth slit q)
    (bu : Small slit u A) (bq : Small slit q M)
    (e : Paid p .weak (mismatch w b u q) M) (f : Paid p .weak (forcing w b u q) M) :
    Paid p .weak (grad u) M ∧ Paid p .strong q M := by
  refine Coupled.estimate ⟨hu, hq, ⟨_, bu⟩, bq, fun P hq => ?_⟩ h.lines
  constructor
  · exact P.of_error (P.map ALin.imag (P.mul ABi.mulVec (ALin.tr.coeff h.coeff_B) hq)) e
  · intro hg
    have r := P.map (ALin.ax.comp ALin.vmat) (P.mul' ABi.mm hg h.coeff_B)
    exact P.of_error (P.run w (P.mul ABi.mulVec (ALin.tr.coeff h.coeff_F)
      (P.mul' ABi.cross r h.coeff_W))) f

/-- Apply the coupling estimate twice, with the same straight reference:
to nominal fields and to differences. -/
lemma response_pair (hu : Smooth slit u) (hu' : Smooth slit u')
    (hq : Smooth slit q) (hq' : Smooth slit q')
    (bu : Small slit u A) (bu' : Small slit u' A')
    (bq : Small slit q' M) (dq : Small slit (q - q') D)
    (e : Twins p .weak (mismatch w b u q) (mismatch w b u' q') M D)
    (f : Twins p .weak (forcing w b u q) (forcing w b u' q') M D) :
    Twins p .weak (grad u) (grad u') M D ∧ Twins p .weak q q' M D := by
  obtain ⟨x, y⟩ := h.response hu' hq' bu' bq e.nom f.nom
  obtain ⟨x', y'⟩ := h.response (hu.sub hu') (hq.sub hq') (bu.sub bu') dq
    (e.diff.congr (mismatch_sub hu hu')) (f.diff.congr (forcing_sub hu hu' hq hq'))
  exact ⟨⟨x, x'.congr fun _ hs => (grad_sub hu hu' hs).symm⟩, y.weak, y'.weak⟩

end Nominal

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
