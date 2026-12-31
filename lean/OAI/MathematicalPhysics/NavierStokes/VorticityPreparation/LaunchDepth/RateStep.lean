module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.DepthRateTheorem
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Tape.Solve
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.InverseSquareRoots
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ToolsForCancellationOfAlias

/-!
# Propagating rates through evaluation

We prove `Rate.Family.propagate`, used both to exclude ripple
alias and to obtain depth rates. There is a family of tapes (same number of events,
each event identified with a fixed time interval, thus running gains
needn't be constant in the family). We test a shade condition on
trajectory values, field-wise in space, with weights distinguishing
planar and off-planar components.

At every instant we assume the scene and force satisfy some local
rules. They ensure the shade condition passes (actually improved by
one unit of weight) to velocity. Here the shade condition on inputs
may be strengthened by a **debt**, an additional shade assumed
satisfied by the true trajectories at this instant. In application
this debt comes from angular alias identities.

The conclusion is that the net increment in state satisfies the
(improved) shade condition.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale]

abbrev Shade.holds {I : Type} {I₀ : ℕ → Type} [Model I I₀] (S : Shade I)
    (f : I → 𝓡) (w : ℤ) : Prop := S.fit f ↑w

namespace Rate

abbrev Palette (I : Type) {I₀ : ℕ → Type} [Model I I₀] :=
  Bool → Shade (I × AsymptoticVector3)

/-- Cost of differentiating a scalar. -/
def price (deep : Bool) (j : Fin 3) : ℤ :=
  colWeight deep j - colWeight deep 0

def clockWeight (deep : Bool) : ℤ :=
  if deep then 0 else -4

/-- Off-planar components receive weight -3. -/
def weight : Reader.Part → Fin 3 → ℤ
  | .x, j => -price true j
  | .n, j => -3 + price true j

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]

/-- Global palette judgement on a family of states;
`extra` is a uniform additive correction. -/
def Colored (C : Palette I) (f : I → State) (extra : ℤ) : Prop :=
  ∀ b part j, (C b).holds (fun q => Reader.Test.eval ⟨b, q.2, part, j⟩ (f q.1))
    (weight part j + extra)

/-- Baseline inverse denominator used for analytic expansion. -/
structure Reference (C : Shade (I × AsymptoticVector3)) (k : I → Scene) (F : I → Force)
    (b : Bool) (v : AsymptoticVector3 → AsymptoticVector3) (d : AsymptoticVector3 → 𝓡) : Prop where
  horizontal (p) : v p 2 = 0
  unit (p) : max ‖v p‖ ‖d p‖ = 1
  close : ∃ r : ℝ, r < 1 ∧ ∀ i p, max ‖(F i).W b p - v p‖ ‖(F i).d b p - d p‖ ≤ r
  fit : C.holds (fun q => (k q.1).baseline b q.2 (v q.2) (d q.2)) 0

/--
Rules on the shade used at an individual instant. The `deep` flag
distinguishes weighting regimes. Inputs include primitive coefficients
and differential rule `diff`; `P` is the projection / shell step.
These rules pertain to how we
evaluate instantaneous velocity (`rhs`, scaled by gain).
-/
structure Rules (e : EvalParams) (deep : Bool) (C : Palette I)
    (F : I → Force) (k : I → Scene) (gain : I → 𝓡) : Prop where
  A (b j l) : (C b).holds (fun q => (k q.1).A b q.2 j l) (colWeight deep l)
  B (b j l) : (C b).holds (fun q => (k q.1).B b q.2 j l) (-colWeight deep j)
  hinv (b) : (C b).holds (fun q => (k q.1).h⁻¹) (-colWeight deep 0)
  gate (b) : (C b).holds (fun q => (k q.1).gate) 0
  clock (b) : (C b).holds (fun q => gain q.1) (clockWeight deep)
  chi (b) : (C b).holds (fun q => e.χ q.2) 0
  W (b j) : (C b).holds (fun q => (F q.1).W b q.2 j) (weight .x j)
  d (b) : (C b).holds (fun q => (F q.1).d b q.2) 0
  a (b) : (C b).holds (fun q => (F q.1).a b q.2) (-3)
  base (b) : ∃ v u, Reference (C b) k F b v u

  P {f : I → Bool → AsymptoticVector3 → AsymptoticVector3} {M w} :
    (∀ b, NearlyInternal (fun q : I × AsymptoticVector3 => f q.1 b q.2)) →
    (∀ i, Scene.Source e (f i) M) →
    (∀ b j, (C b).holds (fun q => f q.1 b q.2 j) w) →
    ∀ b j, (C b).holds (fun q => (k q.1).P (f q.1) b q.2 j) w

  diff (b) {f : I × AsymptoticVector3 → 𝓡} {r M w} : NearlyInternal f →
    (∀ i, Band r (fun p => f (i, p)) M) →
    (C b).holds f w →
    ∀ j, (C b).holds
      (fun q => dirDerivWithin univ (asymptoticUnitVec j) (fun p => f (q.1, p)) q.2)
      (w + price deep j)

/-- Hypotheses to `Family.propagate`. `instant`:
at every slot one has some local extra palette D which
already holds on the solution; local rules work on C combined with D.
(D will often test other requirements such as analyticity,
independent of weights.) -/
structure Family (e : EvalParams) (C : Palette I)
    (F : I → Force) (w : I → State) (T : I → Tape)
    (n : Hyper ℕ) : Prop where
  length (i) : (T i).n = n
  force (i) : (F i).OK e
  state (i) : (w i).OK e
  tape (i) : (T i).OK e
  ni_F : Force.NIFam F univ
  ni_w : State.NIFam w univ
  ni_T : Tape.NIFam e T univ
  launch : Colored C w 0

  instant (q : Slot) (hq : q ∈ Iio n ×ˢ collar) :
    ∃ deep, ∃ D : Palette I,
      (∀ u : 𝓡, ‖u‖ < 1 → Colored D
        (fun i => (T i).solve e (F i) (w i) (e.clock * u) q) 0) ∧
      Rules e deep (fun b => (C b).both (D b)) F
        (fun i => (T i).scene q) (fun i => (T i).gain q.1)

end Rate

/-!
## Instantaneous propagation of rates

Here we work through one evaluation of the velocity in the solver.
The input state is colored; the goal is the same for the velocity,
even improved by one weight unit after clock factors. The key is
the "deep" weighting regime:

* columns of A have weights `(-1,-1,2)`;
* off-planar components of state have weight `-3`;
* stress multiplier has weight `-3`;
* longitude derivative may cost `3`.

In the "shallow" regime the entries of A and all derivatives can be
assigned weight (or cost) zero, and we have a gain in the clocks.
-/

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]

namespace Shade

variable (S : Shade I)
variable {f g : I → 𝓡} {w v u : ℤ}

/-! Convenience operations with integer weights. -/

lemma relax (h : S.holds f w) (le : w ≤ v) : S.holds f v :=
  S.mono h (WithTop.coe_le_coe.mpr le)

lemma times (hf : S.holds f w) (hg : S.holds g v) :
    S.holds (fun i => f i * g i) (w + v) :=
  S.mul hf hg

lemma times_le (hf : S.holds f w) (hg : S.holds g v) (le : w + v ≤ u) :
    S.holds (fun i => f i * g i) u :=
  S.relax (S.times hf hg) le

end Shade

/-!
## Variable translations

A rule for the cost of differentiating implies a rule for variable
translations (on a ball of analyticity). Recurse on Taylor
coefficients in the direction of the displacement; at each step
each coordinate derivative is multiplied by a factor of compensating
weight.
-/

namespace Rate.Rules

variable {e : EvalParams} {deep : Bool} {C : Palette I}
  {F : I → Force} {k : I → Scene} {gain : I → 𝓡}
  (H : Rules e deep C F k gain)

variable {f : I × AsymptoticVector3 → 𝓡} {r A : ℝ} {b : Bool} {w : ℤ}

private lemma succ {f : AsymptoticVector3 → 𝓡} (hf : Band r f A)
    (p : AsymptoticVector3) {v : AsymptoticVector3} (hv : ‖v‖ ≤ r) (n : ℕ) :
    dcoeff (fun t : 𝓡 => f (p + t • v)) (n + 1) = (n + 1 : 𝓡)⁻¹ *
      ∑ j, v j * dcoeff (fun t : 𝓡 => dirDerivWithin univ (asymptoticUnitVec j) f (p + t • v)) n := by
  rw [(hf.bdisc p hv).dcoeff_line (fun _ => hf.discMap.differentiableAt hf.region trivial)]
  simp_rw [dirDerivWithin_eq_sum_asymptoticUnitVec _ v]
  have d j := (hf.dirDerivWithin_asymptoticUnitVec j).bdisc p hv
  rw [BDisc.dcoeff_sum (fun j _ =>
    ((BDisc.const (v j)).weaken (norm_le_pi_norm _ _)).smul (d j))]
  simp_rw [dcoeff_const_smul, smul_eq_mul]

include H

private lemma coeff (ni : NearlyInternal f) (band : ∀ i, Band r (fun p => f (i, p)) A)
    (hf : (C b).holds f w) {v : I × AsymptoticVector3 → AsymptoticVector3}
    (hv : ∀ j, (C b).holds (fun q => v q j) (-price deep j))
    (bound : ∀ q, ‖v q‖ ≤ r) (n : ℕ) :
    (C b).holds (fun q => dcoeff (fun t : 𝓡 => f (q.1, q.2 + t • v q)) n) w := by
  induction n generalizing f A w with
  | zero => simpa only [dcoeff_zero, zero_smul, add_zero] using hf
  | succ n ih =>
    simp_rw [fun q => succ (band q.1) q.2 (bound q) n]
    apply (C b).const_mul
    apply (C b).sum
    intro j _
    have hd := H.diff b ni band hf j
    refine (C b).times_le (hv j)
      (ih ?_ (fun i => (band i).dirDerivWithin_asymptoticUnitVec j) hd) (by omega)
    exact (Band.ni_dirDerivWithin (U := univ) (fun i _ => band i) (ni.mono (subset_univ _)) _).mono
      (fun _ _ => ⟨trivial, trivial⟩)

/-- Substitution with small displacements of the right weights. -/
lemma translate (ni : NearlyInternal f) (band : ∀ i, Band r (fun p => f (i, p)) A)
    (hf : (C b).holds f w) {x : I × AsymptoticVector3 → AsymptoticVector3}
    (hx : ∀ j, (C b).holds (fun q => x q j) (-price deep j))
    {s : ℝ} (hs : 0 < s) (hsr : s < r) (bound : ∀ q, ‖x q‖ ≤ s) :
    (C b).holds (fun q => f (q.1, q.2 + x q)) w := by
  have hr := hs.trans hsr
  obtain ⟨t, ht⟩ := exists_norm_col_eq (div_pos hs hr)
  have pos : 0 < ‖t‖ := ht.symm ▸ div_pos hs hr
  let v q := t⁻¹ • x q
  have hv q : ‖v q‖ ≤ r := by
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ pos, ht, div_mul_cancel₀ _ hr.ne']
    exact bound q
  refine (C b).congr ((C b).of_dcoeff (fun q => (band q.1).bdisc q.2 (hv q))
    (H.coeff ni band hf (fun j => (C b).const_mul _ (hx j)) hv)
    (ht.trans_lt ((div_lt_one hr).mpr hsr))) ?_
  exact fun _ => by rw [smul_inv_smul₀ (norm_pos_iff.mp pos)]

end Rate.Rules

/-! ## Propagation through velocity -/

namespace Rate

variable {e : EvalParams} {deep : Bool} {C : Palette I}
  {F : I → Force} {k : I → Scene} {gain : I → 𝓡}
  {w : I → State}

/-- Collected hypotheses for the instantaneous propagation, including
all regularity for the evaluation. -/
structure Local (e : EvalParams) (deep : Bool) (C : Palette I)
    (F : I → Force) (k : I → Scene) (gain : I → 𝓡) (w : I → State) : Prop where
  rules : Rules e deep C F k gain
  force (i) : (F i).OK e
  scene (i) : (k i).OK e
  state (i) : (w i).OK e
  ni_F : Force.NIFam F univ
  ni_k : Scene.NIFam e k univ
  ni_w : State.NIFam w univ
  colored : Colored C w 0

private lemma Rules.jac (H : Rules e deep C F k gain)
    {f : I → AsymptoticVector3 → AsymptoticVector3} {b : Bool} {A r : ℝ} {j : Fin 3} {a : ℤ}
    (ni : NearlyInternal (Function.uncurry f))
    (band : ∀ i, Band r (f i) A)
    (fit : (C b).holds (fun q => f q.1 q.2 j) a) (l : Fin 3) :
    (C b).holds (fun q => jacobianWithin univ (f q.1) q.2 j l) (a + price deep l) :=
  (C b).congr (H.diff b (ni.apply j) (fun i => (band i).apply j) fit l)
    (fun q => congrFun (jacobianWithin_row
      ((band q.1).discMap.differentiableAt (band q.1).region (mem_univ q.2)) j).symm l)

namespace Local

variable (H : Local e deep C F k gain w)

/-! ### Some weight arithmetic -/

section
omit [Scale]

private lemma weight_x (deep : Bool) (j : Fin 3) :
    weight .x j ≤ -price deep j := by
  cases deep <;> fin_cases j <;> decide

private abbrev vWeight (deep : Bool) : ℤ :=
  2 * colWeight deep 0

private lemma weight_m (deep : Bool) (j : Fin 3) :
    -colWeight deep j + (weight .n j + 0) ≤ vWeight deep := by
  cases deep <;> fin_cases j <;> decide

private lemma weight_drive (deep : Bool) (j : Fin 3) :
    clockWeight deep + (0 + (0 + (-colWeight deep j + vWeight deep))) ≤ weight .x j + -1 := by
  cases deep <;> fin_cases j <;> decide

private lemma weight_stress (deep : Bool) (j : Fin 3) :
    clockWeight deep + (0 + (-3 + colWeight deep j)) ≤ weight .n j + -1 := by
  cases deep <;> fin_cases j <;> decide

end

/-! ### Motion matrices -/

include H

private lemma x (b j) :
    (C b).holds (fun q => (w q.1).x b q.2 j) (-price deep j) :=
  (C b).relax (H.colored b .x j) (by rw [add_zero]; exact weight_x deep j)

private lemma dx (b j l) :
    (C b).holds (fun q => (1 + jacobianWithin univ ((w q.1).x b) q.2) j l)
      (-price deep j + price deep l) := by
  refine (C b).add ?_ (H.rules.jac (f := fun i => (w i).x b)
    ((H.ni_w b).fst.mono univ_prod_univ.symm.subset)
    (fun i => (H.state i).bx b) (H.x b j) l)
  simp only [Matrix.one_apply]
  split
  · subst j; rw [neg_add_cancel]; exact (C b).const _
  · exact (C b).zero _

private lemma translate {b} {M : I → AsymptoticVector3 → AsymptoticMatrix3}
    (ni : NearlyInternalOn (Function.uncurry M) (univ ×ˢ univ))
    (band : ∀ i, Band e.L⁻¹ (M i) e.L) {j l a}
    (fit : (C b).holds (fun q => M q.1 q.2 j l) a) :
    (C b).holds (fun q => M q.1 ((w q.1).X b q.2) j l) a :=
  H.rules.translate ((ni.entry j l).mono univ_prod_univ.symm.subset)
    (fun i => (band i).entry j l) fit (H.x b)
    (pow_pos e.Linv_pos 6)
    (by simpa only [pow_one] using
      pow_lt_pow_right_of_lt_one₀ e.Linv_pos e.Linv_lt (show 1 < 6 from by decide))
    (fun q => ((H.state q.1).bx b).bound q.2)

private lemma J (b j l) :
    (C b).holds (fun q => (k q.1).J (w q.1) b q.2 j l) (colWeight deep l) := by
  simp only [Scene.J, Matrix.mul_apply]
  exact (C b).sum fun m _ => (C b).times_le
    (H.translate (M := fun i => (k i).A b) (H.ni_k.A b)
      (fun i => (H.scene i).bA b) (H.rules.A b j m))
    (H.dx b m l) (by unfold price; omega)

private lemma Z (b j l) :
    (C b).holds (fun q => (k q.1).Z (w q.1) b q.2 j l) 0 := by
  simp only [Scene.Z, Matrix.mul_apply, Matrix.sub_apply]
  exact (C b).sum fun m _ => (C b).times_le
    ((C b).sub (H.J b j m) (H.rules.A b j m)) (H.rules.B b m l) (by omega)

private lemma adj (b j l) :
    (C b).holds (fun q => (k q.1).adj (w q.1) b q.2 j l) 0 := by
  simp only [Scene.adj, Matrix.sub_apply]
  exact (C b).sub ((C b).adjugate
    (fun _ _ => (C b).add ((C b).const _) (H.Z b _ _)) j l) ((C b).const _)

/-! ### Euler velocity -/

private lemma m (b j) :
    (C b).holds (fun q => (k q.1).m (w q.1) b q.2 j) (vWeight deep) := by
  simp only [Scene.m, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact (C b).sum fun l _ => (C b).times_le
    (H.rules.B b l j) (H.colored b .n l) (weight_m deep l)

private lemma lab : Scene.LabNI e k w univ :=
  ⟨H.ni_k, H.ni_w, fun _ => H.scene _, fun _ => H.state _⟩

private lemma iter (n : ℕ) :
    ∀ b j, (C b).holds (fun q => (k q.1).iter (w q.1) n b q.2 j) (vWeight deep) := by
  induction n with
  | zero => exact fun b _ => (C b).zero _
  | succ n ih =>
    have src b j :
        (C b).holds (fun q => (k q.1).source (w q.1) ((k q.1).iter (w q.1) n) b q.2 j)
          (vWeight deep) := by
      simp only [Scene.source, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.transpose_apply]
      exact (C b).add (H.m b j) ((C b).sum fun l _ =>
        (C b).times_le ((C b).sub (H.adj b j l) (H.Z b l j)) (ih b l) (by simp))
    intro b j
    simp only [Scene.iter, Function.iterate_succ_apply', Scene.step, Pi.sub_apply,
      Matrix.mulVec, dotProduct]
    exact (C b).sub
      (H.rules.P (f := fun i => (k i).source (w i) ((k i).iter (w i) n))
        (fun b => (H.lab.ni_iter_source n b).mono univ_prod_univ.symm.subset)
        (fun i => (H.scene i).iter_source (H.state i) n) src b j)
      ((C b).sum fun l _ => (C b).times_le (H.adj b j l) (ih b l) (by simp))

private lemma velocity (b j) :
    (C b).holds (fun q => (k q.1).velocity (w q.1) b q.2 j) (vWeight deep) := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one e.Linv_pos.le e.Linv_lt).mul_const
    (e.L ^ 2 * e.R)
  rw [zero_mul] at t
  refine (C b).of_tendsto t (.of_forall fun n => ⟨_, H.iter n b j, fun q => ?_⟩)
  rw [norm_sub_rev]
  exact (norm_le_pi_norm _ j).trans ((H.scene q.1).error (H.state _) n b q.2)

private lemma drive (b j) :
    (C b).holds (fun q => (k q.1).drive (w q.1) b q.2 j)
      (-colWeight deep j + vWeight deep) := by
  simp only [Scene.drive, Matrix.mulVec, dotProduct]
  exact (C b).sum fun l _ => (C b).times
    (H.translate (M := fun i => (k i).B b) (H.ni_k.B b)
      (fun i => (H.scene i).bB b) (H.rules.B b j l))
    (H.velocity b l)

/-! ### Stress -/

private lemma W (b j) :
    (C b).holds (fun q => (F q.1).W b q.2 j) (-price deep j) :=
  (C b).relax (H.rules.W b j) (weight_x deep j)

private lemma pushW (b j) :
    (C b).holds (fun q => (k q.1).pushW (w q.1) (F q.1) b q.2 j) 0 := by
  simp only [Scene.pushW, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  exact (C b).times_le (H.rules.hinv b)
    ((C b).sum fun l _ => (C b).times_le (u := colWeight deep 0)
      (H.J b j l) (H.W b l) (by unfold price; omega))
    (by omega)

private lemma den (b) :
    (C b).holds (fun q => (k q.1).den (w q.1) (F q.1) b q.2) 0 := by
  simp only [Scene.den, dotProduct]
  exact (C b).add ((C b).sum fun l _ => (C b).mul0 (H.pushW b l) (H.pushW b l))
    ((C b).pow0 (H.rules.d b) 2)

private lemma regulator (b) :
    (C b).holds (fun q => (csqrt ((k q.1).den (w q.1) (F q.1) b q.2))⁻¹) 0 := by
  obtain ⟨v, u, ref⟩ := H.rules.base b
  obtain ⟨r, hr, h⟩ := ref.close
  have lt : max (e.L⁻¹ ^ 3) r < 1 :=
    max_lt (pow_lt_one₀ e.Linv_pos.le e.Linv_lt (by decide)) hr
  refine (C b).invcsqrt (b := fun q => (k q.1).baseDen b q.2 (v q.2) (u q.2))
    (H.den b) ref.fit
    (fun q => ⟨?_, (H.scene q.1).unit_den (H.state _) (H.force _) b q.2⟩) lt (fun q => ?_)
  · exact Scene.den_nonneg ..
  · exact ((H.scene q.1).den_near (H.state _) (H.force _) b q.2 _ _
      (ref.horizontal q.2) (ref.unit q.2)).trans (max_le_max le_rfl (h q.1 q.2))

private lemma dir (b j) :
    (C b).holds (fun q => (k q.1).dir (w q.1) (F q.1) b q.2 j) 0 :=
  (C b).mul0 (H.regulator b) (H.pushW b j)

private lemma stress (b j) :
    (C b).holds (fun q => (k q.1).stress (w q.1) (F q.1) b q.2 j)
      (colWeight deep j) := by
  have jac := fun m => H.rules.jac (f := fun i => (k i).dir (w i) (F i) b)
    ((H.lab.ni_dir H.ni_F (fun i _ => H.force i) b).mono univ_prod_univ.symm.subset)
    (fun i => (H.scene i).bDir (H.state i) (H.force i) b) (H.dir b m)
  simp only [Scene.stress, ← jacobianWithin_mulVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact (C b).sum fun m _ => (C b).times_le (H.J b m j)
    ((C b).sum fun l _ => (C b).times_le (u := 0) (jac m l) (H.W b l) (by omega))
    (by simp)

/-- Instantaneous propagation. -/
lemma slope (a : 𝓡) :
    Colored C (fun i => (a * gain i) • (k i).rhs (w i) (F i) e) (-1) := by
  intro b part j
  have clock := (C b).const_mul a (H.rules.clock b)
  cases part with
  | x =>
    exact (C b).times_le clock
      ((C b).times (H.rules.gate b) ((C b).times (H.rules.chi b) (H.drive b j)))
      (weight_drive deep j)
  | n =>
    exact (C b).times_le clock
      ((C b).times (H.rules.gate b) ((C b).times (H.rules.a b) (H.stress b j)))
      (weight_stress deep j)

end Local
end Rate

/-!
## Propagation across a solver step

Local propagation gave, instant by instant, an improved spectral
bound on velocities. Thus we have a corresponding bound on trajectory
increments across a Picard step. We use shade preservation under the tape integral.

We use this to read one degree at a time in the clock parameter.
The hypothesis on debt involves true trajectories, so it applies
also to their Taylor truncations. These are the paths we test by
one Picard step.
-/

namespace Rate

/-- Slot and time domains for all tapes of a given length. -/
def slots (n : Hyper ℕ) := Iio n ×ˢ collar
def times (n : Hyper ℕ) := Iic n ×ˢ collar

variable {e : EvalParams} {C : Palette I} {F : I → Force} {w : I → State}
  {T : I → Tape} {n : Hyper ℕ}

namespace Family

variable (H : Family e C F w T n)
include H

lemma time (i) : times n ⊆ (T i).times := by
  rw [Tape.times, H.length]; exact Subset.rfl

lemma slot (i) : slots n ⊆ (T i).slots := by
  rw [Tape.slots, H.length]; exact Subset.rfl

private lemma tiny (i) : (T i).Tiny e (F i) (w i) :=
  ⟨H.tape i, H.force i, H.state i⟩

/-- A Picard step from a colored path also paying the debt. -/
private lemma step [Nonempty I]
    {u : 𝓡} (hu : ‖u‖ < 1) {f : I → Slot → State}
    (path : ∀ i, (T i).ValidPath e false (f i))
    (ni : State.NIFam (fun p => f p.1 p.2) (Tape.bundle T univ))
    (color : ∀ q ∈ times n, Colored C (fun i => f i q) 0)
    (debt : ∀ q ∈ times n, ∀ D,
      (∀ u : 𝓡, ‖u‖ < 1 → Colored D
        (fun i => (T i).solve e (F i) (w i) (e.clock * u) q) 0) →
      Colored D (fun i => f i q) 0)
    {q} (hq : q ∈ times n) :
    Colored C
      (fun i => (T i).step e (F i) (w i) (e.clock * u) (f i) q - w i) (-1) := by
  let a := e.clock * u
  let v i := (T i).slope e (F i) a (f i)
  have run : Tape.RunNI e false T F w (fun _ => a) univ :=
    ⟨fun _ => (H.tiny _).run hu, H.ni_T, H.ni_F, H.ni_w, NearlyInternalOn.const _⟩
  -- Each slope gets improved weights, by instantaneous propagation.
  have slope s (hs : s ∈ slots n) : Colored C (fun i => v i s) (-1) := by
    have ht : s ∈ times n := ⟨(mem_Iio.mp hs.1).le, hs.2⟩
    obtain ⟨deep, D, hd, rules⟩ := H.instant s hs
    have h : Local e deep (fun b => (C b).both (D b)) F
        (fun i => (T i).scene s) (fun i => (T i).gain s.1) (fun i => f i s) :=
      { rules
        force := H.force
        scene i := (H.tape i).scene (H.slot i hs)
        state i := ((path i).good (H.time i ht)).ok
        ni_F := H.ni_F
        ni_k := H.ni_T.scene.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const s))
          (fun i _ => ⟨trivial, H.slot i hs⟩)
        ni_w := State.NIFam.comp ni (NearlyInternalOn.id.prod (NearlyInternalOn.const s))
          (fun i _ => ⟨trivial, H.time i ht⟩)
        colored b part j := ⟨color s ht b part j, debt s ht D hd b part j⟩ }
    exact fun b part j => (h.slope a b part j).1
  -- Now integrate, component by component. Use any one of these tapes
  -- as representative for the timeline in the shade lemma.
  intro b part j
  let J (r : I × AsymptoticVector3) : Reader.Test := ⟨b, r.2, part, j⟩
  inhabit I
  have toSlots : (T default).slots ⊆ slots n := by
    rw [Tape.slots, H.length]; exact Subset.rfl
  refine (C b).congr ((C b).tape (H.tape default).small
    (v := fun r s => (J r).eval (v r.1 s))
    (A := e.radius false * (e.L ^ 3 * e.R)) ?_ ?_ ?_ (H.time _ hq)) ?_
  · exact fun s hs => slope s (toSlots hs) b part j
  · simp only [Reader.Test.eval_eq]
    exact ((run.slope_ni (fun i _ => path i) ni b).comp
      ((NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd).prod NearlyInternalOn.id.fst.snd)
      (fun _ h => ⟨⟨trivial, H.slot _ (toSlots h.2)⟩, trivial⟩)).clm (J (default, 0)).proj
  · intro r s hs
    have h := H.slot r.1 (toSlots hs)
    exact ((J r).norm_eval_le _).trans ((run.run trivial).slope_bound (path r.1) h b _)
  · intro r
    have len := (H.length default).trans (H.length r.1).symm
    dsimp only
    rw [Tape.integral_congr_length len, Tape.step, add_sub_cancel_left]
    simp only [Reader.Test.eval_eq]
    exact Tape.integral_map (H.tape _).small
      (((run.run trivial).slope_ni (path r.1)).at_point b r.2) _ (H.time _ hq)

/-! ## Reading one degree at a time -/

private def path (_ : Family e C F w T n) (z : 𝓡) (i : I) : Slot → State :=
  (T i).solve e (F i) (w i) (e.clock * z)

private def cut (_ : Family e C F w T n) (m : ℕ) (z : 𝓡) (i : I) : Slot → State :=
  (T i).taylor e (F i) (w i) m z

private def next (m : ℕ) (z : 𝓡) (i : I) : Slot → State :=
  (T i).step e (F i) (w i) (e.clock * z) (H.cut m z i)

/-- One degree, all components. -/
private def Grade (q : Slot) (D : Palette I) (m : ℕ) (extra : ℤ) : Prop :=
  ∀ b part j, (D b).holds
    (fun r => dcoeff (fun z => Reader.Test.eval ⟨b, r.2, part, j⟩ (H.path z r.1 q)) m)
    (weight part j + extra)

private lemma next_zero {q} (hq : q ∈ times n) (m i) : H.next m 0 i q = w i := by
  rw [next, mul_zero, Tape.step_zero (H.tape i).small (H.time i hq)]

variable [NearlyInternal.ColKernelTheory]

private lemma cut_colored {q} (hq : q ∈ times n) {D m}
    (h : ∀ k ≤ m, H.Grade q D k 0) (z : 𝓡) :
    Colored D (fun i => H.cut m z i q) 0 :=
  fun b part j => (D b).congr
    ((D b).sum (s := Finset.range (m + 1))
      (fun k hk => (D b).const_mul (z ^ k)
        (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) b part j)))
    (fun r => ((H.tiny r.1).eval m (H.time r.1 hq) z _).symm)

private lemma zero {q} (hq : q ∈ times n) (i) : H.path 0 i q = w i := by
  have step := ((H.tiny i).run (z := 0) (by simp)).fixed (H.time i hq)
  apply step.trans
  rw [mul_zero, Tape.step_zero (H.tape i).small (H.time i hq)]

private lemma disc {q} (hq : q ∈ times n) (i) (j : Reader.Test) :
    BDisc (fun z => j.eval (H.path z i q)) e.R :=
  ((H.tiny i).disk (H.time i hq)).test j

private lemma next_disc {q} (hq : q ∈ times n) (m i) (j : Reader.Test) :
    BDisc (fun z => j.eval (H.next m z i q)) e.R :=
  ((H.tiny i).disk_step m (H.time i hq)).test j

variable [Nonempty I]

/-- All positive degrees enjoy the improved weights. -/
private lemma positive (m : ℕ) : m ≠ 0 → ∀ q ∈ times n, H.Grade q C m (-1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm q hq b part j
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have d := (C b).variation_iff
      (fun r => H.next_disc hq m r.1 ⟨b, r.2, part, j⟩)
      (v := ↑(weight part j + -1))
    refine (C b).congr (d.mp (fun z hz => ?_) (m + 1) hm)
      (fun r => (H.tiny r.1).coeff_step m (H.time r.1 hq) _)
    simp only [H.next_zero hq, ← Reader.Test.eval_sub]
    -- So read the next coefficient from a step on a Taylor-cut path.
    refine H.step hz (f := H.cut m z) (fun i => (H.tiny i).valid m hz) ?_ ?_ ?_ hq b part j
    · exact H.ni_T.ni_taylor H.ni_F H.ni_w
        (fun i _ => ⟨H.tape i, H.force i, H.state i⟩) m z
    · -- Colour through degree m by induction
      intro q hq
      refine H.cut_colored hq (fun k hk b part j => ?_) z
      rcases eq_or_ne k 0 with rfl | ne
      · simpa only [dcoeff_zero, H.zero hq] using H.launch b part j
      · exact (C b).relax (ih k (Nat.lt_succ_iff.mpr hk) ne q hq b part j) (by omega)
    · -- Full solution pays the debt at each z; thus so do its Taylor cuts!
      intro q hq D hd
      exact H.cut_colored hq (fun k _ b part j => (D b).fit_dcoeff
        (fun r => H.disc hq r.1 ⟨b, r.2, part, j⟩) (fun u hu => hd u hu b part j) k) z

private lemma propagated {u : 𝓡} (hu : ‖u‖ < 1) {q} (hq : q ∈ times n) :
    Colored C (fun i => H.path u i q - w i) (-1) := by
  intro b part j
  have d := (C b).variation_iff
    (fun r => H.disc hq r.1 ⟨b, r.2, part, j⟩)
    (v := ↑(weight part j + -1))
  simpa only [H.zero hq, ← Reader.Test.eval_sub] using
    d.mpr (fun m hm => H.positive m hm q hq b part j) u hu

/-- Spectral propagation across solver: the increment has improved weights. -/
theorem propagate {u : 𝓡} (hu : ‖u‖ < 1) :
    Colored C (fun i => (T i).finish e (F i) (w i) (e.clock * u) - w i) (-1) := by
  simp only [Tape.finish, H.length]
  exact H.propagated hu (q := (n, 0)) ⟨mem_Iic.mpr le_rfl, zero_collar⟩

end Family
end Rate
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
