module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Clef
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.FlatJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Planes of a gate, and write phase geometry

The gate phase gradients have a linear-algebra profile giving a
unique possible combination into the target axis, with stable
control of the coefficients. Needed for event incidence and
playback. At composite write phases the signed relation at the
mark also has a refined version at nearby points, via the
vanishing of long Taylor jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayHinge

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

open Ultra Param
open scoped FastInstances FastInstances.Normed Matrix Matrix.Norms.Elementwise
sb_fix_matrix

local notation "ly" => Budget.level YY

/-! ## Bases on a YY patch -/

variable {n : ℕ}

lemma mv_upper (m : Hy (Mat n n)) (v : Hy (V n)) :
    ‖m *ᵥ v‖ ≲[ly] ‖m‖ * ‖v‖ :=
  .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (mulVecB.le_opNorm₂ m v))) (.mul (.mul_left (.const _) .rfl) .rfl)

lemma vm_upper (v : Hy (V n)) (m : Hy (Mat n n)) :
    ‖v ᵥ* m‖ ≲[ly] ‖m‖ * ‖v‖ := by
  simpa only [Matrix.norm_transpose, Matrix.mulVec_transpose] using mv_upper mᵀ v

structure Spans (m : Hy (Mat n n)) : Prop where
  lim : ‖m‖ ≲[ly] 1
  rows (c : Hy (V n)) : ‖c‖ ≲[ly] ‖c ᵥ* m‖
  cols (v : Hy (V n)) : ‖v‖ ≲[ly] ‖m *ᵥ v‖

private lemma cont {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    (f : E → E) (cf : Continuous f) {x : Hy E} (hx : Lim ‖x‖) :
    Lim ‖f x‖ :=
  (Warm.of_lim hx).limited (.const _) (.of_forall fun _ _ => cf.continuousAt)

private lemma column {m : Hy (Mat n n)}
    (h : ‖m‖ ≲[ly] 1) (d : 1 ≲[ly] m.det) (v : Hy (V n)) :
    ‖v‖ ≲[ly] ‖m *ᵥ v‖ := by
  have adj : ‖m.adjugate‖ ≲[ly] 1 :=
    cont Matrix.adjugate continuous_id.matrix_adjugate h
  have lo : ‖m.adjugate *ᵥ (m *ᵥ v)‖ ≲[ly] ‖m *ᵥ v‖ :=
    (mv_upper ..).trans (.mul_left adj .rfl)
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, norm_smul] at lo
  ugrow [lo, d]

variable {m : Hy (Mat n n)}

lemma Spans.mk_det (h : ‖m‖ ≲[ly] 1) (d : 1 ≲[ly] m.det) :
    Spans m := by
  refine ⟨h,fun c => ?_,column h d⟩
  simp only [← Matrix.mulVec_transpose]
  apply column <;> simpa

private lemma absorb {E : Type} [NormedAddCommGroup E]
    {x y : Hy E} {z e : Hy ℝ} (a : z ≲[ly] ‖x‖)
    (gap : ‖y-x‖ ≲[ly] e * z) (small : e ≺[ly] 1) :
    z ≲[ly] ‖y‖ := by
  vgrow! [a,gap,small]

lemma Spans.perturb {p : Hy (Mat n n)}
    (h : Spans m) (small : ‖p - m‖ ≺[ly] 1) :
    Spans p where
  lim := by vgrow! [small,h.lim]
  rows c := absorb (h.rows c) (by
    simpa only [Matrix.vecMul_sub] using vm_upper c (p-m)) small
  cols v := absorb (h.cols v) (by
    simpa only [Matrix.sub_mulVec] using mv_upper (p-m) v) small

private lemma mat_le {m : Mat n n} {f : V n →L[ℝ] V n}
    (h : ∀ v, m *ᵥ v = f v) : ‖m‖ ≤ ‖f‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => ?_
  have b := f.le_opNorm (Pi.single j 1)
  rw [← h, Matrix.mulVec_single_one, Pi.norm_single, norm_one, mul_one] at b
  exact (norm_le_pi_norm (mᵀ j) i).trans b

lemma spans_jac {x : Hy (V n)} {f : Hy (V n → V n)}
    (j : JetAt ly 1 1 f x) (d : 1 ≲[ly] (jacmat f x).det) :
    Spans (jacmat f x) :=
  .mk_det (.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (mat_le (jacmat_mulVec f x))))
    (JetAt.fderiv (k := 0) j).val) d

/-- YY-infinitesimal distance from a point. -/
def Halo {X : Type} [NormedAddCommGroup X] (x y : Hy X) :=
  ‖y-x‖ ≺[ly] 1

section
variable {X E : Type} [NormedAddCommGroup X] [NormedAddCommGroup E]
    {x o y z : Hy X}

lemma Halo.small (h : Halo x y) : ‖y-x‖ ≺[ly] 1 := h

lemma Halo.refl : Halo x x := by
  unfold Halo
  simp only [sub_self, norm_zero]
  ugrow []

lemma Halo.symm (h : Halo x y) : Halo y x := by simpa only [Halo, norm_sub_rev] using h

lemma Halo.trans (h : Halo x y) (g : Halo y z) : Halo x z := by
  have b : ‖z-y+(y-x)‖ ≺[ly] 1 := by vgrow [g.small,h.small]
  simpa only [Halo, sub_add_sub_cancel] using b

variable [NormedSpace ℝ X] [NormedSpace ℝ E]

/-- Order-k jets limited on a YY halo. -/
def Mild (k : Hy ℕ) (o : Hy X) (f : Hy (X → E)) :=
  ∀ ⦃x : Hy X⦄, Halo o x → JetAt ly k 1 f x

variable {f g : Hy (X → E)} {k j : Hy ℕ}

lemma mild (h : OnPatch YY o (fun x => JetAt ly k 1 f x)) : Mild k o f :=
  fun _ e => h.halo e

lemma Mild.here (h : Mild k o f) : JetAt ly k 1 f o := h .refl

lemma Mild.of_le (h : Mild k o f) (e : Ev (j ≤ k)) : Mild j o f :=
  fun _ g => (h g).of_le e

lemma Mild.lip (h : Mild 1 o f) (hx : Halo o x) (hy : Halo o y) :
    ‖f y - f x‖ ≲[ly] ‖y-x‖ :=
  halo_lipschitz (fun _ z => h z) hy hx

lemma Mild.halo (h : Mild 1 o f) (hx : Halo o x) : Halo (f o) (f x) :=
  fun bad => hx (bad.trans (h.lip .refl hx))

lemma Mild.square (h : Mild 2 o f) (hx : Halo o x) (hy : Halo o y) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≲[ly] ‖y-x‖ ^ 2 :=
  square_segment fun _ e => h (halo_segment hx hy e)

lemma Mild.der (h : Mild (k+1) o f) :
    Mild k o (fderiv ℝ f) := fun _ e => (h e).fderiv

lemma Mild.d1 (h : Mild 2 o f) :
    Mild 1 o (fderiv ℝ f) := (show Mild (1+1) o f from h).der

lemma Mild.diff (h : Mild 1 o f) (hx : Halo o x) :
    Ev (DifferentiableAt ℝ f x) :=
  (h hx).cd.mono fun e => e.differentiableAt (by simp)

end

structure Rooted (o : Hy (V n)) (f : Hy (V n → V n)) : Prop where
  mild : Mild 2 o f
  zero : Ev (f o = 0)
  jac : 1 ≲[ly] (jacmat f o).det

namespace Rooted
variable {o x y : Hy (V n)} {f : Hy (V n → V n)} (h : Rooted o f)
include h

lemma basis : Spans (jacmat f o) :=
  spans_jac (h.mild.here.of_le (.of_forall (by intro; decide))) h.jac

lemma spans (hx : Halo o x) : Spans (jacmat f x) := by
  refine h.basis.perturb (fun bad => h.mild.d1.halo hx
    (bad.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (mat_le ?_)) )))
  intro v
  rw [Matrix.sub_mulVec, jacmat_mulVec, jacmat_mulVec]
  rfl

lemma lower (hx : Halo o x) (hy : Halo o y) :
    ‖y-x‖ ≲[ly] ‖f y - f x‖ := by
  have s := h.mild.square hx hy
  have b := (h.spans hx).cols (y-x)
  simp only [sq] at s
  simp only [jacmat_mulVec] at b
  exact absorb b s (hx.symm.trans hy)

lemma size (hx : Halo o x) : ‖x-o‖ ≲[ly] ‖f x‖ :=
  (h.lower .refl hx).trans (.of_ev_eq (h.zero.mono fun e => by rw [e, sub_zero]))

end Rooted

/-! ## Phase normals -/

def dp (f : V n → ℝ) (x : V n) : V n := fun i => pd i f x

lemma dp_row {f : V n → V n} {x : V n} (d : DifferentiableAt ℝ f x) (i : Fin n) :
    jacmat f x i = dp (fun y => f y i) x :=
  funext fun _ => (pd_apply d i).symm

lemma dp_jet {b : Budget} {k : Hy ℕ} {A : Hy ℝ} {x : Hy (V n)}
    {f : Hy (V n → ℝ)} (j : JetAt b (k+1) A f x) :
    JetAt b k A (dp f) x :=
  .pi fun i => j.pd i

lemma Mild.dp_lip {x y o : Hy (V n)} {f : Hy (V n → ℝ)}
    (h : Mild 2 o f) (hx : Halo o x) (hy : Halo o y) :
    ‖dp f y - dp f x‖ ≲[ly] ‖y-x‖ :=
  let m : Mild 1 o (dp f) := fun _ e => dp_jet (h e)
  m.lip hx hy

def spikes (l : Hinge) (x : V 4) : Mat 4 4 :=
  Matrix.of fun i => (l.arm (some i)).slope x

def redpole (r : RedFuse) : V 4 → V 4 := dp r.V

lemma spike_eq (l : Hinge) (x : V 4) (d : DifferentiableAt ℝ l.U x) :
    jacmat l.U x = spikes l x :=
  Matrix.ext fun i => congrFun (dp_row d i)

def switch (l : Hinge) (r : RedFuse) (x : V 4) : V 4 :=
  Function.update (l.U x) 0 (r.V x)

lemma switch_row (l : Hinge) (r : RedFuse) (x : V 4)
    (d : DifferentiableAt ℝ (switch l r) x) (i : Fin 4) :
    jacmat (switch l r) x i =
      if i = 0 then redpole r x else spikes l x i := by
  rw [dp_row d i]
  split
  · subst i
    simp only [switch, Function.update_self]
    rfl
  · rename_i e
    simp only [switch, Function.update_of_ne e]
    rfl

def alt (l : Hinge) (x : V 4) :=
  ∑ i, Hb.sign i • spikes l x i

lemma dp_signed (l : Hinge) (x : V 4)
    (d : DifferentiableAt ℝ l.U x) :
    DifferentiableAt ℝ l.signed x ∧ dp l.signed x = alt l x := by
  let s (i : Fin 4) : V 4 → ℝ := fun y => Hb.sign i * l.U y i
  have eq : l.signed = ∑ i, s i :=
    funext fun y => by rw [Finset.sum_apply]; rfl
  have e (i : Fin 4) : DifferentiableAt ℝ (s i) x :=
    ((differentiableAt_pi.mp d) i).const_mul _
  rw [eq]
  refine ⟨.sum fun i _ => e i, funext fun i => ?_⟩
  rw [alt, Finset.sum_apply, dp, pd_sum (fun i _ => e i)]
  exact Finset.sum_congr rfl fun _ _ => pd_const_mul _

def residual (l : Hinge) (r : RedFuse) (x : V 4) :=
  l.signed x - r.a * r.V x * r.T x

def skew (l : Hinge) (r : RedFuse) (x : V 4) :=
  r.T x - (l.U x 0 + r.V x * r.B x)

def drop (r : RedFuse) (x : V 4) := r.a * r.T x

lemma alt_write (l : Hinge) (r : RedFuse) (x : V 4)
    (d : DifferentiableAt ℝ l.U x)
    (v : DifferentiableAt ℝ r.V x) (t : DifferentiableAt ℝ r.T x) :
    alt l x - drop r x • redpole r x =
      dp (residual l r) x + (r.a * r.V x) • dp r.T x := by
  obtain ⟨e,eq⟩ := dp_signed l x d
  rw [← eq, show residual l r = l.signed - ((fun y => r.a * r.V y) * r.T) from rfl]
  funext i
  simp only [drop, redpole, dp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [pd_sub e ((v.const_mul _).mul t), pd_mul (v.const_mul _) t, pd_const_mul]
  ring

/-! ## Recovering coefficients

`miss` is the defect in adding inputs with coefficients c to reach z
times the output pole. For logic, subtract z times the known resonance,
getting the coefficients `diffs`. For write, the resonance has small or
zero output coefficient. Instead we normalize using the *first input*.
-/

def miss (l : Hinge) (x : V 4) (w : V 4) (c : V 4) (z : ℝ) :=
  (∑ i, c i • spikes l x i) - z • w

def diffs (c : V 4) (s : ℝ) : V 4 := fun i => c i - Hb.sign i * s

lemma diffs_mul (l : Hinge) (x : V 4) (c : V 4) (s : ℝ) :
    diffs c s ᵥ* spikes l x = miss l x (alt l x) c s := by
  rw [Matrix.vecMul_eq_sum, miss, alt, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [diffs, sub_smul, smul_smul, mul_comm]

lemma sign0 : Hb.sign 0 = 1 := rfl

def clue (d : ℝ) (c : V 4) (z : ℝ) : V 4 :=
  Function.update (diffs c (c 0)) 0 (d * c 0 - z)

private lemma clue_test (d : ℝ) (c : V 4) (z : ℝ) (i : Fin 4) :
    |c i - Hb.sign i * c 0| ≤ |clue d c z i| := by
  by_cases e : i = 0
  · subst i
    rw [sign0, one_mul, sub_self, abs_zero]; exact abs_nonneg _
  · rw [clue, Function.update_of_ne e]; exact le_rfl

def trail (l : Hinge) (x w : V 4) (d : ℝ) (c : V 4) (z : ℝ) :=
  miss l x w c z - c 0 • (alt l x - d • w)

lemma clue_mul (l : Hinge) (r : RedFuse) (x : V 4)
    (e : DifferentiableAt ℝ (switch l r) x)
    (d : ℝ) (c : V 4) (z : ℝ) :
    clue d c z ᵥ* jacmat (switch l r) x = trail l x (redpole r x) d c z := by
  have a :
      clue d c z ᵥ* jacmat (switch l r) x - diffs c (c 0) ᵥ* spikes l x =
        (d * c 0 - z) • redpole r x := by
    rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · rw [switch_row _ _ _ e, ite_eq_left rfl, clue, Function.update_self,
          diffs, sign0, one_mul, sub_self, zero_smul, sub_zero]
    · intro i _ n
      rw [switch_row _ _ _ e, ite_eq_right n, clue, Function.update_of_ne n, sub_self]
  rw [sub_eq_iff_eq_add.mp a, diffs_mul, trail, miss, miss, sub_smul,
      smul_sub, smul_smul, mul_comm]
  abel

/-! ## Ingress -/

private lemma two_J : Ev (2 ≤ J) := by upar
private lemma two : Ev ((1:ℕ) ≤ 2) := .of_forall (by intro; decide)

lemma Mild.low {X E : Type} [NormedAddCommGroup X] [NormedAddCommGroup E]
    [NormedSpace ℝ X] [NormedSpace ℝ E]
    {f : Hy (X → E)} {x : Hy X} (h : Mild J x f) :
    Mild 2 x f := h.of_le two_J

lemma Mild.one {X E : Type} [NormedAddCommGroup X] [NormedAddCommGroup E]
    [NormedSpace ℝ X] [NormedSpace ℝ E]
    {f : Hy (X → E)} {x : Hy X} (h : Mild J x f) :
    Mild 1 x f := h.low.of_le two

variable {l : Hy Hinge} {r : Hy RedFuse} {x y : Hy (V 4)}

namespace Ingress
variable (h : Hinge.Ingress l)
include h

lemma mildU : Mild J l.mark l.U := mild h.U

lemma spike_jet (hx : Halo l.mark x) (i : Fin 4) :
    JetAt ly 1 1 (fun y => spikes l y i) x :=
  dp_jet (((mildU h).low hx).apply i)

lemma spike_center :
    Ev (∀ i, (l.arm (some i)).stamp.k = spikes l l.mark i) :=
  h.center_in.mono fun g i => by
    change (l.arm (some i)).slope _ = _
    rw [g i]
    rfl

lemma mildSigned : Mild J l.mark l.signed := by
  intro x hx
  refine JetAt.sum (f := fun i y => Hb.sign i * l.U y i) ?_
  intro i _
  simpa only [one_mul, smul_eq_mul] using
    ((mildU h hx).apply i).const_smul (.const (Hb.sign i))

lemma alt_lim (hx : Halo l.mark x) :
    ‖alt l x‖ ≲[ly] 1 :=
  .trans (.of_ev_eq (((mildU h).one.diff hx).mono fun d =>
    congrArg _ (dp_signed l x d).2.symm))
    (dp_jet (k := 0) ((mildSigned h).one hx)).val

end Ingress

namespace Logic
variable (h : Hinge.Logic l)
include h

lemma rootedU : Rooted l.mark l.U :=
  ⟨(Ingress.mildU h.toIngress).low,h.U_zero,h.det.2⟩

lemma diffs_read (hx : Halo l.mark x) (c : Hy (V 4)) (z : Hy ℝ) (i : Fin 4) :
    c i - Hb.sign i * z ≲[ly] ‖miss l x (alt l x) c z‖ := by
  have b := ((rootedU h).spans hx).rows (diffs c z)
  refine .trans (.of_abs_le ?_) (b.trans (.of_ev_eq ?_))
  · exact .of_forall ((norm_le_pi_norm (diffs c z) i).trans (le_abs_self _))
  · filter_upwards [(Ingress.mildU h.toIngress).one.diff hx] with _ e
    rw [spike_eq _ _ e, diffs_mul]

end Logic

/-! ## Writes -/

private lemma J_std : Std YY J := by upar
private lemma J_pow : (ly).PowClosed J := Budget.level_powers _ J_std

namespace Writes
variable (h : Hinge.Writes l r)
include h

lemma mildU : Mild J l.mark l.U := Ingress.mildU h.toIngress
lemma mildT : Mild J l.mark r.T := mild h.T
lemma mildV : Mild J l.mark r.V := mild h.V
lemma mildY : Mild J l.mark r.Y := mild h.Y
lemma mildB : Mild J l.mark r.B := mild h.B

lemma mildResidual : Mild J l.mark (residual l r) := by
  intro x hx
  refine (Ingress.mildSigned h.toIngress hx).sub ?_
  simpa only [one_mul, smul_eq_mul] using
    ((mildV h hx).const_smul h.a_unit.1).mul (mildT h hx) J_pow

lemma mildSkew : Mild J l.mark (skew l r) := by
  intro x hx
  refine (mildT h hx).sub (((mildU h hx).apply 0).add ?_)
  simpa only [one_mul] using (mildV h hx).mul (mildB h hx) J_pow

lemma mildSwitch : Mild J l.mark (switch l r) := by
  intro x hx
  refine JetAt.pi fun i => ?_
  by_cases n : i = 0
  · subst i; simp only [switch, Function.update_self]
    exact mildV h hx
  · simp only [switch, Function.update_of_ne n]; exact (mildU h hx).apply i

lemma switch_zero : Ev (switch l r l.mark = 0) := by
  filter_upwards [h.U_zero, h.V_zero] with _ u v
  rw [switch, u, v]
  exact Function.update_eq_self _ _

lemma rootedSwitch : Rooted l.mark (switch l r) :=
  ⟨(mildSwitch h).low, switch_zero h, (h.replace 0).2⟩

lemma recovered (hx : Halo l.mark x) (d : Hy ℝ) (c : Hy (V 4)) (z : Hy ℝ) :
    (∀ i : Fin 4, c i - Hb.sign i * c 0 ≲[ly] ‖trail l x (redpole r x) d c z‖) ∧
    z - d * c 0 ≲[ly] ‖trail l x (redpole r x) d c z‖ := by
  have a := ((rootedSwitch h).spans hx).rows (clue d c z)
  have b (i : Fin 4) : clue d c z i ≲[ly] ‖trail l x (redpole r x) d c z‖ :=
    .trans (.of_abs_le (.of_forall ((norm_le_pi_norm (clue d c z) i).trans (le_abs_self _))))
      (a.trans (.of_ev_eq (((mildSwitch h).one.diff hx).mono fun e =>
        congrArg _ (clue_mul l r x e d c z))))
  exact ⟨fun i => .trans (.of_abs_le (.of_forall (clue_test ..))) (b i),
    .trans (.of_abs_le (.of_forall (by
      intro; rw [clue, Function.update_self, abs_sub_comm]))) (b 0)⟩

lemma unfold_alt (hx : Halo l.mark x) :
    Ev (alt l x - drop r x • redpole r x =
      dp (residual l r) x + (r.a * r.V x) • dp r.T x) := by
  filter_upwards [(mildU h).one.diff hx, (mildV h).one.diff hx, (mildT h).one.diff hx]
    with _ d v t using alt_write l r x d v t

lemma alt_zero : Ev (alt l l.mark = 0) := by
  filter_upwards [unfold_alt h .refl, h.signed, h.T_zero, h.V_zero, two_J] with
    _ a s t v j
  have b : fderiv ℝ (residual l r) l.mark = 0 :=
    norm_le_zero_iff.mp ((fderiv_le_jnorm ((by decide : 1 ≤ 2).trans j)).trans_eq s)
  have dp0 : dp (residual l r) l.mark = 0 := by
    funext i
    change (fderiv ℝ (residual l r) l.mark) _ = 0
    rw [b]; rfl
  rwa [drop,t,v,dp0,mul_zero,zero_smul,zero_smul,sub_zero,add_zero] at a

lemma redpole_unit (hx : Halo l.mark x) : ‖redpole r x‖ ≐[ly] 1 := by
  constructor
  · exact (dp_jet (k := 0) ((mildV h).one hx)).val
  · simpa [trail, miss] using (recovered h hx 0 0 1).2

end Writes

lemma Mild.flat {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → E)} {o y : Hy X} {k j : Hy ℕ}
    (h : Mild k o f) (a : Ev (jnorm k f o = 0)) (e : Halo o y) (le : Ev (j ≤ k)) :
    JetAt ly j (‖y-o‖ ^ (k-j)) f y := by
  have near : Ev (‖y-o‖ ≤ 1) := by
    simpa using e.small.strict.lt.mono le_of_lt
  simpa only [one_mul] using jetAt_flat_segment
    (a.mono fun a i hi => flat_of_jnorm a i hi.le)
    (fun _ z => h (halo_segment Halo.refl.small e.small z)) near le

namespace Writes
variable (h : Hinge.Writes l r)
include h

lemma jet_residual {k : Hy ℕ} (hx : Halo l.mark x) (le : Ev (k ≤ J)) :
    JetAt ly k (‖x-l.mark‖ ^ (J-k)) (residual l r) x :=
  (mildResidual h).flat h.signed hx le

lemma jet_skew {k : Hy ℕ} (hx : Halo l.mark x) (le : Ev (k ≤ J)) :
    JetAt ly k (‖x-l.mark‖ ^ (J-k)) (skew l r) x :=
  (mildSkew h).flat h.match_T hx le

lemma off_axis (hx : Halo l.mark x) :
    ‖alt l x - drop r x • redpole r x‖ ≲[ly] |r.V x| + ‖x-l.mark‖ ^ (J-1) := by
  have dp_res := (dp_jet (k := 0) (jet_residual h hx (by upar))).val
  have dp_t := (dp_jet (k := 0) ((mildT h).one hx)).val
  have pos : Ev (0 ≤ ‖x-l.mark‖ ^ (J-1)) := .of_forall (pow_nonneg (norm_nonneg _) _)
  simp only [zero_add] at dp_res
  vgrow [dp_res,dp_t,h.a_unit.1,unfold_alt h hx,pos]

lemma lag (hx : Halo l.mark x) :
    r.T x - l.U x 0 ≲[ly] |r.V x| + ‖x-l.mark‖ ^ (J-1) := by
  have z := (jet_skew (k := 1) h hx (by upar)).val
  simp only [skew, ← sub_sub] at z
  have b := ((mildB h) hx).val
  have pos : Ev (0 ≤ ‖x-l.mark‖ ^ (J-1)) := .of_forall (pow_nonneg (norm_nonneg _) _)
  ugrow [z,b,pos]

end Writes

/-! ## Event profiles -/

open Clef Event

namespace Profile
variable {l₀ : Hy (Fin 4 → V 4)}

private lemma fault_eq (gate : Ev (∀ i, l₀ i = spikes l l.mark i))
    (w : Hy (V 4)) (c : Hy (V 4)) (z : Hy ℝ) :
    Ev (‖miss l l.mark w c z‖ = ‖fault l₀ w c z‖) := by
  filter_upwards [gate] with _ e
  rw [miss, fault, show l₀ = fun i => spikes l l.mark i from funext e]

private lemma rods_lim (gate : Ev (∀ i, l₀ i = spikes l l.mark i))
    (h : Hinge.Ingress l) (i : Fin 4) : ‖l₀ i‖ ≲[ly] 1 :=
  .trans (.of_ev_eq (gate.mono fun e => congrArg norm (e i))) (Ingress.spike_jet h .refl i).val

lemma logic (gate : Ev (∀ i, l₀ i = spikes l l.mark i)) (h : Hinge.Logic l) :
    Profile .logic l₀ (alt l l.mark) where
  rods := rods_lim gate h.toIngress
  pole := Ingress.alt_lim h.toIngress .refl
  row c z i := by
    refine .trans ?_ (.of_ev_eq (fault_eq gate _ c z))
    have b := Logic.diffs_read h .refl c z 0
    simp only [sign0, one_mul] at b
    have s := Budget.Bound.mul_left (Budget.Bound.const (Hb.sign i)) b
    simp only [mul_sub] at s
    simpa only [sub_sub_sub_cancel_right] using
      (Logic.diffs_read h .refl c z i).sub s
  top c z := by
    refine .trans ?_ (.of_ev_eq (fault_eq gate _ c z))
    have b := Logic.diffs_read h .refl c z 0
    simp only [sign0, hook, one_mul] at b ⊢
    exact .trans (.of_abs_le (.of_forall (abs_sub_comm ..).le)) b

private lemma trail_fits (gate : Ev (∀ i, l₀ i = spikes l l.mark i))
    (h : Hinge.Writes l r) (c : Hy (V 4)) (z : Hy ℝ) :
    ‖trail l l.mark (redpole r l.mark) 0 c z‖ ≲[ly] ‖fault l₀ (redpole r l.mark) c z‖ := by
  refine .trans (.of_ev_eq ?_) (.of_ev_eq (fault_eq gate _ c z))
  filter_upwards [Writes.alt_zero h] with _ e
  rw [trail,e,zero_smul,sub_zero,smul_zero,sub_zero]

lemma writing (gate : Ev (∀ i, l₀ i = spikes l l.mark i)) (h : Hinge.Writes l r) :
    Profile .write l₀ (redpole r l.mark) where
  rods := rods_lim gate h.toIngress
  pole := (Writes.redpole_unit h .refl).1
  row c z i := ((Writes.recovered h .refl 0 c z).1 i).trans (trail_fits gate h c z)
  top c z := (Writes.recovered h .refl 0 c z).2.trans (trail_fits gate h c z)

end Profile

/-! ## Actual ribbons -/

open Code Stab Cal Ribbons

lemma emitters [Device] [Built] [Scale] {g : Hy Gate} {i : Hy ℤ}
    (t : StampOn .logic g i) :
    Ev (g ∈ circuit.emitters) := by
  filter_upwards [t.mem,t.shelf] with _ m e
  exact circuit.mem_emitters.mpr ⟨m, fun p => by rw [Gate.shelf, ite_eq_left p] at e; contradiction⟩

lemma writes [Device] [Built] [Scale] {g : Hy Gate} {i : Hy ℤ}
    (t : StampOn .write g i) :
    Ev (g ∈ circuit.writes) := by
  filter_upwards [t.mem,t.shelf] with _ m e
  exact circuit.mem_writes.mpr ⟨m, of_not_not (fun p => by
    rw [Gate.shelf, ite_eq_right p] at e; contradiction)⟩

variable [Device] [Built] [Program] [Bench] [Stock] [Colors] [Annual] [Ribbons]
  [RibbonsOK] [Scale]
  {g : Hy Gate} {i : Hy ℤ}

lemma ingress (t : Stamp g i) : Hinge.Ingress (hinge g i) :=
  (RibbonsOK.sharp t.alive).ingress t.mem

lemma writing (t : StampOn .write g i) :
    Hinge.Writes (hinge g i) (red g i) :=
  (RibbonsOK.sharp t.alive).writes (writes t)

lemma gate (t : Stamp g i) :
    Ev (∀ j, rods g i j = spikes (hinge g i) (mark g i) j) :=
  Ingress.spike_center (ingress t)

lemma resonant (t : StampOn .logic g i) :
    Ev (∃ u : ℝ, 0 < u ∧ (outFace g i).stamp.k = u • alt (hinge g i) (mark g i)) := by
  filter_upwards [emitters t, (RibbonsOK.sharp t.alive).resonant, gate t.toStamp]
    with _ m law e
  have pos : 0 < hingeRatio g := by
    unfold hingeRatio
    split <;> positivity
  refine ⟨_,pos,(law g m).trans (congrArg _ ?_)⟩
  exact Finset.sum_congr rfl fun j _ => congrArg (Hb.sign j • ·) (e j)

lemma tuned [Drum] [Badges]
    (temp : ∀ x : Hy (V 4), InCh x → Temp (air x))
    (pose : ∀ (g : Hy Gate) (i : Hy ℤ) (k : Hy Beam), StampOn .write g i →
      Mic 0 (mark g i) k.x → Horizon k → Axis k.k (redpole (red g i) (mark g i))) :
    Tuned where
  temp := temp _
  logic t :=
    ⟨_, Profile.logic (gate t.toStamp)
      ((RibbonsOK.sharp t.alive).logic (emitters t)), resonant t⟩
  writing t :=
    ⟨_, Profile.writing (gate t.toStamp) (writing t), fun k => pose _ _ k t⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayHinge
