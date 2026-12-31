module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsComm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsArrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathAtomic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsResolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.ResPlateau
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BudgetPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPISign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVComm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVCore

/-!
# Operator estimates for the transported filter proof

In the leakage argument (ADS Y setup) we use a high-pass with
signed transport and phase commutator estimates (`WaveComm`).
Here we prepare an algebraic setup to prove those estimates. For
instance we can work with the L²-bounded resolvent R and with
products such as JR, J being unbounded on L², in the same algebra,
on a common smooth core, while tracking errors in the X-space
form norm (`Weak`).

Highlights:

* `Pulse`: a positive commutator certificate propagated by the
  polynomial step.
* `Pedal`: reduce X boundedness to the graph endpoint in terms of
  our chosen transport (`pedal_drive`).
* `Spring`: X-to-X bounds and certificate for the resolvent.
* `Readout`: passing the estimates to the filter, using saturation.
* `criteria`: the remaining task, to set up the transport data by
  symbolic calculus.
* `phase`: input phase commutator bounds for `criteria`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Auction

section
open Ultra RM Years Action Front Micro

variable [Request] [Design] [Scene] [RoughAPI]

/-- Common core. -/
abbrev field : Venue := ⟨_, Full (I := WaveIx), Full.testDom⟩
abbrev Cloud := Arrow field field
abbrev Grid := COp WaveIx WaveIx

variable {A B : Cloud} {c d : Hy ℝ} {T : Hy Grid} {x : Hy Wave} {ι : Type} [Fintype ι]

def raw (A : Cloud) : Hy Grid := (Arrow.exists_rep A).choose

theorem rep (A : Cloud) : A.Rep (raw A) :=
  (Arrow.exists_rep A).choose_spec

attribute [scoped price_rule toll] toll_pos
attribute [scoped price_rule wnorm] wnorm_nonneg
attribute [scoped price_rule Xr] Xr_nonneg
attribute [scoped price_rule Xgraph] Xgraph_nonneg

/-! ## L² operator cost -/

def Strong (c : Hy ℝ) (A : Cloud) : Prop := OMB faint 1 1 (raw A) c

namespace Strong

theorem get (h : Strong c A) (ht : A.Rep T) : OMB faint 1 1 T c :=
  RMB.congr h ((rep A).unique ht)

theorem of_rep (ht : A.Rep T) (h : OMB faint 1 1 T c) : Strong c A :=
  h.congr (ht.unique (rep A))

theorem zero : Strong c 0 := of_rep .zero .zero
theorem one : Strong 1 1 := of_rep .one .one

theorem add (h : Strong c A) (g : Strong c B) : Strong c (A+B) :=
  of_rep ((rep A).add (rep B)) (.add h g)

theorem neg (h : Strong c A) : Strong c (-A) := of_rep (rep A).neg (.neg h)
theorem sub (h : Strong c A) (g : Strong c B) : Strong c (A-B) :=
  sub_eq_add_neg A B ▸ h.add g.neg

theorem sum {f : ι → Cloud} (h : ∀ i, Strong c (f i)) : Strong c (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

theorem dag (h : Strong c A) : Strong c (star A) :=
  of_rep (rep A).star (.dag_one h)

theorem trans (h : Strong c A) (k : c ≲[faint] d) : Strong d A := RMB.trans h k

theorem mul (h : Strong c A) (g : Strong d B) : Strong (c*d) (A*B) :=
  of_rep ((rep A).mul' (rep B)) (.mul h g)

theorem left (h : Strong c A) (g : Strong 1 B) : Strong c (B*A) := by
  simpa only [one_mul] using g.mul h

theorem right (h : Strong c A) (g : Strong 1 B) : Strong c (A*B) := by
  simpa only [mul_one] using h.mul g

theorem smul (h : Strong c A) (z : ℂ) : Strong c (z • A) := by
  refine of_rep ((rep A).smul z) ?_
  have k : ‖z‖ ≲[faint] 1 := by aprice []
  simpa only [one_mul] using RMB.smul h k

theorem ap (h : Strong c A) (ht : A.Rep T) (hx : Full x) :
    wnorm 1 (T x) ≲[faint] c * wnorm 1 x :=
  ((h.get ht).ap (.of_ball (hx.l2.mono Fits.self))).norm

end Strong

/-- L² cost at one input. -/
def At {x : Hy Wave} (_ : Full x) (c : Hy ℝ) (A : Cloud) : Prop :=
  OBall faint 1 (raw A x) c

namespace At
variable {hx : Full x}

theorem trans (h : At hx c A) (k : c ≲[faint] d) : At hx d A := RBall.trans h k
theorem norm (h : At hx c A) : wnorm 1 (raw A x) ≲[faint] c := RBall.norm h

theorem self : At hx (wnorm 1 (raw A x)) A :=
  RBall.of_ball ((((rep A).ready.ap hx : Full _).l2).mono Fits.self)

theorem of_rep (ht : A.Rep T) (h : OBall faint 1 (T x) c) : At hx c A :=
  h.congr (by filter_upwards [ht.unique (rep A)] with _ e; rw [e])

theorem zero : At hx c 0 := of_rep .zero (by simp only [MatOp.zero_ap]; exact .zero)

theorem add (h : At hx c A) (g : At hx c B) : At hx c (A+B) :=
  of_rep ((rep A).add (rep B)) (by simp only [MatOp.add_ap]; exact .add h g)

theorem neg (h : At hx c A) : At hx c (-A) :=
  of_rep (rep A).neg (by simp only [MatOp.neg_ap]; exact .neg h)

theorem sum {f : ι → Cloud} (h : ∀ i, At hx c (f i)) : At hx c (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

theorem mul (h : At hx c A) (g : Strong d B) : At hx (d*c) (B*A) :=
  of_rep ((rep B).mul' (rep A))
    ((RMB.ap g h).congr (((rep B).ready.mul_ap (rep A).ready hx).mono Eq.symm))

theorem left (h : At hx c A) (g : Strong 1 B) : At hx c (B*A) := by
  simpa only [one_mul] using h.mul g

theorem smul (h : At hx c A) (z : ℂ) : At hx c (z • A) := by
  refine of_rep ((rep A).smul z) ?_
  have k : ‖z‖ ≲[faint] 1 := by aprice []
  simpa only [one_mul, MatOp.smul_ap] using RBall.smul h k

theorem get (h : At hx c A) (ht : A.Rep T) : wnorm 1 (T x) ≲[faint] c := by
  have hh : OBall faint 1 (T x) c :=
    RBall.congr h (by filter_upwards [ht.unique (rep A)] with _ e; rw [e])
  exact hh.norm

end At

theorem Strong.at_mul (h : Strong c A) (hx : Full x) : At hx (c * wnorm 1 x) A :=
  RMB.ap h (.of_ball (hx.l2.mono Fits.self))

theorem Strong.at_input (h : Strong 1 A) (hx : Full x) : At hx (wnorm 1 x) A := by
  unfold At
  simpa only [one_mul] using RMB.ap h (.of_ball (hx.l2.mono Fits.self))

omit [RoughAPI] in
theorem switch {w : Hy ℝ} (h : c ≲[faint] d) (k : Ev (w = c)) : w ≲[faint] d := by
  aprice [h,k]

/-! ## Path costs -/

section
variable [Kit]
local notation "path" => X opPath

omit [RoughAPI] in
theorem L_path (hx : Full x) : Ev (wnorm 1 x ≤ path x) :=
  (hx 1).mono (wnorm_le_Xr _ _)

def Ride (c : Hy ℝ) (A : Cloud) : Prop :=
  ∀ ⦃x : Hy Wave⦄, Full x → path (raw A x) ≲[faint] c * path x

namespace Ride

theorem get (h : Ride c A) (ht : A.Rep T) (hx : Full x) :
    path (T x) ≲[faint] c * path x :=
  switch (h hx) (by filter_upwards [ht.unique (rep A)] with _ e; rw [e])

theorem of_rep (ht : A.Rep T)
    (h : ∀ ⦃x : Hy Wave⦄, Full x → path (T x) ≲[faint] c * path x) : Ride c A :=
  fun _ hx => switch (h hx) (by filter_upwards [ht.unique (rep A)] with _ e; rw [e])

theorem trans (h : Ride c A) (k : c ≲[faint] d) : Ride d A :=
  fun _ hx => (h hx).trans (k.mul (by aprice []))

theorem one : Ride 1 1 := by
  refine of_rep .one ?_
  intro x _
  simp only [MatOp.one_ap, one_mul]
  aprice []

theorem sub (h : Ride c A) (g : Ride c B) : Ride c (A-B) := by
  refine of_rep ((rep A).sub (rep B)) ?_
  intro x hx
  have le : Ev (path ((raw A - raw B) x) ≤ path (raw A x) + path (raw B x)) := by
    filter_upwards [((rep A).ready.ap hx : Full _) 1, ((rep B).ready.ap hx : Full _) 1]
      with _ ha hb
    rw [MatOp.sub_ap]
    exact Xr_sub_le _ _ ha hb
  aprice [le,h hx,g hx]

theorem right (h : Ride c A) (g : Ride 1 B) : Ride c (A*B) := by
  refine of_rep ((rep A).mul' (rep B)) ?_
  intro x hx
  have k := switch (h ((rep B).ready.ap hx))
    (((rep A).ready.mul_ap (rep B).ready hx).mono (congrArg path))
  aprice [k,g hx]

end Ride

/-- Cost as a form on X. -/
def Weak (c : Hy ℝ) (A : Cloud) : Prop :=
  ∀ ⦃x y : Hy Wave⦄, Full x → Full y →
    ‖pair x (raw A y)‖ ≲[faint] c * path x * path y

namespace Weak

theorem get (h : Weak c A) (ht : A.Rep T) {y : Hy Wave} (hx : Full x) (hy : Full y) :
    ‖pair x (T y)‖ ≲[faint] c * path x * path y :=
  switch (h hx hy) (by filter_upwards [ht.unique (rep A)] with _ e; rw [e])

theorem of_rep (ht : A.Rep T)
    (h : ∀ ⦃x y : Hy Wave⦄, Full x → Full y →
      ‖pair x (T y)‖ ≲[faint] c * path x * path y) : Weak c A :=
  fun _ _ hx hy => switch (h hx hy) (by filter_upwards [ht.unique (rep A)] with _ e; rw [e])

theorem trans (h : Weak c A) (k : c ≲[faint] d) : Weak d A :=
  fun _ _ hx hy => by aprice [k,h hx hy]

theorem zero : Weak c 0 := by
  refine of_rep .zero ?_
  intro _ _ _ _
  simp only [MatOp.zero_ap, pair_zero_right, norm_zero]
  aprice []

omit [RoughAPI] [Kit] in
theorem plus {f g : Hy ℂ} (h : ‖f‖ ≲[faint] c) (k : ‖g‖ ≲[faint] c) :
    ‖f + g‖ ≲[faint] c := by
  have e : Ev (‖f + g‖ ≤ ‖f‖ + ‖g‖) := .of_forall (norm_add_le ..)
  aprice [h,k,e]

theorem add (h : Weak c A) (g : Weak c B) : Weak c (A+B) := by
  refine of_rep ((rep A).add (rep B)) ?_
  intro _ _ hx hy
  simp only [MatOp.add_ap, pair_add_right]
  exact plus (h hx hy) (g hx hy)

theorem sum {f : ι → Cloud} (h : ∀ i, Weak c (f i)) : Weak c (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

theorem neg (h : Weak c A) : Weak c (-A) := by
  refine of_rep (rep A).neg ?_
  intro _ _ hx hy
  simp only [MatOp.neg_ap, pair_neg_right, norm_neg]
  exact h hx hy

theorem sub (h : Weak c A) (g : Weak c B) : Weak c (A-B) :=
  sub_eq_add_neg A B ▸ h.add g.neg

theorem dag (h : Weak c A) : Weak c (star A) := by
  refine of_rep (rep A).star ?_
  intro x y hx hy
  refine Budget.Bound.trans (switch (h hy hx) ?_) (by aprice [])
  filter_upwards [(rep A).ready.law hx hy] with _ hh
  rw [← hh, ← conj_pair y (raw A x), Complex.norm_conj]

theorem ride (h : Weak c A) (g : Ride d B) : Weak (c*d) (A*B) := by
  refine of_rep ((rep A).mul' (rep B)) ?_
  intro x y hx hy
  have k : ‖pair x (raw A (raw B y))‖ ≲[faint] c*d * path x * path y := by
    aprice [h hx ((rep B).ready.ap hy), g hy]
  exact switch k (by filter_upwards [(rep A).ready.mul_ap (rep B).ready hy] with _ e; rw [e])

theorem rise (h : Weak c A) (g : Ride d (star B)) : Weak (c*d) (B*A) := by
  simpa using (h.dag.ride g).dag

theorem right (h : Weak c A) (g : Ride 1 B) : Weak c (A*B) := by
  simpa only [mul_one] using h.ride g

theorem left (h : Weak c A) (g : Ride 1 (star B)) : Weak c (B*A) := by
  simpa only [mul_one] using h.rise g

end Weak

omit [Kit] in
theorem Strong.form (h : Strong c A) (ht : A.Rep T)
    {y : Hy Wave} (hx : Full x) (hy : Full y) :
    ‖pair x (T y)‖ ≲[faint] c * wnorm 1 x * wnorm 1 y := by
  have k : Ev (‖pair x (T y)‖ ≤ wnorm 1 x * wnorm 1 (T y)) :=
    filter_all _ => (¡(hx.l2)).self.pair_le_one (¡((ht.ready.ap hy : Full _).l2)).self
  aprice [k,h.ap ht hy]

theorem Strong.weak (h : Strong c A) : Weak c A :=
  fun _ _ hx hy => by aprice [h.form (rep A) hx hy,L_path hx,L_path hy]

section Sign
omit [Kit]

/-- Upper bound as a form modulo an inactive region measured by S. -/
def Bad (S A : Cloud) : Prop :=
  ∀ ⦃x : Hy Wave⦄, Full x → max 0 (pair x (raw A x)).re ≲[faint]
    toll * wnorm 1 x ^ 2 + wnorm 1 (raw S x) ^ 2

namespace Bad
variable {S : Cloud}

theorem of_rep (ht : A.Rep T)
    (h : ∀ ⦃x : Hy Wave⦄, Full x → max 0 (pair x (T x)).re ≲[faint]
      toll * wnorm 1 x ^ 2 + wnorm 1 (raw S x) ^ 2) : Bad S A :=
  fun _ hx => switch (h hx) (by filter_upwards [ht.unique (rep A)] with _ e; rw [e])

theorem zero : Bad S 0 := by
  refine of_rep .zero ?_
  intro _ _
  simp only [MatOp.zero_ap, pair_zero_right, Complex.zero_re, sup_idem]
  aprice []

theorem add (h : Bad S A) (g : Bad S B) : Bad S (A+B) := by
  refine of_rep ((rep A).add (rep B)) ?_
  intro _ hx
  simp only [MatOp.add_ap, pair_add_right, Complex.add_re]
  aprice [h hx,g hx]

theorem sum {f : ι → Cloud} (h : ∀ i, Bad S (f i)) : Bad S (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

theorem gram_eq (hx : Full x) :
    Ev ((pair x (raw (star A*A) x)).re = wnorm 1 (raw A x) ^ 2) := by
  have h := (rep A).ready
  filter_upwards [(rep (star A*A)).unique ((rep A).star.mul' (rep A)), h.dag.mul_ap h hx,
    h.law hx (h.ap hx), (h.ap hx : Full _).l2] with _ e e' g f
  rw [e, e', ← g, f.pair_self, Complex.ofReal_re]

theorem gram : Bad S (-(star A*A)) := by
  refine of_rep (rep (star A*A)).neg ?_
  intro _ hx
  simp only [MatOp.neg_ap, pair_neg_right, Complex.neg_re]
  aprice [gram_eq (A := A) hx]

theorem leak : Bad S (star S*S) :=
  fun _ hx => by aprice [gram_eq (A := S) hx]

theorem pull (ht : toll ≲[faint] 1)
    (h : Bad S A) (g : Strong 1 B) (k : Strong toll (S*B-B*S)) :
    Bad S (star B*(A*B)) := by
  have ha := (rep A).ready
  have hb := (rep B).ready
  have hs := (rep S).ready
  refine of_rep ((rep B).star.mul' ((rep A).mul' (rep B))) ?_
  intro x hx
  refine Budget.Bound.trans (switch (h (hb.ap hx)) ?_) ?_
  · filter_upwards [hb.dag.mul_ap (ha.mul hb) hx, ha.mul_ap hb hx, hb.law hx (ha.ap (hb.ap hx))]
      with _ e e' f
    rw [e,e',f]
  · have j : At hx (toll * wnorm 1 x + wnorm 1 (raw S x)) (S*B) := by
      rw [← sub_add_cancel (S*B) (B*S)]
      exact ((k.at_mul hx).trans (by aprice [])).add
        ((At.self.left g).trans (by aprice []))
    have le : wnorm 1 (raw S (raw B x)) ≲[faint] toll * wnorm 1 x + wnorm 1 (raw S x) :=
      switch (j.get ((rep S).mul' (rep B)))
        (by filter_upwards [hs.mul_ap hb hx] with _ e; rw [e])
    aprice [ht, le, (g.at_input hx).norm]

end Bad

end Sign

end

/-! ## Commutator algebra -/

/-- A derivation presented as commutator. -/
def br (D : Cloud) : Cloud →+ Cloud where
  toFun X := D * X - X * D
  map_zero' := by simp
  map_add' := by intros; rw [add_mul,mul_add]; abel

section

variable (D X Y : Cloud)

theorem br_def : br D X = D*X-X*D := rfl

theorem br_push : D*X = br D X + X*D := (sub_add_cancel ..).symm

theorem br_push_mul : D*(X*Y) = br D X * Y + X * (D*Y) := by
  rw [← mul_assoc,br_push D X,add_mul,mul_assoc]

theorem br_skew : br D X = -br X D := (neg_sub ..).symm

theorem br_one : br D 1 = 0 := by simp [br_def]

theorem br_star : star (br D X) = -br (star D) (star X) := by simp [br_def]

theorem br_skew_star (k : star D = -D) : star (br D X) = br D (star X) := by
  rw [br_star, k, br_skew, map_neg, neg_neg, ← br_skew]

theorem br_mul : br D (X*Y) = br D X * Y + X * br D Y := by
  simp only [br_def, mul_sub, sub_mul, mul_assoc]; abel

theorem smul_br (z : ℂ) : br (z • D) X = z • br D X := by
  simp only [br_def, smul_sub, smul_mul_assoc, mul_smul_comm]

end

/-- Bounded and almost commuting with D (L² cost toll). -/
structure Hush (D A : Cloud) : Prop where
  strong : Strong 1 A
  comm : Strong toll (br D A)

namespace Hush
variable {D : Cloud}

theorem add (h : Hush D A) (g : Hush D B) : Hush D (A+B) :=
  ⟨h.strong.add g.strong, by rw [map_add]; exact h.comm.add g.comm⟩

theorem neg (h : Hush D A) : Hush D (-A) :=
  ⟨h.strong.neg, by rw [map_neg]; exact h.comm.neg⟩

theorem sub (h : Hush D A) (g : Hush D B) : Hush D (A-B) :=
  sub_eq_add_neg A B ▸ h.add g.neg

theorem zero : Hush D 0 := ⟨.zero, by rw [map_zero]; exact .zero⟩
theorem one : Hush D 1 := ⟨.one, by rw [br_one]; exact .zero⟩

theorem mul (h : Hush D A) (g : Hush D B) : Hush D (A*B) :=
  ⟨h.strong.right g.strong, by
    rw [br_mul]; exact (h.comm.right g.strong).add (g.comm.left h.strong)⟩

theorem sum {f : ι → Cloud} (h : ∀ i, Hush D (f i)) : Hush D (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

theorem dag (h : Hush D A) (g : star D = D) : Hush D (star A) :=
  ⟨h.strong.dag, by simpa only [br_star,g,neg_neg] using h.comm.dag.neg⟩

theorem symm (h : Hush D A) (g : Strong 1 D) : Hush A D :=
  ⟨g, by rw [br_skew]; exact h.comm.neg⟩

theorem self (h : Strong 1 D) : Hush D D :=
  ⟨h, by rw [br_def,sub_self]; exact .zero⟩

end Hush

/-! ## Iterating the low-pass step -/

section

variable [Kit]
local notation "path" => X opPath

/-- Invariant for filtering. D is the (skew) transport generator,
with sign. S is the bad-region sensor, H is the hinge.
`principal` asserts that the transported A has a good principal part which
commutes with A to leading order; this commutation is needed to transport
inequalities through polynomials. -/
structure Pulse (D S H A : Cloud) : Prop where
  adj : star A = A
  hush : Hush S A
  hinge : Hush H A
  ride : Ride 1 A
  principal : ∃ F : Cloud, Hush A F ∧ Bad S F ∧ Weak toll (br D A - F)

namespace Pulse

variable {D S H : Cloud}

theorem complement (h : Pulse D S H A) : Pulse (-D) S H (1-A) where
  adj := by simp [h.adj]
  hush := Hush.one.sub h.hush
  hinge := Hush.one.sub h.hinge
  ride := Ride.one.sub h.ride
  principal := by
    obtain ⟨F, f, b, w⟩ := h.principal
    refine ⟨F, (Hush.one.sub (f.symm h.hush.strong)).symm f.strong, b, ?_⟩
    rw [map_sub, br_one, zero_sub, br_skew, neg_neg, map_neg, ← br_skew]
    exact w

theorem cube (h : Pulse D S H A) (ht : toll ≲[faint] 1) :
    Pulse D S H (A*(A*A)) where
  adj := by rw [star_mul, star_mul, h.adj, mul_assoc]
  hush := h.hush.mul (h.hush.mul h.hush)
  hinge := h.hinge.mul (h.hinge.mul h.hinge)
  ride := h.ride.right (h.ride.right h.ride)
  principal := by
    obtain ⟨F, f, b, w⟩ := h.principal
    have a := Hush.self h.hush.strong
    have q := a.mul (f.mul a)
    have q' := q.symm h.hush.strong
    have i := (q'.mul (q'.mul q')).symm q.strong
    have j : Bad S (A*(F*A)) := by
      simpa only [h.adj] using Bad.pull ht b h.hush.strong h.hush.comm
    refine ⟨_, i.add (i.add i), j.add (j.add j), ?_⟩
    -- The polynomial commutator has three terms with congruent
    -- principal parts.
    have v : Ride 1 (star A) := by rw [h.adj]; exact h.ride
    have e : Weak toll (br D A*A-A*F) := by
      rw [show br D A*A-A*F = (br D A-F)*A - br A F by rw [br_def A, sub_mul]; abel]
      exact (w.right h.ride).sub f.comm.weak
    have r : Weak toll (A*br D A-F*A) := by
      rw [show A*br D A-F*A = A*(br D A-F) + br A F by rw [br_def A, mul_sub]; abel]
      exact (w.left v).add f.comm.weak
    simpa only [br_mul, sub_mul, mul_sub, mul_assoc, mul_add, add_sub_add_comm] using
      (e.right h.ride).add (((w.right h.ride).left v).add (r.left v))

theorem bound (h : Pulse D S H A) (k : (br D A).Rep T)
    {y : Hy Wave} (hx : Full x) (hy : Full y) :
    ‖pair x (T y)‖ ≲[faint]
      wnorm 1 x * wnorm 1 y + toll * path x * path y := by
  obtain ⟨F, f, _, w⟩ := h.principal
  have p := f.strong.form (rep F) hx hy
  have q := w.get (k.sub (rep F)) hx hy
  simp only [MatOp.sub_ap, pair_sub_right] at q
  have e : Ev (‖pair x (T y)‖ ≤ ‖pair x (T y)-pair x (raw F y)‖+‖pair x (raw F y)‖) :=
    .of_forall (norm_le_norm_sub_add _ _)
  aprice [p,q,e]

theorem positive (h : Pulse D S H A) (k : (br D A).Rep T) (hx : Full x)
    (hc : wnorm 1 (raw S x) ≲[faint] c) :
    max 0 (pair x (T x)).re ≲[faint] toll * path x ^ 2 + c ^ 2 := by
  obtain ⟨F, _, b, w⟩ := h.principal
  have q := w.get (k.sub (rep F)) hx hx
  simp only [MatOp.sub_ap, pair_sub_right] at q
  have e : Ev ((pair x (T x)).re - (pair x (raw F x)).re ≤
      ‖pair x (T x)-pair x (raw F x)‖) :=
    .of_forall (by intro; rw [← Complex.sub_re]; exact Complex.re_le_norm _)
  aprice [b hx, q, e, L_path hx, hc]

end Pulse

end

/-! ## Interpolation on the core itself -/

variable [Kit]

local notation "path" => X opPath
local notation "graph" => Xgraph opPath 1
local notation "atom" => Xatom opPath 1
local notation "Domain" => Ev (MMaps (full 1) 1 opPath)

omit [RoughAPI] in
/-- Pay finitely many atoms on the smooth core. To apply the internal
lemma, interpolate on a very high finite (hyperinteger) regularity
space, still containing the input of interest. -/
theorem core_elim (hd : Domain) (F : Hy (Wave → ℝ))
    (hx : Full x) (hn : Ev (0 ≤ F x))
    (ha : ∀ u v : Hy Wave, Full u → Full v → Ev (F (u+v) ≤ F u + F v))
    (h : ∀ u : Hy Wave, Full u → F u ≲[faint] c * atom u) :
    F x ≲[faint] c * path x := by
  obtain ⟨k, hk, hfit⟩ := overspill (fun n => Fits (full n) x) fun _ => hx _
  have hh := near_atTop.mp (hk.map tendsto_natCast_atTop_atTop (β := ℝ))
  have foo {y : Hy Wave} (g : Ev (Fits (full k) y)) : Full y :=
    fun s => filter_all _ => (¡g).wmono (full.mono ¡(hh s))
  refine Xr_elim_full_budget _ _ hd (hh 1) F hn ?_ (fun _ g => h _ (foo g)) hfit
  exact ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
    ev_imp.mpr fun hu => ev_imp.mpr fun hv => ha _ _ (foo hu) (foo hv)

/-- Transport generator measures the graph norm. -/
structure Pedal (D : Cloud) : Prop where
  maps : Domain
  adj : star D = -D
  forward {x : Hy Wave} (hx : Full x) : At hx (graph x) D
  reverse {x : Hy Wave} (hx : Full x) :
    graph x ≲[faint] wnorm 1 x + wnorm 1 (raw D x)

namespace Pedal
variable {D : Cloud}

/-- A criterion for path boundedness in terms of DA. -/
theorem ride (p : Pedal D) (h : Strong c A)
    (b : ∀ ⦃x : Hy Wave⦄ (hx : Full x), At hx (c * graph x) (D*A)) :
    Ride c A := by
  intro x hx
  have ha := (rep A).ready
  apply core_elim p.maps (fun u => path (raw A u)) hx (.of_forall (Xr_nonneg ..))
  · intro _ _ hu hv
    filter_upwards [(ha.ap hu : Full _) 1, (ha.ap hv : Full _) 1] with _ u v
    rw [map_add]; exact Xr_add_le _ _ u v
  intro u hu
  have k : wnorm 1 (raw D (raw A u)) ≲[faint] c * graph u :=
    switch ((b hu).get ((rep D).mul' (rep A)))
      (by filter_upwards [(rep D).ready.mul_ap ha hu] with _ e; rw [e])
  have huA : Full (raw A u) := ha.ap hu
  refine geom_budget_same (.of_forall (wnorm_nonneg ..)) (.of_forall (Xgraph_nonneg ..))
    (.of_forall (wnorm_nonneg ..)) (.of_forall (Xgraph_nonneg ..)) (h.ap (rep A) hu)
    (show graph (raw A u) ≲[faint] c * graph u from ?_) ?_
  · have j : Ev (wnorm 1 u ≤ graph u) := .of_forall (wnorm_le_Xgraph ..)
    aprice [j,h.ap (rep A) hu,p.reverse huA,k]
  · filter_upwards [huA 1] with _ f
    rw [abs_of_nonneg (Xr_nonneg ..)]
    exact Xr_le_atom _ _ f

theorem weak (p : Pedal D) : Weak 1 D := by
  intro x y hx hy
  simp only [one_mul]
  refine core_elim p.maps (fun v => ‖pair x (raw D v)‖) hy (.of_forall (norm_nonneg _))
    (fun _ _ _ _ => .of_forall (by intro; rw [map_add,pair_add_right]; exact norm_add_le ..)) ?_
  intro v hv
  refine Budget.Bound.trans
    (core_elim (c := atom v) p.maps (fun u => ‖pair u (raw D v)‖) hx (.of_forall (norm_nonneg _))
      (fun _ _ _ _ => .of_forall (by intro; rw [pair_add_left]; exact norm_add_le ..)) ?_)
    (by aprice [])
  intro u hu
  have f {u v : Hy Wave} (hu : Full u) (hv : Full v) :
      ‖pair u (raw D v)‖ ≲[faint] wnorm 1 u * graph v := by
    have : Ev (‖pair u (raw D v)‖ ≤ wnorm 1 u * wnorm 1 (raw D v)) :=
      filter_all _ => (¡(hu.l2)).self.pair_le_one (¡(((rep D).ready.ap hv : Full _).l2)).self
    aprice [this,(p.forward hv).norm]
  have g : Ev (‖pair u (raw D v)‖ = ‖pair v (raw D u)‖) := by
    filter_upwards [(rep D).ready.law' hv hu,
      ((rep D).star.eq_iff (rep D).neg).mp p.adj] with _ e e'
    rw [e, e', MatOp.neg_ap, pair_neg_left, norm_neg, ← conj_pair v (raw D u), Complex.norm_conj]
  simp only [Xatom]
  aprice [g,f hu hv,f hv hu]

end Pedal

/-- Both operator and transport bounded on L². -/
structure PaceCost (D : Cloud) (c : Hy ℝ) (A : Cloud) : Prop where
  strong : Strong c A
  comm : Strong c (br D A)

omit [Kit] in
theorem PaceCost.dag {D : Cloud} (h : PaceCost D c A) (k : star D = -D) :
    PaceCost D c (star A) :=
  ⟨h.strong.dag, by simpa only [br_skew_star _ _ k] using h.comm.dag⟩

theorem PaceCost.ride {D : Cloud} (h : PaceCost D c A) (p : Pedal D) : Ride c A := by
  refine p.ride h.strong ?_
  intro x hx
  have j : Ev (wnorm 1 x ≤ graph x) := .of_forall (wnorm_le_Xgraph ..)
  rw [show D*A = br D A + A*D from (sub_add_cancel ..).symm]
  exact ((h.comm.at_mul hx).trans (by aprice [j])).add ((p.forward hx).mul h.strong)

/-! ## Transport of a resolvent -/

omit [Kit] in
/-- Defect after extracting the transported column. The D coefficient is
small; so is the remainder. -/
def Defect (D T : Cloud) : Prop :=
  ∃ F E : Cloud, PaceCost D toll F ∧ Strong toll E ∧ T = F*D + E

/-- Wave resolvent R, for L = I + J† G J.
Under skew transport D the column J intertwines with bounded row action
A, up to defect T. -/
structure Spring (κ : Type) [Fintype κ] where
  D : Cloud
  J : κ → Cloud
  G : κ → κ → Cloud
  R : Cloud
  A : κ → κ → Cloud
  T : κ → Cloud
  small : toll ≺[faint] 1
  pedal : Pedal D
  j_star (i : κ) : star (J i) = J i
  g_star (i j : κ) : star (G i j) = G j i
  g_cost (i j : κ) : PaceCost D 1 (G i j)
  r_star : star R = R
  inverse : (1 + ∑ i, ∑ j, J i*(G i j*J j)) * R = 1
  strong : Strong 1 R
  smooth (i : κ) : Strong 1 (J i*R)
  smooth₂ (i j : κ) : Strong 1 (J i*(R*J j))
  comm (i : κ) : Strong toll (br (J i) R)
  action (i : κ) : br D (J i) = (∑ j, A i j*J j) + T i
  action_cost (i j : κ) : Strong 1 (A i j)
  defect (i : κ) : Defect D (T i)

namespace Spring
variable (z : Spring ι)

/-- Gain column JR. -/
def U (i : ι) := z.J i*z.R

theorem u_star (i) : star (z.U i) = z.R*z.J i := by
  rw [U, star_mul, z.r_star, z.j_star]

theorem u_strong (i) : Strong 1 (z.U i) := z.smooth i

/-- Sandwich by the gain column. -/
def bowl (K : ι → ι → Cloud) : Cloud := ∑ i, ∑ j, star (z.U i) * (K i j * z.U j)

/-- Right generator differentiated. -/
def tip (Y : ι → Cloud) : Cloud :=
  ∑ i, ∑ j, star (z.U i) * (z.G i j * (Y j * z.R))

/-- Left generator differentiated. -/
def tail (Y : ι → Cloud) : Cloud :=
  ∑ i, ∑ j, z.R * (Y i * (z.G i j * z.U j))

theorem tip_star (Y) : star (z.tip Y) = z.tail (fun i => star (Y i)) := by
  simp only [tip,tail,star_sum,star_mul,z.g_star,z.r_star,star_star,mul_assoc]
  exact Finset.sum_comm

theorem bowl_add (K L) :
    z.bowl (fun i j => K i j + L i j) = z.bowl K + z.bowl L := by
  simp only [bowl,add_mul,mul_add,Finset.sum_add_distrib]

theorem bowl_sub (K L) :
    z.bowl (fun i j => K i j - L i j) = z.bowl K - z.bowl L := by
  simp only [bowl,sub_mul,mul_sub,Finset.sum_sub_distrib]

theorem bowl_star (K) :
    star (z.bowl K) = z.bowl (fun i j => star (K j i)) := by
  simp only [bowl,star_sum,star_mul,star_star,mul_assoc]
  exact Finset.sum_comm

/-- Inverse differentiation. -/
theorem br_R (V) : br V z.R =
    -(z.tail (fun i => br V (z.J i)) +
      (z.bowl (fun i j => br V (z.G i j)) + z.tip (fun j => br V (z.J j)))) := by
  let L := 1 + ∑ i, ∑ j, z.J i * (z.G i j * z.J j)
  have ls : star L = L := by
    simp only [L,star_add,star_one,star_sum,star_mul,z.g_star,z.j_star,mul_assoc]
    rw [Finset.sum_comm]
  have e : z.R*L = 1 := by
    simpa only [star_mul,z.r_star,ls,star_one] using congrArg star (show L*z.R = 1 from z.inverse)
  rw [show br V z.R = -(z.R * (br V L * z.R)) by
    rw [br_def,br_def,sub_mul,mul_assoc V,show L*z.R = 1 from z.inverse,mul_one,mul_sub,
      ← mul_assoc z.R, ← mul_assoc z.R, e, one_mul, neg_sub]]
  simp only [L,map_add,br_one,map_sum,zero_add,br_mul,mul_add,add_mul,Finset.mul_sum,
    Finset.sum_mul,Finset.sum_add_distrib,mul_assoc,tail,bowl,tip,z.u_star]
  rfl

def crook (i j : ι) := ∑ k, z.G i k * z.A k j

/-- Change in the metric, including the row action. -/
def drift (i j : ι) := br z.D (z.G i j) + z.crook i j + star (z.crook j i)

theorem drift_cost (i j : ι) : Strong 1 (z.drift i j) := by
  have h (i j : ι) : Strong 1 (z.crook i j) :=
    .sum fun k => (z.g_cost i k).strong.right (z.action_cost k j)
  exact (((z.g_cost i j).comm).add (h i j)).add (h j i).dag

/-- Replace generator derivatives with drift and defect. -/
theorem transport :
    br z.D z.R = -(z.bowl z.drift + z.tip z.T + z.tail (fun i => star (z.T i))) := by
  have t : z.tip (fun i => br z.D (z.J i)) = z.bowl z.crook + z.tip z.T := by
    simp only [tip,bowl,crook,z.action,add_mul,mul_add,Finset.mul_sum,Finset.sum_mul,
      Finset.sum_add_distrib,mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    rfl
  have t' := congrArg star t
  simp only [z.tip_star,br_skew_star _ _ z.pedal.adj,z.j_star,star_add,z.bowl_star] at t'
  rw [z.br_R,t,t']
  unfold drift
  rw [z.bowl_add,z.bowl_add]
  abel

end Spring

namespace Defect
variable {D T : Cloud}

theorem weak (h : Defect D T) (p : Pedal D) : Weak toll T := by
  obtain ⟨_, _, f, e, rfl⟩ := h
  refine Weak.add ?_ e.weak
  simpa only [one_mul] using p.weak.rise ((f.dag p.adj).ride p)

omit [Kit] in
theorem dag (h : Defect D T) (a : star D = -D) : Defect D (star T) := by
  obtain ⟨F, E, f, e, rfl⟩ := h
  have g := f.dag a
  refine ⟨-star F, _, ⟨g.strong.neg, by rw [map_neg]; exact g.comm.neg⟩, e.dag.sub g.comm, ?_⟩
  rw [star_add,star_mul,a,neg_mul,neg_mul,br_def]; abel

omit [Kit] in
theorem hit (h : Defect D T) {hx : Full x} (g : At hx c A) (d : At hx c (D*A)) :
    At hx (toll*c) (T*A) := by
  obtain ⟨_, _, f, e, rfl⟩ := h
  rw [add_mul,mul_assoc]
  exact (d.mul f.strong).add (g.mul e)

end Defect

namespace Spring
variable (z : Spring ι)

/-! ### Coupled graph estimate -/

/-- R or gain column, written as PR. -/
def row : Option ι → Cloud
  | none => 1
  | some i => z.J i

theorem pr (i) : Strong 1 (z.row i * z.R) := by
  cases i
  · simpa only [row,one_mul] using z.strong
  · exact z.smooth _

theorem pu (i j) : Strong 1 (z.row i * star (z.U j)) := by
  cases i
  · simpa only [row,one_mul] using (z.u_strong j).dag
  · rw [z.u_star]
    exact z.smooth₂ _ _

theorem p_bowl (n K) :
    z.row n * z.bowl K = ∑ i, ∑ j, (z.row n * star (z.U i)) * (K i j * z.U j) := by
  simp only [bowl,Finset.mul_sum,mul_assoc]

theorem p_tip (n Y) :
    z.row n * z.tip Y = ∑ i, ∑ j, (z.row n * star (z.U i)) * (z.G i j * (Y j * z.R)) := by
  simp only [tip,Finset.mul_sum,mul_assoc]

theorem p_tail (n Y) :
    z.row n * z.tail Y = ∑ i, ∑ j, (z.row n * z.R) * (Y i * (z.G i j * z.U j)) := by
  simp only [tail,Finset.mul_sum,mul_assoc]

private theorem bootstrap {hx : Full x} {f : Hy ℝ}
    (dr : At hx c (z.D*z.R))
    (du : ∀ i, At hx c (z.D*z.U i))
    (lc : wnorm 1 x ≲[faint] c)
    (ge : graph x ≲[faint] f) (ge' : toll*c ≲[faint] f)
    (n) : At hx f (z.D*(z.row n*z.R)) := by
  have le : wnorm 1 x ≲[faint] f := by
    have e : Ev (wnorm 1 x ≤ graph x) := .of_forall (wnorm_le_Xgraph ..)
    aprice [e,ge]
  have u (i) := (z.u_strong i).at_input hx
  have t (i) :=
    ((z.defect i).hit ((z.strong.at_input hx).trans lc) dr).trans ge'
  rw [br_push,br_mul]
  refine At.add (At.add ?_ ?_) (((z.pedal.forward hx).trans ge).left (z.pr n))
  · cases n
    · rw [row,br_one,zero_mul]; exact .zero
    · rw [row,z.action,add_mul,Finset.sum_mul]
      refine At.add (.sum fun i => ?_) (t _)
      rw [mul_assoc]
      exact ((u i).trans le).left (z.action_cost ..)
  · rw [z.transport,mul_neg,mul_add,mul_add,z.p_bowl,z.p_tip,z.p_tail]
    refine At.neg (At.add (At.add ?_ ?_) (.sum fun i => .sum fun j => ?_))
    · exact .sum fun i => .sum fun j => (((u j).trans le).left (z.drift_cost ..)).left (z.pu ..)
    · exact .sum fun i => .sum fun j => ((t j).left (z.g_cost i j).strong).left (z.pu ..)
    · refine At.left (At.trans (((z.defect i).dag z.pedal.adj).hit
        (((u j).trans lc).left (z.g_cost i j).strong) ?_) ge') (z.pr n)
      rw [br_push_mul]
      exact (((u j).trans lc).left (z.g_cost i j).comm).add
        ((du j).left (z.g_cost i j).strong)

omit [Request] [Design] [Scene] [Kit] [RoughAPI] in
private theorem worst [Nonempty ι] (w : Hy (ι → ℝ)) :
    ∃ i : ι, ∀ j : ι, Ev (w j ≤ w i) := by
  by_contra h
  have k : Ev (∀ i, ¬ ∀ j, w j ≤ w i) :=
    Filter.eventually_all.mpr fun i => ev_not.mpr fun g => h ⟨i, fun j => g.all j⟩
  obtain ⟨_, hn⟩ := k.exists_point
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  exact hn i fun _ => hi _ (Finset.mem_univ _)

private theorem boot (n) : Ride 1 (z.row n*z.R) := by
  refine z.pedal.ride (z.pr n) ?_
  intro x hx
  let w : Hy (Option ι → ℝ) := fun j => wnorm 1 (raw (z.D*(z.row j*z.R)) x)
  obtain ⟨i,g⟩ := worst w
  have wn (j) : Ev (0 ≤ w j) := .of_forall (wnorm_nonneg ..)
  have start (j) : At hx (graph x + w i) (z.D*(z.row j*z.R)) :=
    At.self.trans (show w j ≲[faint] graph x + w i by aprice [wn j,g j])
  have t : w i ≲[faint] graph x + toll*w i := by
    refine At.norm (z.bootstrap (hx := hx) (c := graph x + w i)
      ?_ (fun j => start (some j)) ?_ ?_ ?_ i)
    · simpa only [row,one_mul] using start none
    · have e : Ev (wnorm 1 x ≤ graph x) := .of_forall (wnorm_le_Xgraph ..)
      aprice [wn i,e]
    · aprice [wn i]
    · aprice [wn i,z.small]
  exact (start n).trans (by aprice [t,wn i,z.small])

theorem r_ride : Ride 1 z.R := by simpa only [row,one_mul] using z.boot none
theorem u_ride (i) : Ride 1 (z.U i) := z.boot (some i)

/-! ### Small commutators -/

theorem tip_weak {Y} (h : ∀ i, Weak c (Y i)) : Weak c (z.tip Y) := by
  refine .sum fun i => .sum fun j => Weak.left
    (Weak.left ((h j).right z.r_ride) ?_) ?_
  · rw [z.g_star]
    exact (z.g_cost ..).ride z.pedal
  · rw [star_star]
    exact z.u_ride _

theorem tail_weak {Y} (h : ∀ i, Weak c (Y i)) : Weak c (z.tail Y) := by
  have k := (z.tip_weak (fun i => (h i).dag)).dag
  simpa only [z.tip_star,star_star] using k

/-- Application to the cone-compressed phase. -/
theorem br_weak (hg : ∀ i j, Weak c (br B (z.G i j)))
    (hj : ∀ i, Weak c (br B (z.J i))) : Weak c (br B z.R) := by
  rw [z.br_R]
  refine Weak.neg ((z.tail_weak hj).add (Weak.add
    (.sum fun i => .sum fun j => ((hg i j).right (z.u_ride j)).left ?_) (z.tip_weak hj)))
  rw [star_star]
  exact z.u_ride _

theorem thrust_weak :
    Weak toll (br (-z.D) z.R - z.bowl z.drift) := by
  have w (i) := (z.defect i).weak z.pedal
  rw [br_skew,map_neg,← br_skew,z.transport,neg_neg,add_assoc,add_sub_cancel_left]
  exact (z.tip_weak w).add (z.tail_weak (fun i => (w i).dag))

/-- A bounded operator K that nearly commutes with generators and metric.
For K of order zero scalar principal by sign; test the lower order
remainder on generators. -/
structure Quiet (K : Cloud) : Prop where
  strong : Strong 1 K
  generator (i) : Strong toll (br K (z.J i))
  metric (i j k) : Strong toll (br K (z.G i j) * z.J k)

namespace Quiet

variable {z} {K : Cloud}

theorem pr_hush (h : z.Quiet K) (n) :
    Strong toll (z.row n * br K z.R) := by
  rw [z.br_R,mul_neg,mul_add,mul_add,z.p_bowl,z.p_tip,z.p_tail]
  refine Strong.neg (.add (.sum fun i => .sum fun j => ?_)
    (.add (.sum fun i => .sum fun j => ?_) (.sum fun i => .sum fun j => ?_)))
  · exact ((h.generator i).right ((z.g_cost i j).strong.right (z.u_strong j))).left (z.pr n)
  · refine Strong.left ?_ (z.pu ..)
    rw [U,← mul_assoc]
    exact (h.metric ..).right z.strong
  · exact (((h.generator j).right z.strong).left (z.g_cost i j).strong).left (z.pu ..)

theorem r_hush (h : z.Quiet K) : Hush K z.R :=
  ⟨z.strong, by simpa only [row,one_mul] using h.pr_hush none⟩

theorem hush (h : z.Quiet K) : Hush z.R K := h.r_hush.symm h.strong

theorem u_hush (h : z.Quiet K) (i) : Hush K (z.U i) :=
  ⟨z.u_strong i, by
    rw [U,br_mul]
    exact ((h.generator i).right z.strong).add (h.pr_hush (some i))⟩

end Quiet

theorem u_hush (i) : Hush z.R (z.U i) :=
  ⟨z.u_strong i, by
    rw [U,br_mul,br_def z.R z.R,sub_self,mul_zero,add_zero,br_skew]
    exact (z.comm i).neg.right z.strong⟩

variable [DecidableEq ι]

/-- Target drift leading term: non-positive modulo bad region. -/
def target (S : Cloud) (F : ι → ι → Cloud) (i j : ι) : Cloud :=
  (if i = j then star S*S else 0) - ∑ k, star (F k i)*F k j

private theorem target_bad {S : Cloud} (h : z.Quiet S) (F) : Bad S (z.bowl (target S F)) := by
  unfold target
  rw [z.bowl_sub,sub_eq_add_neg]
  refine Bad.add ?_ ?_
  · simp only [bowl,ite_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,↓reduceIte]
    exact .sum fun i => Bad.pull z.small.bound Bad.leak (z.u_strong i) (h.u_hush i).comm
  · let f k := ∑ i, F k i * z.U i
    suffices z.bowl (fun i j => ∑ k, star (F k i)*F k j) = ∑ k, star (f k)*f k by
      rw [this,← Finset.sum_neg_distrib]
      exact .sum fun _ => Bad.gram
    simp only [bowl,f,star_sum,star_mul,Finset.sum_mul]
    simp only [Finset.mul_sum,mul_assoc]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem pulse {S H : Cloud} {F : ι → ι → Cloud}
    (hs : z.Quiet S) (hh : z.Quiet H) (hf : ∀ i j, z.Quiet (F i j))
    (hd : ∀ i j k, Strong toll ((z.drift i j - target S F i j)*z.J k)) :
    Pulse (-z.D) S H z.R := by
  refine ⟨z.r_star, hs.r_hush, hh.r_hush, z.r_ride, _, ?_, z.target_bad hs F, ?_⟩
  · have t i j : Hush z.R (target S F i j) := by
      refine .sub ?_ (.sum fun k => ((hf k i).hush.dag z.r_star).mul (hf k j).hush)
      split
      · exact (hs.hush.dag z.r_star).mul hs.hush
      · exact .zero
    exact .sum fun i => .sum fun j =>
      ((z.u_hush i).dag z.r_star).mul ((t i j).mul (z.u_hush j))
  · rw [← sub_add_sub_cancel (br _ _) (z.bowl z.drift),← z.bowl_sub]
    refine z.thrust_weak.add (Strong.weak (.sum fun i => .sum fun j =>
      Strong.left ?_ (z.u_strong i).dag))
    rw [U,← mul_assoc]
    exact (hd ..).right z.strong

end Spring
end

/-!
# Saturating the commutator estimates

Part of the wave high-pass construction for the leakage argument (ADS Y setup).
We need the simultaneous estimates for the commutators for the transported
filter; also we need its smoothing and cutoff effects to arbitrary order.
Ultimately we take an infinite number of polynomial iterations on a resolvent.

Here we pass the commutator estimates from ordinary iteration counts to that
case, using countable saturation. To get the estimate on the commutator
with the compressed phase, we take a little care about quantifiers: the final
choice must work for all such phases.
-/

section
open scoped Ultra.Plateau.Tac
open Ultra RM Years Action Front Micro

variable [Request] [Design] [Scene] [RoughAPI]
variable [Kit]
local notation "path" => X opPath
local notation "Domain" => Ev (MMaps (full 1) 1 opPath)

def cross (V Q : Grid) := V ⊚ Q - Q ⊚ V

omit [Request] [Design] [Scene] [RoughAPI] [Kit] in
theorem cross_maps {V Q : Grid} (h : MMaps 1 1 V) (g : MMaps 1 1 Q) :
    MMaps 1 1 (cross V Q) := (h.mul g).sub (g.mul h)

/-- An internal hypothesis for testing the commutator with the phase. -/
def test [UIdx] (R V : Grid) (c : ℝ) : Prop :=
  MMaps 1 1 V ∧
  ∀ x y : Wave, FinSupp x → FinSupp y → ‖pair x (cross V R y)‖ ≤ |c * path x * path y|

/-- Commutator estimates on finite inputs. -/
def Plate [Pace] [Span] (R Q : Hy Grid) : Prop :=
  (∀ x : Hy Wave, Ev (FinSupp x) → path (Q x) ≲[faint] path x) ∧
  OMB faint 1 1 (cross (clockMul hinge) Q) toll ∧
  (∀ x y : Hy Wave, Ev (FinSupp x) → Ev (FinSupp y) →
    ‖pair x (thrust Q y)‖ ≲[faint]
      wnorm 1 x * wnorm 1 y + toll * path x * path y) ∧
  (∀ x : Hy Wave, Ev (FinSupp x) →
    max 0 (pair x (thrust Q x)).re ≲[faint]
      toll * path x ^ 2 + wnorm 1 (clockMul shield x) ^ 2) ∧
  ∀ V : Hy Grid, ∀ c : Hy ℝ, Ev (test R V c) →
    ∀ x y : Hy Wave, Ev (FinSupp x) → Ev (FinSupp y) →
      ‖pair x (cross V Q y)‖ ≲[faint] c * path x * path y

omit [RoughAPI] in
theorem plate_plateau [Pace] [Span] (R : Hy Grid) :
    Plateau (Plate R) := by
  unfold Plate
  simp only [RMB.iff]
  plateau [ResPlateau.faint_bound]

/-! ## Passing estimates from finite inputs -/

section Density

open Filter Topology

private abbrev Sets := Finset (CIdx × WaveIx)

private abbrev pj (x : Wave) (s : Sets) := projOp s x

omit [Request] [Design] [Scene] [RoughAPI] [Kit] in
private theorem finite (x : Hy Wave) (s : Hy Sets) : Ev (FinSupp (pj x s)) :=
  .of_forall (.proj_finset ..)

omit [Kit] [RoughAPI] in
private theorem limit {x y : Hy ℝ} (f g : Hy (Sets → ℝ))
    (h : ∀ s : Hy Sets, f s ≲[faint] g s)
    (k : Ev (Tendsto f atTop (𝓝 x) ∧ Tendsto g atTop (𝓝 y))) :
    x ≲[faint] y := by
  obtain ⟨c,hc,p,e⟩ := faint.uniform (fun _ => True) f g fun s _ => h s
  refine ⟨c,hc,p,?_⟩
  filter_upwards [k,e] with _ l i
  exact le_of_tendsto_of_tendsto' l.1.abs (l.2.abs.const_mul c) fun s => i s trivial

omit [Kit] [RoughAPI] in
private theorem tendsto_form [UIdx] {T : Grid} {x y : Wave}
    (h : MMaps (full 1) 1 T) (hx : Fits (full 1) x) (hy : Fits (full 1) y) :
    Tendsto (fun s => pair (pj x s) (T (pj y s))) atTop (𝓝 (pair x (T y))) := by
  have x1 : Fits 1⁻¹ x := by rw [inv_one]; exact path_l2 hx
  have m := hy.tendsto_proj.map h.maps
  obtain ⟨_,k⟩ := m.bound (h.maps.ap hy)
  exact x1.tendsto_proj.pair_weak x1 m.tendsto k

omit [RoughAPI] in
private theorem phase_extend (d : Domain) {V Q : Hy Grid} {c : Hy ℝ}
    (v : Ev (MMaps 1 1 V)) (q : Ev (MMaps 1 1 Q))
    (h : ∀ x y : Hy Wave, Ev (FinSupp x) → Ev (FinSupp y) →
      ‖pair x (cross V Q y)‖ ≲[faint] c * path x * path y)
    {x y : Hy Wave} (hx : Full x) (hy : Full y) :
    ‖pair x (cross V Q y)‖ ≲[faint] c * path x * path y := by
  refine limit (fun s => ‖pair (pj x s) (cross V Q (pj y s))‖)
    (fun s => c * path (pj x s) * path (pj y s))
    (fun s => h _ _ (finite ..) (finite ..)) ?_
  filter_upwards [d,v,q,hx 1,hy 1] with _ d v q x1 y1
  exact ⟨(tendsto_form ((cross_maps v q).wmono (full.one_le zero_le_one) le_rfl) x1 y1).norm,
    ((tendsto_Xr _ _ d x1.tendsto_proj).const_mul _).mul (tendsto_Xr _ _ d y1.tendsto_proj)⟩

end Density

/-! ## Commuting a polynomial with arbitrary L²-bounded test operator -/

/-- Form of the commutator with V. Using the form means we can
propagate estimates with no need to know that V preserves the core. -/
def gap (V T : Grid) (x y : Wave) : ℂ := pair x (V (T y)) - pair (T† x) (V y)

omit [Request] [Design] [Scene] [RoughAPI] [Kit] in
theorem gap_eq {V T : Grid} (v : MMaps 1 1 V) (t : MMaps 1 1 T)
    {x y : Wave} (hx : Fits 1 x) (hy : Fits 1 y) :
    gap V T x y = pair x (cross V T y) := by
  rw [gap,cross,MatOp.sub_ap,pair_sub_right,v.mul_ap t hy,t.mul_ap v hy,
    t.law' (v.maps.ap hy) (by rwa [inv_one])]

def Gap (V : Hy Grid) (c : Hy ℝ) (A : Cloud) : Prop :=
  ∀ ⦃x y : Hy Wave⦄, Full x → Full y → ‖gap V (raw A) x y‖ ≲[faint] c * path x * path y

namespace Gap

variable {V T : Hy Grid} {c : Hy ℝ} {A B : Cloud} {x y : Hy Wave}

theorem get (h : Gap V c A) (ht : A.Rep T) (hx : Full x) (hy : Full y) :
    ‖gap V T x y‖ ≲[faint] c * path x * path y :=
  switch (h hx hy) (by filter_upwards [ht.unique (rep A)] with _ e; rw [e])

theorem of_rep (ht : A.Rep T)
    (h : ∀ ⦃x y : Hy Wave⦄, Full x → Full y →
      ‖gap V T x y‖ ≲[faint] c * path x * path y) : Gap V c A :=
  fun _ _ hx hy => switch (h hx hy) (by filter_upwards [ht.unique (rep A)] with _ e; rw [e])

theorem complement (h : Gap V c A) : Gap V c (1-A) := by
  refine of_rep (Arrow.Rep.one.sub (rep A)) ?_
  intro x y hx hy
  refine switch (h hx hy) (.of_forall ?_)
  intro
  rw [← norm_neg, gap, gap, MatOp.dag_sub,MatOp.dag_one,MatOp.sub_ap,MatOp.sub_ap,
    MatOp.one_ap,MatOp.one_ap,map_sub,pair_sub_right,pair_sub_left]
  congr 1; abel

theorem mul (h : Gap V c A) (k : Gap V c B)
    (a : Ride 1 (star A)) (b : Ride 1 B) : Gap V c (A*B) := by
  refine of_rep ((rep A).mul' (rep B)) ?_
  intro x y hx hy
  have ha := (rep A).ready
  have hb := (rep B).ready
  have p : ‖gap V (raw A) x (raw B y)‖ ≲[faint] c * path x * path y := by
    aprice [h hx (hb.ap hy), b hy]
  have q : ‖gap V (raw B) ((raw A)† x) y‖ ≲[faint] c * path x * path y := by
    aprice [k (ha.adj hx) hy, a.get (rep A).star hx]
  refine switch (Weak.plus p q) ?_
  filter_upwards [ha.mul_ap hb hy,ha.dag_mul_ap hb hx] with _ e e'
  rw [gap,gap,gap,e,e',sub_add_sub_cancel]

theorem of_test (ht : A.Rep T) (h : Strong 1 A) (d : Domain)
    (g : Ev (test T V c)) : Gap V c A := by
  have v := g.mono fun e => e.1
  have t := (h.get ht).maps
  refine of_rep ht ?_
  intro x y hx hy
  refine switch (phase_extend d v t ?_ hx hy (c := c)) ?_
  · intro a b ha hb
    have e : Ev (‖pair a (cross V T b)‖ ≤ |c * path a * path b|) :=
      filter_all _ => (¡g).2 _ _ ¡ha ¡hb
    aprice [e]
  · filter_upwards [v,t,hx.l2,hy.l2] with _ v t hx hy
    rw [gap_eq v t hx hy]

end Gap

/-! ## Standard polynomial steps -/

/-- Keep the pulse invariant, and simultaneously pass gap bounds. -/
def Strike (D S H : Cloud) (R Q : Hy Grid) : Prop :=
  ∃ A : Cloud, A.Rep Q ∧ Pulse D S H A ∧
    ∀ (V : Hy Grid) (c : Hy ℝ), Ev (test R V c) → Gap V c A

namespace Strike
variable {D S H A : Cloud} {R Q : Hy Grid}

theorem start (d : Domain) (r : A.Rep R) (p : Pulse D S H A) :
    Strike D S H R R :=
  ⟨A,r,p,fun _ _ => Gap.of_test r p.hush.strong d⟩

theorem complement (h : Strike D S H R Q) : Strike (-D) S H R (1-Q) :=
  let ⟨_,r,p,g⟩ := h
  ⟨_, Arrow.Rep.one.sub r,p.complement,fun _ _ e => (g _ _ e).complement⟩

theorem cube (h : Strike D S H R Q) (t : toll ≲[faint] 1) :
    Strike D S H R (Q ⊚ Q ⊚ Q) := by
  obtain ⟨B,r,p,g⟩ := h
  refine ⟨_, r.mul' (r.mul' r),p.cube t,fun V c e => ?_⟩
  have b := g V c e
  have a : Ride 1 (star B) := by rw [p.adj]; exact p.ride
  exact b.mul (b.mul b a p.ride) a (p.ride.right p.ride)

theorem low (h : Strike D S H R R) (t : toll ≲[faint] 1) (n : ℕ) :
    Strike D S H R (Res.step^[n] R) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    simpa only [neg_neg] using! (((ih.cube t).complement.cube t).complement)

theorem high (h : Strike (-D) S H R R) (t : toll ≲[faint] 1) (n : ℕ) :
    Strike D S H R (Res.high n R) := by
  simpa only [neg_neg] using! (h.low t n).complement

end Strike

variable [Pace] [Span]

/-- Read off the estimates for wave application. -/
structure Readout (D S H : Cloud) : Prop where
  small : toll ≲[faint] 1
  path_maps : Domain
  heart_maps : Ev (MMaps (full 1) 1 opHeart)
  shield_maps : Ev (MMaps 1 1 (clockMul shield : Grid))
  drive : D.Rep ((-Complex.I) • opHeart)
  sense {x : Hy Wave} (hx : Full x) : wnorm 1 (raw S x) ≲[faint] wnorm 1 (clockMul shield x)
  h_rep : H.Rep (clockMul hinge)

namespace Readout
variable {D S H A : Cloud} {R Q : Hy Grid}

omit [Pace] in
theorem rep_thrust (o : Readout D S H) (h : A.Rep Q) :
    (br D A).Rep (thrust Q) :=
  ((o.drive.mul' h).sub (h.mul' o.drive)).congr (.of_forall (by
    intro; rw [thrust,smul_sub,MatOp.smul_mul,MatOp.mul_smul]))

theorem plate (o : Readout D S H) (h : Strike D S H R Q) : Plate R Q := by
  obtain ⟨B,r,p,g⟩ := h
  refine ⟨?_, p.hinge.comm.get ((o.h_rep.mul' r).sub (r.mul' o.h_rep)), ?_, ?_, ?_⟩
  · intro _ hx
    simpa only [one_mul] using p.ride.get r (.of_fin hx)
  · exact fun _ _ hx hy => p.bound (o.rep_thrust r) (.of_fin hx) (.of_fin hy)
  · exact fun _ hx => p.positive (o.rep_thrust r) (.of_fin hx) (o.sense (.of_fin hx))
  · intro V c k x y hx hy
    have v := k.mono fun e => e.1
    refine switch ((g V c k).get r (.of_fin hx) (.of_fin hy)) ?_
    filter_upwards [v,(p.hush.strong.get r).maps,hx,hy] with _ v q hx hy
    rw [gap_eq v q (hx.fits _) (hy.fits _)]

open Filter

theorem spill (o : Readout D S H) (r : A.Rep R) (p : Pulse (-D) S H A)
    {b : Hy ℕ} (hb : Ultra.Near atTop b) :
    ∃ n : Hy ℕ, Ultra.Near atTop n ∧ Ev (n ≤ b) ∧ Plate R (Res.high n R) :=
  Plateau.overspill
    (.and (.ev (· ≤ b)) ((plate_plateau R).pull (fun n => Res.high n R)))
    (.of_forall fun n => ⟨near_atTop.mp hb n,
      o.plate ((Strike.start o.path_maps r p).high o.small n)⟩)

end Readout

/-! ## Final estimates -/

namespace Plate
variable {R Q : Hy Grid}

omit [Pace] [Span] [RoughAPI] in
private theorem to_test {V : Hy Grid}
    (v : Ev (MMaps 1 1 V))
    (h : ∀ x y : Hy Wave, Ev (FinSupp x) → Ev (FinSupp y) →
      ‖pair x (cross V R y)‖ ≲[faint] toll * path x * path y) :
    ∃ c : Hy ℝ, Ev (test R V c) ∧ c ≲[faint] toll := by
  obtain ⟨a,ha,p,g⟩ := faint.uniform (fun z : Wave × Wave => FinSupp z.1 ∧ FinSupp z.2)
    (fun z => ‖pair z.1 (cross V R z.2)‖) (fun z => toll * path z.1 * path z.2)
    fun _ k => h _ _ (k.mono And.left) (k.mono And.right)
  refine ⟨a*toll, ?_, by aprice [ha]⟩
  filter_upwards [v,p,g] with _ v p g
  refine ⟨v,fun x y hx hy => ?_⟩
  rw [mul_assoc a, mul_assoc a, abs_mul,abs_of_pos p]
  exact (le_abs_self _).trans (g (x,y) ⟨hx,hy⟩)

theorem phase (p : Plate R Q) (d : Domain) (q : Ev (MMaps 1 1 Q))
    {V : Hy Grid} {A B : Cloud} (r : A.Rep R) (b : B.Rep V) (v : Ev (MMaps 1 1 V))
    (h : Weak toll (br B A))
    {x y : Hy Wave} (hx : Full x) (hy : Full y) :
    ‖pair x (cross V Q y)‖ ≲[faint] toll * path x * path y := by
  obtain ⟨c,k,hc⟩ := to_test (R := R) v fun _ _ f g =>
    h.get ((b.mul' r).sub (r.mul' b)) (.of_fin f) (.of_fin g)
  exact (phase_extend d v q (p.2.2.2.2 V c k) hx hy).trans (by aprice [hc])

omit [RoughAPI]

theorem ride (p : Plate R Q) (d : Domain) (q : Ev (MMaps (full 1) (full 1) Q))
    {x : Hy Wave} (hx : Full x) :
    path (Q x) ≲[faint] path x := by
  refine limit (fun s => path (Q (pj x s))) (fun s => path (pj x s))
    (fun _ => p.1 _ (finite ..)) ?_
  filter_upwards [d,q,hx 1] with _ d q hx
  exact ⟨tendsto_Xr _ _ d (hx.tendsto_proj.map q.maps), tendsto_Xr _ _ d hx.tendsto_proj⟩

theorem bound (p : Plate R Q) (d : Domain) (t : Ev (MMaps (full 1) 1 (thrust Q)))
    {x y : Hy Wave} (hx : Full x) (hy : Full y) :
    ‖pair x (thrust Q y)‖ ≲[faint]
      wnorm 1 x * wnorm 1 y + toll * path x * path y := by
  refine limit (fun s => ‖pair (pj x s) (thrust Q (pj y s))‖)
    (fun s => wnorm 1 (pj x s) * wnorm 1 (pj y s) + toll * path (pj x s) * path (pj y s))
    (fun _ => p.2.2.1 _ _ (finite ..) (finite ..)) ?_
  filter_upwards [d,t,hx 1,hy 1] with _ d t hx hy
  refine ⟨(tendsto_form t hx hy).norm, ?_⟩
  exact ((gauge_tendsto_norm (wg_valid 1) (path_l2 hx).tendsto_proj).mul
    (gauge_tendsto_norm (wg_valid 1) (path_l2 hy).tendsto_proj)).add
      (((tendsto_Xr _ _ d hx.tendsto_proj).const_mul _).mul (tendsto_Xr _ _ d hy.tendsto_proj))

theorem positive (p : Plate R Q) (d : Domain) (t : Ev (MMaps (full 1) 1 (thrust Q)))
    (k : Ev (MMaps 1 1 (clockMul shield : Grid)))
    {x : Hy Wave} (hx : Full x) :
    max 0 (pair x (thrust Q x)).re ≲[faint]
      toll * path x ^ 2 + wnorm 1 (clockMul shield x) ^ 2 := by
  refine limit (fun s => max 0 (pair (pj x s) (thrust Q (pj x s))).re)
    (fun s => toll * path (pj x s) ^ 2 + wnorm 1 (clockMul shield (pj x s)) ^ 2)
    (fun _ => p.2.2.2.1 _ (finite ..)) ?_
  filter_upwards [d,t,k,hx 1] with _ d t k hx
  refine ⟨tendsto_const_nhds.max ((Complex.continuous_re.tendsto _).comp
    (tendsto_form t hx hx)), ?_⟩
  exact (((tendsto_Xr _ _ d hx.tendsto_proj).pow _).const_mul _).add
    ((gauge_tendsto_norm (wg_valid 1) ((path_l2 hx).tendsto_proj.map k.maps)).pow _)

end Plate

open Filter
variable [Press]

def muffled [UIdx] (v : Veil) : Grid :=
  coneBump 0.45 0.6 ⊚ v.op ⊚ coneBump 0.45 0.6

/-- Sufficient conditions on a resolvent. -/
theorem Readout.finish {s : SeasonSlot} {a : Slide} {D S H A : Cloud} {R : Hy Grid}
    (o : Readout D S H) (r : A.Rep R) (p : Pulse (-D) S H A)
    (filtering : ∃ b : Hy ℕ, Ultra.Near atTop b ∧
      ∀ n : Hy ℕ, Ultra.Near atTop n → Ev (n ≤ b) → Res.Filtered s a (Res.high n R))
    (ph : s ≠ some .medium → ∀ v : Hy Veil, Veil.Basic v → Veil.Placed v → Veil.Scalar v →
      ∃ B : Cloud, B.Rep (muffled v) ∧ Ev (MMaps 1 1 (muffled v)) ∧ Weak toll (br B A)) :
    ∃ Q : Hy Grid, WaveOK s a Q ∧ WaveComm s Q := by
  obtain ⟨b,hb,good⟩ := filtering
  obtain ⟨n,hn,hb,k⟩ := o.spill r p hb
  let Q : Hy Grid := Res.high n R
  change Plate R Q at k
  have f : Res.Filtered s a Q := good n hn hb
  have q0 : Ev (MMaps 1 1 Q) := by simpa using (f.ob 0).maps
  have q1 : Ev (MMaps (full 1) (full 1) Q) := by simpa using (f.ob 1).maps
  have t : Ev (MMaps (full 1) 1 (thrust Q)) :=
    filter_all _ => (((¡(o.heart_maps)).mul ¡q1).sub ((¡q0).mul ¡(o.heart_maps))).smul _
  refine ⟨Q,
    ⟨f.adj, f.ob, f.deep, f.comm_S, k.ride o.path_maps q1, f.smooths, f.kills⟩,
    ⟨f.qpos, k.2.1, k.bound o.path_maps t, k.positive o.path_maps t o.shield_maps, ?_⟩⟩
  intro hs v hv vp vs x y hx hy
  obtain ⟨_,vp,vm,h⟩ := ph hs v hv vp vs
  exact k.phase o.path_maps q0 r vp vm h hx hy

/-! ## Bridge: criteria to check symbolically -/

omit [Kit] [Pace] [Span] [Press] in
private theorem res_ready {R : Hy Grid}
    (h : ∀ k : ℕ, OMB faint (full k) (full k) R 1) (s : Ev (R† = R)) :
    Ready Full Full R := by
  have go {x : Hy Wave} (hx : Full (I := WaveIx) x) : Full (R x) := by
    intro j
    obtain ⟨k,hk⟩ := exists_nat_gt j
    exact filter_all _ => ((¡((h k).maps)).maps.ap ¡(hx k)).wmono (full.mono hk.le)
  refine ⟨Full.testDom,Full.testDom,go,?_,?_⟩
  · intro x hx
    refine (go hx).congr ?_
    filter_upwards [s] with _ e; rw [e]
  · intro x y hx hy
    have m : Ev (MMaps 1 1 R) := by simpa using (h 0).maps
    filter_upwards [m,hx.l2,hy.l2] with _ m hx hy
    exact m.law hx (by rwa [inv_one])

abbrev Square := RayRow → RayRow → Cloud

/-- Sufficient decay of scalar commutators relative to the generators. -/
def Low (J : RayRow → Cloud) (G : Square) (K : Cloud) : Prop :=
  Strong 1 K ∧
  (∀ i, Strong toll (br K (J i))) ∧
  (∀ i j k, Strong toll (br K (G i j) * J k))

/-- Right side for the symbolic comparison. Keep arguments explicit
to make calculating with such expressions easier. -/
def drift (D : Cloud) (G A : Square) (i j : RayRow) :=
  br D (G i j) + (∑ k, G i k * A k j) + star (∑ k, G j k * A k i)

/-- Suffices to have:
* the quantified transport of generators up to defect
* metric transport inequality in Gram form (`transport`)
* indicated phase commutator costs
* metric admissible for the resolvent.
-/
theorem criteria [ResolverAPI] [GoodSpan]
    {s : SeasonSlot} {a : Slide} {D S H : Cloud}
    {J : RayRow → Cloud} {G A F : Square}
    {g : Hy (RayRow → RayRow → Grid)}
    (o : Readout D S H) (ped : Pedal D)
    (small : toll ≺[faint] 1)
    (jr : ∀ i, (J i).Rep (Res.J s a i))
    (adj : ∀ i, star (J i) = J i)
    (gr : ∀ i j, (G i j).Rep (g i j))
    (good : Res.Good g)
    (sym : ∀ i j, Ev (senseOp ⊚ g i j = g i j ⊚ senseOp))
    (speed : ∀ i j, PaceCost D 1 (G i j))
    (action : ∀ i j, Strong 1 (A i j))
    (defect : ∀ i, Defect D (br D (J i) - ∑ j, A i j * J j))
    (ls : Low J G S)
    (lh : Low J G H)
    (lf : ∀ i j, Low J G (F i j))
    (transport : ∀ i j k, Strong toll ((drift D G A i j - Spring.target S F i j)*J k))
    (phase : s ≠ some .medium → ∀ v : Hy Veil, Veil.Basic v → Veil.Placed v → Veil.Scalar v →
      ∃ B : Cloud, B.Rep (muffled v) ∧ Ev (MMaps 1 1 (muffled v)) ∧
        (∀ i j, Weak toll (br B (G i j))) ∧ ∀ i, Weak toll (br B (J i))) :
    ∃ Q : Hy Grid, WaveOK s a Q ∧ WaveComm s Q := by
  obtain ⟨R,f,k⟩ := ResolverAPI.run s a good sym
  let r : Cloud := Arrow.of _ _ R (res_ready f.ob f.adj)
  have rr : r.Rep R := .of_rep _
  have qr : (∑ i, ∑ j, J i*(G i j*J j)).Rep (Res.quad (Res.J s a) g) :=
    .sum fun i _ => .sum fun j _ => (jr i).mul' ((gr i j).mul' (jr j))
  let z : Spring RayRow := {
    D := D, J := J, G := G, R := r, A := A
    T := fun i => br D (J i) - ∑ j, A i j * J j
    small := small, pedal := ped, j_star := adj
    g_star := fun i j => ((gr i j).star.eq_iff (gr j i)).mpr (good.adj i j)
    g_cost := speed, r_star := (rr.star.eq_iff rr).mpr f.adj
    inverse := (((Arrow.Rep.one.add qr).mul' rr).eq_iff .one).mpr f.inverse
    strong := .of_rep rr (by simpa using f.ob 0)
    smooth := fun i => .of_rep ((jr i).mul' rr) (by simpa using f.obJR i 0)
    smooth₂ := fun i j => .of_rep ((jr i).mul' (rr.mul' (jr j))) (f.obJRJ i j)
    comm := fun i => .of_rep (((jr i).mul' rr).sub (rr.mul' (jr i))) (f.comm i)
    action := fun _ => (add_sub_cancel ..).symm
    action_cost := action, defect := defect
  }
  have low {K} (l : Low J G K) : z.Quiet K := ⟨l.1,l.2.1,l.2.2⟩
  refine o.finish rr (z.pulse (low ls) (low lh) (fun i j => low (lf i j)) transport) k ?_
  intro hs v hv vp vs
  obtain ⟨_,b,m,g',j⟩ := phase hs v hv vp vs
  exact ⟨_,b,m,z.br_weak g' j⟩
end

/-!
# The wave operators in the filter estimates

Part of the leakage argument (ADS Y setup). Here we set up:
* The transport derivation from the half-wave evolution
* The phase commutator estimates on our operators (from the phase calculus)
* Some other operator estimates.
-/

open Ultra RM Years Action Front Micro

variable [Request] [Design] [Scene] [RoughAPI]

/-! ## Comparing graph norms -/

section
variable [Kit] [GraphAPI]

local notation "graph" => Xgraph opPath 1

/-- It is enough to be able to write D as a bounded multiple of the
wave operator plus a bounded remainder, and vice versa. -/
private theorem graph_link {D P : Cloud}
    (a : star D = -D)
    (p : P.Rep opPi)
    {S T : Cloud} (s : Strong 1 S) (t : Strong 1 T)
    (f : Strong 1 (D-S*P)) (g : Strong 1 (P-T*D)) :
    Pedal D where
  maps := shift_path.omb_one.maps
  adj := a
  forward {x} hx := by
    have e := graph_equiv 1 (hx 1)
    have l : Ev (wnorm 1 x ≤ graph x) := .of_forall (wnorm_le_Xgraph ..)
    have j : At hx (wnorm 1 (opPi x)) P :=
      .of_rep p (.of_ball ((p.ready.ap hx : Full _).l2.mono Fits.self))
    have k : Ev (wnorm 1 (opPi x) ≤ Xgraph opPi 1 x) := .of_forall (D_le_Xgraph ..)
    rw [← sub_add_cancel D (S*P)]
    exact ((f.at_input hx).trans (by aprice [l])).add ((j.left s).trans (by aprice [k,e]))
  reverse {x} hx := by
    have e := graph_equiv 1 (hx 1)
    have j : At hx (wnorm 1 x + wnorm 1 (raw D x)) P := by
      rw [← sub_add_cancel P (T*D)]
      exact ((g.at_input hx).trans (by aprice [])).add
        ((At.self.left t).trans (by aprice []))
    have k : Ev (Xgraph opPi 1 x = wnorm 1 x + wnorm 1 (opPi x)) :=
      .of_forall (by intro; rw [Xgraph,pathMass_one,one_mul])
    aprice [j.get p,e,k]

variable [KitBasic] [KitCost] [JointAPI] [BaseAPI] [SymbolAPI]

theorem pedal_drive {D : Cloud} (d : D.Rep ((-Complex.I) • opHeart)) :
    Pedal D := by
  have hs := steady_senseOp faint
  let S : Cloud := Arrow.of _ _ _ hs.shift.ready
  let P : Cloud := Arrow.of _ _ _ KitCost.pi.shift.ready
  have s : S.Rep senseOp := .of_rep _
  have p : P.Rep opPi := .of_rep _
  have ss : S*S=1 := ((s.mul' s).eq_iff .one).mpr (.of_forall senseOp_sq)
  have c : Strong 1 S := .of_rep s hs.shift.l2
  have k : Strong 1 (P*S-S*P) := .of_rep ((p.mul' s).sub (s.mul' p)) hs.comm.l2
  have e : D = (-Complex.I) • ((2⁻¹ : ℂ) • (S*P+P*S)) :=
    (d.eq_iff ((((s.mul' p).add (p.mul' s)).smul _).smul _)).mpr (.of_forall (by
      intro; rw [opHeart, show (0.5 : ℝ) = 2⁻¹ by norm_num, ← Complex.coe_smul]
      push_cast
      rfl))
  have f : Strong 1 (D - ((-Complex.I) • S)*P) := by
    rw [e,smul_mul_assoc,← smul_sub,
      show (2⁻¹ : ℂ) • (S*P+P*S) - S*P = (2⁻¹ : ℂ) • (P*S-S*P) by module]
    exact (k.smul _).smul _
  refine graph_link ?_ p (c.smul _) (c.smul Complex.I) f ?_
  · have a : star P = P := (p.star.eq_iff p).mpr KitBasic.pi_dag
    have b : star S = S := (s.star.eq_iff s).mpr (.of_forall dag_senseOp)
    rw [e, star_smul,star_smul,star_add,star_mul,star_mul,a,b,add_comm (P*S),
      show star (-Complex.I) = -(-Complex.I) by simp, neg_smul,
      show star (2⁻¹ : ℂ) = 2⁻¹ by simp]
  · have inv : Complex.I • S * ((-Complex.I) • S) = 1 := by
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,ss]
      simp
    have g := (f.left (c.smul Complex.I)).neg
    rwa [mul_sub,neg_sub,← mul_assoc,inv,one_mul] at g

end

/-! ## Generator size and placement -/

omit [RoughAPI] in
open scoped Years.TimePrice RM.BudgetPrice in
theorem tiny : toll ≺[faint] 1 := by unfold toll; price []

theorem coeff_row [ZAPI] {l w : Hy (ℝ → ℝ)} {c : Hy ℝ}
    (hl : OnTime c (fun t => (l t)⁻¹)) (hw : OnTime c (fun t => (w t)⁻¹))
    (i : RayRow) :
    Coeff faint c (RayRow.v l w i) := by
  unfold RayRow.v
  cases RayRow.index i with
  | inl k =>
    simpa only [mul_one] using hl.smul (ZAPI.coeff k)
  | inr k =>
    simpa only [mul_one] using hw.smul (.const_std (Pi.single k 1 : V 4))

section
variable [Pace] [Span]

abbrev axis [UIdx] (s : SeasonSlot) (a : Slide) :=
  RayRow.v (axle s a) (wheel s a)

section
variable [RatioAPI] [GoodSpan]

theorem axis_cost [ZAPI] (s : SeasonSlot) (a : Slide) (i) :
    Coeff faint toll (axis s a i) :=
  coeff_row (RatioAPI.axle_coeff s a) (RatioAPI.wheel_coeff s a) _

omit [RoughAPI] in
theorem scale (s : SeasonSlot) (a : Slide) :
    Rays.Scale toll (axle s a) (wheel s a) where
  angular := RatioAPI.axle_toll s a
  comparison := RatioAPI.axle_wheel s a
  shape := by
    cases s with
    | none =>
      refine ⟨-1, .inl rfl, .of_forall ?_⟩
      intro
      refine ⟨N ^ (2 + (0.1 * a.val) * b),
        N ^ b * m ^ (-gam) * Real.exp (sigma*tT) * N ^ ((-0.6 + 0.1*a.val)*b),
        Real.rpow_pos_of_pos N_pos _,
        mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos N_pos _)
          (Real.rpow_pos_of_pos m_pos _)) (Real.exp_pos _)) (Real.rpow_pos_of_pos N_pos _),
        fun t => ⟨rfl,?_⟩⟩
      rw [wheel,P,sub_eq_add_neg,Real.exp_add,neg_one_mul]
      ring
    | some s =>
      refine ⟨iota, .inr rfl, .of_forall ?_⟩
      intro
      obtain ⟨l,h,e⟩ : ∃ l : ℝ, 0 < l ∧
          ∀ t : ℝ, axle (some s) a t = l * Real.exp (iota * slow t) := by
        cases s
        · exact ⟨_,Real.rpow_pos_of_pos N_pos _,fun _ => rfl⟩
        · exact ⟨_,mul_pos (inv_pos.mpr m_pos) (Real.rpow_pos_of_pos N_pos _),fun _ => rfl⟩
      exact ⟨l,l,h,h,fun t => ⟨e t,e t⟩⟩

variable {s : SeasonSlot}

open scoped Years.TimePrice RM.BudgetPrice

private theorem coarse_axis [ZAPI] (hs : s ≠ some .medium) (a : Slide) (i) :
    Coeff faint (N ^ (-0.3 : ℝ)) (axis s a i) :=
  (coeff_row (RatioAPI.axle_sharp hs a) (RatioAPI.wheel_sharp hs a) i).mono (by price [])

variable [Timing]

omit [RoughAPI] in
private theorem near_wheel (hs : s ≠ some .medium) (a : Slide) {u : Hy PartVeil}
    (hp : PartVeil.Placed u) (hu : PartVeil.Basic u)
    (t : Hy ℝ) (h : Ev (arc t u.tc ≤ 3 * u.R)) :
    (wheel s a t)⁻¹ ≲[faint] N ^ (-0.3 : ℝ) * u.R := by
  have e : Ev (arc t u.tc ≤ d ^ (-4 : ℝ)) := by price [h,hu.R_le]
  have k : Ev (P u.tc ≤ 2 * P t) :=
    (Timing.drift u.tc t (show Ev (arc u.tc t ≤ d ^ (-4 : ℝ)) by
      filter_upwards [e] with _ e; rwa [arc_comm])).mono And.left
  price [hp.R_low,k,RatioAPI.P_wheel hs a t]

private theorem near_axis [Rays.Stripe] (hs : s ≠ some .medium) (a : Slide) (i)
    {u : Hy PartVeil} (hp : PartVeil.Placed u) (hu : PartVeil.Basic u)
    (p : Hy ESU) (h : Ev (arc p.1 u.tc ≤ 3 * u.R)) (k : width p ≲[faint] u.R) :
    ‖axis s a i p‖ ≲[faint] N ^ (-0.3 : ℝ) * u.R := by
  unfold axis RayRow.v
  cases RayRow.index i with
  | inl j =>
    have e : Ev (‖Z j p‖ ≤ 10 * width p) := .of_forall (Rays.Stripe.Z_width ..)
    have v : ‖(axle s a p.1)⁻¹‖ ≲[faint] N⁻¹ := (RatioAPI.axle_sharp hs a).val p
    change ‖(axle s a p.1)⁻¹ • Z j p‖ ≲[faint] _
    simp only [norm_smul]
    price [e,v,k]
  | inr j =>
    change ‖(wheel s a p.1)⁻¹ • (Pi.single j 1 : V 4)‖ ≲[faint] _
    simp only [norm_smul]
    price [near_wheel hs a hp hu p.1 h]

end

/-! ## Compression commutators at leakage scales -/

section

variable [Kit] [GraphAPI] [Press] [PressAPI] [PressComm]

open scoped Years.TimePrice RM.BudgetPrice

omit [Pace] [Span] [PressComm] in
private theorem muffled_shift {v : Hy Veil} (hv : Veil.Basic v) :
    Shift coarse 1 0 .F .F (muffled v) := by
  have s := (steady_cone (a := 0.45) (d := 0.6) (by norm_num) (by norm_num)
    (by norm_num)).shift.mono_budget (Budget.base_le coarse)
  simpa only [one_mul,zero_add] using! s.mul ((PressAPI.shift hv).mul s)

variable [RatioAPI] [GoodSpan] [ZAPI] [Rays.Stripe] [Timing]
variable [JointAPI] [BaseAPI] [SymbolAPI]

theorem phase {s : SeasonSlot} {a : Slide}
    {J : RayRow → Cloud} {G : Square} {g : Hy (RayRow → RayRow → Grid)}
    (jr : ∀ i, (J i).Rep (Res.J s a i))
    (gr : ∀ i j, (G i j).Rep (g i j))
    (good : Res.Good g)
    (sym : ∀ i j, Ev (senseOp ⊚ g i j = g i j ⊚ senseOp))
    (hs : s ≠ some .medium)
    (v : Hy Veil) (hv : Veil.Basic v) (hp : Veil.Placed v) (_ : Veil.Scalar v) :
    ∃ B : Cloud, B.Rep (muffled v) ∧ Ev (MMaps 1 1 (muffled v)) ∧
        (∀ i j, Weak toll (br B (G i j))) ∧ ∀ i, Weak toll (br B (J i)) := by
  have m := muffled_shift hv
  let B : Cloud := Arrow.of _ _ _ m.ready
  have b : B.Rep (muffled v) := .of_rep _
  refine ⟨B,b,m.l2.maps,?_,?_⟩
  · intro i j
    refine Weak.of_rep ((b.mul' (gr i j)).sub ((gr i j).mul' b)) ?_
    intro x y hx hy
    obtain ⟨_,p,k⟩ := (good.smooth i j).exists_principal_sign (sym i j)
    exact (PressComm.comm_G hv p (k.mono fun e _ _ _ _ _ => not_imp_comm.mp (e _ _ _ _))
      (hy 1) (hx 1)).trans (by unfold toll; price [])
  · intro i
    refine Weak.of_rep ((b.mul' (jr i)).sub ((jr i).mul' b)) ?_
    intro x y hx hy
    exact (PressComm.comm_mom hv hp (coarse_axis hs a i)
      (fun u g p h k => near_axis hs a i (hp u g) (hv.pieces u g) p h k)
      (hy 1) (hx 1)).trans (by unfold toll; price [])

end

end

/-! ## Gram coercivity test -/

abbrev Array2 := RayRow → RayRow → Grid

def gram (r : ℝ) (u : Array2) (i j : RayRow) : Grid :=
  (if i = j then r • (1 : Grid) else 0) + ∑ k, (u k i)† ⊚ u k j

omit [Request] [Design] [Scene] [RoughAPI] in
theorem gram_dag (r : ℝ) (u : Array2) (i j) : (gram r u i j)† = gram r u j i := by
  simp only [gram,MatOp.dag_add,MatOp.dag_sum,MatOp.dag_mul,MatOp.dag_dag]
  by_cases e : i = j
  · rw [ite_eq_left e,ite_eq_left e.symm,MatOp.dag_rsmul,MatOp.dag_one]
  rw [ite_eq_right e,ite_eq_right (Ne.symm e),MatOp.dag_zero]

omit [Request] [Design] [Scene] [RoughAPI] in
private theorem gram_positive (r : ℝ) {u : Array2} (h : ∀ i j, MMaps 1 1 (u i j))
    {x : RayRow → Wave} (hx : ∀ i, Fits 1 (x i)) :
    r * ∑ i, wnorm 1 (x i) ^ 2 ≤
      ∑ i, ∑ j, (pair (x i) (gram r u i j (x j))).re := by
  have e i j : (pair (x i) ((if i=j then r • (1 : Grid) else 0) (x j))).re =
      if i=j then r * wnorm 1 (x i)^2 else 0 := by
    split
    · subst j
      rw [MatOp.smul_ap,MatOp.one_ap,pair_rsmul_right,(hx i).pair_self]
      rw [← Complex.ofReal_mul,Complex.ofReal_re]
    · simp
  have f i j k : pair (x i) (((u k i)† ⊚ u k j) (x j)) =
      pair (u k i (x i)) (u k j (x j)) := by
    have g : MMaps 1 1 (u k i)† := by simpa using (h k i).dag
    rw [g.mul_ap (h k j) (hx j), (h k i).law (hx i)]
    rw [inv_one]
    exact (h k j).maps.ap (hx j)
  simp only [gram,MatOp.add_ap,pair_add_right,Complex.add_re,e,
    MatOp.sum_ap,pair_sum_right,f,Complex.re_sum,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  rw [Finset.mul_sum]
  refine le_add_of_nonneg_right ?_
  simp_rw [show ∀ i, (∑ j, ∑ k, (pair (u k i (x i)) (u k j (x j))).re) =
      ∑ k, (pair (u k i (x i)) (∑ j, u k j (x j))).re by
        intro i
        simp only [pair_sum_right,Complex.re_sum]
        exact Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ => ?_
  have g : Fits 1 (∑ j, u k j (x j)) := .sum fun j _ => (h k j).maps.ap (hx j)
  rw [← Complex.re_sum, ← pair_sum_left,g.pair_self,Complex.ofReal_re]
  exact sq_nonneg _

omit [RoughAPI] in
theorem good_gram {r : Hy ℝ} {u : Hy Array2}
    (unit : r ≐[faint] 1) (p : Ev (0 < r))
    (h : ∀ i j, Ev (MMaps 1 1 (u i j)))
    (sm : ∀ i j, Smooth faint 1 0 (gram r u i j))
    (dp : ∀ i j, Deep (gram r u i j)) :
    Res.Good (gram r u) where
  smooth := sm
  deep := dp
  adj _ _ := .of_forall (gram_dag ..)
  positive := by
    refine ⟨r,unit,p,?_⟩
    have e : Ev (∀ i j, MMaps 1 1 (u i j)) :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h i)
    filter_upwards [e] with _ e
    exact fun _ hx => gram_positive _ e hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Forge
