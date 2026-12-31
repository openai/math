module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Plane

/-!
# Null frame and its estimates

Algebra for diffraction. When both cones are optical we can use
an exact decomposition relative to a generator and the angular
frame. The resulting small perturbation of the angular Laplacian
will see the **metric** wave operator on the source. The identities
will also estimate the difference between the metric and flat
boxes using just one angular derivative on the gradient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open WJ Ultra
open _root_.Filter MeasureTheory _root_.Set
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Mat4 := Mat 4 4
def Qv (z : Z) := N0 z + T
def Pv (z : Z) := N0 z - T

section
variable (z : Z)

lemma qv_eq : Qv z = q z.2.2 := by ext i; cases i using Fin.cases <;> simp [Qv,N_eq,T,q]
lemma pv_eq : Pv z = tx (-1) z.2.2 := by ext i; cases i using Fin.cases <;> simp [Pv,N_eq,T]

lemma eta_q : eta 4 *ᵥ Qv z = Pv z := by
  ext i; cases i using Fin.cases <;> simp [eta,Matrix.mulVec_diagonal,qv_eq,pv_eq,q]
lemma eta_p : eta 4 *ᵥ Pv z = Qv z := by
  ext i; cases i using Fin.cases <;> simp [eta,Matrix.mulVec_diagonal,qv_eq,pv_eq,q]
lemma eta_U (i : Idx) : eta 4 *ᵥ U i z = U i z := by
  ext j; cases j using Fin.cases <;> simp [eta,Matrix.mulVec_diagonal,U_eq]

lemma dot_tx (s t : ℝ) (m n : N) :
    tx s m ⬝ᵥ tx t n = s*t + m ⬝ᵥ n := by rw [dotProduct,Fin.sum_univ_succ]; rfl

lemma qU (i : Idx) : Qv z ⬝ᵥ U i z = 0 := by simp [qv_eq,q,U_eq,dot_tx,turn_dot]
lemma pU (i : Idx) : Pv z ⬝ᵥ U i z = 0 := by simp [pv_eq,U_eq,dot_tx,turn_dot]

variable {z}
lemma qq (hz : round z) : Qv z ⬝ᵥ Qv z = 2 := by rw [qv_eq,q,dot_tx,circle.dot hz]; norm_num
lemma qp (hz : round z) : Qv z ⬝ᵥ Pv z = 0 := by rw [qv_eq,pv_eq,q,dot_tx,circle.dot hz]; norm_num
lemma pp (hz : round z) : Pv z ⬝ᵥ Pv z = 2 := by rw [pv_eq,dot_tx,circle.dot hz]; norm_num

lemma restore (hz : round z) (u : X) :
    u = (T ⬝ᵥ u) • T + (N0 z ⬝ᵥ u) • N0 z + ∑ i, (U i z ⬝ᵥ u) • U i z := by
  ext j
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  conv =>
    rhs
    rw [mul_comm _ (T j),mul_comm _ (N0 z j)]
    arg 2
    arg 2; ext; rw [mul_comm]
  simp only [dotProduct,Finset.mul_sum]
  conv => rhs; arg 2; rw [Finset.sum_comm]
  simp only [← mul_assoc,← Finset.sum_mul,← Finset.sum_add_distrib,← add_mul]
  have e (j k : Fin 4) :
      T j * T k + N0 z j * N0 z k + ∑ i, U i z j * U i z k =
        if j = k then 1 else 0 := by
    cases j using Fin.cases <;> cases k using Fin.cases <;>
      simp [T,N_eq,U_eq,frame3 hz]
    exact (Fin.succ_ne_zero _).symm
  simp [e]

lemma restore_q (hz : round z) (u : X) :
    u = ((Qv z ⬝ᵥ u)/2) • Qv z + ((Pv z ⬝ᵥ u)/2) • Pv z +
      ∑ i, (U i z ⬝ᵥ u) • U i z := by
  refine (restore hz u).trans ?_
  congr 1
  rw [Qv,Pv,add_dotProduct,sub_dotProduct]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end

section
variable (g : Mat4) (z : Z)

def fault (g : Mat4) := g - eta 4
def delta := (Pv z ⬝ᵥ (fault g *ᵥ Qv z))/2
def mass := 1 + delta g z
def tilt (i : Idx) := (U i z ⬝ᵥ (fault g *ᵥ Qv z)) / mass g z
def tip (i : Idx) := U i z ⬝ᵥ (fault g *ᵥ Pv z)
def bend (i j : Idx) := (U i z ⬝ᵥ (fault g *ᵥ U j z)) - tilt g z i * tip g z j

def leadVec := Pv z + ∑ i, tilt g z i • U i z
def tailVec := mass g z • Qv z + ∑ i, tip g z i • U i z

structure Light : Prop where
  round : round z
  sym : g.IsSymm
  q_null : symb g (Qv z) = 0
  p_null : symb g (Pv z) = 0
  ne : mass g z ≠ 0

lemma symb_eq (u : X) : symb g u = u ⬝ᵥ g *ᵥ u := by
  simp only [symb,boxJet,smul_eq_mul,dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {g z}

lemma mv_swap (h : g.IsSymm) (u v : X) : u ⬝ᵥ g *ᵥ v = v ⬝ᵥ g *ᵥ u := by
  rw [Matrix.dotProduct_mulVec,dotProduct_comm,← Matrix.vecMul_transpose,h.eq]

namespace Light
variable (l : Light g z)
include l

lemma qp' : (Pv z ⬝ᵥ g *ᵥ Qv z)/2 = mass g z := by
  rw [mass,delta,fault,Matrix.sub_mulVec,eta_q,dotProduct_sub, pp l.round]
  ring

lemma uq' (i : Idx) : U i z ⬝ᵥ g *ᵥ Qv z = mass g z * tilt g z i := by
  rw [tilt,mul_div_cancel₀ _ l.ne,fault,Matrix.sub_mulVec,eta_q,dotProduct_sub,
    dotProduct_comm _ (Pv z),pU,sub_zero]

omit l in
lemma up' (i : Idx) : U i z ⬝ᵥ g *ᵥ Pv z = tip g z i := by
  rw [tip,fault,Matrix.sub_mulVec,eta_p,dotProduct_sub,
    dotProduct_comm _ (Qv z),qU,sub_zero]

lemma lead : g *ᵥ Qv z = mass g z • leadVec g z := by
  refine (restore_q l.round _).trans ?_
  rw [← symb_eq,l.q_null,l.qp',zero_div,zero_smul,zero_add,leadVec,smul_add,Finset.smul_sum]
  simp only [l.uq',smul_smul]

lemma tail : g *ᵥ Pv z = tailVec g z := by
  refine (restore_q l.round _).trans ?_
  rw [mv_swap l.sym (Qv z),l.qp',← symb_eq,l.p_null,zero_div,zero_smul,add_zero]
  simp only [tailVec,up']

lemma sideways (i : Idx) :
    g *ᵥ U i z =
      ((mass g z * tilt g z i)/2) • Qv z + (tip g z i/2) • Pv z +
      ∑ j, (U j z ⬝ᵥ fault g *ᵥ U i z) • U j z +
      U i z := by
  rw [← sub_eq_iff_eq_add]
  have e : fault g *ᵥ U i z = g *ᵥ U i z - U i z := by rw [fault,Matrix.sub_mulVec,eta_U]
  rw [← e]
  refine (restore_q l.round _).trans ?_
  congr 1
  rw [e,dotProduct_sub,dotProduct_sub,qU,pU,sub_zero,sub_zero,
    mv_swap l.sym (Qv z),mv_swap l.sym (Pv z),l.uq',up']

end Light

variable (H : Mat4)

lemma pair_left (u v : X) :
    pairH u v H = ∑ i, u i * (v ⬝ᵥ H i) := by
  simp only [pairH,dotProduct,Finset.mul_sum,mul_assoc]

set_option backward.isDefEq.respectTransparency.types false in
lemma pair_swap (h : H.IsSymm) (u v : X) : pairH u v H = pairH v u H := by
  rw [pairH,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply i j]; ring

lemma pair_add (u v w : X) :
    pairH (u+v) w H = pairH u w H + pairH v w H := by
  simp [pair_left,add_mul,Finset.sum_add_distrib]

lemma pair_smul (c : ℝ) (u v : X) : pairH (c • u) v H = c * pairH u v H := by
  simp [pair_left,mul_assoc,Finset.mul_sum]
lemma pair_sum (u : Idx → X) (v : X) :
    pairH (∑ i, u i) v H = ∑ i, pairH (u i) v H := by
  simp only [pair_left,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

lemma pair_frame (hz : round z) :
    boxJet g H =
      (pairH (g *ᵥ Qv z) (Qv z) H + pairH (g *ᵥ Pv z) (Pv z) H)/2 +
      ∑ i, pairH (g *ᵥ U i z) (U i z) H := by
  simp only [pair_left,boxJet,smul_eq_mul,Matrix.mulVec]
  conv => rhs; arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change g i ⬝ᵥ H i = _
  conv => lhs; rw [restore_q hz (H i)]
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_sum]
  congr 1
  · simp only [smul_eq_mul]; ring
  · exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul,smul_eq_mul,mul_comm]

variable {H}

lemma expansion (l : Light g z) (h : H.IsSymm) :
    boxJet g H =
      mass g z * pairH (Pv z) (Qv z) H +
      mass g z * (∑ i, tilt g z i * pairH (U i z) (Qv z) H) +
      (∑ i, tip g z i * pairH (U i z) (Pv z) H) +
      (∑ i, ∑ j, (U j z ⬝ᵥ fault g *ᵥ U i z) * pairH (U j z) (U i z) H) +
      (∑ i, pairH (U i z) (U i z) H) := by
  have a (i) := pair_swap H h (Qv z) (U i z)
  have b (i) := pair_swap H h (Pv z) (U i z)
  rw [pair_frame H l.round,l.lead,l.tail]
  simp only [leadVec,tailVec,l.sideways,pair_add,pair_sum,pair_smul,
    pair_swap H h (Qv z) (Pv z),a,b,Finset.sum_add_distrib]
  simp only [div_mul_eq_mul_div,mul_assoc,← Finset.sum_div,← Finset.mul_sum]
  ring

lemma pairing (l : Light g z) (h : H.IsSymm) :
    boxJet g H = pairH (leadVec g z) (tailVec g z) H +
      (∑ i, ∑ j, bend g z j i * pairH (U j z) (U i z) H) +
      (∑ i, pairH (U i z) (U i z) H) := by
  rw [expansion l h,pair_swap H h (leadVec g z),tailVec]
  simp only [pair_add,pair_smul,pair_sum]
  have e (u) := pair_swap H h u (leadVec g z)
  simp only [e]
  have b (i) := pair_swap H h (Pv z) (U i z)
  simp only [leadVec,pair_add,pair_sum,pair_smul,b,bend]
  have a (c t p : ℝ) : c*t*p = t*(c*p) := by ring
  simp only [sub_mul,a (tilt g z _) (tip g z _),mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum]
  abel

lemma eta_frame (hz : round z) (h : H.IsSymm) :
    boxJet (eta 4) H = pairH (Pv z) (Qv z) H +
      ∑ i, pairH (U i z) (U i z) H := by
  rw [pair_frame H hz,eta_q,eta_p,pair_swap H h (Qv z)]
  simp [eta_U]

end

/-! ## Capturing terms of short sums in bounds -/

lemma sum_rep {ι : Type} [Fintype ι] [Nonempty ι] (f : Hy (ι → ℝ)) :
    ∃ i, (∑ j, f j) ≲ f i := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Classical.ofNonempty, ?_⟩
    simp only [Finset.sum_empty]
    ugrow []
  | insert i _ e ih =>
    obtain ⟨j,h⟩ := ih
    simp only [Finset.sum_insert e]
    by_cases k : f i ≲ f j
    · exact ⟨j,by ugrow [k,h]⟩
    · exact ⟨i,by ugrow [k,h]⟩

lemma pick_aux {ι : Type} [Fintype ι] [Nonempty ι] (f : Hy (ι → ℝ))
    {q : Prop} (k : ∀ i, ((∑ j, f j) ≲ f i) → q) : q := (sum_rep f).elim k

meta section
open Lean Elab Tactic Meta

-- First sums below a UIdx binder. Upon adjourning term, add nested sums from term.

partial def sumsUnder (x : Expr) (e : Expr) : MetaM (List Expr) := do
  let e := e.headBeta
  if e.isAppOfArity ``Finset.sum 5 then
    let f := e.appArg!
    return [← mkLambdaFVars #[x] f]
  if e.isApp then return (← sumsUnder x e.appFn!) ++ (← sumsUnder x e.appArg!)
  return []

partial def sumsIn (t : Expr) : MetaM (List Expr) := do
  let t := t.headBeta.consumeMData
  if t.isLambda && t.bindingDomain!.isConstOf ``UIdx then
    return ← withLocalDecl `x .instImplicit t.bindingDomain! fun x =>
      sumsUnder x (t.bindingBody!.instantiate1 x)
  if t.isApp then return (← sumsIn t.appFn!) ++ (← sumsIn t.appArg!)
  return []

partial def pickLoop (goal : MVarId) (terms : List Expr)
    (names : List Ident) : MetaM MVarId := do
  match names with
  | [] => return goal
  | [_] => throwError "need pairs of names"
  | i :: h :: ns =>
    let f :: rest := terms | throwError "no more sums"
    let [g] ← goal.withContext do goal.apply (← mkAppM ``pick_aux #[f])
      | throwError "side goals"
    let (a,g) ← g.intro i.getId
    let (_,g) ← g.intro h.getId
    let more ← g.withContext do
      withLocalDecl `x .instImplicit (mkConst ``UIdx) fun x =>
        sumsUnder x (mkApp2 f x (mkFVar a))
    pickLoop g (more ++ rest) ns

/-- For real finite sums in an ultra expression (target or named
hypothesis), capture a single term controlling each sum. Can get
as many pairs of names as sums in left-to-right order. -/
scoped syntax "pick_terms" (" in " ident)? " with" (ppSpace colGt ident)+ : tactic
elab_rules : tactic
  | `(tactic| pick_terms $[in $h]? with $ns*) => do
    let g ← getMainGoal
    g.withContext do
      let t ← match h with
        | some h => do inferType (← elabTerm h none)
        | none => g.getType
      replaceMainGoal [← pickLoop g (← sumsIn (← instantiateMVars t)) ns.toList]

end

/-! ## Order bounds -/

variable {b : Budget} {A B C : Hy ℝ}
variable {ι : Type} [Fintype ι]

section
omit [NormedSpace ℝ E]
variable {f : Hy (ι → E)}

lemma coord (f : Hy (ι → E)) (i : ι) : ‖f i‖ ≲ ‖f‖ := by
  have e : Ev (‖f i‖ ≤ ‖f‖) := .of_forall (norm_le_pi_norm ..)
  ugrow [e]

lemma rat (f : Hy (ι → ℝ)) (i : ι) : f i ≲ ‖f‖ := by ugrow [coord f i]

lemma cost_sum {f : Hy (ι → ℝ)} (h : ∀ i, A * f i ≲[b] B) :
    A * (∑ i, f i) ≲[b] B := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty,Finset.sum_empty]; ugrow []
  · pick_terms with i p
    ugrow [p,h i]

lemma cost_pi (h : ∀ i, A * ‖f i‖ ≲[b] B) :
    A * ‖f‖ ≲[b] B := by
  have e : Ev (‖f‖ ≤ ∑ i, ‖f i‖) :=
    .of_forall ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
      fun i => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  ugrow [cost_sum h,e]

lemma pay_pi (h : ∀ i, ‖f i‖ ≲[b] A) : ‖f‖ ≲[b] A := by
  simpa using cost_pi (A := 1) (B := A) (f := f) fun i => by ugrow [h i]

lemma cost_dot (x y : Hy (ι → ℝ)) : x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  have s : 1 * (x ⬝ᵥ y) ≲[Budget.base] ‖x‖ * ‖y‖ :=
    cost_sum fun i => by ugrow [rat x i,rat y i]
  ugrow [s]

lemma cost_mv (g : Hy Mat4) (x : Hy X) : ‖g *ᵥ x‖ ≲ ‖g‖ * ‖x‖ := by
  have s : ‖g *ᵥ x‖ ≲[Budget.base] ‖g‖ * ‖x‖ := by
    refine pay_pi fun i => ?_
    change ‖(g i) ⬝ᵥ x‖ ≲[_] _
    have e : ‖g i‖ ≲ ‖g‖ := coord g i
    ugrow [cost_dot (g i) x,e]
  ugrow [s]

lemma cost_cl (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℝ E]
    (L : Hy (E →L[ℝ] F)) (x : Hy E) : ‖L x‖ ≲ ‖L‖ * ‖x‖ := by
  have e : Ev (‖L x‖ ≤ ‖L‖ * ‖x‖) := .of_forall (L.le_opNorm _)
  ugrow [e]

lemma cost_add (x y : Hy E) : ‖x+y‖ ≲ ‖x‖+‖y‖ := by
  have e : Ev (‖x+y‖ ≤ ‖x‖+‖y‖) := .of_forall (norm_add_le ..)
  ugrow [e]
end

variable {z : Hy Z}

lemma sj_dot {x y : Hy (E → ι → ℝ)} {p : Hy E}
    (hx : SmoothJetAt b A x p) (hy : SmoothJetAt b B y p) :
    SmoothJetAt b (A*B) (fun w => x w ⬝ᵥ y w) p :=
  JAt.sum fun i _ => (hx.apply i).mul (hy.apply i)

lemma sj_mv {m : Hy (E → Mat4)} {x : Hy (E → X)} {p : Hy E}
    (hm : SmoothJetAt b A m p) (hx : SmoothJetAt b B x p) :
    SmoothJetAt b (A*B) (fun w => m w *ᵥ x w) p :=
  JAt.pi fun i => sj_dot (JAt.apply hm i) hx

structure Setup (b : Budget) (a : Hy ℝ) (w : Hy (E → Z)) (m : Hy (E → Mat4)) (p : Hy E) : Prop where
  sj : SmoothJetAt b 1 (fun x => (w x).2.2) p
  error : SmoothJetAt b a (fun x => fault (m x)) p

namespace Setup
variable {p : Hy E} {w : Hy (E → Z)} {m : Hy (E → Mat4)}
    (s : Setup b A w m p)
include s

lemma N : SmoothJetAt b 1 (fun x => N0 (w x)) p :=
  (JAt.zero.prodMk s.sj).map cat
lemma angular (i : Idx) : SmoothJetAt b 1 (fun x => U i (w x)) p :=
  (JAt.zero.prodMk (s.sj.map (turn i))).map cat
lemma Q : SmoothJetAt b 1 (fun x => Qv (w x)) p :=
  s.N.add (JAt.const (by ugrow []))
lemma P : SmoothJetAt b 1 (fun x => Pv (w x)) p :=
  s.N.sub (JAt.const (by ugrow []))

lemma loss : SmoothJetAt b A (fun x => delta (m x) (w x)) p := by
  unfold delta
  simp only [div_eq_mul_inv]
  exact ((sj_dot s.P (sj_mv s.error s.Q)).mul (JAt.const (A := 1) (by ugrow []))).mono
    (by ugrow [])

lemma safe (h : A ≺[b] 1) : mass (m p) (w p) ≐ 1 := by
  have k : delta (m p) (w p) ≺[b] 1 := by ugrow [s.loss.val,h]
  unfold mass
  ugrow [k]

end Setup

structure Oriented (b : Budget) (a : Hy ℝ) (w : Hy (E → Z)) (m : Hy (E → Mat4)) (p : Hy E) : Prop
    extends Setup b a w m p where
  size : a ≲[b] 1
  rate : mass (m p) (w p) ≐ 1

namespace Oriented
variable {p : Hy E} {w : Hy (E → Z)} {m : Hy (E → Mat4)}
    (s : Oriented b A w m p)
include s

lemma density : SmoothJetAt b 1 (fun x => mass (m x) (w x)) p :=
  (JAt.const (by ugrow [])).add (s.loss.mono s.size)
lemma lean (i : Idx) : SmoothJetAt b A (fun x => tilt (m x) (w x) i) p :=
  ((sj_dot (s.angular i) (sj_mv s.error s.Q)).div s.density
    (by ugrow [s.rate]) (by ugrow [s.rate])).mono (by ugrow [])

lemma incline (i : Idx) : SmoothJetAt b A (fun x => tip (m x) (w x) i) p :=
  (sj_dot (s.angular i) (sj_mv s.error s.P)).mono (by ugrow [])

lemma rule (i j : Idx) : SmoothJetAt b A (fun x => bend (m x) (w x) i j) p :=
  ((sj_dot (s.angular i) (sj_mv s.error (s.angular j))).mono (by ugrow [])).sub
    (((s.lean i).mul (s.incline j)).mono (by ugrow [s.size]))

lemma first : SmoothJetAt b 1 (fun x => leadVec (m x) (w x)) p :=
  s.P.add (JAt.sum fun i _ =>
    ((s.lean i).smul (s.angular i)).mono (by ugrow [s.size]))

lemma last : SmoothJetAt b 1 (fun x => tailVec (m x) (w x)) p :=
  ((s.density.smul s.Q).mono (by ugrow [])).add (JAt.sum fun i _ =>
    ((s.incline i).smul (s.angular i)).mono (by ugrow [s.size]))

end Oriented

lemma direction_cost (hz : Ev (round z)) : ‖z.2.2‖ ≲ 1 := by
  have e : Ev (‖z.2.2‖ ≤ 1) := hz.mono fun h => (norm_le_rad _).trans_eq h
  ugrow [e]

lemma plain_setup {g : Hy Mat4} (hz : Ev (round z)) (cost : ‖fault g‖ ≲[b] A) :
    Setup b A (fun _ => z) (fun _ => g) (0 : Hy ℝ) :=
  ⟨JAt.const (b.of_bound (direction_cost hz)),JAt.const cost⟩

lemma simple_setup (hz : Ev (round z)) :
    Setup Budget.base 1 (fun _ => z) (fun _ => 0) (0 : Hy ℝ) :=
  plain_setup hz (by ugrow [])

lemma N_cost (hz : Ev (round z)) : ‖N0 z‖ ≲ 1 := by
  ugrow [(simple_setup hz).N.val]
lemma U_cost (hz : Ev (round z)) (i : Idx) : ‖U i z‖ ≲ 1 := by
  ugrow [((simple_setup hz).angular i).val]
lemma Q_cost (hz : Ev (round z)) : ‖Qv z‖ ≲ 1 := by ugrow [(simple_setup hz).Q.val]
lemma P_cost (hz : Ev (round z)) : ‖Pv z‖ ≲ 1 := by ugrow [(simple_setup hz).P.val]
lemma Uo_cost (hz : Ev (round z)) (i j : Idx) : ‖U i (vo j z)‖ ≲ 1 := by
  have n := cost_cl _ (turn j) z.2.2
  let L : N →L[ℝ] X := cat.comp (.prod 0 (turn i))
  change ‖L (turn j z.2.2)‖ ≲ 1
  ugrow [n,cost_cl _ L (turn j z.2.2),direction_cost hz]

structure Frame (b : Budget) (A : Hy ℝ) (g : Hy Mat4) (z : Hy Z) : Prop where
  light : Ev (Light g z)
  rate : mass g z ≐ 1
  cost : ‖fault g‖ ≲[b] A
  size : A ≲[b] 1

namespace Frame
variable {g : Hy Mat4} (s : Frame b A g z)
include s

lemma round : Ev (round z) := s.light.mono fun h => h.round
lemma oriented : Oriented b A (fun _ => z) (fun _ => g) (0 : Hy ℝ) :=
  ⟨plain_setup s.round s.cost,s.size,s.rate⟩
lemma lean (i : Idx) : tilt g z i ≲[b] A := by ugrow [(s.oriented.lean i).val]
lemma incline (i : Idx) : tip g z i ≲[b] A := by ugrow [(s.oriented.incline i).val]

variable {H : Hy Mat4}

lemma fill {u : Hy X} (t : u 0 ≲[b] B)
    (angular : ∀ i, U i z ⬝ᵥ u ≲[b] B)
    (d : leadVec g z ⬝ᵥ u ≲[b] B) :
    ‖u‖ ≲[b] B := by
  have tt : Ev (T ⬝ᵥ u = u 0) := .of_forall (by simp [T_eq])
  have n : N0 z ⬝ᵥ u ≲[b] B := by
    have e : Ev (leadVec g z ⬝ᵥ u =
        N0 z ⬝ᵥ u - T ⬝ᵥ u + ∑ i, tilt g z i * (U i z ⬝ᵥ u)) :=
      .of_forall (by simp [leadVec,Pv,add_dotProduct,sub_dotProduct,sum_dotProduct,smul_dotProduct])
    pick_terms in e with i a
    ugrow [e,d,t,tt,a,s.lean i,s.size,angular i]
  refine pay_pi fun k => ?_
  have e : Ev (u k = (T ⬝ᵥ u) * T k + (N0 z ⬝ᵥ u) * N0 z k +
      ∑ i, (U i z ⬝ᵥ u) * U i z k) :=
    s.round.mono fun hz => by simpa using congrFun (restore hz u) k
  pick_terms in e with i a
  ugrow [e,a,t,tt,n,angular i,rat (N0 z) k,rat (U i z) k,N_cost s.round,U_cost s.round i]

omit s in
lemma pm (u v : X) (H : Mat4) : pairH u v H = u ⬝ᵥ H *ᵥ v := by
  rw [pair_left]
  exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm v (H i)]; rfl

lemma fill_two (h : Ev H.IsSymm) (d : ‖H *ᵥ leadVec g z‖ ≲[b] B)
    (ang : ∀ i j, pairH (U i z) (U j z) H ≲[b] B)
    (t : H 0 0 ≲[b] C)
    (mix : ∀ i, pairH (U i z) T H ≲[b] C) (k : B ≲[b] C) :
    (‖H‖ ≲[b] C) ∧ boxJet g H ≲[b] B := by
  have small (u : Hy X) (cost : ‖u‖ ≲[b] 1) :
      leadVec g z ⬝ᵥ H *ᵥ u ≲[b] B := by
    have e : Ev (leadVec g z ⬝ᵥ H *ᵥ u = u ⬝ᵥ H *ᵥ leadVec g z) :=
      h.mono fun h => mv_swap h ..
    ugrow [e,d,cost,cost_dot u (H *ᵥ leadVec g z)]
  constructor
  · have a (i) : ‖H *ᵥ U i z‖ ≲[b] C := by
      refine s.fill ?_ (fun j => ?_) ((small _ (b.of_bound (U_cost s.round i))).trans k)
      · have e : Ev ((H *ᵥ U i z) 0 = pairH (U i z) T H) :=
          h.mono fun h => by rw [pair_swap _ h,pm,T_eq]; simp
        ugrow [e,mix i]
      · simpa only [pm] using (ang j i).trans k
    have row (i) (t : H i 0 ≲[b] C) : ‖H i‖ ≲[b] C := by
      have e (u : Hy X) : Ev (u ⬝ᵥ H i = (H *ᵥ u) i) := .of_forall (dotProduct_comm ..)
      exact s.fill t (fun j => by ugrow [e (U j z),rat (H *ᵥ U j z) i,a j])
        (by ugrow [e (leadVec g z),rat (H *ᵥ leadVec g z) i,d,k])
    suffices ((fun [UIdx] => ‖show Fin 4 → X from H‖) ≲[b] C) from this
    refine pay_pi fun i => row i ?_
    have e : Ev (H i 0 = H 0 i) := h.mono fun h => h.apply _ _
    ugrow [e,rat (H 0) i,row 0 t]
  · have e := (s.light.and h).mono fun l => pairing l.1 l.2
    have a : pairH (leadVec g z) (tailVec g z) H ≲[b] B := by
      simp only [pm]
      exact small _ s.oriented.last.val
    pick_terms in e with i x j y k w
    ugrow [e,a,x,y,w,(s.oriented.rule j i).val,s.size,ang j i,ang k k]

end Frame

/-! ## Zoom estimates on cylinder -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma evdf {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((h.of_le (show 1 ≤ ∞ from by decide)).eventually (by decide)).mono fun _ h =>
    h.differentiableAt one_ne_zero

lemma sj_variation {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (E → F)} {g : Hy (F → G)} {x : Hy E}
    (hf : SmoothJetAt b B f x) (hg : SmoothJetAt b A g (f x)) (le : B ≲[b] 1) :
    SmoothJetAt b (A*B) (fun y => g (f y) - g (f x)) x := by
  have d : SmoothJetAt b (A*B)
      (fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y)) x :=
    ((hf.mono le).comp_left hg.fderiv).bilinear (ContinuousLinearMap.compL ..) hf.fderiv
  refine ⟨fun k => ((d.jet k).of_hasFDerivAt ?_ ?_).of_le (.of_forall (Nat.le_succ _)), ?_⟩
  · simp only [sub_self,norm_zero]
    ugrow []
  · filter_upwards [hf.sm_if trivial,hg.sm_if trivial] with i hf hg
    filter_upwards [evdf hf,hf.continuousAt.tendsto.eventually (evdf hg)] with y a c
    exact (c.hasFDerivAt.comp y a.hasFDerivAt).sub_const _
  · intro _
    filter_upwards [hf.sm_if trivial,hg.sm_if trivial] with i hf hg using
      (hg.comp _ hf).sub contDiffAt_const

def stretch (r t n : ℝ) : Z →L[ℝ] Z :=
  (r • ContinuousLinearMap.fst ..).prod
    (((t • ContinuousLinearMap.fst ..).prod (n • ContinuousLinearMap.snd ..)).comp
      (ContinuousLinearMap.snd ..))

def zoomZ (r t n : ℝ) (z w : Z) := z + stretch r t n w

lemma stretch_eq (r t n : ℝ) (w : Z) :
    stretch r t n w = (r*w.1,t*w.2.1,n • w.2.2) := rfl

@[simp] lemma zoomZ_zero (r t n : ℝ) (z : Z) : zoomZ r t n z 0 = z := by simp [zoomZ]

abbrev Lens (b : Budget) (r t n : Hy ℝ) (z : Hy Z) (A : Hy ℝ) (f : Hy (Z → E)) :=
  SmoothJetAt b A (fun w => f (zoomZ r t n z w)) 0

abbrev Open (r t n : Hy ℝ) := Ev (r ≠ 0 ∧ t ≠ 0 ∧ n ≠ 0)

variable {r t n r' t' n' : Hy ℝ}

namespace Lens
variable {f : Hy (Z → E)}

lemma value (h : Lens b r t n z A f) : ‖f z‖ ≲[b] A := by
  simpa only [zoomZ_zero] using h.val

lemma stretch_cancel {r t n : ℝ} (o : r ≠ 0 ∧ t ≠ 0 ∧ n ≠ 0) (w : Z) :
    stretch r t n (stretch r⁻¹ t⁻¹ n⁻¹ w) = w := by
  simp [stretch_eq,o]

lemma unzoom {r t n : ℝ} (o : r ≠ 0 ∧ t ≠ 0 ∧ n ≠ 0) (z w : Z) :
    zoomZ r t n z (stretch r⁻¹ t⁻¹ n⁻¹ (w-z)) = w := by simp [zoomZ,stretch_cancel o]

lemma via (h : Lens b r t n z A f) (o : Open r t n)
    {x : Hy F} {w : Hy (F → Z)} (e : Ev (w x = z))
    (hr : SmoothJetAt b r (fun y => (w y).1 - z.1) x)
    (ht : SmoothJetAt b t (fun y => (w y).2.1 - z.2.1) x)
    (hn : SmoothJetAt b n (fun y => (w y).2.2 - z.2.2) x) :
    SmoothJetAt b A (fun y => f (w y)) x := by
  have a : SmoothJetAt b 1 (fun y => stretch r⁻¹ t⁻¹ n⁻¹ (w y-z)) x := by
    simp only [stretch_eq,Prod.fst_sub,Prod.snd_sub]
    exact (((JAt.const (A := r⁻¹) (by ugrow [])).mul hr).mono (by ugrow [])).prodMk
      ((((JAt.const (A := t⁻¹) (by ugrow [])).mul ht).mono (by ugrow [])).prodMk
        (((JAt.const (A := n⁻¹) (by ugrow [])).smul hn).mono (by ugrow [])))
  refine (a.comp_left (h.congr_point (e.mono fun e => by simp [e]))).congr ?_
  exact o.mono fun o => .of_forall fun _ => by simp only [unzoom o]

lemma sm (h : Lens b r t n z A f) (o : Open r t n) : Ev (sm f z) := by
  filter_upwards [h.sm_if trivial,o] with i h o
  have e : f = (fun w => f (zoomZ r t n z w)) ∘ (fun w => stretch r⁻¹ t⁻¹ n⁻¹ (w-z)) :=
    funext fun w => by simp only [Function.comp_apply,unzoom o]
  rw [e]
  refine ContDiffAt.comp _ ?_ (by fun_prop)
  simpa using! h
lemma deriv (h : Lens b r t n z A f) (o : Open r t n)
    {v : Hy (Z → Z)}
    (k : Lens b r t n z B (fun w => stretch r⁻¹ t⁻¹ n⁻¹ (v w))) :
    Lens b r t n z (A*B) (dz v f) := by
  refine (h.fderiv.clm_apply k).congr ?_
  filter_upwards [o,h.sm o] with i o a
  have l (w) : HasFDerivAt (zoomZ r t n z) (stretch r t n) w :=
    (stretch r t n).hasFDerivAt.const_add z
  have t0 := (l 0).continuousAt.tendsto
  rw [zoomZ_zero] at t0
  filter_upwards [t0.eventually (evdf a)] with w d
  rw [fderiv_fun_comp _ d (l w).differentiableAt,(l w).fderiv,
    ContinuousLinearMap.comp_apply,stretch_cancel o]
  rfl

lemma dr (h : Lens b r t n z A f) (o : Open r t n) :
    Lens b r t n z (A/r) (Dr f) := by
  simp only [div_eq_mul_inv]
  apply h.deriv o
  unfold Lens vr
  simp only [stretch_eq,mul_one,mul_zero,smul_zero]
  exact (JAt.const (by ugrow [])).prodMk (JAt.zero.prodMk JAt.zero)
lemma dt (h : Lens b r t n z A f) (o : Open r t n) :
    Lens b r t n z (A/t) (Dt f) := by
  simp only [div_eq_mul_inv]
  apply h.deriv o
  unfold Lens vt
  simp only [stretch_eq,mul_one,mul_zero,smul_zero]
  exact JAt.zero.prodMk ((JAt.const (by ugrow [])).prodMk JAt.zero)

lemma r_coord : Lens b r t n z r (fun w => w.1 - z.1) := by
  unfold Lens zoomZ
  simp only [stretch_eq,Prod.fst_add,add_sub_cancel_left]
  exact ((JAt.const (A := r) (by ugrow [])).mul
    (JAt.id (by ugrow [])).fst).mono (by ugrow [])
lemma t_coord : Lens b r t n z t (fun w => w.2.1 - z.2.1) := by
  unfold Lens zoomZ
  simp only [stretch_eq,Prod.fst_add,Prod.snd_add,add_sub_cancel_left]
  exact ((JAt.const (A := t) (by ugrow [])).mul
    (JAt.id (by ugrow [])).snd.fst).mono (by ugrow [])
lemma n_coord : Lens b r t n z n (fun w => w.2.2 - z.2.2) := by
  unfold Lens zoomZ
  simp only [stretch_eq,Prod.snd_add,add_sub_cancel_left]
  exact ((JAt.const (A := n) (by ugrow [])).smul
    (JAt.id (by ugrow [])).snd.snd).mono (by ugrow [])

lemma shrink (h : Lens b r t n z A f) (o : Open r t n)
    (hr : r' ≲[b] r) (ht : t' ≲[b] t) (hn : n' ≲[b] n) :
    Lens b r' t' n' z A f :=
  h.via o (.of_forall (zoomZ_zero ..)) (r_coord.mono hr) (t_coord.mono ht) (n_coord.mono hn)

lemma rad (hz : z.1 ≲[b] A) (hr : r ≲[b] A) :
    Lens b r t n z A Prod.fst := by
  simpa only [sub_add_cancel] using ((r_coord (t := t) (n := n) (z := z)).mono hr).add
    (JAt.const (c := z.1) (by ugrow [hz]))

lemma normal (hz : Ev (round z)) (hn : n ≲[b] 1) :
    Lens b r t n z 1 (fun w => w.2.2) := by
  simpa only [sub_add_cancel] using
    ((n_coord (r := r) (t := t) (z := z)).mono hn).add
      (JAt.const (b.of_bound (direction_cost hz)))

lemma angular (h : Lens b r t n z A f) (o : Open r t n)
    (hz : Ev (round z)) (hn : n ≲[b] 1) (i : Idx) :
    Lens b r t n z (A/n) (O i f) := by
  simp only [div_eq_mul_inv]
  apply h.deriv o
  unfold Lens vo
  simp only [stretch_eq,mul_zero]
  exact JAt.zero.prodMk (JAt.zero.prodMk
    (((JAt.const (A := n⁻¹) (by ugrow [])).smul ((normal hz hn).map (turn i))).mono (by ugrow [])))

lemma tau_shift (hr : r ≲[b] A) (ht : t ≲[b] A) :
    Lens b r t n z A (fun w => tau w - tau z) :=
  (((t_coord (r := r) (n := n) (z := z)).mono ht).add
    ((r_coord (t := t) (n := n) (z := z)).mono hr)).congr
      (.of_forall (.of_forall fun _ => add_sub_add_comm _ _ _ _))

lemma pull {u : Hy (X → E)} (hz : Ev (round z)) (hn : n ≲[b] 1)
    (h : Magnify b t' r' (ray z) A u) (t0 : Ev (t' ≠ 0)) (r0 : Ev (r' ≠ 0))
    (ht : t ≲[b] t') (hr : r ≲[b] r') (hx : z.1*n ≲[b] r') :
    Lens b r t n z A (u ∘ ray) := by
  unfold Lens
  simp only [Function.comp_apply]
  refine h.via t0 r0 (.of_forall (by simp)) (t_coord.mono ht) ?_
  have a := r_coord (b := b) (r := r) (t := t) (n := n) (z := z)
  have c := n_coord (b := b) (r := r) (t := t) (n := n) (z := z)
  refine (((a.smul (normal (r := r) (t := t) hz hn)).mono (by ugrow [hr])).add
    (((JAt.const (c := z.1) (A := z.1) (by ugrow [])).smul c).mono hx)).congr ?_
  exact .of_forall (.of_forall fun _ => by simp [ray,sub_smul,smul_sub])

end Lens

/-! ## Both branches of the radial inverse -/

def eye (σ : Bool) (x : X) : Z :=
  (sign σ * radius x,x 0,sign σ • dir (sp x))

def branch (z : Z) : Bool := decide (0 < z.1)

def home (z : Z) := eye (branch z)

lemma sign_abs (σ : Bool) : |sign σ| = 1 := by cases σ <;> simp [sign]

section
variable {x : X} {z : Z}

lemma branch_eye (hx : 0 < radius x) (σ : Bool) : branch (eye σ x) = σ := by
  cases σ <;> simp [branch,eye,sign,hx,hx.le]

lemma eye_round (hx : 0 < radius x) (σ : Bool) : round (eye σ x) := by
  simp [round,roundY,circle,eye,rad_smul,sign_abs,rad_dir (radius_pos.mp hx)]

lemma eye_cd (hx : 0 < radius x) (σ : Bool) : ContDiffAt ℝ ∞ (eye σ) x :=
  (contDiffAt_const.mul (cd_radius hx)).prodMk ((by fun_prop :
    ContDiffAt ℝ ∞ (fun x : X => x 0) x).prodMk (contDiffAt_const.fun_smul
     ((contDiffAt_dir (radius_pos.mp hx)).comp _ cd_sp.contDiffAt)))

lemma eye_tau (x : X) (σ : Bool) : tau (eye σ x) = cone σ x := rfl

lemma eye_mirror (x : X) (σ : Bool) : mirror (eye σ x) = eye (!σ) x := by
  cases σ <;> simp [eye,mirror,sign]

lemma ray_eye (hx : 0 < radius x) (σ : Bool) : ray (eye σ x) = x := by
  change 0 < rad (sp x) at hx
  cases σ <;> simp [eye,ray,sign,dir,radius,hx.ne']

lemma eye_grad (hx : 0 < radius x) (σ : Bool) :
    grad (cone σ) x = Qv (eye σ x) := by rw [grad_cone hx,qv_eq]; rfl

lemma eye_ne (hx : 0 < radius x) (σ : Bool) : (eye σ x).1 ≠ 0 :=
  mul_ne_zero (by cases σ <;> simp [sign]) hx.ne'

lemma ray_pos (hz : round z) (hne : z.1 ≠ 0) : 0 < radius (ray z) := by
  rw [radius_ray hz]; exact abs_pos.mpr hne

lemma branch_near (hne : z.1 ≠ 0) : ∀ᶠ w in 𝓝 z, branch w = branch z ∧ w.1 ≠ 0 := by
  rcases hne.lt_or_gt with h|h
  · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with w e
    simp [branch,h.not_gt,e.not_gt,e.ne]
  · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with w e
    simp [branch,h,e,e.ne']

lemma eye_ray (hz : round z) (hne : z.1 ≠ 0) : eye (branch z) (ray z) = z := by
  have e : dir (sp (ray z)) = |z.1|⁻¹ • z.1 • z.2.2 := by
    rw [dir,show rad (sp (ray z)) = _ from radius_ray hz]
    rfl
  rw [eye,e,radius_ray hz]
  change (sign (branch z)*_, z.2.1, _) = _
  rcases hne.lt_or_gt with h|h
  · simp [abs_of_neg h,branch,sign,h.not_gt,hne]
  · simp [abs_of_pos h,branch,sign,h,hne]

end

variable {x : Hy X}

lemma mag_rad_variation {f : Hy (N → E)}
    (hne : Ev (r' ≠ 0)) (hr : r ≲[b] r')
    (h : Magnify b t' r' x A (fun y => f (sp y))) (t : Hy ℝ) :
    Magnify b t r x (A*(r/r')) (fun y => f (sp y) - f (sp x)) := by
  have m : SmoothJetAt b (r/r') (fun u : X => (r/r') • u) 0 :=
    ((JAt.const (A := r/r') (by ugrow [])).smul (JAt.id (by ugrow []))).mono (by ugrow [])
  refine (sj_variation m (h.congr_point (.of_forall (by simp))) (by ugrow [hr])).congr ?_
  filter_upwards [hne] with i hne
  refine .of_forall fun u => ?_
  simp only [smul_zero,zoom_zero,sp_zoom]
  rw [show sp ((r/r') • u) = (r/r') • sp u from rfl,smul_smul,mul_div_cancel₀ _ hne]

lemma mag_radius_var (t : Hy ℝ) (hx : Ev (0 < radius x)) (hr : r ≲[b] radius x) :
    Magnify b t r x r (fun y => radius y - radius x) :=
  (mag_rad_variation (f := SmoothBranching.rad) (by ugrow [hx]) hr
    (mag_radius t hx (by ugrow [])) t).mono (by ugrow [])

lemma mag_dir_var (t : Hy ℝ) (hx : Ev (0 < radius x)) (hr : r ≲[b] radius x) :
    Magnify b t r x (r / radius x) (fun y => dir (sp y) - dir (sp x)) :=
  (mag_rad_variation (by ugrow [hx]) hr
    (mag_dir t hx (by ugrow [])) t).mono (by ugrow [])

lemma Lens.exit {f : Hy (Z → E)} {σ : Hy Bool}
    (hx : Ev (0 < radius x))
    (h : Lens b r t n (eye σ x) A f) (o : Open r t n)
    (le : r' ≲[b] radius x)
    (hr : r' ≲[b] r) (ht : t' ≲[b] t) (hn : r'/radius x ≲[b] n) :
    Magnify b t' r' x A (f ∘ eye σ) := by
  unfold Magnify
  simp only [Function.comp_apply]
  have s : SmoothJetAt b 1 (fun (_ : X) => sign σ) 0 :=
    JAt.const (by simp only [Real.norm_eq_abs,sign_abs]; ugrow [])
  refine h.via o (.of_forall (by simp)) ?_
    (((Magnify.time t' r' x).mono_budget b.base_le).mono ht) ?_
  · simpa only [mul_sub] using! (s.mul (mag_radius_var t' hx le)).mono (by ugrow [hr])
  · simpa only [smul_sub] using! (s.smul (mag_dir_var t' hx le)).mono (by ugrow [hn])

/-! ## Perturbed generator and angular Laplacian -/

abbrev Cloth := Z → Mat4

section
variable (g : Cloth)

def drift (i : Idx) (z : Z) := tilt (g z) z i / z.1
def checkered (i j : Idx) (z : Z) := bend (g z) z i j
def helm (z : Z) := leadVec (g z) z
def stern (z : Z) := tailVec (g z) z
def wind (z : Z) := vr z - vt z + ∑ i, drift g i z • vo i z
abbrev D := dz (E := E) (wind g)
def dap (f : Z → ℝ) (z : Z) :=
  lap f z + ∑ i, ∑ j, checkered g j i z * O j (O i f) z

lemma D_eq (f : Z → E) (z : Z) :
    D g f z = Dr f z - Dt f z + ∑ i, drift g i z • O i f z := by
  simp [D,Dr,Dt,O,dz,wind,map_sum]

lemma D_run (f : Z → ℝ) : run (drift g) f = D g f := by
  ext; exact (D_eq g f _).symm

lemma D_ray {z : Z} (hne : z.1 ≠ 0) : D g ray z = helm g z := by
  simp [D_eq,dr_ray,dt_ray,o_ray,drift,smul_smul,hne,helm,leadVec,Pv]

lemma D_pull {z : Z} {f : X → ℝ} (hne : z.1 ≠ 0) (hf : ContDiffAt ℝ ∞ f (ray z)) :
    D g (f ∘ ray) z = helm g z ⬝ᵥ grad f (ray z) := by
  refine (dz_pull hf).trans ?_
  change fderiv ℝ f _ (D g ray z) = _
  rw [D_ray g hne,fdx]; rfl

lemma wind_eq (z : Z) :
    wind g z = (1,-1,∑ i, drift g i z • turn i z.2.2) := by
  unfold wind
  simp [Prod.ext_iff,vr,vt,vo,Prod.fst_sum,Prod.snd_sum]

lemma windy (z : Z) : Tangent (wind g) z := by
  simp [Tangent,wind_eq,dotProduct_sum,dotProduct_smul,turn_dot]

structure Tidy : Prop where
  drift (i : Idx) : Sm (Drum.drift g i)
  check (i j : Idx) : Sm (checkered g i j)
  helm : Sm (Drum.helm g)
  stern : Sm (Drum.stern g)

variable {g} {z : Z} {f : Z → ℝ}

lemma Tidy.wind (t : Tidy g) : Sm (Drum.wind g) := by
  intro z hz
  exact (sr.sub st).add (ContDiffAt.sum fun i _ => (t.drift i hz).fun_smul (so i))

lemma Field.dap (h : Field f) (t : Tidy g) : Field (Drum.dap g f) :=
  h.lap.add (Field.sum fun i => Field.sum fun j => ((h.o i).o j).smul (t.check j i))

lemma Tidy.D (t : Tidy g) (h : Sm f) : Sm (Drum.D g f) :=
  fun _ hz => (h hz).dz (t.wind hz)

lemma dz_D (t : Tidy g) (hz : round z) (h : sm f z) (v : Z → Z) :
    dz v (D g f) z = dz v (Dr f) z - dz v (Dt f) z +
      ∑ i, (dz v (drift g i) z * O i f z + drift g i z * dz v (O i f) z) := by
  have a i := t.drift i hz
  rw [← D_run]
  have p i := (a i).mul (h.o i)
  unfold run
  rw [dz_add (h.dr.sub h.dt) (ContDiffAt.sum fun i _ => p i),
    dz_sub h.dr h.dt,dz_sum p]
  simp only [dz_mul (a _) (h.o _)]

lemma D_dt (t : Tidy g) (hz : round z) (h : sm f z) :
    D g (Dt f) z = Dt (D g f) z - ∑ i, Dt (drift g i) z * O i f z := by
  have e := dz_D t hz h vt
  change Dt (D g f) z = Dt (Dr f) z - Dt (Dt f) z +
    ∑ i, (Dt (drift g i) z * O i f z + drift g i z * Dt (O i f) z) at e
  rw [e,D_eq,dz_dt_dr h]
  simp only [smul_eq_mul,dz_dt_o h,Finset.sum_add_distrib]
  abel

def bracket (g : Cloth) (i : Idx) (f : Z → ℝ) (z : Z) :=
  drift g (nxt i) z * O (prv i) f z -
    drift g (prv i) z * O (nxt i) f z -
    ∑ j, O i (drift g j) z * O j f z

lemma D_o (t : Tidy g) (hz : round z) (h : sm f z) (i : Idx) :
    D g (O i f) z = O i (D g f) z + bracket g i f z := by
  have e := dz_D t hz h (vo i)
  change O i (D g f) z = O i (Dr f) z - O i (Dt f) z +
    ∑ j, (O i (drift g j) z * O j f z + drift g j z * O i (O j f) z) at e
  rw [e,D_eq,dz_dr_o h,dz_dt_o h]
  have v := o_swap h (prv i)
  rw [nxt_prv,prv2] at v
  simp only [smul_eq_mul,bracket,cycle_sum i,v,o_swap h i]
  ring

lemma bracket_sm (t : Tidy g) (hz : round z) (h : sm f z) (i : Idx) :
    sm (bracket g i f) z :=
  (((t.drift _ hz).mul (h.o _)).sub ((t.drift _ hz).mul (h.o _))).sub
    (ContDiffAt.sum fun j _ => ((t.drift j hz).o i).mul (h.o j))

lemma o_bracket (t : Tidy g) (hz : round z) (h : sm f z) (i j : Idx) :
    O j (bracket g i f) z =
      (O j (drift g (nxt i)) z * O (prv i) f z +
       drift g (nxt i) z * O j (O (prv i) f) z) -
      (O j (drift g (prv i)) z * O (nxt i) f z +
       drift g (prv i) z * O j (O (nxt i) f) z) -
      ∑ k, (O j (O i (drift g k)) z * O k f z +
        O i (drift g k) z * O j (O k f) z) := by
  have a k := t.drift k hz
  have p k := ((a k).o i).mul (h.o k)
  unfold bracket
  rw [show O j = dz (E := ℝ) (vo j) from rfl]
  rw [dz_sub (((a _).mul (h.o _)).sub ((a _).mul (h.o _)))
    (ContDiffAt.sum fun k _ => p k),
    dz_sub ((a _).mul (h.o _)) ((a _).mul (h.o _)),dz_sum p]
  simp only [dz_mul (a _) (h.o _),dz_mul ((a _).o i) (h.o _)]

lemma D_oo (t : Tidy g) (h : Sm f) (hz : round z) (i j : Idx) :
    D g (O j (O i f)) z - O j (O i (D g f)) z =
      O j (bracket g i f) z + bracket g j (O i f) z := by
  rw [D_o t hz ((h hz).o i)]
  have a := ((h hz).o i).dz (t.wind hz)
  have b := (t.D h hz).o i
  have c := bracket_sm t hz (h hz) i
  have e : O j (D g (O i f)) z = O j (O i (D g f)) z + O j (bracket g i f) z :=
    (dz_on hz a (b.add c) (to_ j) (.of_forall fun _ hw => D_o t hw (h hw) i)).trans
      (dz_add b c)
  rw [e]
  abel

lemma D_dap (t : Tidy g) (h : sm f z) (hz : round z) :
    D g (dap g f) z - dap g (D g f) z =
      (∑ i, (D g (O i (O i f)) z - O i (O i (D g f)) z)) +
      ∑ i, ∑ j, (D g (checkered g j i) z * O j (O i f) z +
        checkered g j i z * (D g (O j (O i f)) z - O j (O i (D g f)) z)) := by
  unfold dap lap D
  have a i j := (h.o i).o j
  have b i j := t.check j i hz
  have p i j := (b i j).mul (a i j)
  have s i := ContDiffAt.sum (s := Finset.univ) fun j _ => p i j
  rw [dz_add (ContDiffAt.sum fun i _ => a i i) (ContDiffAt.sum fun i _ => s i),
    dz_sum (fun i => a i i),dz_sum s]
  simp only [dz_sum (p _),dz_mul (b _ _) (a _ _),mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

end

structure Commuting (b : Budget) (g : Hy Cloth) (z : Hy Z) (A : Hy ℝ) : Prop where
  c i : drift g i z ≲[b] A
  o i j : O j (drift g i) z ≲[b] A
  oo i j k : O k (O j (drift g i)) z ≲[b] A
  check i j : checkered g i j z ≲[b] 1
  run i j : D g (checkered g i j) z ≲[b] A

lemma dap_commute {g : Hy Cloth} {f : Hy (Z → ℝ)}
    (k : Commuting b g z A)
    (h : Ev (Tidy g ∧ Sm f ∧ round z))
    (o : ∀ i, O i f z ≲[b] B) (oo : ∀ j i, O j (O i f) z ≲[b] B) :
    D g (dap g f) z - dap g (D g f) z ≲[b] A*B := by
  have diff (i j) :
      D g (O j (O i f)) z - O j (O i (D g f)) z ≲[b] A*B := by
    have a : bracket g j (O i f) z ≲[b] A*B := by
      unfold bracket
      pick_terms with l p
      ugrow [k.c (nxt j),oo (prv j) i,k.c (prv j),oo (nxt j) i,p,k.o l j,oo l i]
    have r : O j (bracket g i f) z ≲[b] A*B := by
      have e := h.mono fun h => o_bracket h.1 h.2.2 (h.2.1 h.2.2) i j
      pick_terms in e with l p
      ugrow [e,k.o (nxt i) j,k.o (prv i) j,o (prv i),o (nxt i),
        k.c (nxt i),k.c (prv i),oo j (prv i),oo j (nxt i),
        p,k.oo l i j,k.o l i,o l,oo j l]
    ugrow [a,r,h.mono (fun h => D_oo h.1 h.2.1 h.2.2 i j)]
  have e := h.mono fun h => D_dap h.1 (h.2.1 h.2.2) h.2.2
  pick_terms in e with i p j q l r
  ugrow [e,p,q,r,diff i i,k.run l j,oo l j,k.check l j,diff j l]

/-! ## Wave structure -/

def endcap (g : Cloth) (f : X → ℝ) (z : Z) :=
  z.1^2 * fderiv ℝ f (ray z) (stern g z)

section
variable {f : X → ℝ} {z : Z} {g : Cloth}

lemma hsym {x : X} (hf : ContDiffAt ℝ ∞ f x) :
    Matrix.IsSymm (hess f x) := by
  ext i j
  exact pd_comm (hf.of_le (by decide)) j i

lemma dz_stern_sm (t : Tidy g) (hz : round z) (hf : ContDiffAt ℝ ∞ f (ray z)) :
    sm (fun w => fderiv ℝ f (ray w) (stern g w)) z :=
  ((hf.fderiv_right (by decide)).comp _ sm_ray).clm_apply (t.stern hz)

lemma endcap_sm (t : Tidy g) (hz : round z) (hf : ContDiffAt ℝ ∞ f (ray z)) :
    sm (endcap g f) z :=
  ((fst_sm hz).pow _).mul (dz_stern_sm t hz hf)

lemma D_endcap (t : Tidy g) (hz : round z) (hne : z.1 ≠ 0)
    (hf : ContDiffAt ℝ ∞ f (ray z)) :
    D g (endcap g f) z =
      2*z.1 * fderiv ℝ f (ray z) (stern g z) +
      z.1^2 * (fderiv ℝ f (ray z) (D g (stern g) z) +
        pairH (helm g z) (stern g z) (hess f (ray z))) := by
  unfold D endcap
  rw [dz_mul ((fst_sm hz).pow _) (dz_stern_sm t hz hf),dz_sq (fst_sm hz),dz_fst,
    wind_eq,dz_grad hf (t.stern hz)]
  have dr : dz (wind g) ray z = helm g z := D_ray g hne
  rw [dr]
  simp only [mul_one]

lemma dap_pull (t : Tidy g) (l : Light (g z) z) (hne : z.1 ≠ 0)
    (hf : ∀ᶠ x in 𝓝 (ray z), ContDiffAt ℝ ∞ f x) :
    dap g (f ∘ ray) z + D g (endcap g f) z =
      z.1^2 * boxJet (g z) (hess f (ray z)) +
      2*z.1 * fderiv ℝ f (ray z) (stern g z) +
      z.1^2 * fderiv ℝ f (ray z) (D g (stern g) z) +
      z.1 * ((∑ i, fderiv ℝ f (ray z) (U i (vo i z))) +
        ∑ i, ∑ j, checkered g j i z * fderiv ℝ f (ray z) (U i (vo j z))) := by
  rw [D_endcap t l.round hne hf.self_of_nhds,pairing l (hsym hf.self_of_nhds)]
  simp only [dap,lap,oo_pull hf,checkered,helm,stern]
  simp only [mul_add,mul_left_comm (bend _ _ _ _),Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

lemma dap_on {f p : Z → ℝ} (g : Cloth) (hz : round z) (hf : Sm f) (hp : Sm p)
    (e : ∀ᶠ w in 𝓝 z, round w → f w = p w) :
    dap g f z = dap g p z := by
  have eq (i j) : O i (O j f) z = O i (O j p) z :=
    dz_on hz ((hf hz).o j) ((hp hz).o j) (to_ i)
      (e.eventually_nhds.mono fun _ e hw => dz_on hw (hf hw) (hp hw) (to_ j) e)
  simp only [dap,lap,eq]

end

lemma cost_df (f : Hy (X → ℝ)) (x v : Hy X) :
    fderiv ℝ f x v ≲ ‖grad f x‖ * ‖v‖ := by
  have e : Ev (fderiv ℝ f x v = v ⬝ᵥ grad f x) := .of_forall (fdx ..)
  ugrow [e,cost_dot v (grad f x)]

lemma dap_est {f : Hy (X → ℝ)} {g : Hy Cloth}
    (h : Ev (Tidy g ∧ Light (g z) z ∧ z.1 ≠ 0 ∧ ContDiff ℝ ∞ f))
    (check : ∀ i j, checkered g i j z ≲[b] 1)
    (e : ‖stern g z‖ ≲[b] 1) (de : z.1 * ‖D g (stern g) z‖ ≲[b] 1)
    (df : z.1 * ‖grad f (ray z)‖ ≲[b] A)
    (wave : z.1^2 * boxJet (g z) (hess f (ray z)) ≲[b] A) :
    (endcap g f z ≲[b] z.1*A) ∧
    dap g (f ∘ ray) z + D g (endcap g f) z ≲[b] A := by
  have hz : Ev (round z) := h.mono fun h => h.2.1.round
  have a := h.mono fun h =>
    dap_pull h.1 h.2.1 h.2.2.1 (.of_forall fun _ => h.2.2.2.contDiffAt)
  have p := cost_df f (ray z)
  constructor
  · unfold endcap; ugrow [df,e,p (stern g z)]
  · pick_terms in a with i hi j hj k hk
    ugrow [a,hi,hj,hk,wave,p (stern g z),e,df,p (D g (stern g) z),de,
      p (U i (vo i z)),Uo_cost hz i i,p (U j (vo k z)),Uo_cost hz j k,check k j]

/-! ## Coming back out -/

lemma pd_skim {x : X} {v : X → X} {f p : X → ℝ}
    (hv : ContDiffAt ℝ ∞ v x) (hf : ContDiffAt ℝ ∞ f x)
    (e : p =ᶠ[𝓝 x] fun y => v y ⬝ᵥ grad f y)
    (i : Fin 4) :
    grad p x i = pd i v x ⬝ᵥ grad f x + (hess f x *ᵥ v x) i := by
  have d := hv.differentiableAt (by decide)
  have a := differentiableAt_pi.mp d
  have b j := (hf.pd (m := ∞) j (by decide)).differentiableAt (by decide)
  rw [grad,e.pd_eq]
  simp only [dotProduct,grad]
  rw [pd_fun_sum (φ := fun j y => v y j * pd j f y) (fun j _ => (a j).mul (b j))]
  simp only [pd_fun_mul (a _) (b _),pd_apply d,Finset.sum_add_distrib]
  exact congrArg (_ + ·) (dotProduct_comm (v x) (hess f x i))

section
variable {σ : Bool} {z : Z} {f : Z → E}

structure Side (σ : Bool) (z : Z) : Prop where
  round : round z
  ne : z.1 ≠ 0
  branch : branch z = σ

lemma side_eye {x : X} (hx : 0 < radius x) (σ : Bool) : Side σ (eye σ x) :=
  ⟨eye_round hx σ, eye_ne hx σ, branch_eye hx σ⟩

def limb (σ : Bool) (f : Z → E) := f ∘ Drum.eye σ

namespace Side
variable (s : Side σ z)
include s

lemma pos : 0 < radius (ray z) := ray_pos s.round s.ne
lemma eye : eye σ (ray z) = z := by rw [← s.branch,eye_ray s.round s.ne]

lemma near : ∀ᶠ w in 𝓝 z, Drum.round w → Side σ w :=
  (branch_near s.ne).mono fun _ h hw => ⟨hw,h.2,h.1.trans s.branch⟩

omit s in
lemma limb_cd (h : Sm f) {x : X} (hx : 0 < radius x) (σ : Bool) :
    ContDiffAt ℝ ∞ (limb σ f) x := (h (eye_round hx σ)).comp _ (eye_cd hx σ)

lemma cd (h : Sm f) : ContDiffAt ℝ ∞ (limb σ f) (ray z) := limb_cd h s.pos σ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma on_ray (f : Z → E) : limb σ f (ray z) = f z := congrArg f s.eye

lemma dz_push (h : Sm f) {v : Z → Z} (t : Tangent v z) :
    dz v (limb σ f ∘ ray) z = dz v f z :=
  dz_on s.round ((s.cd h).comp _ sm_ray) (h s.round) t
    (s.near.mono fun _ e hw => (e hw).on_ray f)

lemma dt (h : Sm f) : Dt f z = pd 0 (limb σ f) (ray z) :=
  (s.dz_push h tt).symm.trans (dt_pull (s.cd h))

lemma rot (h : Sm f) (i : Idx) :
    rot (nxt i) (prv i) (limb σ f) (ray z) = O i f z :=
  (o_pull (s.cd h) i).symm.trans (s.dz_push h (to_ i))

variable {f : Z → ℝ}

lemma o (h : Sm f) (i : Idx) :
    O i f z = z.1 * (U i z ⬝ᵥ grad (limb σ f) (ray z)) := by
  refine (s.dz_push h (to_ i)).symm.trans ((dz_pull (s.cd h)).trans ?_)
  have e : dz (vo i) ray z = _ := o_ray i
  rw [e,map_smul,fdx]; rfl

lemma d (h : Sm f) (g : Cloth) :
    D g f z = helm g z ⬝ᵥ grad (limb σ f) (ray z) :=
  (s.dz_push h (windy g z)).symm.trans (D_pull g s.ne (s.cd h))

lemma row (h : Sm f) (g : Cloth) (t : Tidy g) (p : X → ℝ)
    (k : ∀ w, Side σ w → D g f w = p (ray w))
    (i : Fin 4) :
    grad p (ray z) i =
      pd i (limb σ (helm g)) (ray z) ⬝ᵥ grad (limb σ f) (ray z) +
      (hess (limb σ f) (ray z) *ᵥ helm g z) i := by
  conv => rhs; arg 2; rw [← s.on_ray (helm g)]
  apply pd_skim (s.cd t.helm) (s.cd h) _ i
  filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds s.pos)] with x hx
  exact (congrArg p (ray_eye hx σ)).symm.trans ((k _ (side_eye hx σ)).symm.trans (by
    rw [(side_eye hx σ).d h g,ray_eye hx]; rfl))

lemma oo (h : Sm f) (i j : Idx) :
    O i (O j f) z =
      z.1 * fderiv ℝ (limb σ f) (ray z) (U j (vo i z)) +
      z.1^2 * pairH (U i z) (U j z) (hess (limb σ f) (ray z)) := by
  rw [← oo_pull]
  · exact dz_on s.round ((h s.round).o j)
      (sm.o ((s.cd h).comp _ sm_ray) j) (to_ i)
        (s.near.mono fun _ e hw => ((e hw).dz_push h (to_ j)).symm)
  · exact (continuous_radius.continuousAt.eventually (lt_mem_nhds s.pos)).mono
      fun _ hx => limb_cd h hx σ

set_option backward.isDefEq.respectTransparency.types false in
lemma dz_dt (h : Sm f) {v : Z → Z} (t : Tangent v z) :
    dz v (Dt f) z =
      pairH (dz v ray z) T (hess (limb σ f) (ray z)) := by
  have a : ContDiffAt ℝ ∞ (pd 0 (limb σ f)) (ray z) := (s.cd h).pd _ (by decide)
  refine (dz_on s.round (h s.round).dt (a.comp _ sm_ray) t
    (s.near.mono fun _ e hw => (e hw).dt h)).trans ((dz_pull a).trans ?_)
  simp [fdx,pair_left,T_eq,hess]

set_option backward.isDefEq.respectTransparency.types false in
lemma tt' (h : Sm f) :
    Dt (Dt f) z = hess (limb σ f) (ray z) 0 0 := by
  refine (s.dz_dt h tt).trans ?_
  change pairH (Dt ray z) _ _ = _
  simp [dt_ray,T_eq,pair_left]
  simp [Pi.single_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma ot (h : Sm f) (i : Idx) :
    O i (Dt f) z = z.1 * pairH (U i z) T (hess (limb σ f) (ray z)) := by
  refine (s.dz_dt h (to_ i)).trans ?_
  change pairH (O i ray z) _ _ = _
  rw [o_ray,pair_smul]

end Side
end

lemma limb_est {f : Hy (Z → ℝ)} {σ : Hy Bool} {g : Hy Cloth} {p : Hy (X → ℝ)}
    (frame : Frame b A (g z) z)
    (h : Ev (Side σ z ∧ Sm f ∧ Tidy g ∧ ∀ w, Side σ w → D g f w = p (ray w)))
    (dhelm : ∀ i, z.1 * ‖pd i (limb σ (helm g)) (ray z)‖ ≲[b] 1)
    (t : z.1 * Dt f z ≲[b] B)
    (o : ∀ i, O i f z ≲[b] B)
    (oo : ∀ i j, O i (O j f) z ≲[b] B)
    (s : z.1 * p (ray z) ≲[b] B) (ds : z.1^2 * ‖grad p (ray z)‖ ≲[b] B)
    (tt : z.1^2 * Dt (Dt f) z ≲[b] C)
    (ot : ∀ i, z.1 * O i (Dt f) z ≲[b] C)
    (le : B ≲[b] C) :
    (z.1 * ‖grad (limb σ f) (ray z)‖ ≲[b] B) ∧
    (z.1^2 * boxJet (g z) (hess (limb σ f) (ray z)) ≲[b] B) ∧
    z.1^2 * ‖hess (limb σ f) (ray z)‖ ≲[b] C := by
  have ne : Ev (z.1 ≠ 0) := h.mono fun h => h.1.ne
  have a : ‖grad (limb σ f) (ray z)‖ ≲[b] B/z.1 := by
    refine frame.fill ?_ (fun i => ?_) ?_
    · change pd 0 (limb σ f) (ray z) ≲[_] _
      ugrow [t,ne,h.mono (fun h => h.1.dt h.2.1)]
    · ugrow [o i,ne,h.mono (fun h => h.1.o h.2.1 i)]
    · have e : Ev (p (ray z) = leadVec (g z) z ⬝ᵥ grad (limb σ f) (ray z)) :=
        h.mono fun h => (h.2.2.2 _ h.1).symm.trans (h.1.d h.2.1 g)
      ugrow [e,ne,s]
  have d : ‖hess (limb σ f) (ray z) *ᵥ helm g z‖ ≲[b] B/z.1^2 := by
    refine pay_pi fun i => ?_
    have e := h.mono fun h => h.1.row h.2.1 g h.2.2.1 p h.2.2.2 i
    ugrow [e,a,dhelm i,ds,rat (grad p (ray z)) i,ne,
      cost_dot (pd i (limb σ (helm g)) (ray z)) (grad (limb σ f) (ray z))]
  refine ⟨by ugrow [a],?_⟩
  refine And.imp ?_ ?_ (And.symm (frame.fill_two (C := C/z.1^2)
    (h.mono fun h => hsym (h.1.cd h.2.1)) d (fun i j => ?_) ?_ (fun i => ?_) (by ugrow [le])))
  · intro q; ugrow [q]
  · intro m; ugrow [m]
  · ugrow [a,oo i j,ne,Uo_cost frame.round j i,h.mono (fun h => h.1.oo h.2.1 i j),
      cost_df (limb σ f) (ray z) (U j (vo i z))]
  · ugrow [tt,ne,h.mono (fun h => h.1.tt' h.2.1)]
  · ugrow [ot i,ne,h.mono (fun h => h.1.ot h.2.1 i)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum
