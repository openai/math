module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Geom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.PolyProof
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ProjectionFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Tetrad algebra, horizontal transport and the geometric equivalence

Contents:

* Algebra of the tetrad formulation
* Horizontal gauge, division at Scri, extraction
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

open scoped Entries

open scoped Accelerate FastAdditive

set_option autoImplicit false

/-!
# Algebra of the tetrad formulation

Schouten, Weyl, connection slots as prescribed by the system. Equivalence
of the full system with the geometric identities via polynomial
consequences, using the structure equations from Tetrad.

* `Formal.W`, etc.: compact encoding of Weyl as ten reals.
* Formal consequence lemmas:
  * `flat` (FrameCalc): perfect implies all bracket identities;
  * `frame_curv`: perfect implies curvature slots match (ordered pairs);
  * `rotation_exact`: rotation slot of the discrepancy always zero,
    by design of the prescribed vertical bracket;
  * `recover`: full system follows from bracket, curvature, Bianchi
    and duplicated-slot equalities (in algebraic language), after
    multiplying everything by y²/f.
* `Geom.Full.realizes`, `Realizes.full`: equivalence on any Region.
  Cancel y² on {positive y}, extend by density.
* `Full.dn`: metric of a perfect chart satisfies DNOn.
* `Given` a compatible metric, horizontal frame, and regular
  Weyl division → explicit field solving perfect system.
* `reconstruct` away from Scri: any solution matching the metric and
  horizontal frame has to be given by these same formulas.
-/

@[expose] public section

section
namespace Formal
open scoped PolyProof.Tactic

open PolyProof
open PolyProof.Eqs (single each)

/-! ## Encoding algebraic Weyl tensors -/

abbrev Ten (R : Type) := Fin 5 → Fin 2 → R

def codeW : Ten Ex := fun i => (w i.val).part

def band {R : Type} [Neg R] [Zero R] (a : Fin 6 → R) : Fin 4 → Fin 4 → R :=
  ![![0, a 0, a 1, a 2], ![-a 0, 0, a 3, a 4], ![-a 1, -a 3, 0, a 5], ![-a 2, -a 4, -a 5, 0]]

/-- Full table in lex order of bivectors (LN, L1, L2, N1, N2, 12, with
1,2 the two screen indices); hl means halve. See also `weyl`
(in State) for boost-component interpretation. -/
def table {R : Type} [Neg R] (hl : R → R) (z : Ten R) : Fin 6 → Fin 6 → R :=
  let a := z 0 0
  let b := z 0 1
  let c := z 1 0
  let d := z 1 1
  let e := z 2 0
  let f := z 2 1
  let g := hl (z 3 0)
  let h := hl (z 3 1)
  let s := hl (hl (z 4 0))
  let t := hl (hl (z 4 1))
  ![![e, c, d, -g, h, f], ![c, a, b, -hl e, hl f, d], ![d, b, -a, -hl f, -hl e, -c],
    ![-g, -hl e, -hl f, s, -t, -h], ![h, hl f, -hl e, -t, -s, -g], ![f, d, -c, -h, -g, -e]]

def expandW {R : Type} [Neg R] [Zero R] (hl : R → R) (z : Ten R)
    (i j k l : Fin 4) : R :=
  band (fun a => band (table hl z a) k l) i j

/-- Prescribed rescaled Weyl. -/
def W := expandW half codeW

/-! ## Schouten and connection prescriptions -/

def sBlock {R : Type} [Zero R] (l : R) (v : Fin 2 → R) (a : Fin 2 → Fin 2 → R) :=
  ![![l, 0, v 0, v 1], ![0, 0, 0, 0], ![v 0, 0, a 0 0, a 0 1], ![v 1, 0, a 1 0, a 1 1]]

def gBlock {R : Type} [Zero R] [Neg R] (t : R) (w v : Fin 2 → R) (z : R) :=
  ![![t, 0, v 0, v 1], ![0, -t, w 0, w 1], ![w 0, v 0, 0, -z], ![w 1, v 1, z, 0]]

def S := sBlock sLL sL ss

/-- Prescribed connection (includes the V leg). -/
def gamma : Dir → Fin 4 → Fin 4 → Ex
  | .L => gBlock k 0 q 0
  | .N => gBlock 0 P 0 0
  | .e i => gBlock (q i) (χ i) (μ i) 0
  | .V => gBlock 0 0 0 1

def η : Fin 4 → Fin 4 → Ex := ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Prescribed Riemann tensor, all indices down,
`(i,j,a,b) ↦ ⟨R(a,b)j,i⟩`. -/
def target (i j a b : Fin 4) :=
  y * W i j a b + (η i a * S j b - η i b * S j a - η j a * S i b + η j b * S i a)

def slotLeg {V} (g : Fin 4 → Exp V) : Dir → Exp V
  | .L => g 0
  | .N => g 1
  | .e i => if i = 0 then g 2 else g 3
  | .V => 0

def slotLast {V} (g : Fin 4 → Fin 4 → Exp V) (r t : Dir) :=
  slotLeg (fun i => slotLeg (g i) t) r

def lower {V} (g : Fin 4 → Exp V) := ![-g 1, -g 0, g 2, g 3]

/-- Torsion prescription, projected. -/
def torsEq (r t : Dir) (i : Fin 4) :=
  slotLeg (gamma r i) t - slotLeg (gamma t i) r -
    sumDir (fun u => bracket r t u * slotLeg (fun j => if i = j then 1 else 0) u)

/-- Curvature computation using prescribed bracket, in endomorphism form. -/
def bracketR (r t : Dir) (i j : Fin 4) :=
  D r (gamma t i j) - D t (gamma r i j)
  + up (sum4 (fun a => gamma r i a * gamma t a j) - sum4 (fun a => gamma t i a * gamma r a j))
  - up (sumDir (fun u => bracket r t u * gamma u i j))

def discrepancy (r t : Dir) (i j : Fin 4) :=
  lower (fun a => bracketR r t a j) i - up (slotLast (target i j) r t)

/-- Only include these equations if H. Macro-inline for lazy evaluation
(much faster enumeration of Bianchi slots). -/
@[macro_inline] def provided {V} (H : Prop) [Decidable H] (a : Eqs V) : Eqs V where
  sem P := H → a.sem P
  tree := if H then a.tree else .nil
  all P := by
    split
    · simp [*, a.all]
    · simp [*, Tree.All]

def idx : Fin 5 → Dir := ![.L, .N, .e 0, .e 1, .V]

def upper (w : Fin 4 → Fin 4 → Ex2) :=
  each fun i => each fun j => provided (i < j) (single (w i j))

/-- Vanishing of the curvature discrepancy, in ordered pairs of slots. -/
def curv := each fun r => each fun t =>
  provided (r < t) (upper (discrepancy (idx r) (idx t)))

def rotSlot := each2 fun r t => discrepancy r t 2 3

def derR (r : Dir) (i j a b : Fin 4) :=
  D r (target i j a b) - up (sum4 fun c =>
    gamma r c i * target c j a b + gamma r c j * target i c a b +
    gamma r c a * target i j c b + gamma r c b * target i j a c)

def bianchiSlot (r t u : Dir) (i j : Fin 4) :=
  up y * (slotLast (derR r i j) t u + slotLast (derR t i j) u r + slotLast (derR u i j) r t)

/-- Bianchi equations times y. Helpful to have this factor: one can remove
Schouten derivatives via curvature slots with an N index (in those
the derivative expressions already come with a factor y). -/
def bianchi := each fun r => each fun t => provided (r < t)
  (each fun u => provided (t < u) (upper (bianchiSlot (idx r) (idx t) (idx u))))

theorem tors_exact : Proves Eqs.empty (each fun r => each2 (torsEq r)) := by
  poly_conseq

theorem rotation_exact : Proves Eqs.empty rotSlot := by
  poly_conseq

theorem frame_curv : Proves (complete.map up) curv := by
  poly_conseq

def frameContext :=
  unit.map up ⋏' dup.map up ⋏' (each fun r => dup.map (D r)) ⋏'
  flatBracket.map up ⋏' curv ⋏' bianchi

/-- The bracket, curvature and Bianchi identities imply the **entire**
perfect system after multiplying by y²/f. Here we also assume the
duplicate-slot equations (up to first derivatives). -/
theorem recover : Proves frameContext (complete.map fun p => up (y*y*fi*p)) := by
  poly_conseq

/-! ## Mapping the tables -/

section
variable {α β : Type} {m n : Nat}

private def post (f : α → β) (x : Fin n → α) := f ∘ x
private theorem post_cons (f : α → β) (x : α) (v : Fin n → α) :
    post f (Matrix.vecCons x v) = Matrix.vecCons (f x) (post f v) := Fin.comp_cons ..
private theorem post_nil (f : α → β) : post f ![] = ![] := Subsingleton.elim ..

private theorem at_entry {f : α → β} {A : Fin m → Fin n → α} {B : Fin m → Fin n → β}
    {i j} (h : post (post f) A = B) : f (A i j) = B i j :=
  congrFun (congrFun h i) j

private theorem map_expand [Neg α] [Zero α] [Neg β] [Zero β]
    (f : α → β) (g : α → α) (g' : β → β)
    (f0 : f 0 = 0) (fn : ∀ x, f (-x) = -f x) (fg : ∀ x, f (g x) = g' (f x))
    (z i j k l) :
    f (expandW g z i j k l) = expandW g' (fun i j => f (z i j)) i j k l := by
  have b a i j : f (band a i j) = band (fun i => f (a i)) i j := by
    apply at_entry
    simp only [band, post_cons, post_nil, f0, fn]
  have t i j : f (table g z i j) = table g' (fun i j => f (z i j)) i j := by
    apply at_entry
    simp only [table, post_cons, post_nil, fn, fg]
  simp only [expandW, b, t]
end

end Formal
end

noncomputable section

/-! ## The concrete tensors -/

section
namespace Geom

open Formal (op Dir gBlock sBlock Ten expandW)

/-- Schouten prescription. -/
def sEnc (z : State) : Mat 4 := sBlock (sLL z) (sL z) (ss z)

/-- Rescaled Weyl prescription, in ten slots. -/
def wEnc (z : State) : Ten ℝ :=
  ![fun a => z.1 (.d 0 a), fun a => z.1 (.d 1 a), fun a => z.2 (.d 1 a),
    fun a => z.2 (.d 2 a), fun a => z.2 (.d 3 a)]

def gamma (y : ℝ) (z : State) : Dir → Mat 4
  | .L => gBlock (k y z) 0 (q y z) 0
  | .N => gBlock 0 (P z) 0 0
  | .e i => gBlock (q y z i) (chi z i) (mu y z i) 0
  | .V => gBlock 0 0 0 1

def connection (v : Field) (r : Dir) (x : Shell) := gamma x.1.2 (v x) r

def expand := expandW (fun z : ℝ => z / 2)

/-- Read the ten slots off a tensor (with chosen normalization). -/
def pack (W : Arr4 4) : Ten ℝ :=
  ![![W 0 2 0 2, W 0 2 0 3], ![W 0 1 0 2, W 0 1 0 3],
    ![W 0 1 0 1, W 0 1 2 3], ![-2*W 0 1 1 2, 2*W 0 1 1 3],
    ![4*W 1 2 1 2, -4*W 1 2 1 3]]

def formed (S : Mat 4) (w : Ten ℝ) : Arr4 4 := expand w + kulkarni mink S

def target (y : ℝ) (z : State) := formed (sEnc z) (y • wEnc z)

def targetR (v : Field) (x : Shell) := target x.1.2 (v x)

theorem expand_pack {W} (h : Canon W) : expand (pack W) = W := by
  entries (defs := [pack, expand, expandW, Formal.table, Formal.band, traceR, mink]) [h]

theorem pack_smul (u : ℝ) (W) : pack (u • W) = u • pack W := by
  entries (defs := [pack])

theorem expand_smul (u : ℝ) (w) : expand (u • w) = u • expand w := by
  funext i j k l
  exact (Formal.map_expand (u * ·) (· / 2) (· / 2) (mul_zero u) (mul_neg u)
    (fun _ => (mul_div_assoc ..).symm) w i j k l).symm

open Formal (idx)

/-- Ordered curvature slots (after projecting the two input legs) determine
the Schouten and Weyl slots in the Kulkarni decomposition. -/
theorem detect {a b w z}
    (h : ∀ r t, r < t → ∀ i j, i < j →
      last (formed a w) (leg (idx r)) (leg (idx t)) i j =
      last (formed b z) (leg (idx r)) (leg (idx t)) i j) :
    a = b ∧ w = z := by
  have leg_idx (k l : Fin 4) : leg (idx k.castSucc) l = if k = l then 1 else 0 := by
    fin_cases k <;> fin_cases l <;> rfl
  have e (r t : Fin 4) (hrt : r < t) (i j) (hij : i < j) :
      formed a w i j r t = formed b z i j r t := by
    simpa [last, Mat.bil, leg_idx] using h r.castSucc t.castSucc hrt i j hij
  entries (defs := [formed, expand, expandW, Formal.table, Formal.band, kulkarni, mink]) [e]

theorem gamma_skew (y z r) : both (gamma y z r) mink = 0 := by
  cases r <;> rw [gamma] <;> entries (defs := [gBlock, both, mink])

theorem gamma_V (y z) : gamma y z .V = spin := by
  rw [gamma]
  entries (defs := [gBlock, spin, iota, J])

end Geom
end

section
namespace Formal

open PolyProof PolyProof.Exp

variable {V : Type} (ρ : V → ℝ)

/-! ## Evaluation through slots -/

theorem eval_code (J : Jet) (i j) :
    eval J.env (codeW i j) = Geom.wEnc J.s i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem eval_W (J : Jet) (i j k l) :
    eval J.env (W i j k l) = Geom.expand (Geom.wEnc J.s) i j k l := by
  rw [W, map_expand _ _ (fun x => x / 2) (eval_zero _) (eval_neg _) (eval_half _)]
  simp only [eval_code, Geom.expand]

theorem eval_S (J : Jet) (i j) : eval J.env (S i j) = Geom.sEnc J.s i j := by
  apply at_entry
  simp only [S, Geom.sEnc, sBlock, post_cons, post_nil, eval_zero, eval_sLL, eval_sL, eval_ss]

theorem eval_η (ρ : First → ℝ) (i j) :
    eval ρ (η i j) = mink i j := by
  apply at_entry
  simp only [η, mink, post_cons, post_nil, eval_zero, eval_neg, eval_one]

theorem eval_target (J : Jet) (i j a b) :
    eval J.env (target i j a b) = Geom.target J.y J.s i j a b := by
  simp only [target, eval_add, eval_mul, eval_sub, eval_y, eval_W, eval_η, eval_S]
  rw [Geom.target, Geom.formed, Geom.expand_smul]
  rfl

theorem evalBlock (t w v z i j) :
    eval ρ (gBlock t w v z i j) = gBlock (eval ρ t) (eval ρ ∘ w) (eval ρ ∘ v) (eval ρ z) i j := by
  apply at_entry
  simp only [gBlock, post_cons, post_nil, eval_zero, eval_neg, Function.comp_apply]

theorem eval_gamma (J : Jet) (r i j) :
    eval J.env (gamma r i j) = Geom.gamma J.y J.s r i j := by
  cases r <;> simp only [gamma, Geom.gamma, evalBlock, Function.comp_def,
    Pi.zero_apply, eval_zero, eval_k, eval_q, eval_P, eval_χ, eval_μ, eval_one] <;> rfl

theorem eval_slotLeg (g r) :
    eval ρ (slotLeg g r) = ∑ i, eval ρ (g i) * Geom.leg r i := by
  cases r
  case' e i => fin_cases i
  all_goals simp [slotLeg, Geom.leg, Mat.col, Geom.iota, Fin.sum_univ_four]

theorem eval_slotLast (g r t) :
    eval ρ (slotLast g r t) =
      Mat.bil (fun i j => eval ρ (g i j)) (Geom.leg r) (Geom.leg t) := by
  simp only [slotLast, eval_slotLeg]
  entries

theorem eval_lower (g i) :
    eval ρ (lower g i) = ∑ j, mink i j * eval ρ (g j) := by
  fin_cases i <;> simp [lower, mink, Fin.sum_univ_four]

variable {x : Shell} {v : Field}

theorem eval_deltaLeg (i : Fin 4) (r) :
    eval ρ (slotLeg (fun j => if i = j then 1 else 0) r) = Geom.leg r i := by
  rw [eval_slotLeg]
  simp

theorem prescribes (v : Field) (x : Shell) (r t) :
    Geom.tors (Geom.gamma x.1.2 (v x)) r t =
      Geom.mix (Geom.coeffT v x r t) Geom.leg := by
  funext i
  have h : eval (actual v x).env (torsEq r t i) = 0 := tors_exact.point _ trivial r t i
  simp only [torsEq, eval_sub, eval_sumDir, eval_mul, eval_deltaLeg] at h
  simp only [eval_slotLeg, eval_gamma, sub_eq_zero] at h
  simp only [Geom.mix, Finset.sum_apply, Pi.smul_apply]
  exact h

theorem read_G (v x r i j) :
    eval (actual v x).env (gamma r i j) = Geom.connection v r x i j := eval_gamma ..

theorem read_T (v x i j a b) :
    eval (actual v x).env (target i j a b) = Geom.targetR v x i j a b := eval_target ..

theorem read_has (hv : CAt 2 v x) (r p) :
    Geom.Has v r x (fun y => eval (actual v y).env p) (eval (env2 v x) (D r p)) :=
  ⟨read1_reg hv (by decide) _, (read_D _ hv p).symm⟩

theorem eval_up (v x p) : eval (env2 v x) (up p) = eval (actual v x).env p :=
  read_up _

end Formal
end

namespace Geom

open Formal (op Dir actual Holds Holds2 holds_lift complete env2)
open Formal (eval_up read_has read_G read_T)
open PolyProof PolyProof.Exp
open Set

variable {m : Space} {v : Field} {s : Set Plane} {x : Shell}

/-- LC connection has the prescribed values, everywhere on the region. -/
def Compatible (m : Space) (v : Field) (s : Set Plane) : Prop :=
  ∀ x ∈ tube s, ∀ r, connection v r x = lc m v r x

theorem Compatible.closed (h : Compatible m v s) (hx : x ∈ tube s) : Closed m v x := by
  rw [Closed, show core m v x = gamma x.1.2 (v x) from funext fun r => (h x hx r).symm]
  exact Formal.prescribes _ _

theorem Compatible.d_conn (h : Compatible m v s)
    (c : Chart 2 m v s) (hx : x ∈ tube s) (r t i j) :
    eval (env2 v x) (Formal.D r (Formal.gamma t i j)) = op v r (lc m v t) x i j := by
  have hl := lc_reg (n := 1) (c.point _ hx) (c.reg _ hx) (c.atProj hx) t
  refine (read_has (c.reg _ hx) r _).same ((act _ _ hl).entry i j) c.region hx ?_
  intro z hz
  beta_reduce
  rw [read_G, h z hz]

theorem Compatible.bracket (h : Compatible m v s)
    (c : Chart 2 m v s) (hx : x ∈ tube s) (r t i j) :
    eval (env2 v x) (Formal.bracketR r t i j) = bracketCurv v x (lc m v) r t i j := by
  simp only [Formal.bracketR, eval_sub, eval_add, eval_up, h.d_conn c hx, Formal.eval_sum4,
    Formal.eval_sumDir, eval_mul, read_G, h _ hx]
  simp only [bracketCurv, mix, Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
  rfl

/-- The discrepancy polynomial equals true-minus-target curvature plus
the vertical defect term. -/
theorem Compatible.discrepancy (h : Compatible m v s)
    (c : Chart 2 m v s) (hx : x ∈ tube s) (r t i j) :
    eval (env2 v x) (Formal.discrepancy r t i j) =
      last (frameR m v x) (leg r) (leg t) i j + vert v x r t * mink.mm spin i j -
      last (targetR v x) (leg r) (leg t) i j := by
  have hc := c.curv hx (h.closed hx) r t
  rw [← h _ hx, connection, gamma_V, Mat.mm_sub, Mat.mm_smul, sub_eq_iff_eq_add] at hc
  have hc' := congrFun (congrFun hc i) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc'
  simp only [Formal.discrepancy, eval_sub, Formal.eval_lower, h.bracket c hx,
    eval_up, Formal.eval_slotLast, read_T, ← hc']
  rfl

def Full (v : Field) (s : Set Plane) : Prop := ∀ x ∈ tube s, Perfect v x

/-- Geometric specification of perfect solutions on a chart: connection,
duplicates agreement, Schouten, Weyl. In particular, Weyl equals y
times the indicated tensor. -/
structure Realizes (m : Space) (v : Field) (s : Set Plane) : Prop where
  conn : Compatible m v s
  dup : ∀ x ∈ tube s, agree (v x)
  tensors : ∀ x ∈ tube s, frameS m v x = sEnc (v x) ∧
    pack (frameW m v x) = x.1.2 • wEnc (v x)

theorem Chart.formed_eq (c : Chart 2 m v s) (hx : x ∈ tube s) :
    formed (frameS m v x) (pack (frameW m v x)) = frameR m v x := by
  rw [formed, expand_pack (c.canon hx), ← c.decomp hx]

/-! ## Perfect implies geometric -/

theorem defect_zero (hv : Perfect v x) : ∀ r t k, defect v x r t k = 0 :=
  Formal.flat.point (actual v x).env ⟨Formal.holds_unit _, (perfect_actual.mp hv).2⟩

open Formal (idx)

theorem onto_dir : Function.Surjective idx
  | .L => ⟨0, rfl⟩
  | .N => ⟨1, rfl⟩
  | .e 0 => ⟨2, rfl⟩
  | .e 1 => ⟨3, rfl⟩
  | .V => ⟨4, rfl⟩

theorem conn_unique {A B : Dir → Mat 4}
    (ha : ∀ r, both (A r) mink = 0)
    (hb : ∀ r, both (B r) mink = 0)
    (ht : ∀ r t, tors A r t = tors B r t) :
    ∀ r, A r = B r := by
  refine onto_dir.forall.mpr ?_
  entries (defs := [idx, tors, leg, mink, both, iota, Mat.col]) [
    fun i => ha (idx i), fun i => hb (idx i), fun i j => ht (idx i) (idx j)]

theorem Full.compatible (h : Full v s) (c : Chart 1 m v s) : Compatible m v s := by
  intro x hx
  have hcl : Closed m v x := by
    rw [c.closed_iff hx]
    intro r t
    entries (defs := [horizVec]) (rw := [
      defect_zero (h _ hx) r t (.inl 0), defect_zero (h _ hx) r t (.inl 1),
      defect_zero (h _ hx) r t (.inr 0), defect_zero (h _ hx) r t (.inr 1)])
  exact conn_unique (B := core m v x) (gamma_skew _ _) (c.skew hx)
    (fun r t => (Formal.prescribes v x r t).trans (hcl r t).symm)

theorem Full.realizes (h : Full v s) (c : Chart 2 m v s) : Realizes m v s := by
  have cp := h.compatible c.twoOne
  refine ⟨cp, fun x hx => (h x hx).out.dup, fun x hx => detect fun r t hrt i j hij => ?_⟩
  have hc : Holds2 v x Formal.curv :=
    Formal.frame_curv.point _ (holds_lift (perfect_actual.mp (h x hx)).2)
  have hz : eval (env2 v x) _ = 0 := hc r t hrt i j hij
  rw [c.formed_eq hx]
  rwa [cp.discrepancy c hx, vert, defect_zero (h x hx), zero_mul, add_zero, sub_eq_zero] at hz

theorem Realizes.riem (h : Realizes m v s) (c : Chart 2 m v s) (hx : x ∈ tube s) :
    frameR m v x = targetR v x := by
  rw [← c.formed_eq hx, (h.tensors _ hx).1, (h.tensors _ hx).2]
  rfl

theorem Realizes.weyl (h : Realizes m v s) (c : Chart 2 m v s) (hx : x ∈ tube s) :
    frameW m v x = x.1.2 • expand (wEnc (v x)) := by
  rw [← expand_pack (c.canon hx), (h.tensors _ hx).2, expand_smul]

theorem gamma_H {H : Mat 4} {y z} (h : ∀ r,
    H.tp.mv (leg r) = (gamma y z r).tp.mv (leg .L)) :
    H = (-y) • sEnc z := by
  entries (defs := [idx, leg, iota, Mat.col, gamma, sEnc, Formal.sBlock, Formal.gBlock, k, q, mu])
    [ss_symm z, fun i => h (idx i)]

theorem Realizes.hessian (h : Realizes m v s) (c : Chart 2 m v s) (hx : x ∈ tube s) :
    frameH m v x = (-x.1.2) • frameS m v x := by
  rw [(h.tensors _ hx).1]
  refine gamma_H fun r => ?_
  rw [c.twoOne.hessian hx, ← h.conn _ hx, connection]

theorem Full.dn {k : ℕ} (h : Full v s) (c : Chart k m v s) (hk : 2 ≤ k) :
    Opt.DNOn k m s := by
  have b : Chart 2 m v s := c.lower (by exact_mod_cast hk)
  have r := h.realizes b
  intro z hz
  obtain ⟨x, hx, rfl⟩ := surjOn_project (fun p hp => (c.region.2 p hp).1) hz
  have p := c.point _ hx
  exact ⟨c.metric _ hz, p.form,
    fun hy => (b.phys_vac hx (p.y ▸ hy)).mpr (r.hessian b hx),
    fun hy => (c.weyl_zero hx).mpr (by rw [r.weyl b hx, ← p.y, hy, zero_smul])⟩

/-! ## Geometric implies perfect -/

namespace Realizes

theorem rotation (h : Realizes m v s) (c : Chart 2 m v s) (hx : x ∈ tube s) (r t) :
    vert v x r t = 0 := by
  have hr : eval (env2 v x) (Formal.discrepancy r t 2 3) = 0 :=
    Formal.rotation_exact.point _ trivial r t
  rw [h.conn.discrepancy c hx, h.riem c hx, show mink.mm spin 2 3 = -1 by
    entries (defs := [mink, spin, iota, J]), mul_neg_one, add_sub_cancel_left, neg_eq_zero] at hr
  exact hr

theorem flat (h : Realizes m v s) (c : Chart 2 m v s) (hx : x ∈ tube s) :
    Holds Formal.flatBracket (actual v x) := by
  have he := (c.twoOne.closed_iff hx).mp (h.conn.closed hx)
  intro r t k
  change defect v x r t k = 0
  rw [pure_vertical (he r t), ← vert, h.rotation c hx, ite_self]

theorem curvature (h : Realizes m v s) (c : Chart 2 m v s) (hx : x ∈ tube s) :
    Holds2 v x Formal.curv := by
  intro r t _ i j _
  change eval (env2 v x) _ = 0
  rw [h.conn.discrepancy c hx, h.riem c hx, h.rotation c hx, zero_mul, add_zero, sub_self]

theorem derivative (h : Realizes m v s) (c : Chart 3 m v s) (hx : x ∈ tube s)
    (r i j k l) :
    eval (env2 v x) (Formal.derR r i j k l) = covR m v x r i j k l := by
  have c2 : Chart 2 m v s := c.lower (by decide)
  have e : eval (env2 v x) (Formal.D r (Formal.target i j k l)) =
      op v r (frameR m v) x i j k l := by
    refine (read_has (c2.reg _ hx) r _).same
      ((((act _ _ (c.covariant hx r).1).at_i i).at_i j).entry k l) c.region hx ?_
    intro y hy
    beta_reduce
    rw [read_T, h.riem c2 hy]
  simp only [Formal.derR, eval_sub, e, eval_up, Formal.eval_sum4, eval_add, eval_mul,
    read_G, read_T, h.conn _ hx, ← h.riem c2 hx]
  rfl

theorem bianchi (h : Realizes m v s) (c : Chart 3 m v s) (hx : x ∈ tube s) :
    Holds2 v x Formal.bianchi := by
  intro r t _ u _ i j _
  change eval (env2 v x) (Formal.bianchiSlot _ _ _ i j) = 0
  simp only [Formal.bianchiSlot, eval_mul, eval_add, Formal.eval_slotLast, h.derivative c hx]
  apply mul_eq_zero_of_right
  exact congrFun (congrFun (c.bianchi hx _ _ _) i) j

theorem perfect_positive (h : Realizes m v s) (c : Chart 3 m v s)
    (hx : x ∈ tube s) (hy : 0 < x.1.2) :
    Perfect v x := by
  have c2 : Chart 2 m v s := c.lower (by decide)
  have hd (x) (hx : x ∈ tube s) : Holds Formal.dup (actual v x) :=
    (Formal.holds_dup _).mpr (h.dup _ hx)
  have hc : Holds2 v x Formal.frameContext :=
    ⟨holds_lift (Formal.holds_unit _), holds_lift (hd _ hx),
      fun r => Formal.holds_D (tangent_all c.region.1 r) hd hx (c2.reg _ hx),
      holds_lift (h.flat c2 hx), h.curvature c2 hx, h.bianchi c hx⟩
  have e : complete.sem (ZeroAt (env2 v x) ∘
      (fun p => Formal.up (Formal.y * Formal.y * Formal.fi * p))) := Formal.recover.point _ hc
  refine perfect_actual.mpr ⟨(c.point _ hx).pos, Eqs.imp (fun p hp => ?_) e⟩
  change eval (env2 v x) _ = 0 at hp
  rw [eval_up, eval_mul, eval_mul, eval_mul, Formal.eval_y, Formal.eval_fi] at hp
  exact (mul_eq_zero.mp hp).resolve_left
    (mul_ne_zero (mul_ne_zero hy.ne' hy.ne') (inv_ne_zero (fpos _).ne'))

end Realizes

theorem full_of_positive (c : Chart 1 m v s) (h : ∀ x ∈ positive s, Perfect v x) :
    Full v s := by
  have hp := Formal.sem_point (fun _ hx => (perfect_actual.mp (h _ hx)).2)
  intro x hx
  refine perfect_actual.mpr ⟨(c.point _ hx).pos, Eqs.imp (fun p he => ?_) hp⟩
  exact extend_eq c.region hx ((Formal.read1_reg (c.reg _ hx)
    (m := 0) (by decide) p).continuousAt) (continuousAt_const (y := 0)) he

theorem Realizes.full (h : Realizes m v s) (c : Chart 3 m v s) : Full v s :=
  full_of_positive (c.lower (by decide)) fun _ hx => h.perfect_positive c hx.1 hx.2

/-! ## Dependence on the vertical lift -/

theorem change_congr {z w} (hf : f z = f w) (hb : bh z = bh w) (he : horiz z = horiz w) :
    changeMat z = changeMat w := by rw [changeMat, changeMat, hf, hb, he]

/-- How much V the lift adds (measured relative to the horizontal
reference connection, and put to zero for the vertical leg). -/
def liftAmount (z : State) : Dir → ℝ
  | .N => (f z)⁻¹ * b z 2
  | .e i => E z i 2
  | .L | .V => 0

theorem op_difference {v w : Field} {x} (hf : f (v x) = f (w x))
    (hb : bh (v x) = bh (w x)) (he : horiz (v x) = horiz (w x))
    (g : Shell → Mat 4) (r : Dir) :
    op v r g x = op w r g x + (liftAmount (v x) r - liftAmount (w x) r) • dv g x := by
  cases r with
  | L | V => rw [liftAmount, liftAmount, sub_self, zero_smul, add_zero]; rfl
  | N =>
    have hd := congrFun (dang_two (f := g)) x
    rw [op, op, liftAmount, liftAmount, hf, ← hd]
    entries (defs := [bh]) [hb]
  | e i =>
    rw [op, op, liftAmount, liftAmount, ← congrFun (dang_two (f := g)) x]
    entries (defs := [horiz]) [congrFun he i]

theorem Chart.same_tet {w : Field} (c : Chart 1 m v s) (d : Chart 1 m w s)
    (he : horizontal v = horizontal w) :
    EqOn (tetrad v) (tetrad w) (tube s) := by
  intro x hx
  have p := c.point _ hx
  have q := d.point _ hx
  simp only [tetrad_eq]
  rw [change_congr (p.opt_f.symm.trans q.opt_f)
    (p.shift_eq.trans q.shift_eq.symm) (congrFun he x)]

/-- Vertical relift: same metric and horizontal frame → lc changes
just by the infinitesimal rotation times the relift amount. -/
theorem Chart.vertical_change {w : Field} (c : Chart 1 m v s) (d : Chart 1 m w s)
    (he : horizontal v = horizontal w) (hx : x ∈ tube s)
    (ax : Axial w x) (r) :
    lc m v r x = lc m w r x + (liftAmount (v x) r - liftAmount (w x) r) • spin := by
  have p := c.point _ hx
  have q := d.point _ hx
  have het := c.same_tet d he
  have ho : op v r (tetrad v) x = op v r (tetrad w) x :=
    tangent_all c.region.1 r hx rfl (p.tet_reg (c.reg _ hx)) (q.tet_reg (d.reg _ hx)) het
  unfold lc spaceC projLeg
  rw [het hx, ho, op_difference (p.opt_f.symm.trans q.opt_f)
    (p.shift_eq.trans q.shift_eq.symm) (congrFun he x),
    show dv (tetrad w) x = _ from (q.tet_spin ax).eq]
  dsimp only
  rw [add_right_comm, Mat.mm_add, Mat.mm_smul, ← Mat.mm_assoc _ _ spin,
    Mat.inv_mm_self q.tet_det, Mat.one_mm]

/-! ## Assembling a state -/

/-- Type of the `horizontal` screen frame field. -/
abbrev Eye := Shell → Mat 2

/-- Ingredients other than the metric, horizontal frame, and χ. -/
abbrev Extras := (ℝ × X 2) × X 2 × Mat 4 × Arr4 4

def topSlots (S : Mat 4) (W : Formal.Ten ℝ) : A
  | .sLL => S 0 0
  | .sL i => S 0 i.succ.succ
  | .ss ij => S ij.fst.succ.succ ij.snd.succ.succ
  | .d i a => W i.castSucc a

def appendV (w : X 2) (z : ℝ) : X 3 := Fin.lastCases z w

def bottomSlots (l : ℝ) (d : X 2) (E χ : Mat 2) (u : ℝ × X 2) (p : X 2)
    (W : Formal.Ten ℝ) : B
  | .F => l
  | .b j => appendV d u.1 j
  | .E i j => appendV (E i) (u.2 i) j
  | .chi ij => χ ij.fst ij.snd
  | .P i => p i
  | .d i a => W i.succ a

def formState (l : ℝ) (d : X 2) (E χ : Mat 2) (r : Extras) : State :=
  (topSlots r.2.2.1 (pack r.2.2.2),
    bottomSlots l d E χ r.1 r.2.1 (pack r.2.2.2))

/-- Assemble a state given metric, horizontal frame and the Extras:
vertical slots (b and E last column), P, Schouten and rescaled Weyl. -/
def assemble (m : Space) (e : Eye) (r : Shell → Extras) : Field := fun x =>
  formState (Real.log (Opt.f (project x) (m (project x)))) (drift x (m (project x)))
    (e x) (shearOf m x (e x)) (r x)

def verticalSlots (z : State) : ℝ × X 2 := (b z 2, fun i => E z i 2)

theorem horiz_form (l d E χ r) : horiz (formState l d E χ r) = E := by
  funext i j
  fin_cases j <;> rfl

theorem bh_form (l d E χ r) : bh (formState l d E χ r) = d := by
  funext i
  fin_cases i <;> rfl

theorem vert_form (l d E χ r) : verticalSlots (formState l d E χ r) = r.1 := by
  rfl

theorem agree_form (l d E χ r) : agree (formState l d E χ r) := by
  intro i
  fin_cases i <;> rfl

theorem w_form (l d E χ r) : wEnc (formState l d E χ r) = pack r.2.2.2 := by
  funext i
  fin_cases i <;> rfl

theorem chi_form (l d E χ r) (hc : χ.Symm) :
    chiMat (formState l d E χ r) = χ := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact hc _ _

def KernelN (S : Mat 4) : Prop := ∀ i, S i 1 = 0

theorem s_form (l d E χ r) (hs : r.2.2.1.Symm) (hk : KernelN r.2.2.1) :
    sEnc (formState l d E χ r) = r.2.2.1 := by
  entries (defs := [sEnc, Formal.sBlock, sLL, sL, ss, formState, topSlots,
    pair, Pair.fst, Pair.snd]) [hs, hk]

theorem state_restore (z : State) (h : agree z) :
    z = (topSlots (sEnc z) (wEnc z),
      bottomSlots (F z) (bh z) (horiz z) (chiMat z) (verticalSlots z) (P z) (wEnc z)) := by
  have hd (i : Fin 3) (a) : z.1 (.d i.succ a) = z.2 (.d i.castSucc a) := by
    fin_cases a
    · exact congrArg Complex.re (h i)
    · exact congrArg Complex.im (h i)
  refine Prod.ext (funext ?_) (funext ?_)
  · intro k
    cases k with
    | sLL => rfl
    | sL i => fin_cases i <;> rfl
    | ss ij => cases ij <;> rfl
    | d i a =>
      fin_cases i
      · rfl
      · rfl
      · exact hd 1 _
      · exact hd 2 _
  · intro k
    cases k with
    | b j => fin_cases j <;> rfl
    | E i j => fin_cases j <;> rfl
    | chi ij => cases ij <;> rfl
    | d i a =>
      fin_cases i
      · exact (hd 0 _).symm
      · rfl
      · rfl
      · rfl
    | _ => rfl

variable {n : ℕ∞}

theorem pack_reg (x) : CAt n pack x :=
  let L : Arr4 4 →ₗ[ℝ] Formal.Ten ℝ :=
    { toFun := pack
      map_add' _ _ := by entries (defs := [pack])
      map_smul' := pack_smul }
  L.toContinuousLinearMap.contDiff.contDiffAt

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

theorem form_reg {t : T} {l d E χ r} (hl : CAt n l t) (hd : CAt n d t)
    (he : CAt n E t) (hc : CAt n χ t) (hr : CAt n r t) :
    CAt n (fun z => formState (l z) (d z) (E z) (χ z) (r z)) t := by
  have W := (pack_reg _).comp _ hr.snd.snd.snd
  have hw (i a) := contDiffAt_pi.mp (contDiffAt_pi.mp W i) a
  have S := CAt.entry hr.snd.snd.fst
  refine (contDiffAt_pi.mpr ?_).prodMk (contDiffAt_pi.mpr ?_)
  · intro k
    cases k with
    | sLL => exact S 0 0
    | sL i => exact S 0 i.succ.succ
    | ss ij => exact S ij.fst.succ.succ ij.snd.succ.succ
    | d i a => exact hw i.castSucc a

  · intro k
    cases k with
    | F => exact hl
    | b j =>
      fin_cases j
      · exact contDiffAt_pi.mp hd 0
      · exact contDiffAt_pi.mp hd 1
      · exact hr.fst.fst
    | E i j =>
      fin_cases j
      · exact he.entry i 0
      · exact he.entry i 1
      · exact contDiffAt_pi.mp hr.fst.snd i
    | chi ij => exact hc.entry ij.fst ij.snd
    | P i => exact contDiffAt_pi.mp hr.snd.fst i
    | d i a => exact hw i.succ a

variable {e : Eye}

theorem assemble_reg (p : Here x) (hm : MetricAt (n+1) m (project x))
    (hf : Opt.Form (project x) (m (project x))) (he : CAt n e x)
    {r} (hr : CAt n r x) :
    CAt n (assemble m e r) x := by
  have hn := hm.lower le_self_add
  exact form_reg (((p.speed_reg hn.reg).comp _ (project_reg x)).log hf.f_pos.ne')
    (p.drift_reg hn) he ((CAt.const (2:ℝ)⁻¹).smul ((p.rate_reg hm.reg).pull he.tp)) hr

/-! ### Explicit extraction formula -/

/-- Starting field for full assembly. Use no vertical lift component. -/
def seed (m : Space) (e : Eye) := assemble m e 0

def offset (f : ℝ) (G : Dir → Mat 4) : ℝ × X 2 :=
  (-f * G .N 3 2, fun i => -G (.e i) 3 2)

def driftP (G : Dir → Mat 4) : X 2 :=
  fun i => G .N i.succ.succ 0

/-- Connection slots of the `seed`, plus Schouten and prescribed
rescaled Weyl `D` (the latter in space coordinates). -/
def aux (m : Space) (e : Eye) (D : Shell → Arr4 4) (x : Shell) : Extras :=
  let v := seed m e
  (offset (f (v x)) (core m v x), driftP (core m v x), frameS m v x,
    (D x).pull (tetrad v x))

/-- Full state prescription: match the tetrad, compute seed connection,
correct the lift (subtract the screen connection), read curvatures. -/
def instantiate (m : Space) (e : Eye) (D : Shell → Arr4 4) :=
  assemble m e (aux m e D)

theorem horizontal_assemble (m e r) : horizontal (assemble m e r) = e :=
  funext fun _ => horiz_form ..

theorem point_assemble (p : Here x) (hf : Opt.Form (project x) (m (project x)))
    (hd : 0 < (e x).det) (ho : (celestial m x).pull (e x).tp = Mat.one 2)
    (r) : Point x (m (project x)) (assemble m e r x) := by
  have he := congrFun (horizontal_assemble m e r) x
  unfold horizontal at he
  refine p.mkPoint ?_ hf (Real.exp_log hf.f_pos).symm (bh_form ..) ?_
  · rwa [← det_horiz, he]
  · rw [he]; exact ho

theorem offset_reg {t : T} {f} {G : T → Dir → Mat 4} (hf : CAt n f t)
    (hg : ∀ r, CAt n (fun z => G z r) t) :
    CAt n (fun z => offset (f z) (G z)) t :=
  (hf.neg.mul ((hg _).entry _ _)).prodMk
    (contDiffAt_pi.mpr fun i => ((hg (.e i)).entry _ _).neg)

theorem driftP_reg {t : T} {G : T → Dir → Mat 4} (hg : ∀ r, CAt n (fun z => G z r) t) :
    CAt n (fun z => driftP (G z)) t :=
  contDiffAt_pi.mpr fun _ => (hg _).entry _ _

variable {D : Shell → Arr4 4}

theorem aux_reg (p : Point x (m (project x)) (seed m e x))
    (hm : MetricAt (n+2) m (project x))
    (hs : CAt (n+1) (seed m e) x) (hd : CAt n D x) :
    CAt n (aux m e D) x := by
  have h := hs.lower le_self_add
  have ht := p.tet_reg h
  have hg (r) : CAt n (fun z => core m (seed m e) z r) x :=
    lc_reg p hs (hm.lower (by rw [show n+2 = n+1+1 by rw [add_assoc]; rfl]; exact le_self_add)) r
  have hS : CAt n (fun z => schouten m (project z)) x :=
    (schouten_reg hm.reg hm.det).comp x (project_reg x)
  exact (offset_reg (f_reg h) hg).prodMk ((driftP_reg hg).prodMk
    ((hS.pull ht).prodMk (hd.pull4 ht)))

/-! ## Verifying the extraction -/

/-- Geometric setting. -/
structure Scene (k : ℕ) (m : Space) (s : Set Plane) : Prop where
  high : 3 ≤ k
  region : Region s
  dn : Opt.DNOn (k+2) m s

/-- Division for Weyl. D in space coordinates. -/
structure Divides (k : ℕ) (m : Space) (s : Set Plane) (D : Shell → Arr4 4) : Prop where
  dreg : COn k D (tube s)
  weyl : ∀ x ∈ tube s, StableAttractors.weyl m (project x) = x.1.2 • D x

/-- A parallel horizontal frame from which all slots can be read. -/
structure Given (k : ℕ) (m : Space) (e : Eye) (D : Shell → Arr4 4) (s : Set Plane) : Prop
    extends Scene k m s, Divides k m s D where
  reg : COn ((k:ℕ∞)+1) e (tube s)
  det : ∀ x ∈ tube s, 0 < (e x).det
  ortho : ∀ x ∈ tube s, (celestial m x).pull (e x).tp = Mat.one 2
  parallel : ∀ x ∈ tube s, dy e x = (e x).mm (logarithmic m x)
  spin : ∀ x ∈ tube s, dv e x = vertical (e x)

variable {k : ℕ}

theorem Scene.band (a : Scene k m s) (hx : x ∈ tube s) : Opt.DNAt (k+2) m (project x) :=
  a.dn _ (base_proj a.region hx)

theorem Scene.metric (a : Scene k m s) (hx : x ∈ tube s) : MetricAt (((k:ℕ∞)+1)+1) m (project x) := by
  convert (a.band hx).metric using 1
  rw [Nat.cast_add, Nat.cast_ofNat, add_assoc]
  rfl

namespace Given
variable (a : Given k m e D s)
include a

theorem seedChart : Chart ((k:ℕ∞)+1) m (seed m e) s where
  region := a.region
  reg x hx := assemble_reg (here a.region hx) (a.metric hx)
    (a.band hx).form (a.reg _ hx) (CAt.const _)
  point x hx := point_assemble (here a.region hx) (a.band hx).form
    (a.det _ hx) (a.ortho _ hx) _
  metric z hz := (a.dn z hz).metric.lower (by exact_mod_cast Nat.le_succ (k+1))

theorem chart : Chart k m (instantiate m e D) s := by
  have sc := a.seedChart
  have b := sc.lower le_self_add
  refine ⟨a.region, ?_, fun x hx => point_assemble (here a.region hx) (a.band hx).form
    (a.det _ hx) (a.ortho _ hx) _, b.metric⟩
  intro x hx
  exact assemble_reg (here a.region hx) (sc.atProj hx) (a.band hx).form
    ((a.reg _ hx).lower le_self_add)
    (aux_reg (sc.point _ hx) (by simpa only [add_assoc, one_add_one_eq_two] using a.metric hx)
      (sc.reg _ hx) (a.dreg _ hx))

end Given

theorem kernel_alg {H S : Mat 4} {y : ℝ} {G : Dir → Mat 4}
    (hh : ∀ r, H.tp.mv (leg r) = (G r).tp.mv (leg .L))
    (hs : ∀ r, both (G r) mink = 0)
    (he : H = (-y) • S) (hy : 0 < y) : KernelN S := by
  have hk : KernelN H := by
    entries (defs := [leg, idx, iota, Mat.col, both, mink])
      [fun i => hh (idx i), fun i => hs (idx i)]
  rw [he] at hk
  exact fun i => (mul_eq_zero.mp (hk i)).resolve_left (neg_ne_zero.mpr hy.ne')

theorem Chart.hess_sol (c : Chart 2 m v s) (hk : 2 ≤ k) (hm : Opt.DNOn k m s)
    (hx : x ∈ tube s) : frameH m v x = (-x.1.2) • frameS m v x := by
  rw [frameH, frameS, hess_dn c.region hk hm (base_proj c.region hx),
    Mat.smul_pull, (c.point _ hx).y]

theorem Chart.kernelN (c : Chart 2 m v s) (hk : 2 ≤ k) (hm : Opt.DNOn k m s)
    (hx : x ∈ tube s) : KernelN (frameS m v x) := by
  have hp (z) (hz : z ∈ positive s) : KernelN (frameS m v z) :=
    kernel_alg (G := core m v z) (c.twoOne.hessian hz.1) (c.twoOne.skew hz.1)
      (c.hess_sol hk hm hz.1) hz.2

  have mv := c.atProj hx
  have u : CAt 0 (frameS m v) x :=
    CAt.pull ((schouten_reg mv.reg mv.det).comp x (project_reg _))
      ((c.point _ hx).tet_reg ((c.reg _ hx).lower bot_le))
  exact fun i => extend_eq c.region hx ((u.entry i 1).continuousAt)
    (continuousAt_const (y := 0)) (fun _ hz => hp _ hz i)

theorem rate_symm (hm : MetricAt 1 m (project x)) : (rate m x).Symm := by
  have hf : (fderiv ℝ m (project x) (Opt.L (project x))).Symm := by
    rw [fderiv_eq_sum]
    intro i j
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun a _ => congrArg (_ • ·) (pd_symm hm.symm a i j)
  exact hf.pull _

theorem shear_symm (hm : MetricAt 1 m (project x)) (E) :
    (shearOf m x E).Symm :=
  ((rate_symm hm).pull _).smul _

/-- Any seed-frame connection compatible with the shear transport,
Hessian, and chosen slots yields the prescribed gamma after the
vertical correction. Uses only matrix algebra. -/
theorem adjust_alg {G : Dir → Mat 4} {y : ℝ} {z : State}
    (hh : ∀ r, ((-y) • sEnc z).tp.mv (leg r) = (G r).tp.mv (leg .L))
    (hs : ∀ r, both (G r) mink = 0)
    (hv : G .V = spin)
    (he : ∀ i j, tors G (.e i) (.e j) 1 = 0)
    (hl : ∀ i, tors G .L (.e i) = -iota.mv (chi z i))
    (hb : verticalSlots z = offset (f z) G)
    (hp : P z = driftP G) :
    ∀ r, gamma y z r = G r + liftAmount z r • spin := by
  refine onto_dir.forall.mpr ?_
  have hb1 : b z 2 = -f z * G .N 3 2 := congrArg Prod.fst hb
  have hb2 : ∀ i, E z i 2 = -G (.e i) 3 2 := congrFun (congrArg Prod.snd hb)
  entries +deep (defs := [idx, gamma, Formal.gBlock, Formal.sBlock, sEnc, k, q, mu, tors,
    spin, iota, J, mink, both, leg, Mat.col, liftAmount, driftP])
    [hb1, hb2, hp, (fpos z).ne', chi_symm z, ss_symm z, hv, he, hl, fun i => hh (idx i),
      fun i => hs (idx i)]

theorem seed_zero (m e x r) : liftAmount (seed m e x) r = 0 := by
  cases r
  · rfl
  · rfl
  · exact mul_zero _
  · rfl

theorem horizontal_seed (m e) : horizontal (seed m e) = e := horizontal_assemble ..

theorem horizontal_inst (m e D) : horizontal (instantiate m e D) = e :=
  horizontal_assemble ..

namespace Given
variable (a : Given k m e D s)
include a

theorem instChart : Chart 3 m (instantiate m e D) s :=
  a.chart.lower (by exact_mod_cast a.high)

theorem seed2 : Chart 2 m (seed m e) s :=
  a.seedChart.lower (by exact_mod_cast (show 2 ≤ k+1 by have := a.high; omega))

theorem seedAxial (hx : x ∈ tube s) : Axial (seed m e) x := by
  apply a.seed2.twoOne.axial hx
  rw [horizontal_seed, a.spin _ hx]

theorem seedPar (hx : x ∈ tube s) : Parallel m (seed m e) x := by
  rw [Parallel, horizontal_seed]
  exact a.parallel _ hx

theorem instS (hx : x ∈ tube s) :
    sEnc (instantiate m e D x) = frameS m (seed m e) x :=
  s_form _ _ _ _ _ (a.seed2.frameS_symm hx)
    (a.seed2.kernelN (by omega) a.dn hx)

omit a in
theorem sameEye : horizontal (instantiate m e D) = horizontal (seed m e) := by
  rw [horizontal_seed, horizontal_inst]

theorem compatible : Compatible m (instantiate m e D) s := by
  intro x hx r
  have c := a.seed2.twoOne
  have hax := a.seedAxial hx
  have chiEq : shear m (seed m e) x = chiMat (instantiate m e D x) := by
    unfold shear
    rw [horizontal_seed]
    exact (chi_form _ _ _ _ _ (shear_symm (c.atProj hx) _)).symm
  rw [(a.instChart.lower (by decide : (1 : ℕ∞) ≤ 3)).vertical_change c
    sameEye hx hax, seed_zero, sub_zero]
  refine adjust_alg (G := core m (seed m e) x) (fun r => ?_) (c.skew hx)
    ((c.point _ hx).lc_V hax) (c.tors_ee hx) (fun i => ?_) ?_ rfl _
  · rw [a.instS hx, ← a.seed2.hess_sol (by omega) a.dn hx]
    exact c.hessian hx _
  · rw [c.tors_L hx (a.seedPar hx), chiEq]
  · exact (vert_form ..).trans (congrArg (offset · _) ((c.point _ hx).opt_f.symm.trans
      (a.instChart.point _ hx).opt_f))

theorem realizes : Realizes m (instantiate m e D) s := by
  refine ⟨a.compatible, fun _ _ => agree_form _ _ _ _ _, fun x hx => ?_⟩
  have te := (a.instChart.lower (by decide : (1:ℕ∞) ≤ 3)).same_tet a.seed2.twoOne
    sameEye hx
  have he : wEnc (instantiate m e D x) = pack ((D x).pull (tetrad (seed m e) x)) :=
    w_form ..
  rw [frameS, frameW, te, ← frameS, a.instS hx,
    he, a.weyl _ hx, Arr4.smul_pull, pack_smul]
  exact ⟨rfl, rfl⟩

theorem solves : Sol k (instantiate m e D) s :=
  ⟨a.chart.reg, a.realizes.full a.instChart⟩

end Given

/-! ## Reconstruction away from y zero

Used in quantitative comparison. Only two derivatives needed for this
direction. -/

def paid (m : Space) (x : Shell) : Arr4 4 :=
  x.1.2⁻¹ • StableAttractors.weyl m (project x)

theorem paid_weyl (m : Space) (hy : 0 < x.1.2) :
    StableAttractors.weyl m (project x) = x.1.2 • paid m x := (smul_inv_smul₀ hy.ne' _).symm

/-- Comparison to seed in the reverse direction. -/
theorem offset_alg {G : Dir → Mat 4} {z : State} {y}
    (h : ∀ r, gamma y z r = G r + liftAmount z r • spin) :
    verticalSlots z = offset (f z) G ∧ P z = driftP G := by
  have hz : G .N 3 2 + (f z)⁻¹ * b z 2 = 0 := by
    entries (defs := [spin, liftAmount, iota, J, gamma, Formal.gBlock]) [h .N]
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · change b z 2 = -f z * G .N 3 2
    rw [eq_neg_of_add_eq_zero_left hz, neg_mul_neg, ← mul_assoc,
      mul_inv_cancel₀ (fpos z).ne', one_mul]
  · change (fun i => E z i 2) = _
    entries (defs := [spin, liftAmount, iota, J, gamma, Formal.gBlock, offset]) [fun i => h (.e i)]
  · entries (defs := [spin, iota, J, gamma, Formal.gBlock, driftP]) [h .N]

theorem Chart.seedChart (c : Chart 2 m v s) : Chart 1 m (seed m (horizontal v)) s where
  region := c.region
  reg x hx := assemble_reg (here c.region hx) (c.atProj hx)
    (c.point _ hx).form (horiz_reg (c.twoOne.reg x hx)) (CAt.const _)
  point x hx :=
    let p := c.point x hx
    point_assemble (e := horizontal v) p.toHere p.form
      (by rw [horizontal, det_horiz]; exact p.pos) p.section_ortho 0
  metric := c.twoOne.metric

/-- Any solution on a Chart is necessarily given (y > 0) by
the extraction formula. -/
theorem reconstruct (c : Chart 2 m v s) (h : Full v s)
    (hx : x ∈ tube s) (hy : 0 < x.1.2) :
    v x = instantiate m (horizontal v) (paid m) x := by
  let e := horizontal v
  have d := c.seedChart
  have hE := (horizontal_seed m e).symm
  have p := c.point _ hx
  have q := d.point _ hx
  have t := c.twoOne.same_tet d hE hx
  have hv := h x hx
  have hR := h.realizes c
  have ax := face_axial (c.twoOne.reg _ hx) hv.out.toFaceAt
  have ad : Axial (seed m e) x := by
    apply d.axial hx
    rw [← hE]
    exact ax.screen.eq

  have gEq (r) : gamma x.1.2 (v x) r =
      core m (seed m e) x r + liftAmount (v x) r • spin := by
    rw [← connection, hR.conn x hx, c.twoOne.vertical_change d hE hx ad,
      seed_zero, sub_zero, core]
  obtain ⟨vo, po⟩ := offset_alg gEq
  rw [← p.opt_f, q.opt_f] at vo
  have vs : sEnc (v x) = frameS m (seed m e) x := by
    rw [← (hR.tensors _ hx).1, frameS, t, frameS]
  have vw : wEnc (v x) = pack ((paid m x).pull (tetrad (seed m e) x)) := by
    rw [← t, paid, Arr4.smul_pull, ← frameW, pack_smul,
      (hR.tensors _ hx).2, inv_smul_smul₀ hy.ne']
  have lf : F (v x) = Real.log (Opt.f (project x) (m (project x))) := by
    rw [p.opt_f, f, Real.log_exp]
  have ch : chiMat (v x) = shearOf m x (e x) :=
    (read_shear c.region c.point hx (c.twoOne.atProj hx).reg hv (c.twoOne.reg _ hx)).symm
  refine (state_restore _ hv.out.dup).trans ?_
  rw [vs, vw, lf, p.shift_eq, ch, vo, po]
  rfl

/-! ## Reading the gauge on Scri

If the horizontal frame is chosen to be the reference one on normalized
Scri, all remaining gauge conditions follow automatically.
-/

theorem normal_state (p : Point x (m (project x)) (v x)) (hn : Opt.Normal m (project x)) :
    F (v x) = 0 ∧ bh (v x) = 0 := by
  have h := p.form.du_N
  rw [hn.speed, Opt.du_U p.ret_neg, eq_comm, inv_eq_one] at h
  constructor
  · rw [p.opt_f, f, Real.exp_eq_one_iff] at h
    exact h
  · have hu : (bg x).mv ![0, 1, 0, 0] = Opt.U (project x) := by entries (defs := [bg])
    rw [p.shift_eq, drift, h, hn.speed, one_smul, ← hu, Mat.inv_mv_mv p.bg_det]
    entries (defs := [iota])

theorem slot_tan (c : Chart 1 m v s)
    {t : Set Plane} (h : t ⊆ s) (hx : x ∈ tube t)
    {r} (hr : Tangent t r) (i : iz) {a}
    (hi : ∀ z ∈ tube t, (v z).2 i = a) :
    (op v r v x).2 i = 0 := by
  have p := (act v r (c.reg x ⟨h hx.1, hx.2⟩)).linear (projection (.inr i))
  exact p.eq.symm.trans <| (hr hx (show v x = v x from rfl)
    p.reg (CAt.const a) (fun _ hz => hi _ hz)).trans (op_const ..)

section
variable (c : Chart 1 m v s) (hf : Full v s)
    {t : Set Plane} (h : t ⊆ s) (ht : Tangent t .N)
    (hy : ∀ x ∈ tube t, x.1.2 = 0)
    (hn : ∀ x ∈ tube t, Opt.Normal m (project x))
    (he : ∀ x ∈ tube t, horiz (v x) = Mat.one 2)
include c hf h ht hy hn he

theorem gauge_seed (hx : x ∈ tube t) :
    F (v x) = 0 ∧ P (v x) = 0 ∧ b (v x) = 0 ∧
      ∀ i j, E (v x) i j = if i.castSucc = j then 1 else 0 := by
  have hm z (hz : z ∈ tube t) := normal_state (c.point z ⟨h hz.1, hz.2⟩) (hn z hz)
  obtain ⟨hF, hb⟩ := hm x hx
  have h1 : f (v x) = 1 := by rw [f, hF, Real.exp_zero]
  have hF' i : F (DN.e v x i) = 0 :=
    slot_tan c h hx (tangent_e i) .F (fun _ hz => (hm _ hz).1)
  have hb' i : bh (DN.e v x i) = 0 :=
    funext fun j => slot_tan c h hx (tangent_e i) (.b j.castSucc)
      (fun _ hz => congrFun (hm _ hz).2 j)
  have dE {r} (hr : Tangent t r) : horiz (op v r v x) = 0 :=
    funext fun i => funext fun j => slot_tan c h hx hr (.E i j.castSucc)
      (fun _ hz => congrFun (congrFun (he _ hz) i) j)
  have dEN : horiz (N v x) = 0 := dE ht
  have dEe i : horiz (DN.e v x i) = 0 := dE (tangent_e i)
  have q := hf x ⟨h hx.1, hx.2⟩
  refine ⟨hF, ?_, ?_, ?_⟩
  · entries (defs := [lapse, DN.q]) [hy x hx, hF', q.inc.lapse_eq]
  · entries (defs := [horiz, bh, twist, cross3, mu]) (rw := [h1])
      [hy x hx, hb, hb', he x hx, dEN, q.inc.twist_eq 0 1]
  · entries (defs := [horiz, gauss, cross3]) [he x hx, dEe, q.corner.gauss_eq]

theorem gauge_step (hx : x ∈ tube t) :
    ss (v x) 0 0 + ss (v x) 1 1 = 1 ∧ trChi (du v x) = 1 := by
  have hm z (hz : z ∈ tube t) := gauge_seed c hf h ht hy hn he hz
  obtain ⟨hF, hP, hb, hE⟩ := hm _ hx
  have q := hf x ⟨h hx.1, hx.2⟩
  have dP i : P (DN.e v x i) = 0 :=
    funext fun j => slot_tan c h hx (tangent_e i) (.P j)
      (fun _ hz => congrFun (hm _ hz).2.1 j)
  have dE i j k : E (DN.e v x i) j k = 0 :=
    slot_tan c h hx (tangent_e i) (.E j k) (fun _ hz => (hm _ hz).2.2.2 j k)
  have tr : ss (v x) 0 0 + ss (v x) 1 1 = 1 := by
    entries (defs := [gauss, cross3, cEE, mu, wedge]) (rw := [hE])
      [hy x hx, dE, q.corner.gauss_eq 2]
  refine ⟨tr, ?_⟩
  rw [← show N v x = du v x by simp [N, hb, f, hF]]
  entries (defs := [ric, mu, trChi]) [tr, hy x hx, dP, hP, q.inc.ric_eq]

theorem gauge (hx : x ∈ tube t)
    (seg : ∀ u ∈ uIcc (-1) x.1.1, (u, x.1.2) ∈ t) :
    Gauge x.1.1 (v x) := by
  have hm {z} (hz : z ∈ tube t) : z ∈ tube s := ⟨h hz.1, hz.2⟩
  obtain ⟨hF, hP, hb, hE⟩ := gauge_seed c hf h ht hy hn he hx
  have step z (hz : z ∈ tube t) := gauge_step c hf h ht hy hn he hz
  refine ⟨hE, congrFun hb, hF, congrFun hP, ?_, (step _ hx).1⟩
  let p (u : ℝ) : Shell := ((u, x.1.2), x.2)
  have hp u (hu : u ∈ uIcc (-1) x.1.1) : p u ∈ tube t := ⟨seg u hu, hx.2⟩
  let tr := projection (.inr (.chi .xx)) + projection (.inr (.chi .yy))
  let g u := trChi (v (p u))
  have hd u (hu : u ∈ uIcc (-1) x.1.1) : HasDerivAt g 1 u := by
    have z := hp u hu
    have H : HasDerivAt (v ∘ p) (du v (p u)) u :=
      hasDerivAt_u ((c.reg _ (hm z)).differentiableAt (by decide))
    have H' : HasDerivAt (fun u => trChi (v (p u))) (trChi (du v (p u))) u :=
      tr.hasFDerivAt.comp_hasDerivAt u H
    rwa [(step _ z).2] at H'
  have z := hp _ left_mem_uIcc
  have q := c.point _ (hm z)
  obtain ⟨i, j, hp'⟩ := q.exists_pair
  have hor := (hn _ z).horizon q.u i j hp'
  have hv : Sol 1 v s := ⟨by rw [Nat.cast_one]; exact c.reg, hf⟩
  have g0 : g (-1) = -1 :=
    (read_trace c.region le_rfl hv c.matchesRel (hm z) (c.atProj (hm z)).reg hp').symm.trans hor
  have dc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 1) hd
    intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, g0, sub_left_inj] at dc
  exact dc.symm

end

theorem gauge_face (c : Chart 1 m v s) (hf : Full v s)
    {a b d : ℝ} (hs : s = Icc a b ×ˢ Icc 0 d)
    (hab : -1 ∈ Icc a b)
    (hn : ∀ z ∈ base s, uncY z = 0 → Opt.Normal m z)
    (he : ∀ x ∈ tube s, x.1.2 = 0 → horiz (v x) = Mat.one 2)
    (hx : x ∈ tube s) (hy : x.1.2 = 0) :
    Gauge x.1.1 (v x) := by
  have hxu : x.1.1 ∈ Icc a b := (hs ▸ hx.1 : x.1 ∈ Icc a b ×ˢ Icc 0 d).1
  have hab' : a < b := by
    by_contra! h
    have := c.region.1 hx.1
    rw [hs, interior_prod_eq, interior_Icc, Ioo_eq_empty_of_le h, empty_prod, closure_empty] at this
    exact this
  let t := Icc a b ×ˢ ({x.1.2} : Set ℝ)
  have ht : Tangent t .N := by
    unfold t
    rw [← uIcc_of_le hab'.le]
    exact tangent_N_line hab'.ne
  have h : t ⊆ s := by
    rw [hs] at hx ⊢
    exact fun z hz => ⟨hz.1, (show z.2 = x.1.2 from hz.2).symm ▸ hx.1.2⟩
  have hm {z} (hz : z ∈ tube t) : z ∈ tube s := ⟨h hz.1, hz.2⟩
  have h0 z (hz : z ∈ tube t) : z.1.2 = 0 :=
    (show z.1.2 = x.1.2 from hz.1.2).trans hy

  have h1 z (hz : z ∈ tube t) := hn _ (base_proj c.region (hm hz))
    ((c.point _ (hm hz)).y.trans (h0 _ hz))
  have h2 z (hz : z ∈ tube t) := he _ (hm hz) (h0 _ hz)
  have xt : x ∈ tube t := ⟨⟨hxu, rfl⟩, hx.2⟩
  exact gauge c hf h ht h0 h1 h2 xt (fun _ hu =>
    ⟨ordConnected_Icc.uIcc_subset hab hxu hu, rfl⟩)

end Geom
end
end

/-!
# Horizontal gauge, division at Scri, extraction

Completes the geometric correspondence by constructing a parallel
horizontal frame. We let each outgoing ray start at a prescribed
section and with a preliminary choice of basis. On this section
normalize the frame using the positive square root. Integrate
a linear ODE on each ray to get regular parallel frames throughout.
Check rotation condition by a homogeneous ODE. Also divide Weyl
using its vanishing at Scri when appropriate.
-/

@[expose] public section
noncomputable section

namespace Geom

open Set

/-! ## Symmetric orthogonalization on the screen -/

namespace Polar

def area (A : Mat 2) := Real.sqrt A.det
def discr (A : Mat 2) := A.tr + 2 * area A
def root (A : Mat 2) := (Real.sqrt (discr A))⁻¹ • (A + area A • Mat.one 2)

variable {A : Mat 2}

theorem area_pos (h : A.PosDef) : 0 < area A :=
  Real.sqrt_pos.2 h.det_pos

theorem discr_pos (h : A.PosDef) : 0 < discr A := by
  have htr : 0 < A.tr := h.toMatrix.trace_pos
  exact add_pos htr (mul_pos zero_lt_two (area_pos h))

theorem root_pos (h : A.PosDef) : (root A).PosDef :=
  (h.add (Mat.PosDef.one.smul (area_pos h))).smul
    (inv_pos.mpr (Real.sqrt_pos.mpr (discr_pos h)))

theorem det_two (A : Mat 2) : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A.toMatrix

theorem square (h : A.PosDef) : (root A).mm (root A) = A := by
  have hp : area A ^ 2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
    (Real.sq_sqrt h.det_pos.le).trans (det_two A)
  have hsq : (A + area A • Mat.one 2).mm (A + area A • Mat.one 2) = discr A • A := by
    entries (defs := [discr]) [hp]
  have hd := discr_pos h
  rw [root, Mat.smul_mm, Mat.mm_smul, hsq, smul_smul, ← mul_inv, ← pow_two,
    Real.sq_sqrt hd.le, inv_smul_smul₀ hd.ne']

theorem root_one : root (Mat.one 2) = Mat.one 2 := by
  have h : (Mat.one 2).tr = 2 := by entries
  norm_num [root, discr, area, h]
  rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  entries

variable {n : ℕ∞}

theorem root_reg (h : A.PosDef) : CAt n root A := by
  have ha : CAt n area A := (CAt.det contDiffAt_id).sqrt h.det_pos.ne'
  have hd : CAt n discr A := (CAt.tr contDiffAt_id).add (contDiffAt_const.mul ha)
  have hp := discr_pos h
  exact ((hd.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul
    (contDiffAt_id.add (ha.smul contDiffAt_const))

end Polar

open Polar

/-- Symmetric orthogonalization of basis given by rows of A, w.r.t. G. -/
def normalize (G A : Mat 2) : Mat 2 := (root (G.pull A.tp)).inv.mm A

variable {G A : Mat 2} {n : ℕ∞}

theorem gram_pos (hg : G.PosDef) (ha : A.det ≠ 0) : (G.pull A.tp).PosDef :=
  hg.pull (by rwa [Mat.det_tp])

theorem normalize_det (hg : G.PosDef) (ha : 0 < A.det) : 0 < (normalize G A).det := by
  rw [normalize, Mat.det_mm]
  exact mul_pos (root_pos (gram_pos hg ha.ne')).inv.det_pos ha

private theorem congr_normalize (hp : A.PosDef) :
    A.pull (root A).inv.tp = Mat.one 2 := by
  have r := root_pos hp
  have h : (root A).mm (root A) = A := square hp
  rw [Mat.pull, Mat.tp_tp, r.inv.symm.tp_eq]
  nth_rw 2 [← h]
  rw [Mat.mm_assoc (root A), Mat.mm_inv r.det, Mat.mm_one, Mat.inv_mm_self r.det]

theorem normalize_ortho (hg : G.PosDef) (ha : A.det ≠ 0) :
    G.pull (normalize G A).tp = Mat.one 2 := by
  rw [normalize, Mat.tp_mm, Mat.pull_mm]
  exact congr_normalize (gram_pos hg ha)

theorem normalize_eq (h : G.pull A.tp = Mat.one 2) : normalize G A = A := by
  simp [normalize, h, root_one]

theorem normalize_pos (hg : G.PosDef) : (normalize G (Mat.one 2)).PosDef := by
  simpa [normalize] using (root_pos hg).inv

theorem normalize_reg (hg : G.PosDef) (ha : A.det ≠ 0) :
    CAt n (Function.uncurry normalize) (G, A) := by
  have hp := gram_pos hg ha
  have hr : CAt n (fun p : Mat 2 × Mat 2 => root (p.1.pull p.2.tp)) (G, A) :=
    (root_reg hp).comp (G, A) (f := fun p => p.1.pull p.2.tp)
      (CAt.pull contDiffAt_fst (CAt.tp contDiffAt_snd))
  exact (hr.matInv (root_pos hp).det).mm contDiffAt_snd

/-! ## Vertical rotation -/

/-- Correct vertical derivative for an angular matrix. -/
def Turns (g : Eye) (x : Shell) : Prop :=
  Has 0 .V x g (vertical (g x))

namespace Turns

variable {x : Shell} {g h : Eye}

theorem step (hg : Turns g x) : Has 0 .V x g (vertical (g x)) := hg

theorem id (x) : Turns (fun _ => Mat.one 2) x :=
  (Has.const ..).change (by simp [vertical])

theorem mm (hg : Turns g x) (hh : Turns h x) :
    Turns (fun z => (g z).mm (h z)) x :=
  (hg.step.mm hh.step).change (by entries (defs := [vertical]))

theorem add (hg : Turns g x) (hh : Turns h x) :
    Turns (fun z => g z + h z) x :=
  (hg.step.add hh.step).change (by entries (defs := [vertical]))

theorem scale (hg : Turns g x) {u : Shell → ℝ} (hu : Has 0 .V x u 0) :
    Turns (fun z => u z • g z) x :=
  (hu.smul hg.step).change (by entries (defs := [vertical]))

theorem tp (hg : Turns g x) : Turns (fun z => (g z).tp) x :=
  hg.step.tp.change (by entries (defs := [vertical, J]))

theorem pull (hg : Turns g x) (hh : Turns h x) :
    Turns (fun z => (g z).pull (h z)) x :=
  hh.tp.mm (hg.mm hh)

theorem inv (hg : Turns g x) (hd : (g x).det ≠ 0) :
    Turns (fun z => (g z).inv) x := by
  refine (hg.step.inv hd).change ?_
  rw [vertical, Mat.sub_mm, Mat.mm_assoc J, Mat.mm_inv hd, Mat.mm_one, Mat.mm_sub,
    ← Mat.mm_assoc, ← Mat.mm_assoc, Mat.inv_mm_self hd, Mat.one_mm, neg_sub]
  rfl

theorem det (hg : Turns g x) : Has 0 .V x (fun z => (g z).det) 0 := by
  have f := hg.step.entry
  simp_rw [det_two]
  exact (((f 0 0).mul (f 1 1)).sub ((f 0 1).mul (f 1 0))).change
    (by entries (defs := [vertical]))

theorem tr (hg : Turns g x) : Has 0 .V x (fun z => (g z).tr) 0 :=
  (Has.sum fun i => hg.step.entry i i).change (by entries (defs := [vertical]))

theorem root (hg : Turns g x) (hp : (g x).PosDef) : Turns (fun z => root (g z)) x := by
  have ha : Has 0 .V x (fun z => Polar.area (g z)) 0 :=
    (hg.det.compose (contDiffAt_id.sqrt hp.det)).change (map_zero _)
  have hd : Has 0 .V x (fun z => discr (g z)) 0 :=
    (hg.tr.add ((Has.const _ _ _ 2).mul ha)).change (by simp)
  have p := discr_pos hp
  have hc := hd.compose ((contDiffAt_id.sqrt p.ne').inv (Real.sqrt_pos.mpr p).ne')
  exact (hg.add ((id x).scale ha)).scale (hc.change (map_zero _))

theorem normalize (hg : Turns g x) (hh : Turns h x)
    (hp : (g x).PosDef) (hd : (h x).det ≠ 0) :
    Turns (fun z => normalize (g z) (h z)) x :=
  let p := gram_pos hp hd
  (((hg.pull hh.tp).root p).inv (root_pos p).det).mm hh

theorem congr {s : Set Plane} (hg : Turns g x) (hx : x ∈ tube s)
    (hr : CAt 1 h x) (he : EqOn h g (tube s)) : Turns h x :=
  ⟨hr, (tangent_V hx (show (0 : Field) x = (0 : Field) x from rfl) hr hg.step.reg he).trans
    (hg.step.eq.trans (congrArg _ (he hx).symm))⟩

end Turns

/-! ## Parallel frame ODE
Setting and generic transports. -/

-- Use start time as function of u only

def when (y₀ : ℝ → ℝ) (x : Shell) := y₀ x.1.1

open Travel (kY)

def edge (s : Set Plane) (y₀ : ℝ → ℝ) : Set Plane :=
  {z ∈ s | z.2 = y₀ z.1}

/-- Can travel along each outgoing ray to y = y₀(u). -/
structure Ruled (s : Set Plane) (y₀ : ℝ → ℝ) : Prop where
  smooth : COn ⊤ (when y₀) (tube s)
  line : ∀ x ∈ tube s, ∀ t ∈ uIcc (when y₀ x) (kY.time x), kY.set x t ∈ tube s

variable {s : Set Plane} {y₀ : ℝ → ℝ} {x : Shell}
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {F : Shell → T → T} {g : Shell → T}

theorem edge_sub : tube (edge s y₀) ⊆ tube s := fun _ hx => ⟨hx.1.1, hx.2⟩

theorem evolve_edge : EqOn (kY.evolve F (when y₀) g) g (tube (edge s y₀)) :=
  fun _ hx => kY.evolve_start hx.1.2

/-- Regularity of a (possibly nonlinear) ODE field. -/
def FieldReg (s : Set Plane) (n : ℕ∞) (F : Shell → T → T) : Prop :=
  ∀ x ∈ tube s, ∀ z, CAt n (Function.uncurry F) (x, z)

/-- Frame-friendly format (L = −∂y). -/
def Follows (s : Set Plane) (F : Shell → T → T) (g : Shell → T) : Prop :=
  ∀ x ∈ tube s, Has 0 .L x g (-F x (g x))

theorem follows_const (c : T) (h : ∀ x ∈ tube s, F x c = 0) :
    Follows s F (fun _ => c) :=
  fun x hx => (Has.const ..).change (by rw [h x hx, neg_zero])

theorem Follows.dy_eq (hg : Follows s F g) (hx : x ∈ tube s) :
    dy g x = F x (g x) := neg_injective (hg x hx).eq

namespace Ruled

theorem start (r : Ruled s y₀) (hx : x ∈ tube s) :
    kY.set x (when y₀ x) ∈ tube (edge s y₀) :=
  ⟨⟨(r.line _ hx _ left_mem_uIcc).1, rfl⟩, hx.2⟩

theorem evolve [CompleteSpace T] (r : Ruled s y₀) (hn : 1 ≤ n)
    (hf : FieldReg s n F) (ha : ∀ x, RadAff (F x))
    (hg : COn n g (tube (edge s y₀))) :
    COn n (kY.evolve F (when y₀) g) (tube s) ∧
      Follows s F (kY.evolve F (when y₀) g) := by
  have h (x) (hx : x ∈ tube s) :=
    kY.evolve_smooth hn ((r.smooth x hx).lower le_top) (fun _ _ => rfl)
      (hg _ (r.start hx)) (fun t ht => hf _ (r.line x hx t ht)) (fun _ _ => ha _)
  refine ⟨fun x hx => (h x hx).1, ?_⟩
  intro x hx
  have hr := (h x hx).1.lower hn
  exact ⟨hr, congrArg Neg.neg ((kY.hasDeriv hr).unique (h x hx).2.self_of_nhds)⟩

theorem follows_eq (r : Ruled s y₀) (hf : FieldReg s 1 F)
    (hg : Follows s F g) (hx : x ∈ tube s) :
    g x = kY.evolve F (when y₀) g x := by
  symm
  refine kY.evolve_unique (fun t ht => hf _ (r.line x hx t ht)) ?_
  intro t ht
  have h := r.line x hx t ht
  rw [← hg.dy_eq h]
  exact kY.hasDeriv_set t (hg _ h).reg

theorem unique {g' : Shell → T} (r : Ruled s y₀) (hf : FieldReg s 1 F)
    (hg : Follows s F g) (hg' : Follows s F g')
    (he : EqOn g g' (tube (edge s y₀))) : EqOn g g' (tube s) := by
  intro x hx
  rw [r.follows_eq hf hg hx, r.follows_eq hf hg' hx,
    Travel.evolve, Travel.evolve, he (r.start hx)]

theorem pos (r : Ruled s y₀) {f : Shell → ℝ} (hf : ∀ x ∈ tube s, ContinuousAt f x)
    (hp : ∀ x ∈ tube (edge s y₀), 0 < f x) (hn : ∀ x ∈ tube s, f x ≠ 0)
    (hx : x ∈ tube s) : 0 < f x := by
  by_contra! h
  have hc : ContinuousOn (f ∘ kY.set x) (uIcc (when y₀ x) (kY.time x)) :=
    fun t ht => ((hf _ (r.line x hx t ht)).comp (f := kY.set x)
      (kY.set_reg (n := 1) contDiffAt_const contDiffAt_id).continuousAt).continuousWithinAt
  obtain ⟨t, ht, hz⟩ := intermediate_value_uIcc hc
    (mem_uIcc.mpr (.inr ⟨by simpa using h, (hp _ (r.start hx)).le⟩))
  exact hn _ (r.line x hx t ht) hz

end Ruled

/-! ## Construction -/

def initial (m : Space) (w : Eye) (x : Shell) :=
  normalize (celestial m x) (w x)

def skyRHS (m : Space) (x : Shell) (A : Mat 2) :=
  A.mm (logarithmic m x)

/-- Horizontal frame by normalization then parallel transport. -/
def extend (m : Space) (w : Eye) (y₀ : ℝ → ℝ) : Eye :=
  kY.evolve (skyRHS m) (when y₀) (initial m w)

/-- Preliminary frame, only on the starting section. -/
structure Preliminary (w : Eye) (n : ℕ∞) (t : Set Plane) : Prop where
  reg : COn n w (tube t)
  det : ∀ x ∈ tube t, 0 < (w x).det
  turns : ∀ x ∈ tube t, Turns w x

/-- Metric and data to start extraction (not including the division). -/
structure Setup (k : ℕ) (m : Space) (s : Set Plane) (y₀ : ℝ → ℝ) (w : Eye) : Prop
    extends Scene k m s where
  ruled : Ruled s y₀
  prelim : Preliminary w ((k:ℕ∞)+1) (edge s y₀)

variable {k : ℕ} {m : Space} {w e : Eye}

theorem rhs_affine (m x) : RadAff (skyRHS m x) := by
  intro t z
  rw [skyRHS, skyRHS, skyRHS, Mat.smul_mm, Mat.zero_mm, smul_zero, zero_add]

theorem extend_edge : EqOn (extend m w y₀) (initial m w) (tube (edge s y₀)) :=
  evolve_edge

theorem init_one (n t) : Preliminary (fun _ => Mat.one 2) n t where
  reg _ _ := contDiffAt_const
  det _ _ := Mat.PosDef.one.det_pos
  turns x _ := Turns.id x

namespace Setup
variable (h : Setup k m s y₀ w)
include h

theorem metric_two (hx : x ∈ tube s) : MetricAt 2 m (project x) :=
  (h.band hx).metric.lower (by exact_mod_cast Nat.le_add_left 2 k)

theorem metric_one (hx : x ∈ tube s) : MetricAt 1 m (project x) :=
  (h.metric_two hx).lower (by decide)

theorem cel (hx : x ∈ tube s) : (celestial m x).PosDef :=
  (here h.region hx).sky_pos (h.band hx).form

theorem smooth (hx : x ∈ tube s) : CAt ((k:ℕ∞)+1) (celestial m) x :=
  ((here h.region hx).cel_reg (h.metric hx).reg).lower le_self_add

theorem cel_turns (hx : x ∈ tube s) : Turns (celestial m) x :=
  (here h.region hx).cel_spin _ (h.metric_one hx).reg

theorem initial_prelim : Preliminary (initial m w) ((k:ℕ∞)+1) (edge s y₀) where
  det x hx := normalize_det (h.cel (edge_sub hx)) (h.prelim.det x hx)
  turns x hx := (h.cel_turns (edge_sub hx)).normalize (h.prelim.turns x hx)
    (h.cel (edge_sub hx)) (h.prelim.det x hx).ne'
  reg x hx := (normalize_reg (h.cel (edge_sub hx)) (h.prelim.det x hx).ne').comp x
    (f := fun z => (celestial m z, w z)) ((h.smooth (edge_sub hx)).prodMk (h.prelim.reg x hx))

theorem log_reg (hx : x ∈ tube s) : CAt ((k:ℕ∞)+1) (logarithmic m) x :=
  (CAt.const (2:ℝ)⁻¹).smul (((here h.region hx).rate_reg (h.metric hx).reg).mm
    ((h.smooth hx).matInv (h.cel hx).det))

theorem rhs_reg : FieldReg s ((k:ℕ∞)+1) (skyRHS m) :=
  fun _ hx _ => CAt.mm contDiffAt_snd
    ((h.log_reg hx).comp (_, _) (f := Prod.fst) contDiffAt_fst)

theorem rhs_C1 : FieldReg s 1 (skyRHS m) :=
  fun _ hx z => (h.rhs_reg _ hx z).lower le_add_self

theorem log_turns (hx : x ∈ tube s) : Turns (logarithmic m) x := by
  have t : Turns (rate m) x := (here h.region hx).rate_spin _ (h.metric_two hx).reg
  exact (t.mm ((h.cel_turns hx).inv (h.cel hx).det)).scale (Has.const ..)

theorem curve :
    COn ((k:ℕ∞)+1) (extend m w y₀) (tube s) ∧
      Follows s (skyRHS m) (extend m w y₀) :=
  h.ruled.evolve le_add_self h.rhs_reg (rhs_affine m) h.initial_prelim.reg

end Setup

/-! ## Orthonormal propagation -/

theorem advect_alg {G K : Mat 2} (hg : G.PosDef) (hk : K.Symm) :
    K = both ((2:ℝ)⁻¹ • (K.mm G.inv)).tp G := by
  simp only [both, Mat.tp_smul, Mat.tp_mm, hk.tp_eq, hg.inv.symm.tp_eq, Mat.smul_mm,
    Mat.mm_smul]
  rw [Mat.mm_assoc K, ← Mat.mm_assoc G, Mat.inv_mm_self hg.det, Mat.mm_inv hg.det,
    Mat.mm_one, Mat.one_mm, ← add_smul]
  norm_num

theorem advect_zero (hg : (celestial m x).PosDef) (hm : MetricAt 1 m (project x)) (A) :
    variation (celestial m x) A.tp (rate m x) (-skyRHS m x A).tp = 0 := by
  let C := (logarithmic m x).tp
  have r : rate m x = both C (celestial m x) := advect_alg hg (rate_symm hm)
  rw [r, Mat.tp_neg, skyRHS, Mat.tp_mm]
  simpa [both] using variation_frame (celestial m x) A.tp C 0

namespace Setup
variable (h : Setup k m s y₀ w)
include h

theorem ortho (hx : x ∈ tube s) :
    (celestial m x).pull (extend m w y₀ x).tp = Mat.one 2 := by
  let g z := (celestial m z).pull (extend m w y₀ z).tp
  have hg : Follows s (fun _ _ => 0) g := by
    intro z hz
    rw [neg_zero]
    exact (((here h.region hz).cel_L _ (h.metric_one hz).reg).pull (h.curve.2 _ hz).tp).change
      (advect_zero (h.cel hz) (h.metric_one hz) _)
  refine h.ruled.unique (fun _ _ _ => contDiffAt_const) hg
    (follows_const (Mat.one 2) (fun _ _ => rfl)) ?_ hx
  intro z hz
  dsimp only [g]
  rw [extend_edge hz]
  exact normalize_ortho (h.cel (edge_sub hz)) (h.prelim.det _ hz).ne'

theorem det (hx : x ∈ tube s) : 0 < (extend m w y₀ x).det := by
  refine h.ruled.pos (fun _ hz => (h.curve.1 _ hz).det.continuousAt) ?_ ?_ hx
  · intro z hz
    rw [extend_edge hz]
    exact h.initial_prelim.det _ hz
  · intro z hz
    have o := h.ortho hz
    rw [Mat.pull, Mat.tp_tp] at o
    exact Mat.det_ne_of_right_inv o

end Setup

/-! ## Rotation propagation -/

def anomaly (e : Eye) (x : Shell) := dv e x - vertical (e x)

theorem spin_exchange (he : CAt 2 e x) {a}
    (h : Has 0 .V x (dy e) a) : Has 0 .L x (dv e) (-a) := by
  rw [← dang_two]
  exact ⟨he.dang 2 le_rfl, congrArg Neg.neg (by rw [dy_dang 2 he, dang_two]; exact h.eq)⟩

theorem anomaly_step (hx : x ∈ tube s) (he : CAt 2 e x)
    (hf : Follows s (skyRHS m) e)
    (ht : Turns (logarithmic m) x) :
    Has 0 .L x (anomaly e) (-skyRHS m x (anomaly e x)) := by
  have ev : Has 0 .V x e (dv e x) := act _ _ (he.lower (by decide))
  have hv := ev.mm ht.step
  have r := he.dy (l := 1) le_rfl
  have v : Has 0 .V x (dy e) _ :=
    ⟨r, (tangent_V hx rfl r hv.reg (fun _ hz => hf.dy_eq hz)).trans hv.eq⟩
  have f := hf x hx
  have j := Has.const 0 .L x J
  refine ((spin_exchange he v).sub ((f.mm j).sub (j.mm f))).change ?_
  entries (defs := [vertical, skyRHS, anomaly])

theorem Setup.spin (h : Setup k m s y₀ w) (hx : x ∈ tube s) :
    dv (extend m w y₀) x = vertical (extend m w y₀ x) := by
  have hr : 2 ≤ (k:ℕ∞)+1 := by exact_mod_cast show 2 ≤ k+1 by have := h.high; omega
  have hz : Follows s (skyRHS m) (anomaly (extend m w y₀)) :=
    fun z hz => anomaly_step hz ((h.curve.1 z hz).lower hr) h.curve.2 (h.log_turns hz)
  have h0 : Follows s (skyRHS m) (fun _ => 0) :=
    follows_const 0 (fun _ _ => Mat.zero_mm _)
  refine sub_eq_zero.mp (h.ruled.unique h.rhs_C1 hz h0 ?_ hx)
  intro z hzd
  have t := (h.initial_prelim.turns z hzd).congr hzd (h.curve.2 _ (edge_sub hzd)).reg extend_edge
  exact sub_eq_zero.mpr t.step.eq

/-! ## Divided Weyl -/

theorem Setup.given (h : Setup k m s y₀ w) {D} (hd : Divides k m s D) :
    Given k m (extend m w y₀) D s where
  toScene := h.toScene
  toDivides := hd
  reg := h.curve.1
  det _ hx := h.det hx
  ortho _ hx := h.ortho hx
  parallel _ hx := h.curve.2.dy_eq hx
  spin _ hx := h.spin hx

theorem projected_weyl (hs : Region s) (hm : Opt.DNOn (k+2) m s)
    (hx : x ∈ tube s) : CAt k (StableAttractors.weyl m ∘ project) x := by
  have h := (hm _ (base_proj hs hx)).metric
  rw [Nat.cast_add, Nat.cast_ofNat] at h
  exact (weyl_reg h.reg h.det).comp _ (project_reg _)

theorem pays (hs : Region s) (hm : Opt.DNOn (k+2) m s)
    (hp : ∀ x ∈ tube s, 0 < x.1.2) :
    Divides k m s (paid m) :=
  ⟨fun _ hx => (contDiffAt_fst.snd.inv (hp _ hx).ne').smul (projected_weyl hs hm hx),
    fun _ hx => paid_weyl _ (hp _ hx)⟩

/-- Hadamard division along the y rays when Scri is included. -/
theorem divide (hs : Region s) (hm : Opt.DNOn (k+3) m s)
    (hb : ∀ x ∈ tube s, kY.set x 0 ∈ tube s) :
    ∃ D, Divides k m s D := by
  let g := StableAttractors.weyl m ∘ project
  let b x := kY.set x 0
  let v : Shell := ((0, 1), 0)
  have e (x : Shell) : b x + x.1.2 • v = x := by
    ext <;> simp [b, Travel.set, v]
  have r x (hx : x ∈ tube s) : ContDiffAt ℝ ((↑(k:ℕ∞)) + 1) g x := by
    simpa [CAt] using projected_weyl (k := k+1) hs hm hx
  refine ⟨fun x => slopeAt g (b x) v x.1.2, ?_, ?_⟩
  · intro x hx
    exact contDiffAt_slopeAt (kY.set_reg contDiffAt_id contDiffAt_const)
      contDiffAt_const contDiffAt_fst.snd (r (b x) (hb x hx)) (by rw [e]; exact r x hx)
  · intro x hx
    have y := hb x hx
    have hv : g (b x) = 0 :=
      (hm _ (base_proj hs y)).weyl_zero (here hs y).y
    rw [smul_slopeAt, e, hv, sub_zero]
    rfl

/-! ## Extraction -/

theorem dn_lower {l} (hm : Opt.DNOn k m s) (hl : l ≤ k) : Opt.DNOn l m s :=
  fun x hx => { hm x hx with metric := (hm x hx).metric.lower (by exact_mod_cast hl) }

/-- Full extraction, retaining control of the frame on the starting section. -/
theorem Setup.extract (h : Setup k m s y₀ w) (hd : ∃ D, Divides k m s D) :
    ∃ v, Sol k v s ∧ Chart k m v s ∧
      EqOn (horizontal v) (initial m w) (tube (edge s y₀)) := by
  obtain ⟨D, d⟩ := hd
  have g := h.given d
  refine ⟨_, g.solves, g.chart, ?_⟩
  rw [horizontal_inst]
  exact extend_edge

variable {a b c d t : ℝ}

theorem box_division (hs : Region s) (hm : Opt.DNOn (k+3) m s)
    (hb : s = Icc a b ×ˢ Icc c d) : ∃ D, Divides k m s D := by
  subst s
  by_cases h : 0 ∈ Icc c d
  · exact divide hs hm (fun _ hx => ⟨⟨hx.1.1, h⟩, hx.2⟩)
  · exact ⟨_, pays hs (dn_lower hm (by omega)) fun _ hx =>
      lt_of_le_of_ne (hs.2 _ hx.1).2 (fun he => h (he.symm ▸ hx.1.2))⟩

theorem extract_box (hs : Region s) (hk : 3 ≤ k) (hm : Opt.DNOn (k+3) m s)
    (hb : s = Icc a b ×ˢ Icc c d) (ht : c ≤ d → t ∈ Icc c d) :
    ∃ v, Sol k v s ∧ Chart k m v s ∧
      ∀ x ∈ tube s, x.1.2 = t → (horizontal v x).PosDef ∧
        (Opt.Round (project x) (m (project x)) → horizontal v x = Mat.one 2) := by
  have r : Ruled s (fun _ => t) := by
    subst s
    refine ⟨fun _ _ => contDiffAt_const, ?_⟩
    intro x hx y hy
    have h := hx.1.2
    have i := ht (h.1.trans h.2)
    exact ⟨⟨hx.1.1, ordConnected_Icc.uIcc_subset i h hy⟩, hx.2⟩
  have h : Setup k m s (fun _ => t) (fun _ => Mat.one 2) :=
    ⟨⟨hk, hs, dn_lower hm (by omega)⟩, r, init_one ..⟩
  obtain ⟨v, sv, q, e⟩ := h.extract (box_division hs hm hb)
  refine ⟨v, sv, q, fun x hx hy => ?_⟩
  rw [e ⟨⟨hx.1, hy⟩, hx.2⟩]
  refine ⟨normalize_pos (h.cel hx), fun hx' => ?_⟩
  have cel : celestial m x = Mat.one 2 := ((here hs hx).round_iff _).mp hx'
  exact normalize_eq (by simp [cel])

end Geom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
