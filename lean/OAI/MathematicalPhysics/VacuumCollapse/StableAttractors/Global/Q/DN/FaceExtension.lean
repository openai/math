module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.FaceDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Propagation -- internal
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Propagation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.PolyProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

-- internal

/-!
# Characteristic data extension

See `extendOut`, `extendScri` at end. These construct characteristic
data as needed for [V, Q3.1]. We only need to *extend* data on a
shorter face, preserving agreement there. Free data are given on
the whole face. We get constrained face data on the whole face.
No smallness required; finite derivative loss.

* Marching equations: formal polynomials and certificates.
  See `outgoing`, `scri` for the systems.
* Triangular ODE solution (general March). See `complete_from`
  for the recursion and `propagate` for spin propagation (using
  the ideals machinery in Propagation).
* Extension of null face data: applying in the two cases.
  Including fixing stage zero (e.g., determining news and
  incoming Weyl from shear on Scri, via two differentiations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

-- begin internal

open scoped Accelerate FastAdditive

/-! # Marching equations -/

namespace Formal

open PolyProof
open PolyProof.Eqs (single each)

/-- Stages 0 to 4; stage 0 prescribed, stage k>0 satisfies the transport,
with `rhs` polynomial as function of formal jets. In y the transport
is signed: along L = −∂y; in u along N (only used in gauge N=∂u). -/
structure March where
  axis : Travel
  stage : Slot → Fin 5
  rhs : Slot → Ex

namespace March
open scoped PolyProof.Tactic

variable (m : March)

def row (i : Slot) := d m.axis.dir i - m.rhs i

def onlyIf {V : Type} (p : Prop) [Decidable p] (e : Exp V) : Eqs V :=
  if p then single e else .empty

theorem onlyIf_sem {V : Type} (p : Prop) [Decidable p] (e : Exp V) (P) :
    (onlyIf p e).sem P ↔ (p → P e) := by
  by_cases h : p
  · simp only [onlyIf, h, ite_true, true_implies]; rfl
  · simp only [onlyIf, h, ite_false, IsEmpty.forall_iff]; rfl

/-- Marching equations: transport for every variable past stage zero. -/
def rows := each fun i => onlyIf (0 < m.stage i) (m.row i)

def spinSlot : Slot → Ex
  | .inl i => spinA i
  | .inr i => spinB i

def spun (k : Fin 5) := each fun i => onlyIf (m.stage i = k) (spinSlot i)

def spunLE (k : Fin 5) := each fun i => onlyIf (m.stage i ≤ k) (spinSlot i)

def vertical {V : Type} (q : Dir → Dir → Eqs V) :=
  q .V m.axis.dir ⋏' each (fun i => q .V (.e i))

def spinContext (k : Fin 4) :=
  (unit ⋏' m.rows ⋏' m.spunLE k.succ).map up ⋏'
  m.vertical commute ⋏' m.rows.map (D .V) ⋏'
  dScr (m.spunLE k.castSucc)

/-! ## Triangular affinity

Unroll screen derivatives eᵢ = ∑ Eᵢⱼ Dⱼ in right hand sides, so
the angular derivatives Dⱼ are along *fixed* vector fields, independent
of the unknowns (including E).

The RHS for a slot at stage k > 0 can depend arbitrarily on y,
earlier-stage values and their D derivatives; jointly affinely
on the **values** of stage k; on no other jet data. We certify
this in one polynomial identity.
-/

abbrev Raw := First ⊕ (Fin 3 × Slot)

/-- Unroll the e derivatives. -/
def unroll : First → Exp Raw
  | .d (.e i) l => sum3 fun j =>
      .var (.inl (.slot (.inr (.E i j)))) * .var (.inr (j, l))
  | p => .var (.inl p)

def rate (i : Slot) := (m.rhs i).bind unroll

/-- Variables from earlier stages. -/
def early (k : Fin 5) : Raw → Bool
  | .inl .y => true
  | .inl .f => m.stage (.inr .F) < k
  | .inl (.slot i) | .inr (_, i) => m.stage i < k
  | _ => false

abbrev Index (k : Fin 5) := {i // m.stage i = k}

def current (k : Fin 5) : Raw → Option (m.Index k)
  | .inl (.slot i) => if h : m.stage i = k then some ⟨i, h⟩ else none
  | _ => none

/-- Replace stage k value variables with z. -/
def splice {α} {k} (r : Raw → α) (z : m.Index k → α) (p : Raw) :=
  (m.current k p).elim (r p) z

abbrev Aux := Raw ⊕ Raw ⊕ Slot ⊕ Unit

def left (p : Raw) : Exp Aux := .var (.inl p)

def right (k : Fin 5) (p : Raw) : Exp Aux :=
  if m.early k p then left p else .var (.inr (.inl p))

def Z {k} (i : m.Index k) : Exp Aux := .var (.inr (.inr (.inl i.val)))

def T : Exp Aux := .var (.inr (.inr (.inr ())))

/-- p ∶= rate RHS of any transported variable.
`p(left[t⋅z]) = (1-t) p(right[0]) + t p(right[z])`, where left and
right can differ except at variables flagged `early`. -/
def affinity :=
  each fun i =>
    let k := m.stage i
    let p := m.rate i
    onlyIf (0 < k) (
      p.bind (m.splice left (fun j : m.Index k => T * m.Z j)) -
      ((1 - T) * p.bind (m.splice (k := k) (m.right k) (fun _ => 0)) +
        T * p.bind (m.splice (k := k) (m.right k) m.Z)))

/-- Certificates for triangular transport and propagation of spin
and duplication constraints. For spin we can use differentiated
marching equations and angular derivatives of spin at previous stages.
The bracket certificate licenses commuting vertical with frame
derivatives (modulo controlled errors). -/
structure Valid : Prop where
  affine : Proves .empty m.affinity
  bracket : Proves (m.spunLE 1) (m.vertical deltas)
  spin (k) : Proves (m.spinContext k) ((m.spun k.succ).map (D m.axis.dir))
  duplicates : Proves (m.rows.map up) (dup.map (D m.axis.dir))

/-! ## Outgoing law -/

def outStage : Slot → Fin 5
  | .inl .sLL => 0
  | .inl (.sL _) => 1
  | .inl (.ss _) => 2
  | .inl (.d i _) => i.castSucc
  | .inr .F => 1
  | .inr (.b _) => 2
  | .inr (.E ..) => 1
  | .inr (.P _) => 1
  | .inr (.chi _) => 0
  | .inr (.d i _) => i.succ

def outZ (i) := rhsL i + scrL i

/-- Transport by L: use L rows, cop and symmetric cot;
transport both copies of duplicated Weyl slots the same. -/
def outgoing : March where
  axis := .kY
  stage := outStage
  rhs
    | .inr i => outZ i
    | .inl .sLL => 0
    | .inl (.sL i) => d .L (.inl (.sL i)) - cop i
    | .inl (.ss ij) =>
      d .L (.inl (.ss ij)) - half (cot ij.fst ij.snd + cot ij.snd ij.fst)
    | .inl (.d i a) => outZ (.d (i - 1) a)

theorem outgoing_valid : Valid outgoing where
  affine := by poly_conseq
  bracket := by poly_conseq
  spin := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> poly_conseq
  duplicates := by poly_conseq

/-! ## Scri law -/

def scriStage : Slot → Fin 5
  | .inl .sLL => 2
  | .inl (.sL _) => 1
  | .inl (.ss _) => 0
  | .inl (.d i _) => i.castSucc.rev
  | .inr (.d i _) => i.succ.rev
  | _ => 0

def scriX (i) := rhsN i + scrN i

/-- Transport by N: use N rows;
transport both copies of duplicated Weyl slots the same. -/
def scri : March where
  axis := .kU
  stage := scriStage
  rhs
    | .inl i => scriX i
    | .inr (.d i a) => scriX (.d (i+1) a)
    | .inr _ => 0

theorem scri_valid : Valid scri where
  affine := by poly_conseq
  bracket := by poly_conseq
  spin := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> poly_conseq
  duplicates := by poly_conseq

def focusRow := each1 fun ij => rowL (.chi ij)

theorem march_out : Proves (outFace ⋏' dDup .L) outgoing.rows := by
  poly_conseq

theorem solve_out : Proves (outgoing.rows ⋏' focusRow ⋏' spin ⋏' dup) outFace := by
  poly_conseq

theorem march_scri : Proves (inFace ⋏' dDup .N) scri.rows := by
  poly_conseq

/-! ## Stage zero at Scri

`steady` are slots fixed in the canonical gauge (not including
χ trace, which is linear in u). `radiation` asserts along-N transport
from shear derivative to news, and from news derivative to the
incoming Weyl profile.
-/

namespace Scri

def diagχ (r : Slot → Ex) :=
  r (.inr (.chi .xx)) + r (.inr (.chi .yy))

def diagS (r : Slot → Ex) :=
  r (.inl (.ss .xx)) + r (.inl (.ss .yy))

def steady (r : Slot → Ex) (w : Ex) :=
  each2 (fun i j => r (.inr (.E i j)) - if i.castSucc = j then w else 0) ⋏'
  each1 (fun j => r (.inr (.b j))) ⋏'
  single (r (.inr .F)) ⋏'
  each1 (fun i => r (.inr (.P i))) ⋏'
  single (diagS r - w)

def steadyD (t : Dir) (w : Ex) := steady (d t) 0 ⋏' single (diagχ (d t) - w)

/-- Scri, gauge equations, and derivatives available by tangency. -/
def background :=
  single y ⋏' steady val 1 ⋏'
  steadyD .N 1 ⋏' steadyD .V 0 ⋏' each (fun i => steadyD (.e i) 0)

def profile (f : Pair → Ex) : C First := ⟨half (f .xx - f .yy), f .xy⟩

def strain (r : Slot → Ex) := profile fun ij => r (.inr (.chi ij))
def flux (r : Slot → Ex) := profile fun ij => r (.inl (.ss ij))
def wave (r : Slot → Ex) := ((dz r 3).conj.halfC).halfC

def radiation :=
  (strain (d .N) - flux val).eqs ⋏' (flux (d .N) - wave val).eqs

def rotates (R : (Slot → Ex) → C First) :=
  (R (d .V) + ((R val).i + (R val).i)).eqs

theorem readRadiation : Proves (background ⋏' inFace) radiation := by
  poly_conseq

theorem solve : Proves (background ⋏' radiation ⋏' spin ⋏' dup ⋏' scri.rows) inFace := by
  poly_conseq

theorem spins : Proves (background ⋏' rotates strain ⋏' rotates flux ⋏' rotates wave)
    (scri.spunLE 0) := by
  poly_conseq

end Scri
end March
end Formal

/-!
# Triangular ODE solution of null face equations

Stage zero data are prescribed freely here. Four stages of affine-linear
transport along coordinate lines. Tangential angular derivatives of earlier
stages can occur, with angular coefficients involving the same stage as
well (linearly). This uses a polynomial certificate for dependence.

Propagate spin equations also in stages. Abstracted over outgoing and
Scri cases; see polynomial section for both laws and polynomial certificates.
-/

noncomputable section

open Formal PolyProof Set

/-! ## Coordinate-aligned transport -/

namespace Travel

def orient : Travel → ℝ → ℝ
  | .kU => id
  | .kY => Neg.neg

theorem orient_reg (q : Travel) (n : ℕ∞) (x) : CAt n q.orient x := by
  cases q with
  | kU => exact contDiffAt_id
  | kY => exact contDiffAt_id.neg

theorem orient_blend (q : Travel) (t x y : ℝ) :
    q.orient ((1 - t)*x + t*y) = (1 - t)*q.orient x + t*q.orient y := by
  cases q <;> simp [orient, add_comm]

end Travel

def pack (g : Slot → ℝ) : State :=
  (fun i => g (.inl i), fun i => g (.inr i))

@[local simp] theorem coord_pack (g : Slot → ℝ) (i) : coord (pack g) i = g i := by
  cases i <;> rfl

theorem state_ext {a b : State} (h : ∀ i, coord a i = coord b i) :
    a = b :=
  Prod.ext (funext fun i => h (.inl i)) (funext fun i => h (.inr i))

namespace Formal.March

/-! ## Semantics of affinity -/

abbrev Vars (m : March) (k : Fin 5) := m.Index k → ℝ

variable {m : March} {k : Fin 5}

theorem eval_splice (ρ : Aux → ℝ) (r : Raw → Exp Aux) (z : m.Index k → Exp Aux) :
    (fun p => (m.splice r z p).eval ρ) =
    m.splice (fun p => (r p).eval ρ) (fun j => (z j).eval ρ) := by
  funext p
  unfold splice
  cases m.current k p <;> rfl

/-- RHS at stage k with a trial value for its variables, freezing raw jet r. -/
def frozen (m : March) {k} (r : Raw → ℝ) (z : m.Vars k) : m.Vars k :=
  fun i => m.axis.orient ((m.rate i.val).eval (m.splice r z))

theorem frozen_affine (hm : m.Valid) (hk : 0 < k)
    {r s : Raw → ℝ} (h : ∀ p, m.early k p → r p = s p) (z : m.Vars k) (t : ℝ) :
    m.frozen r (t • z) = (1 - t) • m.frozen s 0 + t • m.frozen s z := by
  let zz (i : Slot) := if h : m.stage i = k then z ⟨i, h⟩ else 0
  let ρ : Aux → ℝ := Sum.elim r (Sum.elim s (Sum.elim zz (fun _ => t)))
  have el : (fun p => (left p).eval ρ) = r := rfl
  have er : (fun p => (m.right k p).eval ρ) = s := by
    funext p
    unfold right
    split
    · exact h _ ‹_›
    · rfl
  have et : T.eval ρ = t := rfl
  have ez (i : m.Index k) : (m.Z i).eval ρ = z i := dite_eq_left i.property
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, frozen, smul_eq_mul, ← Travel.orient_blend]
  have e := hm.affine (zeroAt_isIdeal ρ) trivial i.val
  rw [onlyIf_sem, i.property] at e
  specialize e hk
  simp only [ZeroAt, Exp.eval_sub, Exp.eval_add, Exp.eval_mul, Exp.eval_zero, Exp.eval_one,
    Exp.eval_bind, eval_splice, el, er, et, ez, sub_eq_zero] at e
  exact congrArg _ e

/-! ## Frozen velocity on a field -/

variable {v w : Field} {n : ℕ∞} {x : Shell} {s : Set Plane}

def raw (v : Field) (x : Shell) : Raw → ℝ
  | .inl p => (actual v x).env p
  | .inr (j, i) => dang j (fun y => coord (v y) i) x

theorem unroll_eval (hv : CAt 1 v x) :
    (fun p => (unroll p).eval (raw v x)) = (actual v x).env := by
  funext p
  cases p with
  | d a i =>
    cases a with
    | e l =>
      simp only [unroll, eval_sum3, Exp.eval_mul]
      exact op_coord (v := v) (.e l) i (hv.differentiableAt (by decide))
    | _ => rfl
  | _ => rfl

theorem raw_reg (hv : CAt (n+1) v x) : ∀ p, CAt n (fun y => raw v y p) x
  | .inl p => env_reg (J := actual v) contDiffAt_fst.snd
      (hv.lower le_self_add) (op_self_reg hv le_rfl) p
  | .inr (j, i) => (coord_reg hv i).dang j le_rfl

/-- Field truncated to stage k (just that stage). -/
def layer (m : March) (k) (v : Field) (x : Shell) : m.Vars k :=
  fun i => coord (v x) i.val

/-- Velocity for stage k, freezing other data and earlier stages to v. -/
def velocity (m : March) (k) (v : Field) (x : Shell) : m.Vars k → m.Vars k :=
  m.frozen (raw v x)

theorem velocity_reg (hr : CAt (n+1) v x) (z : m.Vars k) :
    CAt n (Function.uncurry (m.velocity k v)) (x, z) := by
  refine contDiffAt_pi.mpr fun i => (m.axis.orient_reg n _).comp _
    (eval_reg (r := fun t : Shell × m.Vars k => m.splice (raw v t.1) t.2) ?_ _)
  intro p
  unfold splice
  cases m.current k p with
  | some j => exact contDiffAt_pi.mp contDiffAt_snd j
  | none => exact (raw_reg hr p).comp (x, z) (f := Prod.fst) contDiffAt_fst

theorem velocity_affine (hm : m.Valid) (hk : 0 < k) :
    RadAff (m.velocity k v x) :=
  fun t z => frozen_affine hm hk (fun _ _ => rfl) z t

/-- Frozen velocity function determined by earlier stages on the region. -/
theorem velocity_congr (hm : m.Valid) (hk : 0 < k)
    (hx : x ∈ tube s) (hv : CAt 1 v x) (hw : CAt 1 w x)
    (he : ∀ y ∈ tube s, ∀ i, m.stage i < k → coord (v y) i = coord (w y) i) :
    m.velocity k v x = m.velocity k w x := by
  have h : ∀ p, m.early k p → raw v x p = raw w x p := by
    rintro (p | ⟨j, i⟩) hp
    · cases p with
      | y => rfl
      | f => exact congrArg Real.exp (he x hx _ (of_decide_eq_true hp))
      | slot _ => exact he x hx _ (of_decide_eq_true hp)
      | _ => cases hp
    · exact dang_congr j ((coord_reg hv i).differentiableAt (by decide))
        ((coord_reg hw i).differentiableAt (by decide)) hx
        (fun y hy => he y hy i (of_decide_eq_true hp))
  funext z
  simpa [velocity] using frozen_affine hm hk h z 1

/-- Applied to actual values, we recover (signed) RHS of the march. -/
theorem velocity_read (hv : CAt 1 v x) (i : m.Index k) :
    m.velocity k v x (m.layer k v x) i = m.axis.orient (read1 v (m.rhs i.val) x) := by
  have self : m.splice (raw v x) (m.layer k v x) = raw v x := by
    funext p
    unfold splice current
    split
    · split <;> rfl
    · rfl
  rw [velocity, frozen, self, rate, Exp.eval_bind, unroll_eval hv]
  rfl

/-! ## Stage velocities give the marching equation -/

def Moves (m : March) (k : Fin 5) (v : Field) (x : Shell) :=
  HasDerivAt (fun t => m.layer k v (m.axis.set x t))
    (m.velocity k v x (m.layer k v x)) (m.axis.time x)

def Advances (m : March) (v : Field) (s : Set Plane) :=
  ∀ x ∈ tube s, ∀ k, 0 < k → m.Moves k v x

/-- Equivalence when frame transport direction coincides with signed
plane coordinate direction. -/
theorem advances_iff (hv : COn 1 v (tube s))
    (h : ∀ x ∈ tube s, m.axis = .kU → op v .N v x = du v x) :
    m.Advances v s ↔ HoldsOn v s m.rows := by
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  have hd (i) (a) :
      HasDerivAt (fun t => coord (v (m.axis.set x t)) i) a (m.axis.time x) ↔
      coord (m.axis.rate v x) i = a := by
    simp only [← projection_apply]
    have d := (projection i).hasFDerivAt.comp_hasDerivAt _ (m.axis.hasDeriv (hv x hx))
    exact ⟨fun e => d.unique e, fun e => e ▸ d⟩
  have iff (k) : m.Moves k v x ↔
      ∀ i : m.Index k, ZeroAt (actual v x).env (m.row i.val) := by
    rw [Moves, hasDerivAt_pi]
    refine forall_congr' fun i => ?_
    rw [velocity_read (hv _ hx), row, ZeroAt, Exp.eval_sub, sub_eq_zero]
    unfold layer
    rw [hd]
    change _ ↔ coord (op v m.axis.dir v x) i.val = read1 v (m.rhs i.val) x
    cases e : m.axis with
    | kU =>
      simp only [Travel.dir, h x hx e]
      rfl
    | kY =>
      simp only [Travel.dir, op, Travel.rate, Travel.orient, ← projection_apply, map_neg,
        neg_eq_iff_eq_neg]
  constructor
  · exact fun adv i => (onlyIf_sem ..).mpr fun hi => (iff _).mp (adv _ hi) ⟨i, rfl⟩
  · exact fun rows k hk => (iff _).mpr fun i =>
      (onlyIf_sem ..).mp (rows i.val) (i.property.symm ▸ hk)

/-! ## Extend off overlapping domain -/

/-- Shorter and longer regions with common starting slice. -/
structure Cover (q : Travel) (s₁ s : Set Plane) (a : ℝ) : Prop where
  star : q.Star (tube s) a
  star₁ : q.Star (tube s₁) a
  init : ∀ x ∈ tube s, q.set x a ∈ tube s₁
  sub : s₁ ⊆ s

def Same (m : March) (k : Fin 5) (w v : Field) (s : Set Plane) :=
  ∀ x ∈ tube s, ∀ i, m.stage i ≤ k → coord (w x) i = coord (v x) i

variable {a : ℝ} {s₁ : Set Plane} {v₁ : Field}

/-- Next stage k. v agrees with the shorter face v₁ at all earlier stages.
Continue *only* stage k, with lower stages frozen to v. -/
theorem step (hm : m.Valid) (c : Cover m.axis s₁ s a) (hn : 1 ≤ n)
    (h₁ : COn n v₁ (tube s₁)) (adv : m.Advances v₁ s₁) (hk : 0 < k)
    (hv : COn (n+1) v (tube s))
    (he : ∀ y ∈ tube s₁, ∀ i, m.stage i < k → coord (v y) i = coord (v₁ y) i) :
    ∃ z, COn n z (tube s) ∧ EqOn z (m.layer k v₁) (tube s₁) ∧
      ∀ x ∈ tube s, HasDerivAt (fun t => z (m.axis.set x t))
        (m.velocity k v x (z x)) (m.axis.time x) := by
  let q := m.axis
  let f := m.velocity k v
  let g := m.layer k v₁
  let z := q.evolve f (fun _ => a) g
  have rf (x) (hx : x ∈ tube s) (u) :
      CAt n (Function.uncurry f) (x, u) :=
    velocity_reg (hv _ hx) u
  have sol (x) (hx : x ∈ tube s) :
      CAt n z x ∧ HasDerivAt (fun t => z (q.set x t)) (f x (z x)) (q.time x) := by
    have rg : CAt n g (q.set x a) :=
      contDiffAt_pi.mpr fun i => coord_reg (h₁ _ (c.init x hx)) i.1
    have h := q.evolve_smooth hn contDiffAt_const (fun _ _ => rfl) rg
      (fun _ ht => rf _ (c.star hx ht))
      (fun _ _ => velocity_affine hm hk)
    exact ⟨h.1, h.2.self_of_nhds⟩
  -- On overlap v₁ gives a solution of this same ODE.
  have dg (x) (hx : x ∈ tube s₁) :
      HasDerivAt (fun t => g (q.set x t)) (m.velocity k v x (g x)) (q.time x) := by
    rw [velocity_congr hm hk hx (hv.lower le_add_self _ (tube_mono c.sub hx))
      (h₁.lower hn x hx) he]
    exact adv x hx k hk
  refine ⟨z, fun x hx => (sol x hx).1, fun x hx => ?_, fun x hx => (sol x hx).2⟩
  refine q.evolve_unique
    (fun _ ht u => (rf _ (c.star (tube_mono c.sub hx) ht) u).lower hn) ?_
  intro t ht
  simpa using dg (q.set x t) (c.star₁ hx ht)

/-- Complete from stage k through the last stage, losing one
derivative for each stage still to do (= each stage > k).
The result w preserves stages ≤ k of v and solves the
marching equation in all stages > k. -/
theorem complete_from (hm : m.Valid) (c : Cover m.axis s₁ s a) (hn : 1 ≤ n)
    (adv : m.Advances v₁ s₁)
    (h₁ : COn (n+k.rev.val) v₁ (tube s₁))
    (hv : COn (n+k.rev.val) v (tube s))
    (prev : m.Same k v v₁ s₁) :
    ∃ w, COn n w (tube s) ∧ EqOn w v₁ (tube s₁) ∧
      (∀ i, m.stage i ≤ k → ∀ x, coord (w x) i = coord (v x) i) ∧
      ∀ x ∈ tube s, ∀ l, k < l → m.Moves l w x := by
  induction k using Fin.reverseInduction generalizing v with
  | last =>
    exact ⟨v, hv.lower le_self_add,
      fun x hx => state_ext fun i => prev x hx i (Fin.le_last _),
      fun _ _ _ => rfl, fun _ _ _ h => (h.not_ge (Fin.le_last _)).elim⟩
  | cast j ih =>
    -- Complete stage j+1.
    let k := j.succ
    have hk : 0 < k := Fin.succ_pos _
    have pred (l) : l < k ↔ l ≤ j.castSucc := Nat.lt_succ_iff
    have num : n + j.castSucc.rev.val = n + j.succ.rev.val + 1 := by
      rw [Fin.rev_castSucc, Fin.rev_succ, Fin.val_succ, Fin.val_castSucc,
        Nat.cast_add, Nat.cast_one, add_assoc]
    rw [num] at h₁ hv
    have low := h₁.lower le_self_add
    obtain ⟨z, rz, ov, d⟩ := step hm c (hn.trans le_self_add) low adv hk hv
      (fun y hy i hi => prev y hy i ((pred _).mp hi))
    -- Put z in this stage, preserving lower stages.
    let u x := pack fun i => if h : m.stage i = k then z x ⟨i, h⟩ else coord (v x) i
    have old (i) (hi : m.stage i ≠ k) (x) : coord (u x) i = coord (v x) i := by simp [u, hi]
    have new (i) (hi : m.stage i = k) (x) : coord (u x) i = z x ⟨i, hi⟩ := by simp [u, hi]
    have reg : COn (n+k.rev.val) u (tube s) := by
      refine fun x hx => state_reg_iff.mpr fun i => ?_
      by_cases hi : m.stage i = k
      · simp_rw [new i hi]
        exact contDiffAt_pi.mp (rz x hx) _
      · simp_rw [old i hi]
        exact coord_reg (hv.lower le_self_add x hx) i
    have ok : m.Same k u v₁ s₁ := by
      intro x hx i hi
      rcases hi.lt_or_eq with hi | hi
      · exact (old i hi.ne _).trans (prev x hx i ((pred _).mp hi))
      · rw [new i hi, ov hx]; rfl
    -- Recursively complete. Check the marching equation in the final w.
    obtain ⟨w, rw, over, eq, rest⟩ := ih low reg ok
    have kept i (hi : m.stage i < k) x := (eq i hi.le x).trans (old i hi.ne x)
    have put : m.layer k w = z := funext fun x => funext fun i =>
      (eq _ i.property.le x).trans (new _ i.property x)
    refine ⟨w, rw, over, fun i hi => kept i ((pred _).mpr hi), fun x hx l hl => ?_⟩
    have : k ≤ l := hl
    rcases this.lt_or_eq with hi | rfl
    · exact rest x hx l hi
    · rw [Moves, put, velocity_congr hm hk hx (rw.lower hn x hx) (hv.lower le_add_self x hx)
        (fun y _ i hi => kept i hi y)]
      exact d x hx

/-- Solve all stages; preserve shorter overlap and given stage zero on longer region. -/
theorem extend (hm : m.Valid) (c : Cover m.axis s₁ s a)
    (adv : m.Advances v₁ s₁) (init : m.Same 0 v v₁ s₁)
    (hn : 1 ≤ n)
    (h₁ : COn (n+4) v₁ (tube s₁)) (hv : COn (n+4) v (tube s)) :
    ∃ w, COn n w (tube s) ∧ EqOn w v₁ (tube s₁) ∧ m.Same 0 w v s ∧ m.Advances w s := by
  obtain ⟨w, reg, over, eq, moves⟩ := complete_from hm c hn adv (k := 0) h₁ hv init
  exact ⟨w, reg, over, fun x _ i hi => eq i hi x, moves⟩

/-! ## Spin and duplication constraints -/

variable {P : Ex → Prop}

theorem spun_sem : (m.spun k).sem P ↔
    ∀ i, m.stage i = k → P (spinSlot i) :=
  forall_congr' fun _ => onlyIf_sem ..

theorem spunLE_sem : (m.spunLE k).sem P ↔
    ∀ i, m.stage i ≤ k → P (spinSlot i) :=
  forall_congr' fun _ => onlyIf_sem ..

theorem spin_sem : spin.sem P ↔ ∀ i, P (spinSlot i) := by rw [Sum.forall]; rfl

theorem spun_succ (j : Fin 4)
    (h : (m.spunLE j.castSucc).sem P)
    (h' : (m.spun j.succ).sem P) :
    (m.spunLE j.succ).sem P :=
  spunLE_sem.mpr fun i hi => hi.lt_or_eq.elim
    (fun hl => spunLE_sem.mp h i (Nat.lt_succ_iff.mp hl))
    (spun_sem.mp h' i)

theorem closes_spun (hm : m.Valid)
    (h : HoldsOn v s m.rows) (j : Fin 4)
    (hl : HoldsOn v s (m.spunLE j.castSucc)) :
    Closes v s (m.spun j.succ) m.axis.dir := by
  intro Z hsuc
  have spun := spun_succ j (Z.holds hl) hsuc
  have early : (m.spunLE 1).sem Z.low :=
    spunLE_sem.mpr fun i hi => spunLE_sem.mp spun i (hi.trans (Nat.succ_pos j.val))
  obtain ⟨br, be⟩ := hm.bracket Z.low_ideal early
  exact hm.spin j Z.high_ideal
    ⟨Z.lift ⟨Z.unit_low, Z.holds h, spun⟩,
      ⟨Z.comm br, fun i => Z.comm (be i)⟩,
      Z.tangent h tangent_V,
      fun i => Z.tangent hl (tangent_e i)⟩

theorem along_axis (c : Cover m.axis s₁ s a)
    (hc : IsCompact s) (hv : COn 2 v (tube s))
    {Γ} (h : Closes v s Γ m.axis.dir)
    (hi : HoldsOn v s₁ Γ) :
    HoldsOn v s Γ := by
  have init : ∀ x ∈ tube s, m.axis.time x = a → Holds Γ (actual v x) := by
    intro x hx ht
    have hx₁ := c.init x hx
    rw [← ht, Travel.set_time] at hx₁
    exact hi x hx₁
  exact along _ a hc hv h c.star init

/-- Propagate spin (given it at stage zero) and agreement of
duplicated variables; using both of these on overlap at initial time. -/
theorem propagate (hm : m.Valid) (c : Cover m.axis s₁ s a)
    (hc : IsCompact s) (hv : COn 2 v (tube s))
    (h : HoldsOn v s m.rows)
    (hz : HoldsOn v s (m.spunLE 0))
    (hv₁ : COn 1 v₁ (tube s₁)) (he : EqOn v v₁ (tube s₁))
    (start : ∀ x ∈ tube s₁, FaceAt v₁ x) :
    HoldsOn v s (spin ⋏' dup) := by
  have hi : HoldsOn v s₁ (spin ⋏' dup) := by
    intro x hx
    have reg : CAt 1 v x := (hv _ (tube_mono c.sub hx)).lower (by decide)
    simp only [holds_and, holds_spin, holds_dup, actual]
    rw [tangent_V hx (he hx) reg (hv₁ x hx) he, he hx]
    exact ⟨(start x hx).spin, (start x hx).dup⟩
  have d : HoldsOn v s dup := along_axis c hc hv
    (fun Z _ => hm.duplicates Z.high_ideal
      (Z.lift (Z.holds h)))
    (fun x hx => (hi x hx).2)
  have ps (k : Fin 5) : HoldsOn v s (m.spunLE k) := by
    induction k using Fin.induction with
    | zero => exact hz
    | succ j ih =>
      have step := along_axis c hc hv (closes_spun hm h j ih)
        (fun x hx => spun_sem.mpr fun i _ => spin_sem.mp (hi x hx).1 i)
      exact fun x hx => spun_succ j (ih x hx) (step x hx)
  exact fun x hx => ⟨spin_sem.mpr (fun i =>
    spunLE_sem.mp (ps 4 x hx) i (Fin.le_last _)), d x hx⟩

/-- Spin constraint restricted to certain stages, as real equation. -/
theorem holds_spunLE (J : Jet) :
    Holds (m.spunLE k) J ↔
    ∀ i, m.stage i ≤ k →
      coord (J.der .V) i = coord (DN.vA J.s, DN.vB J.s) i := by
  rw [Holds, spunLE_sem]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  cases i <;>
    simp only [spinSlot, ZeroAt, spinA, spinB, Exp.eval_sub, sub_eq_zero, eval_vA, eval_vB] <;>
    rfl

end Formal.March

/-! # Extension of null face data -/

namespace Faces

open Formal.March

variable {v : Field} {x : Shell} {s : Set Plane} {n : ℕ∞}

theorem project_op {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (B : State →L[ℝ] T) (hv : CAt 1 v x) (hx : x ∈ tube s)
    {r : Shell → T} (hr : CAt 1 r x) (h : ∀ y ∈ tube s, B (v y) = r y)
    {t} (ht : Tangent s t) :
    B (op v t v x) = op v t r x :=
  (op_linear (v := v) t B (hv.differentiableAt (by decide))).symm.trans
    (ht hx rfl (B.contDiff.contDiffAt.comp x hv) hr (fun _ hy => h _ hy))

theorem part_reg {g : Shell → ℂ} (hg : CAt n g x) (a) :
    CAt n (fun t => DN.part (g t) a) x := by
  unfold DN.part
  split
  · exact Complex.reCLM.contDiff.contDiffAt.comp x hg
  · exact Complex.imCLM.contDiff.contDiffAt.comp x hg

def complexCLM (a b : State →L[ℝ] ℝ) : State →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (a.prod b)

/-! ## Outgoing prescription -/

theorem outData_eq_iff {s t : State} :
    outData s = outData t ↔
    ∀ i, outgoing.stage i ≤ 0 → coord s i = coord t i := by
  constructor
  · intro h
    have c := congrArg Prod.fst h
    have w := congrArg Prod.snd (congrArg Prod.snd h)
    rintro (i | i) hi
    · cases i with
      | d i a =>
        change i.castSucc ≤ 0 at hi
        have : i = 0 := le_antisymm (show i ≤ 0 from hi) (Fin.zero_le _)
        subst i
        revert a
        rw [Fin.forall_fin_two]
        exact ⟨congrArg Complex.re w, congrArg Complex.im w⟩
      | sLL => exact congrArg Prod.fst (congrArg Prod.snd h)
      | _ => simp [outgoing, outStage] at hi
    · cases i with
      | chi ij => exact congrFun c ij
      | d i a => exact ((Fin.succ_pos i).not_ge hi).elim
      | _ => simp [outgoing, outStage] at hi
  · intro h
    exact Prod.ext (funext fun ij => h (.inr (.chi ij)) le_rfl)
      (Prod.ext (h (.inl .sLL) le_rfl)
        (Complex.ext (h (.inl (.d 0 0)) le_rfl) (h (.inl (.d 0 1)) le_rfl)))

/-- Stage zero prescription (later-stage values can be anything). -/
def outSeed (r : OutData) : State :=
  pack fun
  | .inl .sLL => r.2.1
  | .inl (.d _ a) => DN.part r.2.2 a
  | .inr (.chi ij) => r.1 ij
  | _ => 0

theorem outData_seed (r) : outData (outSeed r) = r := rfl

theorem outSeed_reg {r : Shell → OutData} (hr : CAt n r x) :
    CAt n (fun t => outSeed (r t)) x := by
  refine state_reg_iff.mpr ?_
  rintro (i | i)
  · cases i with
    | sLL => exact hr.snd.fst
    | d _ a => exact part_reg hr.snd.snd a
    | _ => exact contDiffAt_const
  · cases i with
    | chi ij => exact contDiffAt_pi.mp hr.fst ij
    | _ => exact contDiffAt_const

def outCLM : State →L[ℝ] OutData :=
  let c := ContinuousLinearMap.pi fun ij => projection (.inr (.chi ij))
  let d a := projection (.inl (.d 0 a))
  c.prod ((projection (.inl .sLL)).prod (complexCLM (d 0) (d 1)))

theorem outData_spin (w : State) :
    outData (DN.vA w, DN.vB w) =
      (DN.rot2 (fun i j => (outData w).1 (pair i j)), 0,
        -2 * Complex.I * (outData w).2.2) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (((0 : Fin 4).val : ℂ) - 2) * Complex.I * (outData w).2.2 = _
  simp

/-- Stage zero: spin and focussing come directly from OutAdmissible. -/
theorem out_zero {r : Shell → OutData}
    (hr : CAt 1 r x) (ad : OutAdmissible r x) (hv : CAt 1 v x) (hx : x ∈ tube s)
    (h : ∀ y ∈ tube s, outData (v y) = r y) (ht : Tangent s .L) :
    Holds (outgoing.spunLE 0) (actual v x) ∧ Holds focusRow (actual v x) := by
  have d {t} (ht : Tangent s t) : outData (op v t v x) = op v t r x :=
    project_op outCLM hv hx hr h ht
  constructor
  · rw [holds_spunLE, ← outData_eq_iff]
    change outData (op v .V v x) = outData (DN.vA (v x), DN.vB (v x))
    rw [d tangent_V, outData_spin, h x hx]
    exact ad.spin
  · intro ij
    change ZeroAt (actual v x).env (rowL (.chi ij))
    simp only [rowL, ZeroAt, Exp.eval_sub, Exp.eval_add, eval_rhsL, eval_scrL,
      sub_eq_zero]
    change (outData (op v .L v x)).1 ij = DN.rhsL x.1.2 (v x) (.chi ij) + 0
    rw [d ht, op, Prod.fst_neg, Pi.neg_apply, ad.focus,
      ← h x hx, add_zero]
    simp only [DN.rhsL, DN.k, outData, sq, DN.chi]
    have ps : pair ij.fst ij.snd = ij := by cases ij <;> rfl
    have diag : (if ij = Pair.xy then 0 else DN.sLL (v x)) =
        (if ij.fst = ij.snd then DN.sLL (v x) else 0) := by cases ij <;> rfl
    rw [ps, diag]
    simp only [pair_symm, neg_add, neg_mul, sub_eq_add_neg]

theorem out_advances (hv : COn 1 v (tube s)) (ht : Tangent s .L)
    (h : ∀ x ∈ tube s, OutAt v x) :
    outgoing.Advances v s := by
  rw [advances_iff (m := outgoing) hv (fun _ _ e => nomatch e)]
  intro x hx
  exact march_out.point _ ⟨(out_actual.mp (h x hx)).2, (holds_dDup ..).mpr
    (agree_op (hv x hx) hx (fun y hy => (h y hy).dup) ht)⟩

/-! ## Prescribed profiles at Scri -/

open Formal.March.Scri
open scoped ComplexConjugate

def pulse (s : State) := conj (DN.dz s.2 3) / 2 / 2

def profileCLM (slot : Pair → Slot) : State →L[ℝ] ℂ :=
  let d ij := projection (slot ij)
  let half := (ContinuousLinearMap.mul ℝ ℝ).flip 2⁻¹
  complexCLM (half.comp (d .xx - d .yy)) (d .xy)

def shearCLM := profileCLM fun ij => .inr (.chi ij)
def newsCLM := profileCLM fun ij => .inl (.ss ij)

def pulseCLM : State →L[ℝ] ℂ :=
  let a i := projection (.inr (.d 3 i))
  let half := (ContinuousLinearMap.mul ℝ ℂ).flip 2⁻¹
  half.comp (half.comp
    (Complex.conjCLE.toContinuousLinearMap.comp (complexCLM (a 0) (a 1))))

def both (t : ℝ) (z : ℂ) : Pair → ℝ
  | .xx => t/2 + z.re
  | .xy => z.im
  | .yy => t/2 - z.re

def seed (u : ℝ) (r z h : ℂ) : State :=
  pack fun
  | .inr (.E i j) => if i.castSucc = j then 1 else 0
  | .inr (.chi ij) => both u r ij
  | .inl (.ss ij) => both 1 z ij
  | .inr (.d _ a) => DN.part (4 * conj h) a
  | _ => 0

theorem both_reg {t : Shell → ℝ} {z : Shell → ℂ}
    (ht : CAt n t x) (hz : CAt n z x) (ij) :
    CAt n (fun y => both (t y) (z y) ij) x := by
  cases ij with
  | xx => exact (ht.div_const _).add (part_reg hz 0)
  | yy => exact (ht.div_const _).sub (part_reg hz 0)
  | xy => exact part_reg hz 1

theorem seed_reg {r z h : Shell → ℂ}
    (hr : CAt n r x) (hz : CAt n z x) (hh : CAt n h x) :
    CAt n (fun y => seed y.1.1 (r y) (z y) (h y)) x := by
  refine state_reg_iff.mpr ?_
  rintro (i | i)
  · cases i with
    | ss ij => exact both_reg contDiffAt_const hz ij
    | _ => exact contDiffAt_const
  · cases i with
    | chi ij => exact both_reg contDiffAt_fst.fst hr ij
    | d _ a => exact part_reg (contDiffAt_const.mul
        (Complex.conjCLE.contDiff.contDiffAt.comp x hh)) a
    | _ => exact contDiffAt_const

/-- Stage zero prescription at Scri; `profile_iff` expresses it in
terms of the `seed` (its later-stage values are arbitrary). -/
structure Profile (u : ℝ) (r z h : ℂ) (s : State) : Prop where
  gauge : Gauge u s
  shear_eq : shear s = r
  news_eq : news s = z
  pulse_eq : pulse s = h

theorem both_iff (s : Pair → ℝ) (u : ℝ) (r : ℂ) :
    (∀ ij, s ij = both u r ij) ↔
    s .xx + s .yy = u ∧
      (⟨(s .xx - s .yy)/2, s .xy⟩ : ℂ) = r := by
  constructor
  · intro h
    simp only [h, both]
    refine ⟨by ring, Complex.ext ?_ rfl⟩
    simp only
    ring
  · rintro ⟨rfl, rfl⟩ ij
    cases ij <;> simp only [both] <;> ring

theorem pulse_iff (s : State) (h : ℂ) :
    pulse s = h ↔ ∀ a, s.2 (.d 3 a) = DN.part (4 * conj h) a := by
  have hp : pulse s = h ↔ DN.dz s.2 3 = 4 * conj h := by
    constructor
    · rintro rfl
      simp only [pulse, map_div₀, map_ofNat, starRingEnd_self_apply]
      ring
    · intro eq
      simp only [pulse, eq, map_mul, map_ofNat, starRingEnd_self_apply]
      ring
  rw [hp, Complex.ext_iff, Fin.forall_fin_two]
  rfl

theorem profile_iff (s : State) (u : ℝ) (r z h : ℂ) :
    Profile u r z h s ↔
    ∀ i, scri.stage i ≤ 0 → coord s i = coord (seed u r z h) i := by
  have bc := both_iff (fun ij => s.2 (.chi ij)) u r
  have bs := both_iff (fun ij => s.1 (.ss ij)) 1 z
  constructor
  · rintro ⟨g, c, n, p⟩ (i | i) hi
    · cases i with
      | ss ij => exact bs.mpr ⟨g.ss_tr, n⟩ ij
      | d i a =>
        exact (show ∀ i, ¬ i.castSucc.rev ≤ (0 : Fin 5) from by decide) i hi |>.elim
      | _ => simp [scri, scriStage] at hi
    · cases i with
      | F => exact g.F_eq
      | b i => exact g.b_eq i
      | E i j => exact g.E_eq i j
      | chi ij => exact bc.mpr ⟨g.chi_tr, c⟩ ij
      | P i => exact g.P_eq i
      | d i a =>
        have : i = 3 := (show ∀ i : Fin 4, i.succ.rev ≤ 0 → i = 3 from by decide) i hi
        subst i
        exact (pulse_iff ..).mp p a
  · intro e
    obtain ⟨ct, c⟩ := bc.mp (fun ij => e (.inr (.chi ij)) le_rfl)
    obtain ⟨st, n⟩ := bs.mp (fun ij => e (.inl (.ss ij)) le_rfl)
    exact ⟨⟨fun i j => e (.inr (.E i j)) le_rfl, fun j => e (.inr (.b j)) le_rfl,
      e (.inr .F) le_rfl, fun i => e (.inr (.P i)) le_rfl, ct, st⟩, c, n,
      (pulse_iff ..).mpr (fun a => e (.inr (.d 3 a)) le_rfl)⟩

theorem N_flat {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (g : Gauge x.1.1 (v x)) (h : Shell → T) :
    op v .N h x = du h x := by simp [op, g.b_eq, DN.f, g.F_eq]

theorem u_der (g : Gauge x.1.1 (v x)) (t : Dir) :
    op v t (fun y => y.1.1) x = if t = .N then 1 else 0 := by
  rw [op_eq]
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fst.fderiv]
  change (vec v t x).1.1 = _
  cases t <;> simp [vec, Prod.fst_sum, angVec_apply, DN.f, g.F_eq]

theorem steady_value {J : Jet} {u}
    (g : Gauge u J.s) : Holds (steady val 1) J := by
  refine ⟨fun i j => ?_, fun j => g.b_eq j, g.F_eq, fun i => g.P_eq i, ?_⟩
  · simp only [Eqs.single, ZeroAt, Exp.eval_sub, sub_eq_zero]
    simpa only [apply_ite (Exp.eval J.env), Exp.eval_one, Exp.eval_zero] using! g.E_eq i j
  · simp only [Eqs.single, ZeroAt, Exp.eval_sub, sub_eq_zero, Exp.eval_one]
    exact g.ss_tr

def Normalized (v : Field) (s : Set Plane) :=
  ∀ x ∈ tube s, Gauge x.1.1 (v x)

theorem steady_der
    (g : Normalized v s) (hv : CAt 1 v x) (hx : x ∈ tube s) {t} (ht : Tangent s t) :
    Holds (steadyD t (if t = .N then 1 else 0)) (actual v x) := by
  have pc (B : State →L[ℝ] ℝ) {z} (h : ∀ y ∈ tube s, B (v y) = z) :
      B (op v t v x) = 0 :=
    (project_op B hv hx contDiffAt_const h ht).trans (op_const ..)
  let S := projection (.inl (.ss .xx)) + projection (.inl (.ss .yy))
  let C := projection (.inr (.chi .xx)) + projection (.inr (.chi .yy))
  refine ⟨⟨fun i j => ?_, fun j => ?_, ?_, fun i => ?_, ?_⟩, ?_⟩
  · simp only [Eqs.single, ZeroAt, Exp.eval_sub, ite_self, sub_eq_zero, Exp.eval_zero]
    exact pc (projection (.inr (.E i j))) (fun y hy => (g y hy).E_eq i j)
  · exact pc (projection (.inr (.b j))) (fun y hy => (g y hy).b_eq j)
  · exact pc (projection (.inr .F)) (fun y hy => (g y hy).F_eq)
  · exact pc (projection (.inr (.P i))) (fun y hy => (g y hy).P_eq i)
  · simp only [Eqs.single, ZeroAt, Exp.eval_sub, sub_eq_zero, Exp.eval_zero]
    exact pc S (fun y hy => (g y hy).ss_tr)
  · simp only [Eqs.single, ZeroAt, Exp.eval_sub, sub_eq_zero, apply_ite (Exp.eval _),
      Exp.eval_one, Exp.eval_zero]
    exact (project_op C hv hx contDiffAt_fst.fst
      (fun y hy => (g y hy).chi_tr) ht).trans (u_der (g x hx) t)

theorem background_holds (g : Normalized v s) (hv : CAt 1 v x) (hx : x ∈ tube s)
    (hx₀ : x.1.2 = 0) (ht : Tangent s .N) :
    Holds March.Scri.background (actual v x) :=
  ⟨hx₀, steady_value (g x hx), steady_der g hv hx ht, steady_der g hv hx tangent_V,
    fun i => steady_der g hv hx (tangent_e i)⟩

def Encodes (R : (Slot → Ex) → C First) (f : State → ℂ) :=
  ∀ (ρ : First → ℝ) (r : Slot → Ex) (s : State),
    (∀ i, (r i).eval ρ = coord s i) → ceval ρ (R r) = f s

theorem strain_enc : Encodes strain shear := by
  intro ρ r s h
  simp only [strain, profile, ceval, eval_half, Exp.eval_sub, h]
  rfl

theorem flux_enc : Encodes flux news := by
  intro ρ r s h
  simp only [flux, profile, ceval, eval_half, Exp.eval_sub, h]
  rfl

theorem wave_enc : Encodes wave pulse := by
  intro ρ r s h
  simp only [wave, ceval_half, ceval_conj, Formal.dz, ceval_ofPair, h]
  rfl

theorem Encodes.value {R f} (h : Encodes R f) (J : Jet) :
    ceval J.env (R val) = f J.s := h _ _ _ fun _ => rfl

theorem Encodes.dir {R f} (h : Encodes R f) (J : Jet) (t) :
    ceval J.env (R (d t)) = f (J.der t) := h _ _ _ fun _ => rfl

theorem radiation_iff (J : Jet) :
    Holds radiation J ↔ shear (J.der .N) = news J.s ∧ news (J.der .N) = pulse J.s := by
  simp only [radiation, Eqs.and, Holds, ceval_zero_iff, ceval_sub,
    strain_enc.dir, flux_enc.value, flux_enc.dir, wave_enc.value, sub_eq_zero]

def Spins (r : Shell → ℂ) (x : Shell) := dv r x = -2 * Complex.I * r x

theorem Encodes.spins {R} (f : State →L[ℝ] ℂ)
    (e : Encodes R f)
    {r : Shell → ℂ} (hx : x ∈ tube s)
    (hv : CAt 1 v x) (hr : CAt 1 r x) (sp : Spins r x)
    (h : ∀ y ∈ tube s, f (v y) = r y) :
    Holds (rotates R) (actual v x) := by
  rw [rotates, Holds, ceval_zero_iff, ceval_add, ceval_add, ceval_i, e.dir, e.value]
  dsimp [actual]
  rw [project_op f hv hx hr h tangent_V, h x hx]
  change dv r x + _ = 0
  rw [sp]
  ring

theorem spin_du {r : Shell → ℂ}
    (hx : x ∈ tube s) (ht : Tangent s .N) (g : Gauge x.1.1 (v x))
    (hr : CAt 2 r x) (sp : ∀ y ∈ tube s, Spins r y) :
    Spins (du r) x := by
  unfold Spins
  rw [← dang_two, ← du_dang 2 hr, dang_two, ← N_flat g, ← N_flat g r]
  let f := (ContinuousLinearMap.mul ℝ ℂ) (-2 * Complex.I)
  have hr₁ : CAt 1 r x := hr.of_le (by decide)
  exact (ht hx (show v x = v x from rfl) (hr.dv (by decide))
    (f.contDiff.contDiffAt.comp x hr₁) (fun _ hy => sp _ hy)).trans
    (op_linear _ f (hr₁.differentiableAt (by decide)))

variable {r : Shell → ℂ}

def Trace (v : Field) (s : Set Plane) (r : Shell → ℂ) : Prop :=
  ∀ x ∈ tube s, Profile x.1.1 (r x) (du r x) (du (du r) x) (v x)

/-- Radiation equations on normalized Scri are equivalent to
prescribing the news and pulse as ∂u shear and ∂u² shear. -/
theorem trace_iff (ht : Tangent s .N)
    (hv : COn 1 v (tube s)) (hr : COn 2 r (tube s)) (g : Normalized v s)
    (h : ∀ x ∈ tube s, shear (v x) = r x) :
    HoldsOn v s radiation ↔ Trace v s r := by
  have d (x) (hx : x ∈ tube s) :
      shear ((actual v x).der .N) = du r x :=
    (project_op shearCLM (hv x hx) hx ((hr x hx).of_le (by decide)) h ht).trans
      (N_flat (g x hx) _)
  have dd (e : ∀ x ∈ tube s, news (v x) = du r x) (x) (hx : x ∈ tube s) :
      news ((actual v x).der .N) = du (du r) x :=
    (project_op newsCLM (hv x hx) hx ((hr x hx).du (by decide)) e ht).trans
      (N_flat (g x hx) _)
  constructor
  · intro rad
    have hh x hx := (radiation_iff _).mp (rad x hx)
    have e x hx := (hh x hx).1.symm.trans (d x hx)
    exact fun x hx => ⟨g x hx, h x hx, e x hx, (hh x hx).2.symm.trans (dd e x hx)⟩
  · intro tr
    have e x hx := (tr x hx).news_eq
    exact fun x hx => (radiation_iff _).mpr ⟨(d x hx).trans (e x hx).symm,
      (dd e x hx).trans (tr x hx).pulse_eq.symm⟩

/-- Spin at stage zero from spin of shear, commuting with ∂u. -/
theorem spun_zero (ht : Tangent s .N) (hx : x ∈ tube s)
    (hv : CAt 1 v x) (hr : COn 3 r (tube s))
    (tr : Trace v s r) (sp : ∀ x ∈ tube s, Spins r x)
    (b : Holds March.Scri.background (actual v x)) :
    Holds (scri.spunLE 0) (actual v x) := by
  have sp' x hx := spin_du hx ht (tr x hx).gauge ((hr x hx).of_le (by decide)) sp
  have r' : CAt 2 (du r) x := (hr x hx).du (by decide)
  have sp'' := spin_du hx ht (tr x hx).gauge r' sp'
  exact March.Scri.spins.point _
    ⟨b,
     Encodes.spins shearCLM strain_enc hx hv ((hr x hx).of_le (by decide))
       (sp x hx) (fun y hy => (tr y hy).shear_eq),
     Encodes.spins newsCLM flux_enc hx hv (r'.of_le (by decide))
       (sp' x hx) (fun y hy => (tr y hy).news_eq),
     Encodes.spins pulseCLM wave_enc hx hv (r'.du (by decide))
       sp'' (fun y hy => (tr y hy).pulse_eq)⟩

def seedField (r : Shell → ℂ) (x : Shell) :=
  seed x.1.1 (r x) (du r x) (du (du r) x)

theorem seed_field_iff : Trace v s r ↔ scri.Same 0 v (seedField r) s :=
  forall_congr' fun _ => forall_congr' fun _ => profile_iff ..

theorem scri_start (ht : Tangent s .N)
    (y0 : ∀ x ∈ tube s, x.1.2 = 0)
    (hv : COn 1 v (tube s)) (hr : COn 2 r (tube s))
    (h : ∀ x ∈ tube s, InAt v x ∧ Gauge x.1.1 (v x) ∧ shear (v x) = r x) :
    scri.Advances v s ∧ scri.Same 0 (seedField r) v s := by
  have g : Normalized v s := fun x hx => (h x hx).2.1
  have inc x hx := (in_actual.mp (h x hx).1).2
  constructor
  · rw [advances_iff hv (fun _ hx _ => N_flat (g _ hx) v)]
    exact fun x hx => march_scri.point _ ⟨inc x hx, (holds_dDup ..).mpr
      (agree_op (hv x hx) hx (fun y hy => (h y hy).1.dup) ht)⟩
  · have tr : Trace v s r :=
      (trace_iff ht hv hr g (fun x hx => (h x hx).2.2)).mp (fun x hx =>
        readRadiation.point _
          ⟨background_holds g (hv x hx) hx (y0 x hx) ht, inc x hx⟩)
    exact fun x hx i hi => (seed_field_iff.mp tr x hx i hi).symm

theorem small_le (n : ℕ∞) : n+1+4 ≤ n+20 := by
  rw [add_assoc]
  exact add_le_add le_rfl (by decide)

theorem seed_high (hr : CAt (n+20) r x) : CAt (n+1+4) (seedField r) x := by
  have h : CAt (n+1+4+1) (du r) x := hr.du (by
    simp only [add_assoc]
    exact add_le_add le_rfl (by decide))
  exact seed_reg (hr.lower (small_le n)) (h.lower le_self_add) (h.du le_rfl)

theorem det_gauge {s : State} {u} (g : Gauge u s) : 0 < det s := by
  norm_num [det, g.E_eq]

theorem one_budget (n : ℕ∞) : 1 ≤ n + 20 :=
  (show (1 : ℕ∞) ≤ 20 by decide).trans le_add_self

theorem two_budget {k : ℕ} (hk : 1 ≤ k) : (2 : ℕ∞) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk

end Faces
end

open Formal Formal.March Faces

-- end internal

/-! # Results -/

open Set

/-- Outgoing face extension with u as parameter.

Continue already-constrained data v₁ to the longer interval, satisfying the
same outgoing face equations and prescribed free data. -/
public theorem extendOut {u₀ u₁ y₀ y₂ : ℝ} (h : y₀ ≠ y₂)
    {s : Set Plane} (hs : s = uIcc u₀ u₁ ×ˢ uIcc y₀ y₂)
    {y₁ : ℝ} (hy₁ : y₁ ∈ uIcc y₀ y₂) (hy : y₀ ≠ y₁)
    {s₁ : Set Plane} (hs₁ : s₁ = uIcc u₀ u₁ ×ˢ uIcc y₀ y₁)
    {k : ℕ} (hk : 1 ≤ k) {r : Shell → OutData}
    (hr : COn (k+20) r (tube s))
    (hr' : ∀ x ∈ tube s, OutAdmissible r x)
    {v₁ : Field} (hv₁ : COn (k+20) v₁ (tube s₁))
    (hv₁' : ∀ x ∈ tube s₁, OutAt v₁ x ∧ outData (v₁ x) = r x) :
    ∃ v : Field, COn k v (tube s) ∧
      (∀ x ∈ tube s, OutAt v x ∧ outData (v x) = r x) ∧ EqOn v v₁ (tube s₁) := /-impl-/ by
  have c : Cover outgoing.axis s₁ s y₀ := by
    rw [hs, hs₁]
    exact
      ⟨Travel.starY, Travel.starY,
       fun _ hx => ⟨⟨hx.1.1, left_mem_uIcc⟩, hx.2⟩,
       prod_mono Subset.rfl (uIcc_subset_uIcc_left hy₁)⟩
  have hc : IsCompact s := by rw [hs]; exact isCompact_uIcc.prod isCompact_uIcc
  have t : Tangent s .L := by rw [hs]; exact tangent_L_line h
  have t₁ : Tangent s₁ .L := by rw [hs₁]; exact tangent_L_line hy
  -- March through the four stages.
  have reg₁ := hv₁.lower (one_budget _)
  have start := out_advances reg₁ t₁ (fun _ hx => (hv₁' _ hx).1)
  have same : outgoing.Same 0 (fun x => outSeed (r x)) v₁ s₁ :=
    fun x hx => outData_eq_iff.mp ((outData_seed _).trans (hv₁' x hx).2.symm)
  obtain ⟨v, hv, ov, seed, adv⟩ :=
    extend outgoing_valid c start same (show (1 : ℕ∞) ≤ k + 1 from le_add_self)
      (hv₁.lower (small_le _))
      (fun _ hx => outSeed_reg (hr.lower (small_le _) _ hx))
  have reg : COn 1 v (tube s) := hv.lower le_add_self
  have reg2 := hv.lower (two_budget hk)
  have rows : HoldsOn v s outgoing.rows := (advances_iff (m := outgoing) reg
    (fun _ _ e => nomatch e)).mp adv
  have data (x) (hx : x ∈ tube s) : outData (v x) = r x :=
    (outData_eq_iff.mpr (seed x hx)).trans (outData_seed _)
  -- This solves: use stage 0 data and propagate.
  have zero x hx := out_zero (hr.lower (one_budget _) x hx) (hr' x hx) (reg x hx) hx data t
  have sd := propagate outgoing_valid c hc reg2 rows (fun x hx => (zero x hx).1)
    reg₁ ov (fun x hx => (hv₁' x hx).1.toFaceAt)
  have face : HoldsOn v s outFace := fun x hx =>
    solve_out.point _ ⟨rows x hx, (zero x hx).2, sd x hx⟩
  refine ⟨v, hv.lower le_self_add, fun x hx =>
    ⟨out_actual.mpr ⟨?_, face x hx⟩, data x hx⟩, ov⟩
  have hx₁ : ((x.1.1, y₀), x.2) ∈ tube s₁ := c.init x hx
  exact det_pos_y (a := y₀) (b := x.1.2) reg2
    (fun _ hx => (face _ hx).2.2.1)
    (fun _ ht => c.star hx ht)
    (by rw [ov hx₁]; exact (hv₁' _ hx₁).1.det_pos)

/-- Incoming face extension on normalized Scri.

Continue normalized constrained data, prescribing shear. -/
public theorem extendScri {u₀ u₂ : ℝ} (h : u₀ ≠ u₂)
    {s : Set Plane} (hs : s = uIcc u₀ u₂ ×ˢ {0})
    {u₁ : ℝ} (hu₁ : u₁ ∈ uIcc u₀ u₂) (hu : u₀ ≠ u₁)
    {s₁ : Set Plane} (hs₁ : s₁ = uIcc u₀ u₁ ×ˢ {0})
    {k : ℕ} (hk : 1 ≤ k) {r : Shell → ℂ}
    (hr : COn (k+20) r (tube s))
    (hr' : ∀ x ∈ tube s, dv r x = -2 * Complex.I * r x)
    {v₁ : Field} (hv₁ : COn (k+20) v₁ (tube s₁))
    (hv₁' : ∀ x ∈ tube s₁, InAt v₁ x ∧ Gauge x.1.1 (v₁ x) ∧ shear (v₁ x) = r x) :
    ∃ v : Field, COn k v (tube s) ∧
      (∀ x ∈ tube s, InAt v x ∧ Gauge x.1.1 (v x) ∧ shear (v x) = r x)
      ∧ EqOn v v₁ (tube s₁) := /-impl-/ by
  have c : Cover scri.axis s₁ s u₀ := by
    rw [hs, hs₁]
    exact
      ⟨Travel.starU, Travel.starU,
       fun _ hx => ⟨⟨left_mem_uIcc, hx.1.2⟩, hx.2⟩,
       prod_mono (uIcc_subset_uIcc_left hu₁) Subset.rfl⟩
  have hc : IsCompact s := by rw [hs]; exact isCompact_uIcc.prod isCompact_singleton
  have t : Tangent s .N := by rw [hs]; exact tangent_N_line h
  have t₁ : Tangent s₁ .N := by rw [hs₁]; exact tangent_N_line hu
  have y0 : ∀ x ∈ tube s, x.1.2 = 0 := by rw [hs]; exact fun _ hx => hx.1.2
  have sub := tube_mono c.sub
  -- March through the four stages.
  have reg₁ := hv₁.lower (one_budget _)
  have r3 := hr.lower ((show (3 : ℕ∞) ≤ 20 by decide).trans le_add_self)
  have r2 := r3.lower (show (2 : ℕ∞) ≤ 3 by decide)
  obtain ⟨start, same⟩ := scri_start t₁ (fun _ hx => y0 _ (sub hx))
    reg₁ (fun _ hx => r2 _ (sub hx)) hv₁'
  obtain ⟨v, hv, ov, seed, adv⟩ :=
    extend scri_valid c start same (show (1 : ℕ∞) ≤ k + 1 from le_add_self)
      (hv₁.lower (small_le _)) (fun _ hx => seed_high (hr _ hx))
  have reg : COn 1 v (tube s) := hv.lower le_add_self
  -- This solves: use stage 0 data and propagate.
  have tr := seed_field_iff.mpr seed
  have g : Normalized v s := fun x hx => (tr x hx).gauge
  have b x hx := background_holds g (reg x hx) hx (y0 x hx) t
  have rad := (trace_iff t reg r2 g (fun x hx => (tr x hx).shear_eq)).mpr tr
  have rows : HoldsOn v s scri.rows :=
    (advances_iff reg (fun x hx _ => N_flat (g x hx) v)).mp adv
  have sd := propagate scri_valid c hc (hv.lower (two_budget hk)) rows
    (fun x hx => spun_zero t hx (reg x hx) r3 tr hr' (b x hx))
    reg₁ ov (fun x hx => (hv₁' x hx).1.toFaceAt)
  refine ⟨v, hv.lower le_self_add, fun x hx => ⟨?_, g x hx, (tr x hx).shear_eq⟩, ov⟩
  exact in_actual.mpr ⟨det_gauge (g x hx), March.Scri.solve.point _
    ⟨b x hx, rad x hx, (sd x hx).1, (sd x hx).2, rows x hx⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
