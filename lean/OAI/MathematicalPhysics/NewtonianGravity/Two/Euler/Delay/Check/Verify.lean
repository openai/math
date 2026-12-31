module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Formula
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The finite checks of V.4

For the main calculation we bisect the parameter region (not necessarily at
midpoints). A box is discarded, or checked by enclosing both passages
on each branch. There are additional checks at three points and for
the asymptotics (a region near δ = 0).

`discard` and `check` are the checks on one box. A certificate here
provides the step data for:

* early A;
* early B in two parts;
* far A, B;
* last.

To enable kernel evaluation on the leaves separately, there is no
recursive solver at the outer level. Instead we offer lemmas like
`MainOn.split_a`, `MainOn.split_δ`, to combine the results.
-/

/-!
## Interval evaluation of arc formulas
-/

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check
open Checks

instance : Extra Iv where
  root := Iv.sqrt
  cbrt := Iv.cbrt
  clipDiv lo hi x y :=
    let q := x / y
    bif q.err == 0 then min hi (max lo q) else lo.hull hi

theorem clipDiv_mem {l h x y : ℝ} {lo hi i j : Iv}
    (hl : lo.Mem l) (hh : hi.Mem h) (hx : i.Mem x) (hy : j.Mem y) :
    (clipDiv lo hi i j).Mem (clipDiv l h x y) := by
  rw [clipDiv_eq]
  change Iv.Mem (bif (i/j).err == 0 then _ else _) _
  cases ((i/j).err == 0)
  · rcases le_total h (max l (x/y)) with a | a
    · rw [min_eq_left a]
      exact hh.hull_right _
    · rw [min_eq_right a]
      exact Iv.mem_of_between (hl.hull_left hi) (hh.hull_right lo) (le_max_left ..) a
  · exact hh.min (hl.max (hx.div hy))

/-! ## Preservation by the formulas

For example we prove `ParamMem.farField`, saying that farField lifts
the relation ParamMem on parameters, interval membership on y, and
BoxMem on its third argument, to BoxMem on outputs.

The tactic below just applies the corresponding theorems recursively.
-/

abbrev Box := Iv × Iv

structure ParamMem (i : Param Iv) (p : Param ℝ) : Prop where
  a : i.a.Mem p.a
  δ : i.δ.Mem p.δ

structure BoxMem (b : Box) (x : Plane) : Prop where
  fst : b.1.Mem x.1
  snd : b.2.Mem x.2

private theorem box {i j : Iv} {x y : ℝ} (a : i.Mem x) (b : j.Mem y) :
    BoxMem (i, j) (x, y) := ⟨a, b⟩

private theorem rootMem {i : Iv} {x : ℝ} (a : i.Mem x) :
    (root i).Mem (root x) := a.sqrt

private theorem cbrtMem {i : Iv} {x : ℝ} (a : i.Mem x) :
    (cbrt i).Mem (cbrt x) := a.cbrt (cube_cbrt _)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check
end

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check
open Checks
open Lean Meta

meta partial def liftProof (g : MVarId) : MetaM Unit := do
  let t ← instantiateMVars (← g.getType)
  if t.isForall || t.isAppOf ``Relator.LiftFun then
    return ← liftProof (← g.intro1).2
  let .app _ x := t | throwError "expected a relation goal"
  let x := x.headBeta
  let some n := x.getAppFn.constName? | return ← withReducible g.assumption
  let lem ← match n with
    | ``HAdd.hAdd => pure ``Iv.Mem.add
    | ``HSub.hSub => pure ``Iv.Mem.sub
    | ``HMul.hMul => pure ``Iv.Mem.mul
    | ``HDiv.hDiv => pure ``Iv.Mem.div
    | ``Neg.neg => pure ``Iv.Mem.neg
    | ``HPow.hPow => pure ``Iv.Mem.pow
    | ``Max.max => pure ``Iv.Mem.max
    | ``Min.min => pure ``Iv.Mem.min
    | ``OfNat.ofNat =>
      match (x.getArg! 1).rawNatLit? with
      | some 0 => pure ``Iv.mem_zero
      | some 1 => pure ``Iv.mem_one
      | _ => pure ``Iv.mem_ofNat
    | ``Extra.root => pure ``rootMem
    | ``Extra.cbrt => pure ``cbrtMem
    | ``Extra.clipDiv => pure ``clipDiv_mem
    | ``Prod.mk => pure ``box
    | ``Prod.fst => pure ``BoxMem.fst
    | ``Prod.snd => pure ``BoxMem.snd
    | _ =>
      if (``Param).isPrefixOf n then pure (n.replacePrefix ``Param ``ParamMem)
      else throwError "unknown expression"
  for h in ← g.applyConst lem do
    liftProof h

local elab "lift_formula" : tactic =>
  Elab.Tactic.liftMetaTactic fun g => do liftProof g; return []

-- Group consecutive formulas with the same signature.
local macro "lift_rules " fs:ident,+ " : " r:term : command => do
  let thms ← fs.getElems.mapM fun (f : Ident) => do
    let fn := mkIdentFrom f (``Param ++ f.getId)
    `(public theorem $f:ident : $r $fn $fn := by
        dsimp only [Relator.LiftFun, $fn:ident]
        lift_formula)
  return ⟨.node .none nullKind (thms.map (·.raw))⟩

namespace ParamMem

local infixr:20 " ⟹ " => Relator.LiftFun
local notation "P" => ParamMem
local notation "I" => Iv.Mem
local notation "X" => BoxMem

lift_rules b, den, num : P ⟹ I
lift_rules D, ci, σ, A, B, AB, Q, rho, α, s0, g : P ⟹ I
lift_rules L, f : P ⟹ I ⟹ I
lift_rules f0, tanA, β, H, C : P ⟹ I
lift_rules pressure : P ⟹ I ⟹ I ⟹ I
lift_rules pressure0, gTerm, γ, Γ, lambda : P ⟹ I

lift_rules distSq : P ⟹ I ⟹ I
lift_rules rProj, uA, uC, w0, wA, wB, wC : P ⟹ I
lift_rules J : P ⟹ I ⟹ I
lift_rules earlyP : P ⟹ I
lift_rules earlyInit : P ⟹ X
lift_rules earlyV : P ⟹ I ⟹ I ⟹ I
lift_rules earlyW : P ⟹ I ⟹ I ⟹ I ⟹ I
lift_rules earlyField : P ⟹ I ⟹ I ⟹ X ⟹ X

lift_rules m, n : P ⟹ I ⟹ I
lift_rules tE, sE, uE, eE, kE, yE, fE, Zv, Zt : P ⟹ I
lift_rules enter : P ⟹ I ⟹ X ⟹ X
lift_rules uF, kF, yF : P ⟹ I
lift_rules u, kk, ratio : P ⟹ I ⟹ I
lift_rules d0, F, d, denom, G : P ⟹ I ⟹ I ⟹ I
lift_rules farField : P ⟹ I ⟹ X ⟹ X

lift_rules vDen, vBase, vTerm, tBase, tTerm : P ⟹ I
lift_rules farV : P ⟹ I ⟹ I
lift_rules farY : P ⟹ X ⟹ I
lift_rules lastJ : P ⟹ I ⟹ I
lift_rules lastV, lastW : P ⟹ I ⟹ I ⟹ I
lift_rules lastField : P ⟹ I ⟹ I ⟹ X ⟹ X
lift_rules aStar : P ⟹ I ⟹ I ⟹ I
lift_rules delay : P ⟹ I ⟹ I

lift_rules ur, fr, refV, dLam, dA, dAlpha, dM, dF, dV : P ⟹ I
lift_rules coeff : P ⟹ I ⟹ I
lift_rules halfTan : I ⟹ I
lift_rules test : P ⟹ I ⟹ I ⟹ I
lift_rules test4, test5 : P ⟹ I

end ParamMem
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check
open Checks Set

structure Rule where
  start : Iv
  stop : Iv
  field : Iv → Box → Box
  guard : Iv → Box → Bool
  singular : Bool := false

/-- Packed Run data. -/
structure Run where
  n : Nat
  code : Nat

namespace Run

def decodeEnd (k : Nat) : Grid :=
  ⟨(k % 2^24) <<< 110, 1 <<< 133⟩

def decodeIv (k : Nat) : Iv :=
  Iv.interval (decodeEnd k) (decodeEnd (k >>> 24))

def output (r : Run) (i : Nat) : Box :=
  let k := r.code >>> (i*96)
  (decodeIv k, decodeIv (k >>> 48))

def last (r : Run) := r.output (r.n - 1)

def input (r : Run) (initial : Box) (i : Nat) :=
  bif i == 0 then initial else r.output (i-1)

def tubeMargin : Grid := ⟨2^98, 0⟩

def expand (i : Iv) : Iv := i + Iv.interval (-tubeMargin) tubeMargin

def tube (u v : Box) : Box :=
  (expand (u.1.hull v.1), expand (u.2.hull v.2))

/-- Mesh. -/
def time (g : Rule) (n i : Nat) : Iv :=
  (g.start.scale (n-i) + g.stop.scale i).divNat n

def euler (singular : Bool) (a b h u f : Iv) : Iv :=
  bif singular then
    let r := a^2 / b^2
    r * u + (1-r) * f
  else u + h * f

def step (g : Rule) (n i : Nat) (u v : Box) : Bool :=
  let a := time g n i
  let b := time g n (i+1)
  let h := (g.stop - g.start).divNat n
  let x := a.hull b
  let t := tube u v
  let f := g.field x t
  g.guard x t &&
    (euler g.singular a b h u.1 f.1).subset v.1 &&
    (euler g.singular a b h u.2 f.2).subset v.2

def loop (n : Nat) (f : Nat → Bool) := (List.range n).all f

def check (r : Run) (g : Rule) (initial : Box) :=
  r.n != 0 &&
    loop r.n fun i => step g r.n i (r.input initial i) (r.output i)

end Run

noncomputable section

/-- Real derivative statement, with special treatment of the early arc. -/
def Trajectory (sol : ℝ → Plane) (x : ℝ) (v : Plane) : Bool → Prop
  | true => HasDerivAt (fun x => x^(2:ℕ) • sol x) ((2*x) • v) x
  | false => HasDerivAt sol v x

/-- Given a real solution, requirements on the interval rule.
`extra` gives any desired extra bounds. -/
structure Rule.Spec (g : Rule) (p q : ℝ) (sol : ℝ → Plane) (extra : ℝ → Prop) : Prop where
  lt : p < q
  nonneg : g.singular = true → 0 ≤ p
  start : g.start.Mem p
  stop : g.stop.Mem q
  cont : ContinuousOn sol (Icc p q)
  field {x : ℝ} {j : Iv} {u : Box} (hx : x ∈ Icc p q) (hj : j.Mem x)
      (hu : BoxMem u (sol x)) (h : g.guard j u = true) :
    extra x ∧ (x ∈ Ioo p q → ∃ v, BoxMem (g.field j u) v ∧ Trajectory sol x v g.singular)

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check
end

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check.Run
open Checks Set
noncomputable section

/-! ## Partial step formula -/

variable {s : Bool} {a b t u v : ℝ}

private def advance (s : Bool) (a b u v : ℝ) : ℝ :=
  bif s then a^2/b^2*u + (1-a^2/b^2)*v else u+(b-a)*v

private theorem cauchy (π : Plane →L[ℝ] ℝ) {sol vel : ℝ → Plane}
    (hab : a < b) (ha : s = true → 0 ≤ a)
    (hc : ContinuousOn sol (Icc a b))
    (h : ∀ x ∈ Ioo a b, Trajectory sol x (vel x) s) :
    ∃ x ∈ Ioo a b, π (sol b) = advance s a b (π (sol a)) (π (vel x)) := by
  cases s with
  | false =>
    obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope _ _
      hab (π.continuous.comp_continuousOn hc) (fun x hx => π.hasFDerivAt.comp_hasDerivAt x (h x hx))
    refine ⟨x, hx, ?_⟩
    dsimp only [Function.comp_apply] at e
    simp only [advance, Bool.cond_false]
    vector [e, hab]
  | true =>
    obtain ⟨x, hx, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun x => π (x^(2:ℕ) • sol x)) _
      hab (π.continuous.comp_continuousOn ((continuousOn_id.pow 2).smul hc))
      (fun x hx => π.hasFDerivAt.comp_hasDerivAt x (h x hx))
      (fun x => x^(2:ℕ)) (fun x => 2*x) (continuousOn_id.pow 2)
      (fun x _ => by simpa using hasDerivAt_pow 2 x)
    refine ⟨x, hx, ?_⟩
    simp only [map_smul, smul_eq_mul] at e
    simp only [advance, Bool.cond_true]
    generalize π (sol a) = va, π (sol b) = vb, π (vel x) = vx at e ⊢
    vector [e, (ha rfl).trans_lt hab, (ha rfl).trans_lt hx.1]

private theorem advance_mem {A B H U F : Iv}
    (ma : A.Mem a) (mb : B.Mem b) (mh : H.Mem (b-a))
    (mu : U.Mem u) (mv : F.Mem v) :
    (euler s A B H U F).Mem (advance s a b u v) := by
  cases s
  · exact mu.add (mh.mul mv)
  · have r := (ma.pow 2).div (mb.pow 2)
    exact (r.mul mu).add ((Iv.mem_one.sub r).mul mv)

private theorem advance_partial {i : Iv}
    (ha : s = true → 0 ≤ a) (l : a < t) (h : t ≤ b)
    (mu : i.Mem u) (mb : i.Mem (advance s a b u v)) :
    i.Mem (advance s a t u v) := by
  have aux {w p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) (mq : i.Mem (u + q*w)) :
      i.Mem (u + p*w) := by
    rcases le_total 0 w with h|h
    · exact Iv.mem_of_between mu mq (by est [hp,h]) (by est [hq,h])
    · exact Iv.mem_of_between mq mu (by est [hq,h]) (by est [hp,h])
  cases s
  · exact aux (sub_nonneg.mpr l.le) (sub_le_sub_right h _) mb
  · have e (x) : advance true a x u v = u + (1-a^2/x^2) * (v-u) := by
      simp only [advance, Bool.cond_true]; vector
    rw [e] at mb ⊢
    have t0 := (ha rfl).trans_lt l
    exact aux (by est [ha rfl,l]) (sub_le_sub_left
      (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos t0 _)
        (pow_le_pow_left₀ t0.le h _)) _) mb

/-! ## Topology of tubes -/

open Filter
open scoped Topology

private theorem ivClosed (i : Iv) : IsClosed {x | i.Mem x} := by
  by_cases h : i.err = 0
  · simp only [Iv.Mem, h, true_implies]
    exact isClosed_Icc
  · simp [Iv.Mem, h]

private theorem boxClosed (U : Box) : IsClosed {x | BoxMem U x} := by
  have e : {x | BoxMem U x} = {x | U.1.Mem x} ×ˢ {x | U.2.Mem x} :=
    Set.ext fun _ => ⟨fun h => ⟨h.fst,h.snd⟩, fun h => ⟨h.1,h.2⟩⟩
  rw [e]
  exact (ivClosed _).prod (ivClosed _)

private theorem expand_mem {i : Iv} (hu : i.Mem u) :
    ∀ᶠ y in 𝓝 u, (expand i).Mem y := by
  have p : 0 < tubeMargin.val :=
    div_pos (sub_pos.mpr (Nat.cast_lt.mpr (Nat.two_pow_pos _))) Grid.denom_pos
  filter_upwards [Icc_mem_nhds (sub_lt_self u p) (lt_add_of_pos_right u p)] with y h
  have hm : (Iv.interval (-tubeMargin) tubeMargin).Mem (y-u) :=
    Iv.mem_interval (by rw [Grid.val_neg]; est [h.1]) (by est [h.2])
  simpa only [expand, add_sub_cancel] using hu.add hm

private def HullMem (U V : Box) (x : Plane) :=
  (U.1.hull V.1).Mem x.1 ∧ (U.2.hull V.2).Mem x.2

variable {U V : Box}

private theorem tube_mem {x} (hx : HullMem U V x) :
    ∀ᶠ y in 𝓝 x, BoxMem (tube U V) y :=
  ((continuous_fst.continuousAt.eventually (expand_mem hx.1)).and
    (continuous_snd.continuousAt.eventually (expand_mem hx.2))).mono
      fun _ h => ⟨h.1,h.2⟩

/-! ## A single successful step -/

variable {g : Rule} {p q : ℝ} {sol : ℝ → Plane} {extra : ℝ → Prop}

private theorem single (hs : g.Spec p q sol extra)
    (ha : p ≤ a) (hab : a < b) (hb : b ≤ q)
    (start : BoxMem U (sol a))
    {X : Iv} (domain : ∀ t ∈ Icc a b, X.Mem t)
    (guard : g.guard X (tube U V) = true)
    (test : ∀ v, BoxMem (g.field X (tube U V)) v →
      BoxMem V (advance g.singular a b (sol a).1 v.1, advance g.singular a b (sol a).2 v.2)) :
    BoxMem V (sol b) ∧ ∀ t ∈ Icc a b, extra t := by
  let S := sol ⁻¹' {x | BoxMem (tube U V) x}
  have hc := hs.cont.mono (Icc_subset_Icc ha hb)
  have ha' : g.singular = true → 0 ≤ a := fun h => (hs.nonneg h).trans ha
  have fld {x} (hx : x ∈ Icc a b) (hS : x ∈ S) :=
    hs.field (Icc_subset_Icc ha hb hx) (domain _ hx) hS guard
  have run {t} (ht : a < t) (le : t ≤ b) (sub : Icc a t ⊆ S) :
      HullMem U V (sol t) ∧ (t = b → BoxMem V (sol t)) := by
    have exists_vel (x) (hx : x ∈ Ioo a t) := (fld
      ⟨hx.1.le, hx.2.le.trans le⟩ (sub ⟨hx.1.le,hx.2.le⟩)).2
        ⟨ha.trans_lt hx.1, (hx.2.trans_le le).trans_le hb⟩
    choose! vel m d using exists_vel
    have c := hc.mono (Icc_subset_Icc_right le)
    obtain ⟨x,hx,e⟩ := cauchy (ContinuousLinearMap.fst ℝ ℝ ℝ) ht ha' c d
    obtain ⟨y,hy,f⟩ := cauchy (ContinuousLinearMap.snd ℝ ℝ ℝ) ht ha' c d
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at e f
    have one := (test _ (m x hx)).fst
    have two := (test _ (m y hy)).snd
    constructor
    · rw [HullMem, e, f]
      exact ⟨advance_partial ha' ht le (start.fst.hull_left _) (one.hull_right _),
        advance_partial ha' ht le (start.snd.hull_left _) (two.hull_right _)⟩
    · rintro rfl
      exact ⟨e.symm ▸ one, f.symm ▸ two⟩

  have startHull : HullMem U V (sol a) := ⟨start.fst.hull_left _, start.snd.hull_left _⟩
  have all : Icc a b ⊆ S := by
    have closed : IsClosed (S ∩ Icc a b) := by
      rw [inter_comm]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc (boxClosed _)
    refine closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      (tube_mem startHull).self_of_nhds ?_
    intro t ht sub
    have h : HullMem U V (sol t) := by
      rcases ht.1.eq_or_lt with e | h
      · exact e ▸ startHull
      · exact (run h ht.2.le sub).1
    have ct := hc t ⟨ht.1,ht.2.le⟩
    have mem := mem_of_superset (Icc_mem_nhdsGT ht.2) (Icc_subset_Icc_left ht.1)
    exact (ct.mono_of_mem_nhdsWithin mem).eventually (tube_mem h)
  exact ⟨(run hab le_rfl all).2 rfl, fun _ ht => (fld ht (all ht)).1⟩

/-! ## From a run to bounds throughout -/

/-- End box is valid, and the extra check holds throughout. -/
public theorem sound {r : Run}
    (hs : g.Spec p q sol extra) (hp : BoxMem U (sol p))
    (h : r.check g U = true) :
    BoxMem r.last (sol q) ∧ ∀ x ∈ Icc p q, extra x := by
  simp only [check, loop, Bool.and_eq_true, bne_iff_ne,
    List.all_eq_true, List.mem_range] at h
  have hn : 0 < (r.n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.1)
  let d := (q-p) / r.n
  let mesh (i : Nat) := p + i * d
  have left : mesh 0 = p := by simp [mesh]
  have right : mesh r.n = q := by dsimp only [mesh,d]; vector [hn]
  have mono : StrictMono mesh := fun _ _ hi =>
    add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hi)
      (div_pos (sub_pos.mpr hs.lt) hn)) _
  have encl i (hi : i ≤ r.n) : (time g r.n i).Mem (mesh i) := by
    have e := ((hs.start.scale (r.n-i)).add (hs.stop.scale i)).divNat r.n
    rwa [show (↑(r.n-i)*p+i*q)/(r.n:ℝ) = mesh i by
      rw [Nat.cast_sub hi]; dsimp only [mesh,d]; vector [hn]] at e

  have tick i (hi : i < r.n) (m : BoxMem (r.input U i) (sol (mesh i))) :
      BoxMem (r.output i) (sol (mesh (i+1))) ∧
        ∀ x ∈ Icc (mesh i) (mesh (i+1)), extra x := by
    have e := h.2 i hi
    simp only [step, Bool.and_eq_true] at e
    refine single hs (left ▸ mono.monotone (Nat.zero_le i)) (mono (Nat.lt_succ_self _))
      (right ▸ mono.monotone hi) m ?_ e.1.1 ?_
    · intro t ht
      exact Iv.mem_of_between ((encl i hi.le).hull_left _)
        ((encl (i+1) hi).hull_right _) ht.1 ht.2
    · intro v mf
      have diff := (hs.stop.sub hs.start).divNat r.n
      have eq : (q-p)/r.n = mesh (i+1)-mesh i := by
        change d = _
        simp only [mesh,Nat.cast_add,Nat.cast_one]
        vector
      rw [eq] at diff
      exact ⟨(advance_mem (encl i hi.le) (encl (i+1) hi) diff m.fst mf.fst).subset e.1.2,
        (advance_mem (encl i hi.le) (encl (i+1) hi) diff m.snd mf.snd).subset e.2⟩

  have through i (hi : i < r.n) :
      BoxMem (r.output i) (sol (mesh (i+1))) ∧
        ∀ x ∈ Icc p (mesh (i+1)), extra x := by
    induction i with
    | zero =>
      rw [← left]
      apply tick 0 hi
      rw [left]
      exact hp
    | succ i ih =>
      obtain ⟨m,pre⟩ := ih (lt_trans (Nat.lt_succ_self _) hi)
      obtain ⟨m',post⟩ := tick (i+1) hi (by simpa [input] using m)
      refine ⟨m', fun x hx => ?_⟩
      rcases le_total x (mesh (i+1)) with l|l
      · exact pre x ⟨hx.1,l⟩
      · exact post x ⟨l,hx.2⟩
  have pos := Nat.pos_of_ne_zero h.1
  have result := through (r.n-1) (Nat.sub_lt pos Nat.one_pos)
  rw [Nat.sub_add_cancel pos, right] at result
  exact result

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check.Run

/-!
## Main checks
-/

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check
open Checks Set

/-! ## Rules to step through the arcs -/

def earlyGuard (v : Box) : Bool :=
  Iv.le (1/2) v.1 && v.1.le 4

def lastGuard (v : Box) : Bool :=
  v.1.abs.le 2

def farGuard (p : Param Iv) (y : Iv) (v : Box) : Bool :=
  v.1.abs.le (5/2) && Iv.le (2/3) (p.d y v.1) && (p.G y v.1).abs.le 2

def early (p : Param Iv) (z a b : Iv) (extra : Bool) : Rule where
  start := a
  stop := b
  field := p.earlyField z
  guard _ v := !extra || earlyGuard v
  singular := true

-- Here the increasing running variable is -y.
def far (p : Param Iv) (extra : Bool) : Rule where
  start := -p.yE
  stop := -p.yF
  field x := p.farField (-x)
  guard x v := Iv.lt 0 (p.denom (-x) v.1) && (!extra || farGuard p (-x) v)

def last (p : Param Iv) (vA : Iv) (extra : Bool) : Rule where
  start := -1
  stop := 1
  field := p.lastField vA
  guard _ v := !extra || lastGuard v

/-! ## The check -/

def discard (p : Param Iv) :=
  p.num.le (5*p.a * p.δ^3 * p.den) || p.test4.lt 0

inductive Mode
  | main
  | pos
  | neg
  | small

def Mode.extra : Mode → Bool
  | .small => true
  | .main | .pos | .neg => false

structure Cert where
  eA : Run
  eB : Run
  moreB : Run
  fA : Run
  fB : Run
  final : Run

def runs (p : Param Iv) (ex : Bool) (c : Cert) :=
  c.eA.check (early p 1 0 (1/2) ex) p.earlyInit &&
  c.eB.check (early p (-1) 0 2 ex) p.earlyInit &&
  c.moreB.check (early p (-1) 2 (5/2) ex) c.eB.last &&
  c.fA.check (far p ex) (p.enter (1/2) c.eA.last) &&
  c.fB.check (far p ex) (p.enter (5/2) c.moreB.last) &&
  c.final.check (last p (p.farV c.fA.last.1) ex) (0, p.farY c.fA.last)

def header (p : Param Iv) (mode : Mode) :=
  Iv.lt 0 p.sE && p.yF.lt p.yE &&
    match mode with
    | .main => p.test5.lt 0
    | .pos | .neg | .small => true

def finish (p : Param Iv) (mode : Mode) (c : Cert) :=
  let x := c.fA.last.1 + c.fB.last.1
  let q := p.aStar x c.final.last.1
  match mode with
  | .main =>
    (p.earlyV 2 c.eB.last.1 + p.farV c.fB.last.1).lt 0 &&
    ((p.a.lt q || q.lt p.a) ||
      let d := p.delay (c.final.last.2 + p.farY c.fB.last)
      Iv.lt (63/128) (max p.a q) && p.δ.lt (1/4) && Iv.lt (1/4) d && d.lt 1)
  | .pos => p.a.lt q
  | .neg => q.lt p.a
  | .small =>
    let k := p.coeff x
    Iv.le (-35/64) k && k.le (-25/64)

def check (p : Param Iv) (mode : Mode) (c : Cert) :=
  header p mode && runs p mode.extra c && finish p mode c

/-! ## Results on a parameter box -/

def MainOn (b : Param Iv) :=
  ∀ p, ParamMem b p →
    5*p.a*p.δ^3*p.den < p.num → 0 ≤ p.test4 →
    p.test5 < 0 ∧ p.Ready ∧
      ∀ t : Tour p, t.Valid →
        t.vB + t.vBA < 0 ∧
        (p.a = t.aStar → 63/128 < p.a ∧ p.δ < 1/4 ∧ t.delay ∈ Ioo (1/4) 1)

-- Auxiliary entry points for the four additional checks.
def pointBox (d : Iv) : Param Iv := ⟨511/1024, d^4⟩

def smallBox : Param Iv := ⟨Iv.hull (63/128) (1/2), Iv.hull 0 (1 / 2^40)⟩

-- Parameter partition cuts in units of 1/65536.
def cut (k : Nat) : Grid := ⟨k * 2^112, 0⟩

def rect (al ah dl dh : Nat) : Param Iv :=
  ⟨Iv.interval (cut al) (cut ah), Iv.interval (cut dl) (cut dh)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check
end

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check
open Checks Set
variable {b : Param Iv} {p : Param ℝ} {t : Tour p} {c : Cert}

/-! ## Spec for each arc rule -/

section

private theorem half_mem : (1/2 : Iv).Mem (1/2) :=
  Iv.mem_one.div (Iv.mem_ofNat 2)
private theorem quarter_mem : (1/4 : Iv).Mem (1/4) :=
  Iv.mem_one.div (Iv.mem_ofNat 4)
private theorem five_halves_mem : (5/2 : Iv).Mem (5/2) :=
  (Iv.mem_ofNat 5).div (Iv.mem_ofNat 2)
private theorem lo_mem : (63/128 : Iv).Mem (63/128) :=
  (Iv.mem_ofNat 63).div (Iv.mem_ofNat 128)

variable (m : ParamMem b p) (ht : t.Valid) (D : Wall) (ex : Bool)
include m ht

private theorem earlySpec {z lo hi : Iv} {l r : ℝ} (mz : z.Mem D.sgn)
    (ml : lo.Mem l) (mr : hi.Mem r) (hl : 0 ≤ l) (h : l < r) (hr : r ≤ xe D) :
    (early b z lo hi ex).Spec l r (t.early D)
      (fun x => ex → (t.early D x).1 ∈ Icc (1/2) 4) where
  lt := h
  nonneg _ := hl
  start := ml
  stop := mr
  cont := (ht.early_cont D).mono (Icc_subset_Icc hl hr)
  field _ mj mu q := by
    constructor
    · intro e
      simp [early, earlyGuard, e] at q
      exact ⟨half_mem.le mu.fst q.1, mu.fst.le (Iv.mem_ofNat 4) q.2⟩
    · intro hx
      exact ⟨_, m.earlyField mz mj mu, ht.early_deriv D (Ioo_subset_Ioo hl hr hx)⟩

private theorem lastSpec {v : Iv} (mv : v.Mem t.vA) :
    (last b v ex).Spec (-1) 1 t.last (fun x => ex → |(t.last x).1| ≤ 2) where
  lt := by norm_num
  nonneg := by simp [last]
  start := Iv.mem_one.neg
  stop := Iv.mem_one
  cont := ht.last_cont
  field _ mj mu q := by
    constructor
    · intro e
      simp [last, lastGuard, e] at q
      exact mu.fst.abs.le (Iv.mem_ofNat 2) q
    · exact fun hx => ⟨_, m.lastField mv mj mu, ht.last_deriv hx⟩

private theorem farSpec (h : p.Ready) :
    (far b ex).Spec (-p.yE) (-p.yF) (fun x => t.far D (-x)) (fun x => ex →
      let u := (t.far D (-x)).1
      |u| ≤ 5/2 ∧ 0 < p.denom (-x) u ∧ 2/3 ≤ p.d (-x) u ∧ |p.G (-x) u| ≤ 2) where
  lt := neg_lt_neg h.2
  nonneg := by simp [far]
  start := m.yE.neg
  stop := m.yF.neg
  cont := (ht.far_cont D).comp continuousOn_id.neg
    (fun _ hx => ⟨le_neg.mpr hx.2, neg_le.mpr hx.1⟩)
  field {x _ _} _ mj mu q := by
    simp only [far, Bool.and_eq_true] at q
    have safe := Iv.mem_zero.lt (m.denom mj.neg mu.fst) q.1
    constructor
    · intro e
      have k := q.2
      simp [e, farGuard] at k
      exact ⟨mu.fst.abs.le five_halves_mem k.1.1, safe,
        ((Iv.mem_ofNat 2).div (Iv.mem_ofNat 3)).le (m.d mj.neg mu.fst) k.1.2,
        (m.G mj.neg mu.fst).abs.le (Iv.mem_ofNat 2) k.2⟩
    · intro hx
      refine ⟨_, m.farField mj.neg mu, ?_⟩
      have dv := ht.far_deriv D ⟨lt_neg.mpr hx.2, neg_lt.mpr hx.1⟩ safe
      have w := dv.scomp_of_eq x ((hasDerivAt_id x).neg) rfl
      rw [neg_smul, one_smul, neg_neg] at w
      exact w

end

/-! ## Outputs of successful runs -/

private structure Outputs (t : Tour p) (c : Cert) : Prop where
  b : BoxMem c.eB.last (t.early .B 2)
  a : BoxMem c.fA.last (t.far .A p.yF)
  ba : BoxMem c.fB.last (t.far .B p.yF)
  ab : BoxMem c.final.last (t.last 1)

private theorem run_far (m : ParamMem b p) (ht : t.Valid) (hr : p.Ready) (D : Wall)
    {I : Iv} (mi : I.Mem (xe D)) {u : Box} (mu : BoxMem u (t.early D (xe D)))
    {r : Run} {ex : Bool} (h : r.check (far b ex) (b.enter I u) = true) :
    BoxMem r.last (t.far D p.yF) ∧ (ex → ∀ y ∈ Icc p.yF p.yE,
      let x := (t.far D y).1
      |x| ≤ 5/2 ∧ 0 < p.denom y x ∧ 2/3 ≤ p.d y x ∧ |p.G y x| ≤ 2) := by
  have init : BoxMem (b.enter I u) (t.far D (- -p.yE)) := by
    rw [neg_neg, ht.far_init]
    exact m.enter mi mu
  obtain ⟨e,f⟩ := Run.sound (farSpec m ht D _ hr) init h
  rw [neg_neg] at e
  refine ⟨e, fun k y hy => ?_⟩
  have g := f (-y) ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩ k
  rwa [neg_neg] at g

private theorem output (m : ParamMem b p) (hr : p.Ready)
    {ex : Bool} (h : runs b ex c) (ht : t.Valid) :
    Outputs t c ∧ (ex → t.Bounds) := by
  simp only [runs, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨e,f⟩,g⟩,a⟩,ba⟩,l⟩ := h

  have ei (D) : BoxMem b.earlyInit (t.early D 0) := by
    rw [ht.early_init]; exact m.earlyInit
  have ia : (1/2 : Iv).Mem (xe .A) :=
    (show xe .A = 1/2 by norm_num [xe]) ▸ half_mem
  have ib : (5/2 : Iv).Mem (xe .B) :=
    (show xe .B = 5/2 by norm_num [xe]) ▸ five_halves_mem
  have k : 2 < xe .B := by norm_num [xe]

  obtain ⟨mA,bA⟩ := Run.sound (earlySpec m ht .A _ Iv.mem_one Iv.mem_zero
    ia le_rfl (by norm_num [xe]) le_rfl) (ei _) e
  obtain ⟨m2,b2⟩ := Run.sound (earlySpec m ht .B _ Iv.mem_one.neg Iv.mem_zero
    (Iv.mem_ofNat 2) le_rfl zero_lt_two k.le) (ei _) f
  obtain ⟨mB,bB⟩ := Run.sound (earlySpec m ht .B _ Iv.mem_one.neg
    (Iv.mem_ofNat 2) ib zero_lt_two.le k le_rfl) m2 g

  obtain ⟨ma,fa⟩ := run_far m ht hr .A ia mA a
  obtain ⟨mb,fb⟩ := run_far m ht hr .B ib mB ba

  have li : BoxMem (0,b.farY c.fA.last) (t.last (-1)) := by
    rw [ht.last_init]; exact ⟨Iv.mem_zero, m.farY ma⟩
  obtain ⟨ml,bl⟩ := Run.sound (lastSpec m ht _ (m.farV ma.fst)) li l

  refine ⟨⟨m2, ma, mb, ml⟩, fun h => ⟨?_, ?_, fun hz => bl _ hz h⟩⟩
  · intro D x hx
    cases D
    · exact bA x hx h
    · rcases le_total x 2 with k | k
      · exact b2 x ⟨hx.1,k⟩ h
      · exact bB x ⟨k,hx.2⟩ h
  · intro D y hy
    cases D
    · exact fa h y hy
    · exact fb h y hy

private theorem ready_of_header (m : ParamMem b p) {mode} (h : header b mode) :
    p.Ready := by
  simp only [header, Bool.and_eq_true] at h
  exact ⟨Iv.mem_zero.lt m.sE h.1.1, m.yF.lt m.yE h.1.2⟩

private theorem star_mem (m : ParamMem b p) (o : Outputs t c) :
    (b.aStar (c.fA.last.1 + c.fB.last.1) c.final.last.1).Mem t.aStar :=
  m.aStar (o.a.fst.add o.ba.fst) o.ab.fst

/-! ## Main rectangle lemmas -/

public theorem MainOn.ofDiscard (h : discard b) : MainOn b := by
  intro p m hc ht
  simp only [discard, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (hc.not_ge (m.num.le ((((Iv.mem_ofNat 5).mul m.a).mul (m.δ.pow 3)).mul m.den) h)).elim
  · exact ((m.test4.lt Iv.mem_zero h).not_ge ht).elim

public theorem MainOn.ofCheck (h : check b .main c) : MainOn b := by
  intro p m _ _
  simp only [check, finish, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨head,runs⟩,v,k⟩ := h
  have hr := ready_of_header m head
  simp only [header, Bool.and_eq_true] at head
  refine ⟨m.test5.lt Iv.mem_zero head.2, hr, ?_⟩
  intro t ht
  have o := (output m hr runs ht).1
  constructor
  · exact ((m.earlyV (Iv.mem_ofNat 2) o.b.fst).add (m.farV o.ba.fst)).lt Iv.mem_zero v
  intro he
  have ms := star_mem m o
  rcases k with (lt | gt) | ⟨⟨⟨a,d⟩,l⟩,u⟩
  · exact ((m.a.lt ms lt).ne he).elim
  · exact ((ms.lt m.a gt).ne he.symm).elim
  · have al := lo_mem.lt (m.a.max ms) a
    rw [← he, max_self] at al
    have md := m.delay (o.ab.snd.add (m.farY o.ba))
    exact ⟨al, m.δ.lt quarter_mem d, quarter_mem.lt md l, md.lt Iv.mem_one u⟩

private theorem range_split {l r : Grid} {x} (k : Grid)
    (h : (Iv.interval l r).Mem x) :
    (Iv.interval l k).Mem x ∨ (Iv.interval k r).Mem x :=
  (le_total x k.val).imp (fun s _ => ⟨(h rfl).1,s⟩) (fun s _ => ⟨s,(h rfl).2⟩)

public theorem MainOn.split_a {al ah dl dh s}
    (l : MainOn (rect al s dl dh)) (r : MainOn (rect s ah dl dh)) :
    MainOn (rect al ah dl dh) := by
  intro p m
  rcases range_split (cut s) m.a with h | h
  · exact l p ⟨h,m.δ⟩
  · exact r p ⟨h,m.δ⟩

public theorem MainOn.split_δ {al ah dl dh s}
    (l : MainOn (rect al ah dl s)) (r : MainOn (rect al ah s dh)) :
    MainOn (rect al ah dl dh) := by
  intro p m
  rcases range_split (cut s) m.δ with h | h
  · exact l p ⟨m.a,h⟩
  · exact r p ⟨m.a,h⟩

/-! ## Additional checks -/

private theorem point_mem {i : Iv} {d} (h : i.Mem d) :
    ParamMem (pointBox i) (point d) :=
  ⟨(Iv.mem_ofNat 511).div (Iv.mem_ofNat 1024), h.pow 4⟩

private theorem pos (m : ParamMem b p) (h : check b .pos c) :
    p.Ready ∧ ∀ t : Tour p, t.Valid → p.a < t.aStar := by
  simp only [check, Bool.and_eq_true] at h
  have r := ready_of_header m h.1.1
  exact ⟨r, fun _ ht => m.a.lt (star_mem m (output m r h.1.2 ht).1) h.2⟩

private theorem neg (m : ParamMem b p) (h : check b .neg c) :
    p.Ready ∧ ∀ t : Tour p, t.Valid → t.aStar < p.a := by
  simp only [check, Bool.and_eq_true] at h
  have r := ready_of_header m h.1.1
  exact ⟨r, fun _ ht => (star_mem m (output m r h.1.2 ht).1).lt m.a h.2⟩

private theorem small_mem (ha : p.a ∈ Icc (63/128) (1/2))
    (hd : p.δ ∈ Ioc 0 (1 / 2^40)) :
    ParamMem smallBox p :=
  ⟨Iv.mem_of_between (lo_mem.hull_left _) (half_mem.hull_right _) ha.1 ha.2,
    Iv.mem_of_between (Iv.mem_zero.hull_left _)
      ((Iv.mem_one.div ((Iv.mem_ofNat 2).pow 40)).hull_right _) hd.1.le hd.2⟩

private theorem small (m : ParamMem b p) (h : check b .small c) :
    p.Ready ∧ ∀ t : Tour p, t.Valid → t.Bounds ∧ t.coeff ∈ Icc (-35/64) (-25/64) := by
  simp only [check, finish, Bool.and_eq_true] at h
  have r := ready_of_header m h.1.1
  refine ⟨r, fun t ht => ?_⟩
  obtain ⟨o,v⟩ := output m r h.1.2 ht
  have k := m.coeff (o.a.fst.add o.ba.fst)
  exact ⟨v rfl,
    ((Iv.mem_ofNat 35).neg.div (Iv.mem_ofNat 64)).le k h.2.1,
    k.le ((Iv.mem_ofNat 25).neg.div (Iv.mem_ofNat 64)) h.2.2⟩

private theorem val_cut (k) : (cut k).val = k / (65536:ℝ) := by
  simp only [cut, Grid.val_mk, Grid.unit, Grid.bits, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_zero, sub_zero]
  ring

private theorem root_mem (ha : p.a ∈ Icc (1/6) (1/2)) (hd : p.δ ∈ Ioc 0 (1/2)) :
    ParamMem (rect 10922 32768 0 32768) p := by
  refine ⟨Iv.mem_interval ?_ ?_, Iv.mem_interval ?_ ?_⟩
  · exact le_trans (by rw [val_cut]; norm_num) ha.1
  · exact ha.2.trans (by rw [val_cut]; norm_num)
  · exact le_trans (by rw [val_cut]; norm_num) hd.1.le
  · exact hd.2.trans (by rw [val_cut]; norm_num)

public theorem of_checks {c₁ c₂ c₃ cs}
    (h : MainOn (rect 10922 32768 0 32768))
    (h₁ : check (pointBox (1/4)) .pos c₁)
    (h₂ : check (pointBox (5/8)) .neg c₂)
    (h₃ : check (pointBox (3/4)) .pos c₃)
    (hs : check smallBox .small cs) : Verified where
  main ha hd := h _ (root_mem ha hd)
  sign1 := pos (point_mem quarter_mem) h₁
  sign2 := neg (point_mem ((Iv.mem_ofNat 5).div (Iv.mem_ofNat 8))) h₂
  sign3 := pos (point_mem ((Iv.mem_ofNat 3).div (Iv.mem_ofNat 4))) h₃
  small ha hd := small (small_mem ha hd) hs

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check
