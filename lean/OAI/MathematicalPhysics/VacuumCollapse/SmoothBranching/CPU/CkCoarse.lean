module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Coarse accounting

For Ck6–7 it's convenient to pass from frequencies and costs to
coarse standardized quantities for the event-bookkeeping part of the proof.
Prices in units S. We multiply both by 1000 for convenience. We do this
only for quantities in fixed bounded ranges (in the right units).

`carith` is linear arithmetic combining both levels, allowing losses that are
negligible at the coarse level. It can automate many passages to coarse
inequalities as well as back to fine inequalities (when there's a margin).

These notions are not used as induction predicates within the ultrapower.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

open Ultra Param Filter Topology

@[expose] public section

def Freq0 (r : Hy ℝ) (x : ℝ) : Prop := Near (𝓝 x) (1000 * r)
def Price0 (a : Hy ℝ) (x : ℝ) : Prop := Freq0 (a / S) x

namespace CArith
open scoped RealArith

def Tail (p : ℝ → Prop) := ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε

lemma useHint (g h : ℝ → Prop) (t : Tail h)
    (s : Tail (fun ε => h ε → g ε)) : Tail g :=
  t.mp s

lemma done (p : ℝ → Prop) (h : ∀ ε, p ε) : Tail p :=
  Eventually.of_forall h

lemma bounds : Tail (fun ε => Ev ((giant 1 : ℝ)⁻¹ < ε ∧ ε < 1 / 10^30)) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 10^30 by positivity))]
    with ε pos small
  change 0 < ε at pos
  filter_upwards [(Std.const ε⁻¹).lt_giant_real (show 0 < 1 by decide)] with i hi
  exact ⟨by simpa using one_div_lt_one_div_of_lt (inv_pos.mpr pos) hi, small⟩

lemma hintConst (p : Prop) (hp : p) : Tail (fun _ => Ev p) :=
  done _ (fun _ => Ev.of_forall hp)

lemma hintLt (x y : ℝ) (h : x < y) : Tail (fun ε => Ev (x + ε < y)) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr h))] with ε hε
  exact ev_const.mpr (by rarith [show ε < y - x from hε])

lemma hintFreq (r : Hy ℝ) (x : ℝ) (h : Freq0 r x) :
    Tail (fun ε => Ev (x - ε / 10^15 < 1000 * r ∧ 1000 * r < x + ε / 10^15)) := by
  filter_upwards [self_mem_nhdsWithin] with ε pos
  change 0 < ε at pos
  exact h.tendsto (Ioo_mem_nhds (by rarith [pos]) (by rarith [pos]))

lemma hintPrice (a : Hy ℝ) (x : ℝ) :
    Price0 a x →
    Tail (fun ε => Ev (x - ε / 10^15 < 1000 * (a / S) ∧ 1000 * (a / S) < x + ε / 10^15)) :=
  hintFreq (a / S) x

lemma goalEv (p : Hy Prop) (h : Tail (fun _ => Ev p)) : Ev p :=
  h.exists.choose_spec

lemma goalConst (p : Prop) (h : Tail (fun _ => Ev p)) : p :=
  ev_const.mp (goalEv p h)

lemma goalLe (x y : ℝ) (h : Tail (fun ε => Ev (x ≤ y + ε))) : x ≤ y := by
  by_contra! lt
  obtain ⟨_, e, f⟩ := (h.and (hintLt _ _ lt)).exists
  exact (ev_const.mp e).not_gt (ev_const.mp f)

lemma goalEq (x y : ℝ) (h : Tail (fun ε => Ev (x ≤ y + ε ∧ y ≤ x + ε))) : x = y :=
  (goalLe _ _ (h.mono fun _ e => e.left)).antisymm (goalLe _ _ (h.mono fun _ e => e.right))

lemma goalFreq (r : Hy ℝ) (x : ℝ)
    (h : Tail (fun ε => Ev (x - ε ≤ 1000 * r ∧ 1000 * r ≤ x + ε))) :
    Freq0 r x := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨ε, hε, small⟩ := (h.and (show ∀ᶠ ε in _, ε < δ from
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ))).exists
  filter_upwards [hε] with i hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> rarith [hi.1, hi.2, small]

lemma goalPrice (a : Hy ℝ) (x : ℝ) :
    Tail (fun ε => Ev (x - ε ≤ 1000 * (a / S) ∧ 1000 * (a / S) ≤ x + ε)) → Price0 a x :=
  goalFreq (a / S) x

end CArith
end

namespace CArith
meta section
open Lean Meta Elab Tactic

private def app (n : Name) (args : Array Expr) : MetaM Expr :=
  args.foldlM (init := mkConst n) fun f x => do
    let t ← inferType f
    unless t.isForall && (← isDefEq t.bindingDomain! (← inferType x)) do
      throwError "carith: wrong type for {x}"
    return mkApp f x

private def lastTwo (e : Expr) := #[e.appFn!.appArg!, e.appArg!]

private def hint (t h : Expr) : MetaM Expr := do
  let args := lastTwo
  if t.isAppOfArity ``Freq0 2 then app ``hintFreq ((args t).push h)
  else if t.isAppOfArity ``Price0 2 then app ``hintPrice ((args t).push h)
  else if t.isAppOfArity ``LT.lt 4 then app ``hintLt ((args t).push h)
  else if t.isAppOfArity ``GT.gt 4 then app ``hintLt ((args t).reverse.push h)
  else app ``hintConst #[t, h]

private def start (t : Expr) : MetaM Expr :=
  if t.isAppOfArity ``Ev 1 then app ``goalEv #[t.appArg!]
  else if t.isAppOfArity ``Freq0 2 then app ``goalFreq (lastTwo t)
  else if t.isAppOfArity ``Price0 2 then app ``goalPrice (lastTwo t)
  else if t.isAppOfArity ``LE.le 4 then app ``goalLe (lastTwo t)
  else if t.isAppOfArity ``GE.ge 4 then app ``goalLe (lastTwo t).reverse
  else if t.isAppOfArity ``Eq 3 then app ``goalEq (lastTwo t)
  else app ``goalConst #[t]

private def finish (ev : Array Expr) (step : Expr) (hints : List Expr) : MetaM Expr := do
  let g := (← inferType step).bindingDomain!.appArg! -- body of Tail
  match hints with
  | h :: hs =>
    let p := (← inferType h).appArg!
    return mkApp step (← finish ev (mkApp3 (mkConst ``useHint) g p h) hs)
  | [] =>
    let body ← withLocalDeclD `ε (mkConst ``Real) fun ε => do
      -- Telescope through all the implications, up to the Ev goal
      let mut t := (mkApp g ε).headBeta
      let mut prems := #[]
      while t.isForall do
        prems := prems.push t.bindingDomain!.headBeta
        t := t.bindingBody!.headBeta
      withLocalDeclsD (prems.map fun p => (`h, fun _ => pure p)) fun hs => do
        let pr ← UPar.prove t (ev ++ hs.reverse)
        mkLambdaFVars (#[ε] ++ hs) pr
    return mkApp step (mkApp2 (mkConst ``CArith.done) g body)

/-- Like `upar`, but also takes coarse-scale hypotheses/goals (see `Freq0`, `Price0`).
Accepts explicit hints. Each hint and the goal may be:
* `Ev` of arithmetic, as in `upar`,
* `Freq0` or `Price0`,
* an ordinary real inequality or equality,
* `False` (goal only).
We run `upar` once at variable small tolerance ε. Pay ε/10¹⁵ on coarse hints,
earn ε on coarse goals and strict ordinary inequality hints. Also have 0<ε<10⁻³⁰
and ε>1/(giant 1), the tolerance for infinitesimal quantities. Thus there's
typically room to absorb errors. These are just heuristic margins. Like `upar`,
we may fail even on true statements.
-/
scoped syntax "carith" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| carith $[[$hs,*]]?) =>
  closeMainGoalUsing `carith fun goal _ => do
    let hs ← (hs.map (·.getElems) |>.getD #[]).mapM fun t => elabTerm t none
    withNewMCtxDepth do
      let g := (← instantiateMVars goal).headBeta.consumeMData
      let mut ev := #[]
      let mut tails := #[mkConst ``bounds]
      for h in hs do
        let h ← instantiateMVars h
        let t := (← instantiateMVars (← inferType h)).headBeta.consumeMData
        if t.isAppOfArity ``Ev 1 then ev := ev.push h
        else tails := tails.push (← hint t h)
      let pr ← finish ev (← start g) tails.toList
      unless (← isDefEq g (← inferType pr)) && (← getPostponed).isEmpty do
        throwError "carith: unsupported goal"
      instantiateMVars pr

end
end CArith

public section
open scoped CArith

variable {r s : Hy ℝ} {x y : ℝ}

namespace Freq0

lemma unique (hr : Freq0 r x) (hr' : Freq0 r y) : x = y :=
  tendsto_nhds_unique hr hr'

lemma le (hr : Freq0 r x) (hs : Freq0 s y) (h : Ev (r ≤ s)) : x ≤ y := by
  carith [hr, hs, h]

lemma ev_lt (hr : Freq0 r x) (hs : Freq0 s y) (h : x < y) : Ev (r < s) := by
  carith [hr, hs, h]

lemma add (hr : Freq0 r x) (hs : Freq0 s y) : Freq0 (r + s) (x + y) := by
  carith [hr, hs]

lemma const (x : ℝ) : Freq0 x (1000 * x) := tendsto_const_nhds

lemma zero : Freq0 0 0 := by carith
lemma one : Freq0 1 1000 := by simpa using const 1

lemma price (hr : Freq0 r x) : Price0 (r * S) x := by carith [hr]

end Freq0

lemma exists_freq0 (l u : ℝ) (h : Ev (l ≤ r ∧ r ≤ u)) : ∃ x, Freq0 r x := by
  let f : Hy ℝ := 1000 * r
  have hf : Ev (f ∈ Set.Icc (1000*l) (1000*u)) := h.mono fun ⟨a,b⟩ =>
    ⟨mul_le_mul_of_nonneg_left a (by norm_num), mul_le_mul_of_nonneg_left b (by norm_num)⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (ultra.map @f) hf
  exact ⟨x, hx⟩

lemma Freq0.exists_between {t : Hy ℝ} (hr : Freq0 r x) (hs : Freq0 s y)
    (h : Ev (r ≤ t ∧ t ≤ s)) : ∃ z, Freq0 t z :=
  exists_freq0 ((x-1)/1000) ((y+1)/1000) (by carith [hr, hs, h])

namespace Price0

lemma unique (hr : Price0 r x) (hr' : Price0 r y) : x = y :=
  Freq0.unique hr hr'

private lemma sPos : Ev ((0:ℝ) < S) := .of_forall (Nat.cast_pos.mpr (Nat.succ_pos _))

lemma le (hr : Price0 r x) (hs : Price0 s y) (h : Ev (r ≤ s)) : x ≤ y :=
  Freq0.le hr hs ((sPos.and h).mono fun ⟨p,e⟩ => div_le_div_of_nonneg_right e p.le)

lemma ev_lt (hr : Price0 r x) (hs : Price0 s y) (h : x < y) : Ev (r < s) := by
  carith [hr, hs, h]

lemma add (hr : Price0 r x) (hs : Price0 s y) : Price0 (r + s) (x + y) := by
  carith [hr, hs]

lemma zero : Price0 0 0 := by carith

lemma exists_between {t : Hy ℝ} (hr : Price0 r x) (hs : Price0 s y)
    (h : Ev (r ≤ t ∧ t ≤ s)) : ∃ z, Price0 t z :=
  Freq0.exists_between hr hs ((sPos.and h).mono fun ⟨p,h,k⟩ =>
    ⟨div_le_div_of_nonneg_right h p.le, div_le_div_of_nonneg_right k p.le⟩)

end Price0

lemma exists_price0 (l u : ℝ) (h : Ev (l * S ≤ r ∧ r ≤ u * S)) : ∃ x, Price0 r x :=
  Price0.exists_between (Freq0.const l).price (Freq0.const u).price h

lemma price0_a : Price0 a 244 := by carith
lemma price0_aW : Price0 aW 250 := by carith
lemma price0_aG : Price0 aG 976 := by carith

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
