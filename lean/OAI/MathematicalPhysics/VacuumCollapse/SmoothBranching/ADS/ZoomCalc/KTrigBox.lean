module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TrigBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Trig box estimates in K

The `ktrigbox` tactic (see end of file) transfers strict inequalities
via the standard part in ℝ and uses the `trigbox` solver there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox

set_option autoImplicit false

@[expose] public section

variable [Zoom]

open Ultra Set
open scoped Topology

/-- A standard part. -/
def St (x : K) (a : ℝ) : Prop :=
  ∃ s, Reads x s ∧ Near (𝓝 a) s

lemma st_real (c : ℝ) : St (K.real c) c := ⟨_, .real c, .const c⟩

section
open Ultra.Extensions
variable (x : K) (a : ℝ) (hx : St x a) (y : K) (b : ℝ) (hy : St y b)

include hx hy in
lemma close_lt (h : a < b) : x < y := by
  obtain ⟨s,hs,hs'⟩ := hx
  obtain ⟨t,ht,ht'⟩ := hy
  obtain ⟨c,hc,cb⟩ := exists_between h
  obtain ⟨d,cd,db⟩ := exists_between cb
  have xc := hs.le (.real c) ((hs'.ev_lt (.const c) hc).mono fun e => e.le)
  have dy := (Reads.real d).le ht (((Near.const d).ev_lt ht' db).mono fun e => e.le)
  exact (xc.trans_lt (K.real_strictMono cd)).trans_le dy

include hx hy in
lemma close_le (h : a < b) : x ≤ y := (close_lt x a hx y b hy h).le

include hx hy in
lemma down_le (h : x ≤ y) : a ≤ b :=
  le_of_not_gt fun e => (close_lt y b hy x a hx e).not_ge h

noncomputable def residue (z : K) : ℝ := Classical.epsilon (St z)

include hx hy in
lemma hint (z : K) (h : z ∈ Icc x y) :
    St z (residue z) ∧ residue z ∈ Icc a b := by
  obtain ⟨s,hs⟩ := exists_reads z
  let lo := a-1
  let hi := b+1
  have h₁ := (Reads.real lo).ev_lt hs ((close_lt _ lo (st_real lo) x a hx
    (sub_lt_self _ zero_lt_one)).trans_le h.1)
  have h₂ := hs.ev_lt (Reads.real hi) (h.2.trans_lt (close_lt y b hy _ hi (st_real hi)
    (lt_add_of_pos_right _ zero_lt_one)))
  have hs' : Ev (s ∈ Icc lo hi) := (h₁.and h₂).mono fun hp => ⟨hp.1.le, hp.2.le⟩
  obtain ⟨c,_,hc⟩ := isCompact_Icc.exists_near hs'
  have hz : St z (residue z) := Classical.epsilon_spec (p:=St z) ⟨c,_,hs,hc⟩
  exact ⟨hz, down_le x a hx _ _ hz h.1, down_le _ _ hz y b hy h.2⟩

include hx hy in
lemma st_add : St (x + y) (a + b) := by
  obtain ⟨_,hx,h⟩ := hx
  obtain ⟨_,hy,k⟩ := hy
  exact ⟨_, hx.add hy, h.add k⟩

include hx hy in
lemma st_sub : St (x - y) (a - b) := by
  obtain ⟨_,hx,h⟩ := hx
  obtain ⟨_,hy,k⟩ := hy
  exact ⟨_, hx.sub hy, h.sub k⟩

include hx hy in
lemma st_mul : St (x * y) (a * b) := by
  obtain ⟨_,hx,h⟩ := hx
  obtain ⟨_,hy,k⟩ := hy
  exact ⟨_, hx.mul hy, h.mul k⟩

include hx in
lemma st_neg : St (-x) (-a) := by
  obtain ⟨_,hx,h⟩ := hx
  exact ⟨_, hx.neg, h.tendsto.neg⟩

include hx in
lemma st_abs : St (|x|) (|a|) := by
  obtain ⟨_,hx,h⟩ := hx
  exact ⟨_, hx.abs, h.tendsto.abs⟩

include hx in
lemma st_pow (n : ℕ) : St (x^n) (a^n) := by
  obtain ⟨_,hx,h⟩ := hx
  exact ⟨_, hx.pow n, h.tendsto.pow n⟩

include hx in
lemma st_sin : St (K.sin x) (Real.sin a) := by
  obtain ⟨_,hx,h⟩ := hx
  exact ⟨_, hx.sin, h.map_nhds Real.continuous_sin.continuousAt⟩

include hx in
lemma st_cos : St (K.cos x) (Real.cos a) := by
  obtain ⟨_,hx,h⟩ := hx
  exact ⟨_, hx.cos, h.map_nhds Real.continuous_cos.continuousAt⟩

include hx in
lemma st_sqrt : St (K.sqrt x) (Real.sqrt a) := by
  obtain ⟨_,hx,h⟩ := hx
  exact ⟨_, hx.sqrt, h.tendsto.sqrt⟩

lemma st_zero : St 0 0 := ⟨_, .zero, .const _⟩
lemma st_one : St 1 1 := ⟨_, .one, .const _⟩
lemma st_pi : St K.pi Real.pi := ⟨_, .pi_const, .const _⟩
lemma st_nat (n : ℕ) : St n n := ⟨_, .natCast n, .const _⟩

lemma st_sci (m : ℕ) (s : Bool) (e : ℕ) :
    St (OfScientific.ofScientific m s e) (OfScientific.ofScientific m s e) := by
  have h : K.real (OfScientific.ofScientific m s e) = OfScientific.ofScientific m s e := by
    erw [NNRatCast.toOfScientific_def, map_nnratCast]
    rfl
  rw [← h]
  exact st_real _

include hx in
lemma st_inv (ha : 0 < |a|) : St x⁻¹ a⁻¹ := by
  have h := close_lt _ _ st_zero _ _ (st_abs x a hx) ha
  obtain ⟨_,hx,hx'⟩ := hx
  exact ⟨_, hx.inv (abs_pos.mp h), hx'.tendsto.inv₀ (abs_pos.mp ha)⟩

include hx hy in
lemma st_div (hb : 0 < |b|) : St (x/y) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact st_mul x a hx _ _ (st_inv y b hy hb)

include hx in
lemma st_exp : St (K.exp x) (Real.exp a) := by
  have hu := close_le x a hx _ _ (st_real _) (lt_add_one a)
  obtain ⟨_,hx,h⟩ := hx
  exact ⟨_, hx.exp ((ExpOK.real _).of_le hu), h.map_nhds Real.continuous_exp.continuousAt⟩

include hx in
lemma st_sinh : St ((K.exp x - K.exp (-x)) / 2) (Real.sinh a) := by
  rw [Real.sinh_eq]
  exact st_div _ _ (st_sub _ _ (st_exp x a hx) _ _ (st_exp _ _ (st_neg x a hx)))
    _ _ (st_nat 2) (by norm_num)

include hx in
lemma st_cosh : St ((K.exp x + K.exp (-x)) / 2) (Real.cosh a) := by
  rw [Real.cosh_eq]
  exact st_div _ _ (st_add _ _ (st_exp x a hx) _ _ (st_exp _ _ (st_neg x a hx)))
    _ _ (st_nat 2) (by norm_num)

end

/-! ## Tactic -/

open Lean Meta Elab Tactic

meta section

structure Part where
  x : Expr
  a : Expr
  pf : Expr

def Part.args (u : Part) := #[u.x,u.a,u.pf]

structure Ctx where
  zoom : Expr
  depth : Nat
  atoms : Array Part := #[]
  hints : Array TrigBox.Cert := #[]

def Ctx.app (c : Ctx) (n : Name) (args : Array Expr) :=
  mkAppN (mkApp (mkConst n) c.zoom) args

def Ctx.make (c : Ctx) (x : Expr) (n : Name) (args : Array Expr) : MetaM Part := do
  let pf := c.app n args
  let some (_,z,a) := (← inferType pf).app3? ``St | throwError "bad rule"
  unless ← withTransparency .default (isDefEq z x) do
    throwError "not standard operations on K: {x}"
  return ⟨x,a,pf⟩

def Ctx.lt (c : Ctx) (a b : Expr) : MetaM Expr := do
  TrigBox.search c.hints (← mkLt a b) c.depth

def Ctx.away (c : Ctx) (u : Part) : MetaM Expr := do
  c.lt (← mkNumeral (mkConst ``Real) 0) (← mkAppM ``abs #[u.a])

partial def Ctx.parse (c : Ctx) (x : Expr) : MetaM Part := withIncRecDepth do
  let x := x.headBeta.consumeMData
  for u in c.atoms do
    if u.x == x ||
        (u.x.getAppFn == x.getAppFn && (← withImplicit (isDefEq u.x x))) then
      return u
  let mk := c.make x
  let unary n z := do mk n (← c.parse z).args
  let binary n z w := do mk n ((← c.parse z).args ++ (← c.parse w).args)
  match_expr x with
  | OfNat.ofNat _ n _ =>
    let some k := n.rawNatLit? | throwError "expected numeral"
    match k with
    | 0 => mk ``st_zero #[]
    | 1 => mk ``st_one #[]
    | _ =>
      let u ← mk ``st_nat #[n]
      return { u with a := ← mkNumeral (mkConst ``Real) k }
  | OfScientific.ofScientific _ _ m s e => mk ``st_sci #[m,s,e]
  | DFunLike.coe _ _ _ _ _ z =>
    unless ← isDefEq (← inferType z) (mkConst ``Real) do throwError "expected K.real"
    mk ``st_real #[z]
  | Neg.neg _ _ z => unary ``st_neg z
  | abs _ _ _ z => unary ``st_abs z
  | Inv.inv _ _ z =>
    let u ← c.parse z
    mk ``st_inv (u.args.push (← c.away u))
  | HAdd.hAdd _ _ _ _ z w => binary ``st_add z w
  | HSub.hSub _ _ _ _ z w => binary ``st_sub z w
  | HMul.hMul _ _ _ _ z w => binary ``st_mul z w
  | HDiv.hDiv _ _ _ _ z w =>
    let u ← c.parse z
    let v ← c.parse w
    mk ``st_div (u.args ++ v.args.push (← c.away v))
  | HPow.hPow _ _ _ _ z n =>
    unless ← isDefEq (← inferType n) (mkConst ``Nat) do throwError "expected natural power"
    mk ``st_pow ((← c.parse z).args.push n)
  | K.pi _ => mk ``st_pi #[]
  | K.sin _ z => unary ``st_sin z
  | K.cos _ z => unary ``st_cos z
  | K.sqrt _ z => unary ``st_sqrt z
  | _ =>
    -- Recognize the hyperbolic functions of Geod.Round if imported
    -- (Ctx.make checks that these have the expected definition).
    if x.isAppOfArity `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.cosh 2 then
      unary ``st_cosh x.appArg!
    else if x.isAppOfArity `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.sinh 2 then
      unary ``st_sinh x.appArg!
    else
      throwError "expected K expression with hints for atoms: {x}"

def Ctx.addHint (c : Ctx) (h : Expr) : MetaM Ctx := do
  let tp ← instantiateMVars (← inferType h)
  let some (p,q) := (← whnf tp).and? | throwError "expected Icc membership hint"
  let some (false,x,z) := TrigBox.cmp? p | throwError "expected lower bound"
  let some (false,_,y) := TrigBox.cmp? q | throwError "expected upper bound"
  unless ← isDefEq (← inferType z) (mkApp (mkConst ``K) c.zoom) do
    throwError "expected element of K"
  let z := z.headBeta.consumeMData
  let f := c.app ``hint ((← c.parse x).args ++ (← c.parse y).args.push z)
  unless ← isDefEq tp (← inferType f).bindingDomain! do
    throwError "expected Icc membership hint"
  let hp := mkApp f h
  let u : Part := ⟨z, c.app ``residue #[z], mkProj ``And 0 hp⟩
  return { c with
    atoms := c.atoms.push u
    hints := ← TrigBox.addHint c.hints (mkProj ``And 1 hp) }

partial def Ctx.solve (c : Ctx) (p : Expr) : MetaM Expr := withIncRecDepth do
  if let some (strict,x,y) := TrigBox.cmp? p then
    let u ← c.parse x
    let v ← c.parse y
    return c.app (if strict then ``close_lt else ``close_le)
      (u.args ++ v.args.push (← c.lt u.a v.a))
  if let some (l,r) := (← whnf p).and? then
    return mkApp4 (mkConst ``And.intro) l r (← c.solve l) (← c.solve r)
  throwError "expected comparison, conjunction or Icc membership"

/-- Like `trigbox`, for K. Goals ≤, <, ≥, >, interval membership (`Icc`), or
conjunctions; hints `x ∈ Set.Icc l u` in K. Need **strict** real comparisons
even for non-strict K goals; the proof transfers via taking standard parts.

* `ktrigbox` or `ktrigbox [h,...]` or `ktrigbox 3 [h,...]` to allow bisection.
  Same ranges, precision, and cautions as `trigbox` (see its docstring).
* Understands decimals, +,-,*,/, literal natural powers, abs, K.sin,
  K.cos, K.pi, K.sqrt, K.real (of real `trigbox` expressions), and the
  sinh and cosh of Geod.Round (if imported).
* Hint endpoints may depend on expressions bounded by earlier hints.
  For repeated atoms only first used. Use without metavariables. -/
scoped syntax "ktrigbox" (ppSpace num)? (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| ktrigbox $[$d:num]? $[[$hs,*]]?) => do
    closeMainGoalUsing `ktrigbox fun p _ => do
      let mut c : Ctx := {
        zoom := ← synthInstance (mkConst ``Zoom)
        depth := (d.map (·.getNat)).getD 0 }
      if let some ts := hs then
        for t in ts.getElems do
          c ← c.addHint (← instantiateMVars (← elabTerm t none))
      c.solve (← instantiateMVars p)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox
