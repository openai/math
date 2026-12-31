module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.PinnedInk
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

-- internal

/-!
# Conormal filtration on launch tubes

Three-index bounds for use in WKB; internal. The indices of
`Bill G a p m r`:

* family scale `K⁻ᵖ`;
* conormal order `m` of the difference from a regular
  (circle-independent) extension;
* conormal order `r` of the total field on the tail.

The third index makes products including a factor vanishing at the
source work easily, e.g. a principal coefficient paying for a
derivative loss. The gauge can be `ordinary` for base fields but
will usually be `K.g` allowing subpowers.

The accompanying automation will let us estimate many differential
monomials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Est

open Germ Set Ink

variable {B : Book}

/-- Three-index ledger, larger is better; see header. -/
@[estimate a -p -m -r]
structure Bill (G : Gauge) (a : B.R) (p m r : ℝ) : Prop where
  tail : Edge B a.rep p r G
  split : Line B a.rep p m G

variable {G : Gauge} {a b : B.R} {p q m n r s : ℝ} {f : ℋ (Point → ℂ)}

theorem Ink.Line.bill_aux (h : Line B f p m G) (edge : Edge B f p r G) (e : a.Holds f) :
    Bill G a p m r := /-impl-/
  ⟨edge.congr e, h.congr e⟩

/-! ## Bill calculus -/

@[est_weaken]
theorem Bill.weaken (k : Bill G a p m r)
    (h : q ≤ p ∧ (¬ B.Flat → n ≤ m ∧ s ≤ r)) : Bill G a q n s := /-impl-/ by
  exact ⟨k.tail.relax h.1 (fun d => (h.2 d).2), k.split.relax h.1 (fun d => (h.2 d).1)⟩

theorem Bill.mono (k : Bill G a p m r) (le : q ≤ p) (hm : n ≤ m) (hr : s ≤ r) :
    Bill G a q n s := /-impl-/ k.weaken ⟨le, fun _ => ⟨hm, hr⟩⟩

theorem Bill.add (k : Bill G a p m r) (l : Bill G b p m r) : Bill G (a+b) p m r := /-impl-/ by
  exact (k.split.add l.split).bill_aux (k.tail.add l.tail) (rep_add ..)

@[est]
theorem Bill.add' (k : Bill G a p m r) (l : Bill G b q n s) :
    Bill G (a+b) (min p q) (min m n) (min r s) := /-impl-/
  (k.mono (min_le_left ..) (min_le_left ..) (min_le_left ..)).add
    (l.mono (min_le_right ..) (min_le_right ..) (min_le_right ..))

@[est]
theorem Bill.neg (k : Bill G a p m r) : Bill G (-a) p m r := /-impl-/ by
  let M := -ContinuousLinearMap.id ℝ ℂ
  exact (k.split.clm M).bill_aux (k.tail.clm M) (rep_neg ..)

theorem Bill.sub (k : Bill G a p m r) (l : Bill G b p m r) : Bill G (a-b) p m r := /-impl-/
  sub_eq_add_neg a b ▸ k.add l.neg

@[est]
theorem Bill.sub' (k : Bill G a p m r) (l : Bill G b q n s) :
    Bill G (a-b) (min p q) (min m n) (min r s) := /-impl-/
  sub_eq_add_neg a b ▸ k.add' l.neg

theorem Bill.zero : Bill G (0 : B.R) p m r := /-impl-/ by
  exact Back.zero.line.bill_aux Wisp.zero.edge rep_zero

theorem Bill.raise (k : Bill G a p m r) : Bill G a p m (max r (min m 0)) := /-impl-/ by
  rcases max_choice r (min m 0) with e|e <;> rw [e]
  · exact k
  · exact ⟨k.split.edge_floor, k.split⟩

/-- The split remainder of a product still has high tail order.
Notice that if one factor is paying for a derivative with its *total*
tail order, we need high split order for that factor as well. -/
@[est]
theorem Bill.mul (k : Bill G a p m r) (l : Bill G b q n s) :
    Bill G (a*b) (p+q) (min (min (m+s) (r+n)) (m+n)) (r+s) := /-impl-/ by
  let M := ContinuousLinearMap.mul ℝ ℂ
  have t := k.split.product M l.split k.tail l.tail
    (min_le_of_left_le (min_le_left ..))
    (min_le_of_left_le (min_le_right ..))
    (min_le_right ..)
  exact t.bill_aux (k.tail.op M l.tail) (rep_mul ..)

@[est]
theorem Bill.cc (k : Bill G a p m r) : Bill G a.cc p m r := /-impl-/ by
  let M := Complex.conjCLE.toContinuousLinearMap
  exact (k.split.clm M).bill_aux (k.tail.clm M) (rep_cc ..)

theorem Bill.ordinary (k : Bill ordinary a p m r) : Bill G a p m r := /-impl-/ by
  exact ⟨k.tail.of_ordinary, k.split.of_ordinary⟩

theorem Bill.const {z : ℋ ℂ} (k : G.Dom z (B.ε p)) : Bill G (c z : B.R) p m 0 := /-impl-/
  (Back.const k).line.bill_aux (Back.const k).edge (rep_c _)

@[est]
theorem Bill.fixed (z : ℂ) : Bill G (c z : B.R) 0 (B.level+100) 0 := /-impl-/ by
  apply Bill.const
  simp only [Book.ε_zero]
  exact Gauge.Dom.const z

@[est] theorem Bill.ofNat (n : ℕ) [n.AtLeastTwo] :
    Bill G (ofNat(n) : B.R) 0 (B.level+100) 0 := /-impl-/ Germ.c_ofNat n ▸ Bill.fixed _

@[est] theorem Bill.one :
    Bill G (1 : B.R) 0 (B.level+100) 0 := /-impl-/ Germ.c_one ▸ Bill.fixed _

@[est] theorem Germ.bill_ι : Bill G (ι : B.R) 0 (B.level+100) 0 := /-impl-/ Bill.fixed _

@[est]
theorem Bill.dif (k : Bill G a p m r) (i : Ix) :
    Bill G (dif i a) p (m-B.charge i)
      (max (r-B.charge i) (min (m-B.charge i) 0)) := /-impl-/ by
  exact ((k.split.pd i).bill_aux (k.tail.pd i) (rep_dif ..)).raise

@[est]
theorem Bill.dx (k : Bill G a p m r) (i : Fin 4) :
    Bill G (dx i a) p (m-B.wt i) (max (r-B.wt i) (min (m-B.wt i) 0)) := /-impl-/
  k.dif (.inl (.inr i))

@[est]
theorem Bill.ds (k : Bill G a p m r) :
    Bill G (ds a) p m r := /-impl-/ by
  have h := k.dif (.inl (.inl ()))
  simp only [Book.charge, sub_zero] at h
  exact h.mono le_rfl le_rfl (le_max_left ..)

theorem Bill.circle (k : Bill G a p m r) : Wisp B (wheel a).rep p m G := /-impl-/
  k.split.circle.congr (rep_dif ..)

theorem Ink.Wisp.over (h : Wisp B a.rep p m G) : Bill G a p m m := /-impl-/
  ⟨h.edge, h.line⟩

@[est]
theorem Bill.wheel (k : Bill G a p m r) : Bill G (wheel a) p m m := /-impl-/ by
  exact k.circle.over

theorem Bill.sum {ι : Type} (s : Finset ι) {a : ι → B.R} (k : ∀ i, Bill G (a i) p m r) :
    Bill G (∑ i ∈ s, a i) p m r := /-impl-/
  Finset.sum_induction a (fun x => Bill G x p m r) (fun _ _ => Bill.add) Bill.zero
    (fun i _ => k i)

/-! ## Cost automation

A finite sum uses a worst-case order independently for each index. This
is particularly useful for spacetime sums, where a summand's order can
refer to derivative costs depending on the index of summation. -/

/-- Worst-case order. Definitionally transparent on constant families. -/
def floorBill {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :=
  f (Finite.exists_min f).choose

theorem floorBill_le {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (i : ι) :
    floorBill f ≤ f i := /-impl-/ (Finite.exists_min f).choose_spec i

theorem ofFloor {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (P : ℝ → Prop) (k : ∀ i, P (f i)) : P (floorBill f) := /-impl-/ k _

@[est]
theorem Bill.sum' {ι : Type} [Fintype ι] [Nonempty ι] (s : Finset ι)
    {a : ι → B.R} {p m r : ι → ℝ}
    (k : ∀ i, Bill G (a i) (p i) (m i) (r i)) :
    Bill G (∑ i ∈ s, a i) (floorBill p) (floorBill m) (floorBill r) := /-impl-/
  Bill.sum _ (fun i => (k i).mono (floorBill_le ..) (floorBill_le ..) (floorBill_le ..))

theorem Book.wt_high (B : Book) (i : Fin 4) : B.wt i ∈ Icc 0 1 := /-impl-/
  B.valid.wt i

meta section
open Lean Elab Tactic Meta

def Ledger.arithmetic (tgt : Expr) : MetaM Expr := do
  let extra ← Prod.snd <$> StateT.run (s := #[]) (do
    tgt.forEach fun e => do
      unless e.hasLooseBVars do
        if e.isAppOfArity ``Band.wt 2 then
          let B := e.appFn!.appArg!
          if B.isAppOfArity ``Book.toBand 1 then
            modify (·.push <| mkApp2 (mkConst ``Book.wt_high) B.appArg! e.appArg!)
        else if e.isAppOfArity ``Book.charge 2 then
          modify (·.push <| mkAppN (mkConst ``Book.charge_mem) e.getAppArgs)
        else if e.isAppOfArity ``Book.level 1 then
          modify (·.push <| mkApp (mkConst ``Book.high) e.appArg!))
  let prove (x : Expr) := Price.prove x extra
    {props := true, nonlinear := false, lex := false, fuel := 2048}
  -- Bottom-up simplification is useful for the nested min/max from
  -- multiplying many factors.
  let mut thms : SimpTheorems := {}
  for n in #[``min_eq_left, ``min_eq_right, ``max_eq_left, ``max_eq_right,
      ``add_zero, ``zero_add] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext {} #[thms]
  let (r, _) ← Meta.simp tgt ctx (discharge? := some fun x => do (observing? (prove x) : MetaM _))
  let pf ← prove r.expr
  if let some e := r.proof? then mkEqMPR e pf else pure pf

-- Discharge worst-case index assertions by successively releasing an index.

partial def release (tgt : Expr) : MetaM Expr := withIncRecDepth do
  -- Different ledger columns can have unrelated floor indices. Also
  -- skip the last two columns entirely in the flat case when available.
  if tgt.isAppOfArity ``And 2 then
    let a := tgt.getArg! 0
    let b := tgt.getArg! 1
    return mkApp4 (mkConst ``And.intro) a b (← release a) (← release b)
  if tgt.isArrow then
    let a := tgt.bindingDomain!
    let b := tgt.bindingBody!
    return ← withLocalDeclD `h a fun h => do
      if a.isAppOfArity ``Not 1 then
        for d in ← getLCtx do
          if !d.isImplementationDetail && d.type == a.appArg! then
            let p ← mkFalseElim b (mkApp h d.toExpr)
            return ← mkLambdaFVars #[h] p
      mkLambdaFVars #[h] (← release b)
  if let some e := tgt.find? (·.isAppOfArity ``floorBill 4) then
    if e.hasLooseBVars then throwError "dependency in cost"
    -- Abstract syntactically: nested floorBills differing in a column
    -- must be free to attain their minima independently. Replace the
    -- outer floorBill by the order paid for an arbitrary summand;
    -- this also keeps us from trying to abstract an inner one around
    -- a bound variable.
    let x := mkFVar ⟨← mkFreshId⟩
    let body := (tgt.replace fun a => if a == e then some x else none).abstract #[x]
    let P := mkLambda `amount .default (mkConst ``Real) body
    let h ← withLocalDeclD `i (e.getArg! 0) fun i => do
      let pf ← release (body.instantiate1 (e.appArg!.beta #[i]))
      mkLambdaFVars #[i] pf
    return mkAppN (mkConst ``ofFloor) (e.getAppArgs ++ #[P, h])
  Ledger.arithmetic tgt

/-- Combines `price` with known size constraints of ledger indices.
For concrete side conditions as produced by bill rules (canonical
instances, nondependent arithmetic, moderate expression sizes). -/
scoped elab &"ledger" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let proof ← release tgt
    g.checkNotAssigned `ledger
    if proof.hasExprMVar then throwError "unresolved metavars"
    g.assign proof
  replaceMainGoal []

end

/-- Ledger automation. Use `est_core` for the version without side condition
discharge; extra work from unresolved metas indicates a missing rule. -/
scoped syntax &"cash" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| cash $[[$hs,*]]?) => `(tactic| est_core $[[$hs,*]]? <;> ledger)

/-! ## Slow profiles and powers of the carrier -/

namespace Germ

variable {P : Patch}

/-- No circle dependence; defined by vanishing of the derivative. -/
@[estimate a]
def Slow (a : Germ P) : Prop := wheel a = 0

variable {a b : Germ P}

namespace Slow
@[est] theorem add (ha : Slow a) (hb : Slow b) : Slow (a+b) := /-impl-/ by
  simp_all only [Slow, wheel, dif_add, add_zero]
@[est] theorem sub (ha : Slow a) (hb : Slow b) : Slow (a-b) := /-impl-/ by
  simp_all only [Slow, wheel, dif_sub, sub_zero]
@[est] theorem neg (ha : Slow a) : Slow (-a) := /-impl-/ by
  simp_all only [Slow, wheel, dif_neg, neg_zero]
@[est] theorem mul (ha : Slow a) (hb : Slow b) : Slow (a*b) := /-impl-/ by
  simp_all only [Slow, wheel, dif_mul, mul_zero, zero_mul, add_zero]
@[est] theorem c (x : ℋ ℂ) : Slow (c x : Germ P) := /-impl-/ dif_c _ _
@[est] theorem zero : Slow (0 : Germ P) := /-impl-/ dif_zero _
@[est] theorem one : Slow (1 : Germ P) := /-impl-/ dif_one _
@[est] theorem ofNat (n : ℕ) [n.AtLeastTwo] : Slow (ofNat(n) : Germ P) := /-impl-/ dif_ofNat ..
@[est] theorem i : Slow (ι : Germ P) := /-impl-/ dif_c _ _
@[est] theorem cc (ha : Slow a) : Slow (cc a) := /-impl-/ by
  simp_all only [Slow, wheel, dif_cc, cc_zero]
@[est] theorem dif (ha : Slow a) (i : Ix) : Slow (dif i a) := /-impl-/ by
  unfold Slow wheel at *
  rw [dif_comm, ha, dif_zero]
@[est] theorem dx (ha : Slow a) (i : Fin 4) : Slow (dx i a) := /-impl-/ ha.dif _
@[est] theorem ds (ha : Slow a) : Slow (ds a) := /-impl-/ ha.dif _

@[est] theorem sum {ι : Type} (s : Finset ι) {f : ι → Germ P} (k : ∀ i, Slow (f i)) :
    Slow (∑ i ∈ s, f i) := /-impl-/ by
  simp only [Slow, wheel] at *
  simp only [dif_sum, k, Finset.sum_const_zero]

end Slow
end Germ

namespace Book

variable (B)

/-- Scalar germ for pure family order `p`. -/
def token (p : ℝ) : B.R := c (Complex.ofReal (B.ε p))

/-- Carrier. -/
abbrev k := B.token (-1)
/-- Reciprocal. -/
abbrev α := B.token 1

@[est]
theorem bill_token : Bill G (B.token p) p (B.level+100) 0 := /-impl-/ by
  refine Bill.const (Gauge.Dom.of_le (Ev.all ?_))
  intro
  rw [Complex.norm_real, Real.norm_eq_abs]

@[est] theorem bill_k : Bill G B.k (-1) (B.level+100) 0 := /-impl-/ B.bill_token
@[est] theorem bill_α : Bill G B.α 1 (B.level+100) 0 := /-impl-/ B.bill_token

@[simp] theorem cc_token : cc (B.token p) = B.token p := /-impl-/ Germ.cc_ofReal _
@[simp] theorem cc_k : cc B.k = B.k := /-impl-/ B.cc_token
@[simp] theorem cc_α : cc B.α = B.α := /-impl-/ B.cc_token

@[simp] theorem dif_token (i : Ix) : dif i (B.token p) = 0 := /-impl-/ dif_c ..
@[simp] theorem dif_k (i : Ix) : dif i B.k = 0 := /-impl-/ dif_c ..
@[simp] theorem dif_α (i : Ix) : dif i B.α = 0 := /-impl-/ dif_c ..

@[est] theorem slow_token : Slow (B.token p) := /-impl-/ B.dif_token _
@[est] theorem slow_k : Slow B.k := /-impl-/ B.slow_token
@[est] theorem slow_α : Slow B.α := /-impl-/ B.slow_token

theorem token_mul : B.token p * B.token q = B.token (p+q) := /-impl-/ by
  simp [token, Germ.c_mul]

@[simp] theorem token_zero : B.token 0 = 1 := /-impl-/ by simp [token]
@[simp] theorem cancel : B.k * B.α = 1 := /-impl-/ by
  rw [k, α, token_mul, neg_add_cancel, token_zero]
@[simp] theorem cancel' : B.α * B.k = 1 := /-impl-/ (mul_comm ..).trans B.cancel

theorem k_eq : B.k = c (Complex.ofReal B.K.val) := /-impl-/ by
  simp [k, token, ε]

theorem α_eq : B.α = c (Complex.ofReal B.K.val⁻¹) := /-impl-/ by
  apply c_eq
  apply Ev.all
  intro
  rw [ε, Real.rpow_neg B.K.pos.le, Real.rpow_one]

end Book

/-! ## Registering real entries -/

lemma Germ.Reads.k (B : Book) : Reads B.k (fun _ => B.K.val) := /-impl-/ by
  rw [Book.k_eq]; exact rep_c _

namespace Ink

variable {f : ℋ (Point → ℝ)}

lemma Line.bill (h : Line B f p m G) (edge : Edge B f p n G) {a : B.R} (e : Reads a f) :
    Bill G a p m n := /-impl-/
  (h.clm Complex.ofRealCLM).bill_aux (edge.clm _) e

lemma Line.bill₀ (h : Line B f p m G) (hm : 0 ≤ m) {a : B.R} (e : Reads a f) :
    Bill G a p m 0 := /-impl-/
  h.bill (h.edge hm) e

lemma Wisp.bill (h : Wisp B f p m G) {a : B.R} (e : Reads a f) :
    Bill G a p m m := /-impl-/ h.line.bill h.edge e

open Classical in
/-- Turn a real entry into a germ (use for a split entry). -/
def read (B : Book) (f : ℋ (Point → ℝ)) : B.R :=
  if h : Fine B.page (fun y => Complex.ofReal (f y)) then wrap h else 0

lemma Line.reads (h : Line B f p m G) : Reads (read B f) f := /-impl-/ by
  rw [read, dite_eq_left (by exact (h.clm Complex.ofRealCLM).fine)]
  exact wrap_eq _

end Ink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
