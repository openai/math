module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial

/-!
# Accounting in Era geometry

A `ksolve` variant for certain arithmetic problems at the scales
of the glider connectors. Allows specified additional well-separated
coefficients, such as the lengths used to measure thru-scores.
We provide a set of these from Era data (D dials).

Basic separation datum: `Chill d l`. This licenses coefficients
(in reciprocal form for the small ones) ordered as follows, from
small to large:

1. 2 (seed for the arithmetic engine)
2. `c 42`
3. `(d ^ s q)⁻¹`, for 42 < q < 780
4. reciprocal of each element of the list `l`.

`chill ok [hints]` is like ksolve (including optional
`with [aliases]`; see its usage notes). `ok : Chill d l`, where
`l` is expected to be a literal list after head-reducing abbrevs.
No ksolve dial. Use consistent syntax for d and list elements.
Extra list arguments are recognized after the reducer
(requesting reducible defeq, same-head); they take priority over
d-slot and c-slot. Slot syntax as for price. Expects ordinary syntax,
valid keys, standard instances, no metavariables, single Block,
Zoom etc. As in ksolve, mistaking terms of unusual types or instances
for standard ones may produce kernel errors.

```
open ADS ZoomCalc Ext Relay Fly

variable [Zoom] [Request] [Design] [Block] {d : K} {w : D.Dial K}

example (h : Chill d (Chill.flakes w)) : w.a ≤ 0.01 * w.Hdiam := by
  chill h []
```

`Chill.event` for dial scales. `Chill.ensemble` for consecutive
years, also recognizing a few rates for payments across.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Stage Silo

open Ultra Ultra.Grow Ultra.Auction KSolve

namespace Chill

variable [Zoom]

/-- Gap from one large coefficient to the next. -/
def Wins (a b : K) := 2 ≤ a ∧ a^cap ≤ b

theorem Wins.ge {a b} (h : Wins a b) : a ≤ b :=
  (le_self_pow₀ (one_le_two.trans h.1) (Nat.ne_zero_of_lt one_cap)).trans h.2

theorem Wins.trans {a b c'} (h : Wins a b) (g : Wins b c') : Wins a c' :=
  ⟨h.1,h.2.trans g.ge⟩

instance : IsTrans K Wins := ⟨fun _ _ _ => Wins.trans⟩

def Steps (a b : K) := Wins a⁻¹ b⁻¹
instance : IsTrans K Steps := ⟨fun _ _ _ => Wins.trans⟩

end Chill

open Chill

structure Chill [Zoom] [Request] [Design] [Block] (d : K) (l : List K) : Prop where
  half : 0 < d ∧ d ≤ 0.5
  chain : (d ^ s 780 :: l).IsChain Steps

namespace Chill

section Gap

variable [Zoom]

lemma Wins.big {x y} (h : Wins x y) : BigOver (leaf y) (leaf x) := by
  filter_upwards [reprK_le.mpr h.1,reprK_le.mpr h.2,reprK_pow x cap,reprK_natCast 2]
    with i h₁ h₂ h₃ h₄
  norm_num at h₄
  exact ⟨h₄.ge.trans h₁,h₃.ge.trans h₂⟩

lemma Wins.start {x} (h : Wins 2 x) : BigOver (leaf x) Two := by
  filter_upwards [h.big] with i h
  exact ⟨le_rfl,(pow_le_pow_left₀ zero_le_two h.1 cap).trans h.2⟩

variable [Request] [Design]

set_option exponentiation.threshold 4096 in
private theorem powerBase {n : ℕ} (hn : n ≤ 2^4096) :
    (2 : K)^n ≤ (c 42 : K) := by
  have hc : 2 ≤ c 1 := le_trans (by decide) <|
    (Slot.base_step _).le.trans (c_start (by decide))
  have hp : (2 : ℕ)^n ≤ c 42 := calc
    _ ≤ c 1 ^ (c 1 + 2 ^ 4096) :=
        (Nat.pow_le_pow_left hc _).trans
          (Nat.pow_le_pow_right (c_pos (by decide)) (hn.trans (Nat.le_add_left ..)))
    _ ≤ _ := (Slot.pow_step _).le.trans (c_step (by decide) (by decide) (by decide))
  exact_mod_cast hp

set_option exponentiation.threshold 4096 in
private theorem seed42 : Wins 2 (c 42 : K) :=
  ⟨le_rfl,powerBase (by decide)⟩

variable [Block]

omit [Zoom] in
set_option exponentiation.threshold 4096 in
private theorem wide {p q : ℚ} (hp : Slot.Valid p) (hq : Slot.Valid q) (h : p < q) :
    s p * cap ≤ s q := by
  have ge : 2 ^ 4096 ≤ s p := (Slot.base_step _).le.trans (s_start hp)
  calc
    _ ≤ s p ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (le_trans (by decide) ge)
    _ ≤ s p ^ (s p + 2 ^ 4096) :=
      Nat.pow_le_pow_right (s_pos hp) (le_trans (by decide) (Nat.le_add_left (2 ^ 4096) _))
    _ ≤ _ := (Slot.pow_step _).le.trans (s_step hp hq h)

variable {d : K} {l : List K} (ok : Chill d l)
include ok

private theorem dlarge : 2 ≤ d⁻¹ :=
  (le_inv_comm₀ zero_lt_two ok.half.1).mpr (ok.half.2.trans (by norm_num))

private theorem slotGap {p q} (hp : Slot.Valid p) (hq : Slot.Valid q) (h : p < q) :
    Steps (d ^ s p) (d ^ s q) := by
  unfold Steps
  rw [← inv_pow, ← inv_pow]
  exact ⟨ok.dlarge.trans (le_self_pow₀ (one_le_two.trans ok.dlarge) (s_pos hp).ne'),
    by rw [← pow_mul]; exact pow_le_pow_right₀ (one_le_two.trans ok.dlarge) (wide hp hq h)⟩

private theorem firstGap {q} (hq : Slot.Valid q) (h : 42 < q) :
    Wins (c 42 : K) (d ^ s q)⁻¹ := by
  have h₁ : (c 42 : K) ≤ (2 : K) ^ s 42 := by
    rw [s_eq_c (by decide)]
    exact_mod_cast Nat.lt_two_pow_self.le
  have h₂ : (c 42 : K) ≤ (d ^ s 42)⁻¹ := by
    rw [← inv_pow]
    exact h₁.trans (pow_le_pow_left₀ zero_le_two ok.dlarge _)
  exact ⟨seed42.ge,
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ cap).trans
      (ok.slotGap (by decide) hq h).2⟩

private theorem extraGap (i : Fin l.length) :
    Steps (d ^ s 780) (l.get i) :=
  (List.pairwise_cons.mp ok.chain.pairwise).1 _ (List.get_mem ..)

end Gap

/-! ## Tags -/

inductive Tag (len : ℕ)
| base
| slot (q : ℚ) (hv : Slot.Valid q) (lo : 42 < q) (hi : q < 780)
| extra (i : Fin len)

namespace Tag

def before {n} : Tag n → Tag n → Bool
| .base, .slot .. | .base, .extra .. => true
| .slot p .., .slot q .. => decide (p < q)
| .slot .., .extra .. => true
| .extra i, .extra j => decide (i < j)
| _, _ => false

variable [Zoom] [Request] [Design] [Block] (d : K) (l : List K)

def large : Tag l.length → K
| .base => c 42
| .slot q .. => (d ^ s q)⁻¹
| .extra i => (l.get i)⁻¹

def peg (a : Tag l.length) : Seq := leaf (a.large d l)

variable (ok : Chill d l)
include ok

private theorem seedWins (a : Tag l.length) : Wins 2 (a.large d l) := by
  cases a with
  | base => exact seed42
  | slot _ h p => exact seed42.trans (ok.firstGap h p)
  | extra i =>
      exact seed42.trans
        (Wins.trans (ok.firstGap (by decide) (by decide)) (ok.extraGap i))

lemma start (a : Tag l.length) : BigOver (a.peg d l) Two :=
  (seedWins d l ok a).start

lemma gap (a b : Tag l.length) (h : a.before b = true) :
    BigOver (b.peg d l) (a.peg d l) := by
  refine Wins.big (x := a.large d l) (y := b.large d l) ?_
  match a,b with
  | .base, .slot _ v p _ => exact ok.firstGap v p
  | .base, .extra i =>
    exact Wins.trans (ok.firstGap (by decide) (by decide)) (ok.extraGap i)
  | .slot _ v _ _, .slot _ w _ _ =>
    exact ok.slotGap v w (of_decide_eq_true h)
  | .slot _ v _ q, .extra i =>
    exact Wins.trans (ok.slotGap v (by decide) q) (ok.extraGap i)
  | .extra i, .extra j =>
    exact (List.pairwise_cons.mp ok.chain.pairwise).2.rel_get_of_lt
      (of_decide_eq_true h : i < j)
  | a,.base => cases a <;> contradiction
  | .extra _,.slot .. => contradiction

lemma view_direct (a : Tag l.length) :
    0 < a.large d l ∧ View (a.large d l) (a.peg d l) one :=
  ⟨zero_lt_two.trans_le (seedWins d l ok a).ge, View.atom _⟩

lemma view_inverse (x : K) (a : Tag l.length) (e : x⁻¹ = a.large d l) :
    0 < x ∧ View x one (a.peg d l) := by
  have v := view_direct d l ok a
  rw [← inv_inv x,e]
  exact ⟨inv_pos.mpr v.1, View.inv _ _ _ v.2 v.1⟩

end Tag

end Chill

/-! ## Annual scales -/

namespace Chill

variable [Zoom] [Request] [Design] [Forecast]

/-- Scales for a single dial. -/
abbrev flakes (w : D.Dial K) : List K := [w.Δ,w.W,w.a]

/-- Scales for consecutive years. -/
abbrev sequence (y z : Slip) : List K :=
  [y.dial.Δ, z.dial.Δ, y.dial.W, y.dial.a, z.dial.W,
    mon (y.x * c 180), mon (y.x * y.page.v 219), mon (y.x * y.page.v 220),
    z.dial.a]

/-- Annual ranges, stated for instance to track shrink in price. -/
structure Bill [Block] (dw : ℝ) (y : Slip) : Prop where
  cut : y.Cut
  nonneg : 0 ≤ dw
  lb : dw * s 790 < y.x / y.page.v 245
  first : dw ≠ 0 → y.page = firstMenu

section

variable {y z : Slip}

omit [Zoom] in
private theorem next_ratio {m n : Menu} (g : m.Next n) (q : ℚ)
    (hq : Menu.Valid q := by decide +kernel) :
    ((m.v q : ℝ) ≤ n.v q) ∧ (n.v q : ℝ) ≤ 2 * m.v q := by
  refine ⟨Nat.cast_le.mpr (g.le q),?_⟩
  exact_mod_cast (show n.v q ≤ 2 * m.v q by
    have := g.small q
    have := m.pos hq
    omega)

theorem delta_bounds (cut : y.Cut) :
    y.x / y.page.v 244.8 ≤ y.dialPrices.Δ ∧
    y.dialPrices.Δ ≤ 2 * y.x / y.page.v 244.8 := by
  have h : (y.oldPage.v 244.8 : ℝ) > 0 := by eprice []
  have g := next_ratio cut.page 244.8
  have p : (y.page.v 244.8 : ℝ) > 0 := h.trans_le g.1
  rw [show y.dialPrices.Δ = y.x * (1 / y.oldPage.v 244.8) from rfl,mul_one_div]
  refine ⟨div_le_div_of_nonneg_left y.pos.le h g.1,
    (div_le_div_iff₀ h p).mpr ?_⟩
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left g.2 y.pos.le

theorem W_bounds (cut : y.Cut) :
    y.x / y.page.v 244.55 ≤ y.dialPrices.W ∧
    y.dialPrices.W * c 10 < y.x := by
  refine And.imp_left (le_trans (b := y.x / y.oldPage.v 244.55)
    (div_le_div_of_nonneg_left y.pos.le (by eprice []) (next_ratio cut.page 244.55).1)) ?_
  unfold Slip.dialPrices D.Dial.fees
  dsimp only
  split
  · eprice [y.pos]
  · rw [cut.rate]
    eprice [cut.old_pos]

theorem A_eq (y : Slip) : y.dialPrices.a = y.x * 10 := rfl

theorem season_prices (g : y.SendsTo z) :
    z.dialPrices = y.nextDialPrices := by
  refine y.dialPrices_step z ?_ g.page g.old g.x
  have := g.age
  omega

theorem half_delta (cut : y.Cut) (g : y.SendsTo z) :
    y.dialPrices.Δ * c 10 < z.dialPrices.Δ := by
  rw [season_prices g]
  change _ < y.f * D.Dial.room y.page
  eprice [delta_bounds cut,y.pos]

theorem delta_before (cut : y.Cut) (g : y.SendsTo z) :
    z.dialPrices.Δ * c 10 < y.dialPrices.W := by
  rw [season_prices g]
  change y.f * D.Dial.room y.page * _ < _
  eprice [W_bounds cut,y.pos]

variable [Block] {dw : ℝ}

theorem Bill.slot_delta (h : Bill dw y) :
    dw * s 780 * c 10 < y.dialPrices.Δ := by
  refine lt_trans (b := y.x / y.page.v 245) ?_ ?_
  · exact lt_of_le_of_lt (by eprice [h.nonneg]) h.lb
  · eprice [delta_bounds h.cut,y.pos]

end

section

open Calendar (Stamp)

omit [Zoom] [Forecast] in
set_option exponentiation.threshold 4096 in
private theorem cap_bound : (cap : ℝ) ≤ c 10 :=
  Nat.cast_le.mpr (le_trans (by decide)
    ((Slot.base_step _).le.trans (c_start (by decide))))

/-- Certify an annual scale followed by a list, using prices (e.g.
estimates on the charges). -/
private def Trail (p : ℝ) (l : List K) : Prop :=
  ∀ x, Stamp p x → 0 ≤ p → 2 ≤ x⁻¹ → (x :: l).IsChain Steps

omit [Forecast] in
private theorem step {p : ℝ} {l} (q : ℝ) (fee : p * c 10 < q)
    (next : Trail q l) : Trail p (mon q :: l) := by
  intro x s hp hx
  have t := Calendar.Tag.mon q
  have c₀ : 0 ≤ (c 10 : ℝ) := Nat.cast_nonneg _
  have e : Wins x⁻¹ (mon q)⁻¹ := by
    refine ⟨hx, ((s.inv.pow cap).lt t.inv ?_).le⟩
    rw [neg_mul, neg_lt_neg_iff]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left cap_bound hp) fee
  exact List.isChain_cons_cons.mpr
    ⟨e,next _ t ((mul_nonneg hp c₀).trans fee.le) (hx.trans e.ge)⟩

variable [Block]

theorem pair {dw : ℝ} {y z} {d : K} (hd : 0 < d ∧ d ≤ 0.5)
    (stamp : Stamp dw d) (h : Bill dw y) (g : y.SendsTo z) :
    Chill d (sequence y z) := by
  refine ⟨hd,?_⟩
  have dLow : 2 ≤ (d ^ s 780)⁻¹ := by ksolve (dial := hd) []
  suffices Trail (dw * s 780) (sequence y z) from
    this _ (stamp.pow _) (mul_nonneg h.nonneg (Nat.cast_nonneg _)) dLow
  have wp : z.dialPrices.W = D.Depth.W y.x := by rw [season_prices g]; rfl
  refine step _ h.slot_delta ?_
  refine step _ (half_delta h.cut g) ?_
  refine step _ (delta_before h.cut g) ?_
  refine step y.dialPrices.a (by rw [A_eq]; eprice [W_bounds h.cut,y.pos]) ?_
  refine step z.dialPrices.W (by rw [A_eq,wp]; eprice [y.pos]) ?_
  refine step (y.x * c 180) (by rw [wp]; eprice [y.pos]) ?_
  refine step (y.x * y.page.v 219) (by eprice [y.pos]) ?_
  refine step (y.x * y.page.v 220) (by eprice [y.pos]) ?_
  refine step z.dialPrices.a (by rw [A_eq,g.x]; eprice [y.pos]) ?_
  exact fun _ _ _ _ => List.isChain_singleton ..

omit [Forecast] in
theorem sublist {d : K} {m l : List K} (h : Chill d l) (g : m.Sublist l) : Chill d m :=
  ⟨h.half,h.chain.sublist (.cons_cons _ g)⟩

theorem alone {y z : Slip} {d} (h : Chill d (sequence y z)) :
    Chill d (flakes y.dial) :=
  sublist h (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
variable [Forecast.Ready] {p : Province} (hp : p.OK)

include hp
theorem calendar_bill {i : ℤ} (hi : Calendar.Run i) :
    Bill Calendar.dw (Calendar.slip i) := by
  have := hp.compact
  have r := Calendar.patterns hp.main hi
  exact ⟨Calendar.cut hi, Calendar.dw_nonneg, r.x_base, fun h =>
    (r.d_cases.resolve_left (fun g => h g.1)).2.1⟩

theorem calendar_pair {i : ℤ} (hi : Calendar.Run i) :
    Chill p.hall.d (sequence (Calendar.slip i) (Calendar.slip (i+1))) := by
  have := hp.compact
  have t := hp.conditions.coins.d
  refine pair ⟨t.pos,?_⟩ t (calendar_bill hp hi) (Calendar.sendsTo hi)
  ksolve [hp.conditions.d_le_eta,(hp.conditions.margin hi).eta_tiny]

theorem event {i} {b} {w} (h : Event p i b w) :
    Chill b.hall.d (flakes b.slip.dial) := by
  have hi : Calendar.Run i := by
    rcases h.index with rfl|rfl
    · exact Calendar.today
    · exact Calendar.today.next
  rw [h.hall,h.edition.slip]
  exact (calendar_pair hp hi).alone

theorem ensemble {e : Ensemble} (h : e.OK p) (g : e.pair) :
    Chill e.y.b.hall.d (sequence e.y.b.slip e.z.b.slip) := by
  rw [h.y.hall,h.y.edition.slip,h.z.edition.slip,(h.pair g).1,(h.pair g).2.1]
  exact calendar_pair hp Calendar.today

end
end Chill

end
end

/-! ## Solver extension -/

namespace Chill
open Ultra Ultra.Grow Ultra.Auction KSolve ZoomCalc

meta section

open Lean Meta Elab Tactic

structure Key where
  index : Rat
  term : Expr
  deriving Inhabited

structure Store where
  cfg : KSolve.Config
  d : Expr
  args : Array Expr
  ok : Expr
  nth : Array Expr
  /-- Used tags (local to a single call). -/
  seen : IO.Ref (Array Key)

partial def head (cfg : KSolve.Config) (x : Expr) : MetaM Expr := withIncRecDepth do
  let x := Build.head x
  match ← (Build.reduce? x).run' { settings := { unfold := cfg.unfold } } with
  | some y => head cfg y
  | none =>
    if let some y ← cfg.reduce? x then head cfg y
    else return x

def setup (cfg : KSolve.Config) (ok : Expr) : MetaM Store := do
  let p ← head cfg (← instantiateMVars (← inferType ok))
  let_expr Chill _ _ _ _ d₀ l := p | throwError "chill: expected Chill witness, got {p}"
  let d ← head cfg d₀
  let mut nth := #[]
  let mut l := l
  repeat
    checkSystem "chill"
    l ← head cfg l
    if l.isAppOfArity ``List.nil 1 then break
    unless l.isAppOfArity ``List.cons 3 do throwError "chill: not an explicit list: {l}"
    nth := nth.push (← head cfg (l.getArg! 1))
    l := l.appArg!
  return ⟨cfg,d,p.getAppArgs,ok,nth,← IO.mkRef #[]⟩

def same (x y : Expr) : MetaM Bool :=
  if x == y then pure true
  else if x.getAppFn != y.getAppFn then pure false
  else withImplicit (isDefEq x y)

def key? (s : Store) (x : Expr) : MetaM (Option Key) := do
  let len := num s.nth.size
  for h : i in [:s.nth.size] do
    if ← same s.nth[i] x then
      let a : Fin s.nth.size := ⟨i,h.upper⟩
      return some ⟨800 + i, call ``Tag.extra #[len,toExpr a]⟩
  match_expr (meta := false) x with
  | HPow.hPow _ _ _ _ d n =>
    let_expr Block.s _ _ _ p := ← head s.cfg n | return none
    unless ← same s.d (← head s.cfg d) do return none
    let some q ← Market.readKey? p | return none
    unless 42 < q && q < 780 do return none
    return some ⟨q, call ``Tag.slot #[len,Market.keyExpr q,Market.validProof q,
      Market.ltProof 42 q,Market.ltProof q 780]⟩
  | Nat.cast _ _ n =>
    let_expr Design.c _ _ p := ← head s.cfg n | return none
    if (← Market.readKey? p) == some 42 then return some ⟨0, call ``Tag.base #[len]⟩
    return none
  | _ => return none

def peg (s : Store) (k : Key) : Expr :=
  call ``Tag.peg (s.args.push k.term)

def stamp (s : Store) (x : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let some k ← key? s x | return none
  s.seen.modify fun ks => if ks.any (·.index == k.index) then ks else ks.push k
  let args := s.args.push s.ok
  let a := peg s k
  let u := mkConst ``one
  if k.index == 0 then
    let r := call ``Tag.view_direct (args.push k.term)
    return some (a,u,.proj ``And 1 r,.proj ``And 0 r)
  let e ← mkEqRefl (call ``Tag.large (s.args.push k.term))
  let r := call ``Tag.view_inverse (args ++ #[x,k.term,e])
  return some (u,a,.proj ``And 1 r,.proj ``And 0 r)

def refute (s : Store) (hs : Array Expr) : MetaM Expr := do
  let t ← KSolve.parse hs none {s.cfg with stamped := stamp s}
  let keys := (← s.seen.get).qsort fun a b => a.index < b.index
  let args := s.args.push s.ok
  let gap (hi lo : Auction.Atom) : Expr :=
    let a := keys[hi.id-1]!.term
    if lo.id == 0 then call ``Tag.start (args.push a)
    else call ``Tag.gap (args ++ #[keys[lo.id-1]!.term,a,mkConst ``rflTrue])
  KSolve.refute { t with slots := keys.map (peg s), hierarchy := ⟨keys.size+1,gap⟩ }

public section

/-- As ksolve, but given a `Chill` witness to support coefficients.
No ksolve dial. -/
def prove (p ok : Expr) (hs : Array Expr) (cfg : KSolve.Config) : MetaM Expr := do
  let s ← setup cfg ok
  if (Build.head p).isConstOf ``False then refute s hs
  else withLocalDeclD `hn (mkNot p) fun h => do
    let pf ← refute s (#[h] ++ hs)
    return call ``Classical.byContradiction #[p, ← mkLambdaFVars #[h] pf]

scoped syntax &"chill " term:max " [" term,* "]" (" with " "[" term,* "]")? : tactic

def eval (tac : Name) (cfg : KSolve.Config)
    (ok : Term) (hs as : Array Term) : TacticM Unit :=
  closeMainGoalUsing tac fun p _ => do
    let ok ← elabTerm ok none
    let hs ← hs.mapM (fun i => elabTerm i none)
    let as ← as.mapM (fun i => elabTerm i none)
    liftMetaM <| withNewMCtxDepth do
      prove (← instantiateMVars p) (← instantiateMVars ok) (← hs.mapM instantiateMVars)
        { cfg with aliases := ← as.mapM instantiateMVars }

elab_rules : tactic
  | `(tactic| chill $v [$hs,*] $[with [$as,*]]?) =>
    eval `chill {} v hs.getElems (as.map (·.getElems) |>.getD #[])

end
end

end Chill

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
