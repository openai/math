module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Desk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Exterior price arithmetic (`eprice`)

A variant of `price` using slots from the menus and rules for the desk.

The fine slots used as LP coefficients must be suitably related.
In particular slots at neighboring offsets cannot both be coefficients
if at the *same* slot index (unless known equal!). Otherwise mixing
offsets is fine. We also take minus log of the zoom as a coefficient,
and use structural relations between the weights translating prices.

The tactic is a heuristic; in particular nonlinear comparisons,
mixtures of many offsets, etc., can easily tax the LP.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc Ultra Ultra.Grow Ultra.Auction Ultra.Auction.Film

namespace Bazaar

public section
noncomputable section

/-! ### The infinitary slot -/

section Night
variable [Zoom]

theorem eps_facts : Ev (0 < Zoom.eps) ∧ Zoom.eps ≺[thin] 1 := by
  have t := stepR_thin_strict_iff.mpr (zero_lt_one' ℝ)
  have he : @stepR _ 1 = @Zoom.eps _ := funext fun i =>
    (stepR_eq 1).trans (Real.rpow_one _)
  have hz : @stepR _ 0 = fun _ => 1 := funext fun i => stepR_zero
  rw [he, hz] at t
  exact ⟨.of_forall Zoom.pos, t⟩

theorem eps_wide : Zoom.eps ≐[wide] 1 := by
  have he : @stepR _ 1 = @Zoom.eps _ := funext fun i =>
    (stepR_eq 1).trans (Real.rpow_one _)
  simpa only [he] using stepR_wide 1

@[expose] def night : Seq := fun _ => -Real.log Zoom.eps

theorem night_inf : InfSlot night := by
  intro x
  filter_upwards [Zoom.huge.const_lt (Real.exp x)] with i hi
  change x ≤ -Real.log Zoom.eps
  rw [← Real.log_inv]
  exact ((Real.lt_log_iff_exp_lt Zoom.big_pos).mpr hi).le

theorem night_rung [Request] : Market.Rung night := night_inf _

theorem night_eq : v (@Zoom.eps _) = neg night :=
  funext fun _ => (neg_neg _).symm

theorem night_eq2 : v (v (@Zoom.eps _)) = v night :=
  funext fun _ => (Real.log_neg_eq_log _).symm

theorem night_eq3 : v (neg (v (@Zoom.eps _))) = v night := rfl

end Night

@[expose, instance_reducible] def black [Request] [Design] [Block] : Zoom where
  eps := d
  pos := d_pos
  tiny := d_small

-- Don't make giant growth at the default request definitionally computable.

@[expose, instance_reducible] def defaultReq : Request := Classical.choice ⟨⟨1, by decide⟩⟩

/-! ### Finite slots -/

theorem menu_valid (q : ℚ) (v : Slot.Valid q) (h : decide (q ≤ 245) = true) :
    Menu.Valid q := ⟨v, of_decide_eq_true h⟩

theorem rung_lower [Request] (x y : Seq) (r : Market.Rung x)
    (g : BigOver (v (v x)) y) :
    EL (plus y one) x ∧ EL y (v x) := by
  have h := big_upTo (v x) y (big_trans _ _ _ (Market.gap_two x r) g)
  have p := big_large _ _ (Market.gap_one x r)
  refine ⟨?_, Ev.mono h (fun a => a.2)⟩
  filter_upwards [h,p] with i h p
  exact (add_le_add_left h.2 (1:ℝ)).trans (le_sub_iff_add_le.mp
    (Real.log_le_sub_one_of_pos (zero_lt_two.trans_le p)))

variable [Request] [Design]

structure Source where
  r : ℚ → Prop
  get : ℚ → ℕ
  spaced : Slot.Spaced r get
  coarse {q : ℚ} : Slot.Coarse q → r q
  agree {q : ℚ} : Slot.Coarse q → get q = c q

@[expose] def light : Source :=
  ⟨Slot.Coarse, c, Design.spaced, id, fun _ => rfl⟩

@[expose] def globalSrc [Block] : Source :=
  ⟨Slot.Valid, s, Block.full.toSpaced, fun h => h.1, Block.full.agree⟩

@[expose] def localSrc [Forecast] (a : Menu) : Source :=
  ⟨Menu.Valid, a.v, a.spaced, Menu.valid_of_coarse, a.agree⟩

@[expose] def coin (s : Source) (q : ℚ) : Seq := fun _ => s.get q

variable (t : Source)

theorem rung (q : ℚ) (h : t.r q) : Market.Rung (coin t q) :=
  Ev.of_forall (Nat.cast_le.mpr (t.spaced.start h))

theorem fixed (q : ℚ) : Fixed (coin t q) := ⟨_, .of_forall rfl⟩

theorem base (q : ℚ) (h : Slot.Coarse q) :
    coin t q = coin light q :=
  funext fun _ => congrArg _ (t.agree h)

theorem gap (p q : ℚ) (hp : t.r p) (hq : t.r q) (lt : p < q) :
    BigOver (v (v (coin t q))) (coin t p) :=
  Market.gap t.r (fun _ => t.get) (fun _ => t.spaced) p q hp hq lt

theorem gap_light (p q : ℚ) (hp : Slot.Coarse p) (hq : t.r q) (lt : p < q) :
    BigOver (v (v (coin t q))) (coin light p) := by
  rw [← base t p hp]
  exact gap t p q (t.coarse hp) hq lt

variable [Forecast]

theorem initial0 [Block] [Forecast.Ready] (q : ℚ) (h : Menu.Valid q) :
    coin (localSrc firstMenu) q = coin globalSrc q :=
  funext fun _ => congrArg _ (firstMenu_v h)

variable [Zoom] [Desk]

open Desk

@[expose] def offset (i : ℤ) : Source := localSrc (menu i)

theorem initialDesk [Block] [Forecast.Ready] [Initial] (i : ℤ) (q : ℚ) (h : Menu.Valid q) :
    coin (offset i) q = coin globalSrc q :=
  funext fun _ => congrArg _ (menu_v_first i h)

set_option exponentiation.threshold 4096 in
private theorem twice (i j : ℤ) (h : (i-j).toNat ≤ 2^256)
    (q : ℚ) (hq : Menu.Valid q) :
    (menu i).v q ≤ (menu j).v q * 2 := by
  have f := Nat.pow_le_pow_right (n := 2) (by decide) (show 256 ≤ 4096 by decide)
  have d := h.trans <| f.trans <|
    (Slot.base_step Request.k).le.trans ((menu j).start hq)
  rw [mul_two]
  exact (menu_le j i q).trans (Nat.add_le_add_left d _)

/-- Fine slots at two bounded offsets *with different keys* can
still be used as LP coefficients in the same program. -/
theorem gap_offset (i j : ℤ) (h : decide ((i-j).toNat ≤ 2^256) = true)
    (p q : ℚ) (hp : Menu.Valid p) (hq : Menu.Valid q) (lt : p < q) :
    BigOver (v (v (coin (offset j) q))) (coin (offset i) p) := by
  refine Market.looseLink _ _ ((menu i).one_lt hp) (Ev.of_forall ?_)
  intro _
  change _ ≤ ((menu j).v q : ℝ) * 2
  exact_mod_cast ((menu i).step hp hq lt).trans (twice i j (of_decide_eq_true h) q hq)

/-! ### Different offsets at one key

Simple LP row bounds, including a log bound.
-/

omit [Request] [Design] [Forecast] [Zoom] [Desk] in
private theorem log_delta {x y d : ℝ} (p : 0 < x) (one : 1 ≤ y)
    (hd : 0 ≤ d) (l : x ≤ y + d) :
    Real.log x ≤ Real.log y + d := by
  have u := zero_lt_one.trans_le one
  have h := Real.log_le_sub_one_of_pos (div_pos p u)
  rw [Real.log_div p.ne' u.ne'] at h
  have k : x / y ≤ 1 + d :=
    (div_le_iff₀ u).mpr (l.trans (by
      rw [add_mul, one_mul]
      exact add_le_add_right (le_mul_of_one_le_right hd one) _))
  linarith only [h,k]

theorem close (q : ℚ) (hq : Menu.Valid q)
    (i j : ℤ) (d : ℕ) (h : (j-i).toNat = d) :
    EL (coin (offset j) q) (plus (coin (offset i) q) (nat d)) ∧
    EL (v (coin (offset j) q)) (plus (v (coin (offset i) q)) (nat d)) := by
  have b : ((menu j).v q : ℝ) ≤ ((menu i).v q : ℝ) + d := by
    subst d; exact_mod_cast menu_le i j q
  exact ⟨Ev.of_forall b, Ev.of_forall
    (log_delta (Nat.cast_pos.mpr ((menu j).pos hq))
      (Nat.one_le_cast.mpr ((menu i).one_lt hq).le) (Nat.cast_nonneg _) b)⟩

/-! ### Rates at the desk -/

@[expose] def r (i : ℤ) : Seq := fun _ => stride i

@[expose] def w (i : ℤ) : Seq := fun _ => xw i

theorem rate_slot [Compact] (i : ℤ) :
    r i = coin (offset i) 240 :=
  funext fun _ => congrArg _ (congrFun Compact.compact _)

theorem rate_pos (i : ℤ) (x : Seq) (h : x = r i) (two : ℕ) (t : two = 2) :
    P x ∧ NZ x ∧ EL (nat two) x := by
  subst x
  subst two
  have b : ((2:ℕ):ℝ) ≤ stride i := Nat.cast_le.mpr (one_lt_stride i)
  have p : (0:ℝ) < stride i := Nat.cast_pos.mpr (stride_pos i)
  exact ⟨Ev.of_forall p.le, Ev.of_forall p.ne', Ev.of_forall b⟩

theorem weight_pos (i : ℤ) (x : Seq) (h : x = w i) : P x ∧ NZ x := by
  subst x
  exact ⟨Ev.of_forall (xw_pos i).le, Ev.of_forall (xw_pos i).ne'⟩

/-- For the LP: substitute a weight by a product (short strings only). -/
theorem weight_alias (i : ℤ) :
    w (i+1) = times (w i) (r i) :=
  funext fun _ => fw_eq i

theorem weight_log (i : ℤ) :
    v (w (i+1)) = plus (v (w i)) (v (r i)) := by
  rw [weight_alias]
  exact funext fun _ => Real.log_mul (xw_pos i).ne'
    (Nat.cast_pos.mpr (stride_pos i)).ne'

theorem weight_double (i j : ℤ) (h : decide (i < j) = true) :
    EL (plus (w i) (w i)) (w j) := by
  have hi := of_decide_eq_true h
  have lo : (2:ℝ) ≤ stride i := by exact_mod_cast (one_lt_stride i)
  refine Ev.of_forall ?_
  intro _
  change xw i + xw i ≤ xw j
  rw [← mul_two]
  exact (mul_le_mul_of_nonneg_left lo (xw_pos i).le).trans <|
    (fw_eq i).symm.le.trans (xw_strictMono.monotone (by omega : i+1 ≤ j))

private theorem stride_twice [Compact] (i j : ℤ) (h : (i-j).toNat ≤ 2^256) :
    (stride i : ℝ) ≤ stride j * 2 := by
  unfold stride
  rw [Compact.compact]
  exact_mod_cast twice i j h 240 (by decide)

private theorem spread [Compact] (i a : ℤ) (n : ℕ)
    (hl : (a-i).toNat ≤ 2^256) (hr : (i+n-a).toNat ≤ 2^256) :
    xw i * (stride a : ℝ)^n ≤ xw (i+n) * 2^n ∧
    xw (i+n) ≤ xw i * ((stride a : ℝ) * 2)^n := by
  have p : (0:ℝ) ≤ stride a := Nat.cast_nonneg _
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    rw [Nat.cast_succ, ← add_assoc, show xw (i+n+1) = _ from fw_eq (i+n),
        pow_succ, pow_succ, pow_succ]
    constructor
    · rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right h₁ p).trans ?_
      rw [mul_mul_mul_comm (xw (i+n)) (stride (i+n) : ℝ)]
      exact mul_le_mul_of_nonneg_left (stride_twice _ _ (by omega))
        (mul_nonneg (xw_pos _).le (by positivity))
    · rw [← mul_assoc]
      exact mul_le_mul h₂ (stride_twice _ _ (by omega)) (Nat.cast_nonneg _)
        ((xw_pos _).le.trans h₂)

/-- Larger offset gaps, using one designated rate for linearizing. -/
theorem weight_spread [Compact] (i j a : ℤ) (n : ℕ)
    (hj : decide (j = i+n) = true)
    (hl : decide ((a-i).toNat ≤ 2^256) = true)
    (hr : decide ((j-a).toNat ≤ 2^256) = true) :
    EL (times (w i) (pow (r a) n))
      (times (w j) (pow (plus one one) n)) ∧
    EL (w j) (times (w i) (pow (times (r a) (plus one one)) n)) := by
  have e := of_decide_eq_true hj
  subst j
  have h := spread i a n (of_decide_eq_true hl) (of_decide_eq_true hr)
  rw [← one_add_one_eq_two] at h
  exact ⟨Ev.of_forall h.1, Ev.of_forall h.2⟩

/-! ### Raw menu hits in a desk -/

theorem desk_here (q : ℚ) : Ev (here.page.v q = (menu 0).v q) :=
  page_eq.mono (fun h => congrArg (fun m : Menu => m.v q) h)

theorem desk_shift (k : ℤ) (q : ℚ) :
    Ev ((here.shift k).page.v q = (menu k).v q) :=
  (page_shift k).mono (fun h => congrArg (fun m : Menu => m.v q) h)

end
end

meta section

open Lean Meta
open Market (Book)

private def tru := mkConst ``Grow.rflTrue

private def menuProof (q : Rat) : Expr :=
  call ``menu_valid #[Market.keyExpr q, Market.validProof q, tru]

private def refl (x : Expr) := call ``Market.refl_seq #[x]

private def natRefl (d : Nat) := call ``Grow.rflNat #[num d]

private def same (x y : Expr) : MetaM Bool :=
  if x == y then return true
  else if x.hasLooseBVars || y.hasLooseBVars then return false
  else withImplicit <| fitsDefEq x y

/-! #### Literal offsets -/

private def index (i : Int) : Expr :=
  match i with
  | .ofNat i => call ``Int.ofNat #[num i]
  | .negSucc n => call ``Int.negSucc #[num n]

private partial def readInt? (e : Expr) : StateT Nat Option Int := do
  guard ((← get) < 32)
  modify (· + 1)
  match_expr (meta := false) Build.head e with
  | OfNat.ofNat _ n _ => return (← n.rawNatLit?)
  | Neg.neg _ _ x => return -(← readInt? x)
  | HAdd.hAdd _ _ _ _ x y => return (← readInt? x) + (← readInt? y)
  | HSub.hSub _ _ _ _ x y => return (← readInt? x) - (← readInt? y)
  | _ => failure

private def readOffset? (e : Expr) : MetaM (Option Int) := do
  if e.hasLooseBVars then return none
  let some i := (readInt? e).run' 0 | return none
  if i.natAbs > 2^30 then return none
  unless ← withTransparency .all (fitsDefEq e (index i)) do return none
  return some i

/-! #### Ambient configuration -/

structure Setup where
  req : Expr
  /-- `#[request, design]`, or empty if there's no design -/
  conf : Array Expr := #[]
  zoom : Option Expr
  block : Option Expr := none
  forecast : Option Expr := none
  ready : Option Expr := none
  desk : Option Expr := none
  compact : Option Expr := none
  initial : Option Expr := none

def Setup.forBlock (s : Setup) := s.conf.push s.block.get!
def Setup.forMenu (s : Setup) := s.conf.push s.forecast.get!
def Setup.forDesk (s : Setup) := (s.forMenu.push s.zoom.get!).push s.desk.get!

def Setup.get : MetaM Setup := do
  let zoom ← synthInstance? (mkConst ``Zoom)
  let some req ← synthInstance? (mkConst ``Request)
    | return { zoom, req := mkConst ``defaultReq }
  let some d ← synthInstance? (call ``Design #[req]) | return { zoom, req }
  let conf := #[req, d]
  let block ← synthInstance? (call ``Block conf)
  let forecast ← synthInstance? (call ``Forecast conf)
  let s := { zoom, req, conf, block, forecast }
  if forecast.isNone then return s
  let ready ← if let some b := block then
      synthInstance? (call ``Forecast.Ready (s.forMenu.push b))
    else pure none
  let s := { s with ready }
  let some z := zoom | return s
  let some desk ← synthInstance? (call ``Desk (s.forMenu.push z)) | return s
  let s := { s with desk := some desk }
  let compact ← synthInstance? (call ``Desk.Compact s.forDesk)
  let initial ← if ready.isSome then
      synthInstance? (call ``Desk.Initial (s.forDesk.push block.get!))
    else pure none
  return { s with compact, initial }

/-! #### Raw frequencies

Add the corresponding desk facts as additional hints, so now we only need
to handle the desk vocabulary and powers of the zoom. Require the ordinary
syntactic spelling (heads, not hidden behind aliases).
-/

private def rawHint? (s : Setup) (e : Expr) : Option Expr := do
  match_expr (meta := false) e with
  | Mark.X _ _ _ z => fromMark z ``Desk.X_eq ``Desk.X_shift
  | Mark.F _ _ _ z => fromMark z ``Desk.F_eq ``Desk.F_shift
  | Mark.stride _ _ _ z => fromMark z ``Desk.stride_eq ``Desk.stride_shift
  | Menu.v _ _ _ p q =>
    guard (!q.hasLooseBVars)
    let_expr Mark.page _ _ _ z := Build.head p | none
    let fn ← fromMark z ``desk_here ``desk_shift
    return mkApp fn q
  | _ => none
where
  fromMark (z : Expr) (bare sh : Name) : Option Expr := do
    let target := call ``Desk.here (s.forDesk.push (.bvar 0))
    match_expr (meta := false) Build.head z with
    | Mark.shift _ _ _ z k =>
      guard (Build.head z == target && !k.hasLooseBVars)
      return call sh (s.forDesk.push k)
    | _ =>
      guard (Build.head z == target)
      return call bare s.forDesk

def withRaw (s : Setup) (p : Problem) : MetaM Problem := do
  if s.desk.isNone then return p
  let hs := p.tokens.filterMap (fun t => rawHint? s t.body)
  if hs.isEmpty then return p
  p.add hs

/-! #### Zoom

If the ambient zoom occurs use it; otherwise try the block scale.
Also provide facts on the thin and wide budgets.
-/

private def scaleHead (e : Expr) : Bool :=
  e.isAppOfArity ``Zoom.eps 2 || e.isAppOfArity ``d 3 ||
  e.isAppOfArity ``Block.scale 4

private def scaleAtoms (p : Problem) (z : Expr) : MetaM (Array Expr) := do
  let target := call ``Zoom.eps #[z]
  let mut xs := #[]
  for t in p.tokens do
    if !scaleHead t.body || xs.contains t.atom then continue
    if ← same target t.atom then
      xs := xs.push t.atom
  return xs

def withZoom (s : Setup) (p : Problem) : MetaM (Problem × Option Expr) := do
  let mut zs := s.zoom.toArray
  if s.block.isSome then
    let z := call ``black s.forBlock
    unless ← zs.anyM (same z) do zs := zs.push z
  let mut hs := #[]
  let mut chosen := none
  for z in zs do
    let both := p.budgets.size > 1
    let kw ← if both then p.budgets.anyM (same (call ``wide #[z])) else pure false
    let kt ← if both then p.budgets.anyM (same (call ``thin #[z])) else pure false
    let occurs := !(← scaleAtoms p z).isEmpty
    if occurs then
      if chosen.isNone then chosen := some z
      hs := hs.push (call ``eps_facts #[z])
      if kw then hs := hs.push (call ``eps_wide #[z])
    if kw && (kt || occurs) then hs := hs.push (call ``thin_le_wide #[z])
  if hs.isEmpty then return (p, none)
  return (← p.add hs, chosen)

def finalZoom (b : Book) (z? : Option Expr) : MetaM Book := do
  let some z := z? | return b
  let x := call ``night #[z]
  let mut b := b
  for e in ← scaleAtoms b.problem z do
    let y := Market.log e
    b := b.alias y (call ``neg #[x]) (call ``night_eq #[z]) 0
    b := b.alias (Market.log y) (Market.log x) (call ``night_eq2 #[z]) 1
    b := b.alias (Market.log (call ``neg #[y])) (Market.log x) (call ``night_eq3 #[z]) 1
  let more := Market.triple b.req x (call ``night_rung #[z,b.req])
    (call ``Market.loglog_inf #[x,call ``night_inf #[z]])
  return { b with slots.infinite := more }

/-! #### Collecting slots

Each LP atom specializing to a slot gets:

* positivity and fixity rules;
* aliases (LP normalization) sending it and its logs to canonical atoms
  at a source and key.

This also covers rewriting stride values to slots when available.
Similarly we send weight/stride hits to canonical atoms for their offsets.
-/

inductive Src where
  | base
  | ambient
  | free (menu : Expr)
  | pos (offset : Int)
  deriving BEq, Inhabited

def Src.term (s : Setup) : Src → Expr
  | .base => call ``light s.conf
  | .ambient => call ``globalSrc s.forBlock
  | .free menu => call ``localSrc (s.forMenu.push menu)
  | .pos i => call ``offset (s.forDesk.push (index i))

structure Key where
  src : Src
  q : Rat
  deriving BEq, Inhabited

def Key.index (k : Key) := Market.keyExpr k.q

def Key.args (s : Setup) (k : Key) := s.conf ++ #[k.src.term s, k.index]

def Key.term (s : Setup) (k : Key) := call ``coin (k.args s)

def Key.scope (k : Key) :=
  match k.src with
  | .base => Market.coarseProof k.q
  | .ambient => Market.validProof k.q
  | _ => menuProof k.q

def Key.rung (s : Setup) (k : Key) := call ``Bazaar.rung ((k.args s).push k.scope)

def Key.fixed (s : Setup) (k : Key) := call ``Bazaar.fixed (k.args s)

structure Ledger where
  b : Book
  keys : Array Key := #[]
  menus : Array Expr := #[]
  strides : Array Int := #[]
  weights : Array Int := #[]

abbrev M := StateRefT Ledger MetaM

def rule (n : Name) (args : Array Expr) : M Unit := do
  let l ← get
  set { l with b := ← l.b.rule n args }

def aliasTo (x y pf : Expr) (logs : Nat := 2) : M Unit :=
  modify fun l => { l with b := l.b.alias x y pf logs }

private def pushNew {α} [BEq α] (a : Array α) (x : α) :=
  if a.contains x then a else a.push x

/-- Send a key on to its canonical destination. -/
def addKey (s : Setup) (k : Key) : M Unit := do
  let (src, pf) ← dest
  let k' : Key := ⟨src,k.q⟩
  aliasTo (k.term s) (k'.term s) pf
  modify fun l => { l with keys := pushNew l.keys k' }
where
  dest : M (Src × Expr) := do
    if k.q ≤ 200 then
      return (.base, call ``base ((k.args s).push (Market.coarseProof k.q)))
    if s.ready.isSome then
      match k.src with
      | .free menu =>
        if ← same menu (call ``firstMenu (s.forMenu.push s.block.get!)) then
          return (.ambient, call ``initial0
            (s.forMenu ++ #[s.block.get!,s.ready.get!,k.index,k.scope]))
      | .pos i =>
        if let some h := s.initial then
          return (.ambient, call ``initialDesk
            (s.forDesk ++ #[s.block.get!,s.ready.get!,h,index i,k.index,k.scope]))
      | _ => pure ()
    return (k.src, refl (k.term s))

/-- `x` atom at key, definitionally. -/
def tokenKey (s : Setup) (x : Expr) (k : Key) : M Unit := do
  let eq := refl x
  rule ``Market.slot_pos #[s.req,x,k.term s,eq,k.rung s]
  rule ``Market.slot_fixed #[x,k.term s,eq,k.fixed s]
  aliasTo x (k.term s) eq
  addKey s k

/-- Try to see through a few (non-class) projections to find a desk use.
For the menu record also try reducible wrappers. -/
private def through (x : Expr) (menu : Bool) : MetaM Expr := withImplicit do
  let mut e := Build.head x
  for _ in [:8] do
    let some c := e.getAppFn.constName? | break
    if let some info ← getProjectionFnInfo? c then
      if info.fromClass || e.getAppNumArgs != info.numParams + 1 then break
      let some r ← project? e.appArg! info.i | break
      e := Build.head r
    else if menu then
      let some r ← unfoldDefinition? e | break
      e := Build.head r
    else break
  if x == e then return e
  if ← fitsDefEq x e then return e
  return x

/-- Menu expression -> source. -/
def menuSrc (s : Setup) (e : Expr) : M Src := do
  let e ← through e true
  if s.desk.isSome && e.isAppOfArity ``Desk.menu 6 then
    if ← same e.appFn! (call ``Desk.menu s.forDesk) then
      if let some i ← readOffset? e.appArg! then return .pos i
  -- Free menu. Compare with known free menus only as for price atoms.
  let ms := (← get).menus
  if let some m ← ms.findM? (fun x => same e x) then return .free m
  modify fun l => { l with menus := ms.push e }
  return .free e

def strideExpr (s : Setup) (i : Int) := call ``r (s.forDesk.push (index i))

def weightExpr (s : Setup) (i : Int) := call ``w (s.forDesk.push (index i))

def strideUse (i : Int) : M Unit :=
  modify fun l => { l with strides := pushNew l.strides i }

def strideHit (s : Setup) (x : Expr) (i : Int) : M Unit := do
  rule ``rate_pos (s.forDesk ++ #[index i,x,refl x,num 2,natRefl 2])
  aliasTo x (strideExpr s i) (refl x)
  strideUse i

def weightHit (s : Setup) (x k : Expr) : M Unit := do
  rule ``weight_pos (s.forDesk ++ #[k,x,refl x])
  if let some i ← readOffset? k then
    aliasTo x (weightExpr s i) (refl x)
    modify fun l => { l with weights := pushNew l.weights i }

def process (s : Setup) (t : Token) : M Unit := do
  if s.conf.isEmpty then return
  let e := t.body
  if e.isAppOfArity ``c 3 then
    unless ← same e.appFn! (call ``c s.conf) do return
    let some q ← Market.readKey? e.appArg! | return
    if q ≤ 200 then tokenKey s t.atom ⟨.base,q⟩
  else if s.block.isSome &&
      (e.isAppOfArity ``s 4 || e.isAppOfArity ``S 4) then
    if ← same (wrap e.appFn!) (wrap (call ``s s.forBlock)) then
      let some q ← Market.readKey? e.appArg! | return
      tokenKey s t.atom ⟨.ambient,q⟩
  else if s.forecast.isSome && !e.hasLooseBVars && e.isAppOfArity ``Menu.v 5 then
    if ← same e.appFn!.appFn! (call ``Menu.v s.forMenu) then
      let some q ← Market.readKey? e.appArg! | return
      if q ≤ 245 then tokenKey s t.atom ⟨← menuSrc s e.appFn!.appArg!,q⟩
  else if s.desk.isSome && !e.hasLooseBVars then
    let e ← through e false
    if e.isAppOfArity ``Desk.xw 6 then
      if ← same e.appFn! (call ``Desk.xw s.forDesk) then
        weightHit s t.atom e.appArg!
    else if e.isAppOfArity ``Desk.stride 6 then
      if ← same e.appFn! (call ``Desk.stride s.forDesk) then
        if let some i ← readOffset? e.appArg! then strideHit s t.atom i

/-! #### Weight relations -/

def relate (s : Setup) (i : Int) : M Unit := do
  let x := weightExpr s (i+1)
  let y := weightExpr s i
  let r := strideExpr s i
  aliasTo x (call ``times #[y,r]) (call ``weight_alias (s.forDesk.push (index i))) 0
  aliasTo (Market.log x) (call ``plus #[Market.log y, Market.log r])
    (call ``weight_log (s.forDesk.push (index i))) 0
  strideUse i

def weights (s : Setup) : M Unit := do
  let l ← get
  let chosen := l.keys.findSome? fun k =>
    if k.q == 240 then match k.src with
    | .pos i => some i
    | _ => none
    else none
  let sorted := l.weights.mergeSort
  let vals := sorted.toList
  let start :: _ := vals | return
  let a := chosen.getD (l.strides.toList.headD start)
  let mut left := start
  for (i,j) in vals.zip (vals.drop 1) do
    let n := (j-i).toNat
    -- Add bounds between these two weight atoms, linear over slots.
    -- Try to use the same rate coefficient as will be picked for the palette.
    let near := j-left ≤ 4
    if let some compact := s.compact then
      unless near && n == 1 && (a == i || s.initial.isSome) do
        strideUse a
        if n ≤ 64 then
          rule ``weight_spread
            (s.forDesk ++ #[compact,index i,index j,index a,num n,tru,tru,tru])
        else
          rule ``weight_double (s.forDesk ++ #[index i,index j,tru])
    else
      rule ``weight_double (s.forDesk ++ #[index i,index j,tru])
    -- Substitute exact products only for short connected clusters.
    if near then
      for k in [:n] do relate s (i+k)
    else left := j

def rates (s : Setup) : M Unit := do
  for i in (← get).strides do
    let x := strideExpr s i
    if let some compact := s.compact then
      let k : Key := ⟨.pos i,240⟩
      aliasTo x (k.term s) (call ``rate_slot (s.forDesk ++ #[compact,index i]))
      addKey s k
    else
      rule ``rate_pos (s.forDesk ++ #[index i,x,refl x,num 2,natRefl 2])

/-! #### Adjacent bounds and palette -/

def neighbors (s : Setup) : M Unit := do
  let keys := (← get).keys.filterMap fun k => match k.src with
    | .pos i => some (k.q,i)
    | _ => none
  let mut prev := none
  for (q,j) in keys.mergeSort (fun (p,i) (q,j) => if p == q then i ≤ j else p ≤ q) do
    if let some (p,i) := prev then
      if p == q then
        bound q i j
        bound q j i
    prev := some (q,j)
where
  bound (q : Rat) (i j : Int) : M Unit :=
    let d := (j-i).toNat
    rule ``close (s.forDesk ++ #[Market.keyExpr q,menuProof q,index i,index j,num d,natRefl d])

def Src.family : Src → Src
  | .pos _ => .pos 0
  | other => other

def Src.score : Src → Nat
  | .pos _ => 3
  | .free _ => 2
  | .ambient => 1
  | .base => 0

def gapProof (s : Setup) (l k : Key) : Expr :=
  let src := s.conf.push (k.src.term s)
  let args := #[l.index,k.index,l.scope,k.scope,Market.ltProof l.q k.q]
  if l.src == k.src then call ``gap (src ++ args)
  else match l.src, k.src with
  | .pos i, .pos j => call ``gap_offset (s.forDesk ++ #[index i,index j,tru] ++ args)
  | _, _ => call ``gap_light (src ++ args)

/-- We use one family of fine slots for coefficients. The others
just get LP bounds. -/
def fill (s : Setup) (l : Ledger) : MetaM Book := do
  let best := l.keys.foldl (fun src k =>
    if k.src.score > src.score then k.src else src) Src.base
  let mut b := l.b
  let mut seen : List Key := []
  for k in l.keys.mergeSort (fun k l => k.q ≤ l.q) do
    let prev := seen.find? (fun y => y.src == .base || y.src.family == k.src.family)
    -- Only one offset per key can figure as coefficient.
    if prev.any (fun y => y.q == k.q) then continue
    seen := k :: seen
    let x := k.term s
    let rung := k.rung s
    let (y,gap) := match prev with
      | none => (call ``Market.anchor #[s.req], call ``Market.gap_base #[s.req,x,rung])
      | some y => (y.term s, gapProof s y k)
    if k.src == .base || k.src.family == best.family then
      b := { b with slots := {
        b.slots with
        finite := b.slots.finite ++ Market.triple s.req x rung gap
        top := call ``Market.rung_fin #[s.req,x,rung,k.fixed s]
      } }
    else
      b ← b.rule ``rung_lower #[s.req,x,y,rung,gap]
  return b

/-! #### Putting it together -/

def run (s : Setup) (p : Problem) : M Unit := do
  for t in p.tokens do process s t
  weights s
  rates s
  neighbors s

public def backend : Backend := fun p => do
  let s ← Setup.get
  let p ← withRaw s p
  let (p,z?) ← withZoom s p
  let (_,l) ← (run s p).run { b := ← Market.start p s.req }
  (← finalZoom (← fill s l) z?).finish

end
end Bazaar

public meta section

def menuPriceOptions : Auction.Options where
  backend := Bazaar.backend
  unfold n := priceOptions.unfold n || n == ``stepR || n == ``Zoom.big ||
    n == ``Flat || n == ``Moderate
  rigid n := priceOptions.rigid n || n == ``Menu.v || n == ``Desk.stride ||
    n == ``Desk.xw

open Lean Lean.Elab Lean.Elab.Tactic

/-- As `price`, with menu slots, weights at the desk, zoom. Only for
static slots and blocks (not a general scene). -/
scoped elab &"eprice" "[" hs:term,* "]" : tactic => evalWith menuPriceOptions hs.getElems

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
