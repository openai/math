module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.Plane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The six-point motif and the shrinking price

Combine many six-point configurations sharing A and B.
We want multiplicities 1/3 on AB and 1 on each CD; as there are
three times as many CDs as AB labels this is achieved simply by
using one demand per AB and per CD label.
For the bypass-compatible layout interface we also supply the
extra demand, always a loop at target.
All supplies are multiplied up front to integer parallel edges,
using multiplicities (n(66,33,110,132)) for some n ≥ 1.
The template-price coefficient is then 1/(132 n). The two
placements keep disjoint halves of the supplies. A layout with
destination arc count enlarged by exactly (256 n)
then gives price factor <1.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle

/-- A bundle for combining AB and CD demands into one motif. -/
structure Six where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  n : ℕ
  pos : 0 < n
attribute [instance] Six.finite Six.nonempty

namespace Six

abbrev Kind := Option Bool
abbrev Flag := Option Kind
abbrev ab : Flag := none
abbrev cc : Kind := none
abbrev ct : Kind := some false
abbrev tc : Kind := some true

/-- TC flags (old arc to C) have the demand reversed from D to C. -/
def flip : Flag → Bool
  | some (some b) => b
  | _ => false

variable (m : Six)

abbrev CD := Kind × m.I


/-- Points A,B and for each CD its C,D,M,N. -/
abbrev Point := Bool ⊕ ((Bool × Bool) × m.CD)
def A : m.Point := .inl false
def B : m.Point := .inl true
def C (j : m.CD) : m.Point := .inr ((false,false),j)
def D (j : m.CD) : m.Point := .inr ((false,true),j)
def middle (b : Bool) (j : m.CD) : m.Point := .inr ((true,b),j)

abbrev Label := Flag × m.I

def start : m.Label → m.Point
  | (none,_) => m.A
  | (some k,i) => m.C (k,i)
def stop : m.Label → m.Point
  | (none,_) => m.B
  | (some k,i) => m.D (k,i)

def src (l : m.Label) : m.Point := if flip l.1 then m.stop l else m.start l
def tgt (l : m.Label) : m.Point := if flip l.1 then m.start l else m.stop l

abbrev Dem := Bool × m.Label
def dem (d : m.Dem) (side : Bool) : m.Point :=
  if side || d.1 then m.tgt d.2 else m.src d.2

/-! ## Supply -/

/-- Multiplicities for AC,AM,CM,DN (or BC,BN,CN,DM). -/
abbrev Parallel := Fin (66*m.n) ⊕ Fin (33*m.n) ⊕ Fin (110*m.n) ⊕ Fin (132*m.n)

lemma card_parallel : Fintype.card m.Parallel = 341 * m.n := by
  simp [Parallel]
  omega

instance parallelNonempty : Nonempty m.Parallel := Fintype.card_pos_iff.mp <|
  m.card_parallel.symm ▸ Nat.mul_pos (by decide) m.pos

abbrev Half := m.CD × m.Parallel
abbrev Edge := Bool × m.Half

def sup (e : m.Edge) (side : Bool) : m.Point :=
  let b := e.1
  let j := e.2.1
  match e.2.2 with
  | .inl _ => if side then m.C j else .inl b
  | .inr (.inl _) => if side then m.middle b j else .inl b
  | .inr (.inr (.inl _)) => if side then m.middle b j else m.C j
  | .inr (.inr (.inr _)) => if side then m.middle (!b) j else m.D j

lemma connected (f : m.Point → Bool)
    (h : ∀ e, f (m.sup e false) = f (m.sup e true)) (x y : m.Point) : f x = f y := by
  have ac (b : Bool) (j : m.CD) : f (.inl b) = f (m.C j) :=
    h (b,j, .inl ⟨0,Nat.mul_pos (by decide) m.pos⟩)
  have am (b : Bool) (j : m.CD) : f (.inl b) = f (m.middle b j) :=
    h (b,j, .inr (.inl ⟨0,Nat.mul_pos (by decide) m.pos⟩))
  have dm (j : m.CD) : f (m.D j) = f (m.middle false j) :=
    h (true,j, .inr (.inr (.inr ⟨0,Nat.mul_pos (by decide) m.pos⟩)))
  have a (b : Bool) : f m.A = f (.inl b) :=
    (ac false (Classical.ofNonempty)).trans (ac b _).symm
  have hall : ∀ z, f m.A = f z
    | .inl b => a b
    | .inr ((false,false),j) => ac false j
    | .inr ((false,true),j) => (am false j).trans (dm j).symm
    | .inr ((true,b),j) => (a b).trans (am b j)
  exact (hall x).symm.trans (hall y)

def motif : Motif where
  P := m.Point
  D := m.Dem
  E := m.Edge
  dem := m.dem
  sup := m.sup
  p d := if d.1 then 100 else 1
  p_pos d := by split <;> norm_num
  connected := m.connected
  J := 1/(132*m.n)
  J' := 1/(131*m.n)
  J_pos := by have := m.pos; positivity
  slack := by
    have : (0:ℝ) < m.n := by exact_mod_cast m.pos
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

def price : Price where
  W := 1+1/100
  P := 1/2
  D := 0
  W_nn := by norm_num
  P_nn := by norm_num

def ratio := 256 * m.n

def factor : ℝ := 128 * (1+1/100) / 131

lemma factor_pos : 0 < factor := by norm_num [factor]
lemma factor_lt : factor < 1 := by norm_num [factor]

lemma mult : m.ratio * price.mult m.motif = factor := by
  simp [ratio, Price.mult, price, motif, factor]
  have : (m.n:ℝ) ≠ 0 := by have := m.pos; positivity
  field_simp
  ring

/-! ## Placement combinatorics -/

/-- Abstract locations A,B and D per CD. -/
abbrev Loc := Bool ⊕ m.CD

/-- Must have distinct base images. -/
def Apart : m.Loc → m.Loc → Prop
  | .inl b, .inl b' => b ≠ b'
  | .inr _, .inr _ => False
  | _, _ => True

/-- Placement false (true) locally contracts AC,AM,CM,DN
(resp. BC,BN,CN,DM). -/
def assign (b : Bool) : m.Point → m.Loc
  | .inl a => .inl a
  | .inr ((false,false),_) => .inl b
  | .inr ((false,true),j) => .inr j
  | .inr ((true,a),j) => if b = a then .inl b else .inr j

def keep (b : Bool) (e : m.Edge) : Bool := e.1 != b

lemma localize (b : Bool) (s : m.Half) :
    m.assign b (m.sup (b,s) false) = m.assign b (m.sup (b,s) true) := by
  rcases s with ⟨j, p|p|p|p⟩ <;> cases b <;> rfl

lemma separate (b : Bool) (s : m.Half) :
    m.Apart (m.assign b (m.sup (!b,s) false)) (m.assign b (m.sup (!b,s) true)) := by
  rcases s with ⟨j, p|p|p|p⟩ <;> cases b <;>
    first | exact True.intro | exact Bool.false_ne_true | exact Ne.symm Bool.false_ne_true

lemma slots :
    Fintype.card m.Half ≤ Fintype.card m.Label * m.ratio := by
  simp [Half,CD,Flag,Kind,Label,ratio]
  nlinarith

/-! ## Metric calculation -/

section Good
variable (d : m.Point → m.Point → ℝ)

def demandTarget (j : m.CD) : ℝ :=
  1/3 * d m.A m.B ^ 2 + d (m.C j) (m.D j) ^ 2

def supplyTarget (b : Bool) (j : m.CD) : ℝ :=
  1/2 * d (.inl b) (m.C j) ^ 2 +
  1/4 * d (.inl b) (m.middle b j) ^ 2 +
  5/6 * d (m.C j) (m.middle b j) ^ 2 +
        d (m.D j) (m.middle (!b) j) ^ 2

private lemma label_sum :
    ∑ l, d (m.start l) (m.stop l) ^ 2 = ∑ j, m.demandTarget d j := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  unfold demandTarget
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [start,stop,CD,Kind]
    ring
  · exact (Fintype.sum_prod_type (fun j : m.CD => d (m.C j) (m.D j)^2)).symm

lemma demand_sum (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x) :
    ∑ i : m.Dem, m.motif.p i * d (m.dem i false) (m.dem i true) ^ 2 =
      ∑ j, m.demandTarget d j := by
  have hs (l : m.Label) : d (m.src l) (m.tgt l) = d (m.start l) (m.stop l) := by
    cases h : flip l.1
    · simp [src,tgt,h]
    · simpa [src,tgt,h] using hsymm (m.stop l) (m.start l)
  rw [← m.label_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [motif,dem,hs,hself]

private lemma parallel_sum (b : Bool) (j : m.CD) :
    ∑ h, d (m.sup (b,j,h) false) (m.sup (b,j,h) true) ^ 2 =
      (132*m.n) * m.supplyTarget d b j := by
  simp [Fintype.sum_sum_type,sup,supplyTarget]
  ring

private lemma half_sum (b : Bool) :
    m.motif.J * (∑ s, d (m.sup (b,s) false) (m.sup (b,s) true) ^ 2) =
      ∑ j, m.supplyTarget d b j := by
  have h : m.motif.J * (132*m.n) = 1 := by
    change 1/(132*m.n) * (132*m.n) = (1:ℝ)
    have : (132*(m.n:ℝ)) ≠ 0 := by have := m.pos; positivity
    exact div_mul_cancel₀ _ this
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [parallel_sum, ← mul_assoc, h, one_mul]

lemma supply_sum :
    m.motif.J * (∑ e, d (m.sup e false) (m.sup e true) ^ 2) =
      ∑ j, (m.supplyTarget d false j + m.supplyTarget d true j) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, mul_add,
    half_sum, half_sum, Finset.sum_add_distrib, add_comm]

/-- Apply the six-point inequality once per CD. -/
lemma good (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (h : ∀ j, m.demandTarget d j ≤ m.supplyTarget d false j + m.supplyTarget d true j) :
    m.motif.GoodFor d :=
  le_of_eq_of_le (m.demand_sum d hself hsymm)
    (le_trans (Finset.sum_le_sum (fun j _ => h j)) (m.supply_sum d).symm.le)

end Good

/-! ## Constructing full layouts from permutations

At each occurrence we have A,B positions and many CD slots.
Abstract positions after placement are `Loc`: anchors A,B,
and D of each CD.

Organize occurrences by a color j plus a new cell x. We assume:
* each abstract position as a function of x is a permutation,
* for each CD, its D and A,B all lie at distinct new bases.

Then there is a natural new grid to route supplies: one strand
for each (j, CD, retained supply label), given by composing those
permutations. Crowd is bounded by number of colors. We also
assume a move and an assignment of old arcs to the AB/CD slots,
respecting positions at each end of each arc.
-/

open Rows
variable {q : ℕ} {S : Shape q}

def frame (S T : Shape q) (c : ℕ) : Frame m.motif S where
  dst := T
  O := Fin c × T.B × Binary T.h
  keep := m.keep
  crowd := c

structure Atlas (g : Grid S) (T : Shape q) (c : ℕ) where
  /-- slot for each occurrence (j,x) and AB/CD label -/
  arc : (m.Label × Fin c × T.Cell) ≃ S.Arc
  /-- movement of old cells, by placement -/
  move : Bool → S.Cell → T.Cell
  /-- locations indexed by x, for occurrence (j,x) -/
  img : Bool → Fin c → m.Loc → Equiv.Perm T.Cell
  arc_shift : ShiftEq (Binary q) arc
  move_shift : ∀ b, ShiftEq (Binary q) (move b)
  respects : ∀ b j r, ShiftEq T.Lane (img b j r)
  sep : ∀ b j r r' x, m.Apart r r' → (img b j r x).1 ≠ (img b j r' x).1
  source : ∀ b j l x, move b (g.place (false, arc (l,j,x))) =
    img b j (m.assign b (m.src l)) x
  target : ∀ b j l x, move b (g.place (true, arc (l,j,x))) =
    img b j (m.assign b (m.tgt l)) x

namespace Atlas
variable {m} {g : Grid S} {T : Shape q} {c : ℕ} (a : m.Atlas g T c)

def unpack : (m.frame S T c).Occ ≃ Fin c × T.Cell where
  toFun o := (o.1.1,o.1.2.1,o.1.2.2,o.2)
  invFun y := ((y.1,y.2.1,y.2.2.1),y.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def which : (m.frame S T c).Dem ≃ S.Inc :=
  (Equiv.prodAssoc Bool m.Label _).trans ((Equiv.refl _).prodCongr
    (((Equiv.refl _).prodCongr unpack).trans a.arc))

lemma which_shift : ShiftEq (Binary q) a.which :=
  fun y u => Prod.ext rfl (a.arc_shift ((y.1 : m.Dem).2,unpack y.2) u)

variable (b : Bool)

lemma img_shift (j : Fin c) (r : m.Loc) : ShiftEq (Binary q) (a.img b j r) := by
  intro x u
  have h (y : T.Cell) : shift y u = shift y ((0,u) : T.Lane) :=
    Prod.ext rfl (Prod.ext (add_zero _).symm rfl)
  rw [h,h]
  exact a.respects _ _ _ _ _

def loc (p : (m.frame S T c).Role) : T.Cell :=
  a.img b (unpack p.2).1 (m.assign b p.1) (unpack p.2).2

lemma loc_shift : ShiftEq (Binary q) (a.loc b) :=
  fun p u => a.img_shift b _ _ (unpack p.2).2 u

lemma loc_inj (p : m.Point) (o o' : (m.frame S T c).Occ)
    (h : a.loc b (p,o) = a.loc b (p,o'))
    (hc : (unpack o).1 = (unpack o').1) : o = o' := by
  change a.img b (unpack o).1 (m.assign b p) (unpack o).2 =
    a.img b (unpack o').1 (m.assign b p) (unpack o').2 at h
  rw [hc] at h
  exact unpack.injective (Prod.ext hc ((a.img ..).injective h))

lemma crowd (p : m.Point) (y : T.Cell) :
    Nat.card {o // a.loc b (p,o) = y} ≤ c :=
  (fiber_bound (fun o => a.loc b (p,o)) (fun o => (unpack o).1) (a.loc_inj b p) y).trans_eq
    (Fintype.card_fin c)

def bypass (z : S.Arc) : T.Bank :=
  Sum.inl (a.move b (g.place (true,z)))

lemma bypass_shift : ShiftEq (Binary q) (a.bypass b) :=
  fun z u => congrArg Sum.inl ((a.move_shift b).comp g.shift_place (true,z) u)

/-! ### Grid -/

def send (j : Fin c) (h : m.Half) (i : Bool) : Equiv.Perm T.Cell :=
  a.img b j (m.assign b (m.sup (!b,h) i))

lemma send_respects (j : Fin c) (h : m.Half) (i : Bool) :
    ShiftEq T.Lane (a.send b j h i) := a.respects _ _ _

def strand (z : Fin c × m.Half) : Strand T where
  step := (a.send b z.1 z.2 false).symm.trans (a.send b z.1 z.2 true)
  respects := (a.send_respects b z.1 z.2 true).comp (a.send_respects b z.1 z.2 false).symm
  diff y := by
    obtain ⟨x,rfl⟩ := (a.send b z.1 z.2 false).surjective y
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (a.sep b z.1 _ _ x (m.separate b z.2)).symm

variable (pad : Padding (Fin c × m.Half) T.d)

def grid : Grid T := pad.grid (a.strand b)

lemma step_slot (j : Fin c) (h : m.Half) (x : T.Cell) :
    (a.grid b pad).step (pad.slot (j,h)) (a.send b j h false x) = a.send b j h true x := by
  rw [grid,Padding.step_slot]
  simp [strand]

def bankAt (e : m.Edge) (o : (m.frame S T c).Occ) : T.Bank :=
  let y := a.loc b (m.sup e false,o)
  if e.1 = b then .inl y else .inr (pad.slot ((unpack o).1,e.2),y)

def bank (s : (m.frame S T c).Sup) : T.Bank :=
  a.bankAt b pad s.1 s.2

lemma exposed (e : m.Edge) (o : (m.frame S T c).Occ) :
    (a.bankAt b pad e o).isRight = m.keep b e := by
  by_cases h : e.1 = b <;> simp [bankAt,keep,h]

lemma bank_shift : ShiftEq (Binary q) (a.bank b pad) := by
  rintro ⟨e,o⟩ u
  change m.Edge at e
  change a.bankAt b pad e (shift o u) = shift (a.bankAt b pad e o) u
  have hl := a.loc_shift b (m.sup e false,o) u
  by_cases h : e.1 = b
  · simp only [bankAt, _root_.ite_eq_left h]
    exact congrArg Sum.inl hl
  · simp only [bankAt, _root_.ite_eq_right h]
    rw [shift_inr]
    exact congrArg Sum.inr (Prod.ext rfl hl)

private lemma other {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

lemma supply (e : m.Edge) (o : (m.frame S T c).Occ) (i : Bool) :
    (a.grid b pad).endAt i (a.bankAt b pad e o) = a.loc b (m.sup e i,o) := by
  rcases e with ⟨k,h⟩
  by_cases hk : k = b
  · subst k
    simp only [bankAt, _root_.ite_true, Grid.endAt_local]
    cases i
    · rfl
    · simp only [loc,m.localize]
  · simp only [bankAt, _root_.ite_eq_right hk]
    rw [other hk]
    cases i
    · rfl
    · exact a.step_slot b pad (unpack o).1 h (unpack o).2

lemma bank_inj (z : T.Arc) (e e' : m.Edge) (o o' : (m.frame S T c).Occ)
    (he : a.bankAt b pad e o = .inr z) (he' : a.bankAt b pad e' o' = .inr z) :
    (e,o) = (e',o') := by
  simp only [bankAt] at he he'
  split at he
  · contradiction
  rename_i h
  split at he'
  · contradiction
  rename_i h'
  have hh := Sum.inr.inj (he.trans he'.symm)
  have hs : pad.slot ((unpack o).1,e.2) = pad.slot ((unpack o').1,e'.2) :=
    congrArg Prod.fst hh
  have hs' := pad.slot.injective hs
  have hs₁ := congrArg Prod.fst hs'
  have hs₂ := congrArg Prod.snd hs'
  have : e = e' := Prod.ext ((other h).trans (other h').symm) hs₂
  subst e'
  exact Prod.ext rfl
    (a.loc_inj b (m.sup e false) o o' (congrArg Prod.snd hh) hs₁)

/-! ### Assembly and price certificate -/

def routing : Routing (m.frame S T c) where
  grid := a.grid b pad
  move := a.move b
  loc := a.loc b
  bypass := a.bypass b
  bank := a.bank b pad
  move_shift := a.move_shift b
  loc_shift := a.loc_shift b
  bypass_shift := a.bypass_shift b
  bank_shift := a.bank_shift b pad
  supply := a.supply b pad
  crowd := a.crowd b

lemma near (d : m.Dem) (o : (m.frame S T c).Occ) :
    a.move b (g.place (a.which (d,o))) = a.loc b (m.dem d false,o) := by
  rcases d with ⟨_|_,l⟩
  · exact a.source b (unpack o).1 l (unpack o).2
  · exact a.target b (unpack o).1 l (unpack o).2

def layout : Layout (m.frame S T c) g where
  which := a.which
  rt b := a.routing b pad
  which_shift := a.which_shift
  near := a.near
  far b d o := a.target b (unpack o).1 (d : m.Dem).2 (unpack o).2
  exposed b := a.exposed b pad

lemma multiplicity (z : T.Arc) : Nat.card {x // a.bypass b x = .inr z} ≤ 0 := by
  let : IsEmpty {x // a.bypass b x = .inr z} := ⟨fun x => by cases x.2⟩
  simp

lemma pays : (a.layout pad).Pays price where
  allowed _ := by
    change (1:ℝ) / 1 + 1/100 ≤ 1+1/100
    norm_num
  fraction e := by
    change m.Edge at e
    change ((e.1 != false).toNat:ℝ) + (e.1 != true).toNat ≤ 2 * (1/2)
    cases e.1 <;> norm_num
  bank_inj b z u v := a.bank_inj b pad z u.1 v.1 u.2 v.2
  multiplicity := a.multiplicity

end Atlas
end Six
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle
