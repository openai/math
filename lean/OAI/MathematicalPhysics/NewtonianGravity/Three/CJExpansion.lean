module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Barrington
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CJ.Instructions
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.ShearAlphabet

open NC NC.Barrington

abbrev Letter := Bool × Option Bool

variable {d : ℕ} (i : Fin d)

def axis : Bool → Axis d
  | false => .inl i
  | true => .inr i

@[simp] theorem pair_axis (b : Bool) : (axis i b).pair = i := by cases b <;> rfl

def coeff : Option Bool → RawQ
  | none => 0
  | some false => 1 / 6
  | some true => -(1 / 6)

def time (c : Option Bool) : ℝ := (coeff c).toRat

theorem time_none : time none = 0 := by simp [time, coeff]
theorem time_pos : time (some false) = 1 / 6 := by simp [time, coeff]
theorem time_neg : time (some true) = -(1 / 6) := by simp [time, coeff]

theorem abs_time (c : Option Bool) : |time c| ≤ 1 := by
  rcases c with (_ | _ | _) <;> norm_num [time_none, time_pos, time_neg]

def val (a : Letter) : Sp d ℝ := (Root.long (axis i a.1)).sp (time a.2)

theorem linear_val (a : Letter) :
    Lift.linear (val i a) = (Shape.quad (axis i a.1)).lift (time a.2) :=
  (Root.long (axis i a.1)).linear_sp _

private def H := Subgroup.closure (Set.range (val i))

private theorem gen_mem (b c) : (Root.long (axis i b)).sp (time c) ∈ H i :=
  Subgroup.subset_closure ⟨(b, c), rfl⟩

private theorem shear_mem (b : Bool) (t : ℝ) (n : ℕ) (h : t = n / 6) :
    (Root.long (axis i b)).sp t ∈ H i := by
  subst t
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_div, Root.sp_zero]
    exact (H i).one_mem
  | succ n ih =>
    rw [Nat.cast_succ, add_div, ← time_pos, Root.sp_add]
    exact (H i).mul_mem ih (gen_mem i b _)

private theorem rotate_mem (u : ℝˣ) (n m : ℕ)
    (h : (u : ℝ) = n / 6) (k : ((u⁻¹ : ℝˣ) : ℝ) = m / 6) : Sp.rotate i u ∈ H i :=
  let a := shear_mem i true _ _ h
  (H i).mul_mem ((H i).mul_mem a (shear_mem i false _ _ k)) a

private theorem turn_mem : Sp.turn i ∈ H i :=
  rotate_mem i 1 6 6 (by norm_num) (by norm_num)

private theorem squeeze_mem (u : ℝˣ) (h : Sp.rotate i u ∈ H i) :
    Sp.squeeze i u ∈ H i := by
  rw [← mul_inv_cancel_right (Sp.squeeze i u) (Sp.turn i), ← Sp.rotate_eq]
  exact (H i).mul_mem h ((H i).inv_mem (turn_mem i))

/-- A squeeze (or its inverse) in the subgroup that scales the indicated shear. -/
private theorem scaler (b : Bool) (u : ℝˣ) (h : Sp.squeeze i u ∈ H i) :
    ∃ D ∈ H i, ∀ t : ℝ, D * (Root.long (axis i b)).sp t * D⁻¹ =
      (Root.long (axis i b)).sp (t * (u : ℝ) ^ 2) := by
  cases b
  · refine ⟨_, (H i).inv_mem h, fun t => ?_⟩
    rw [inv_inv]
    exact Root.long_conj_squeeze_q i u t
  · refine ⟨_, h, fun t => ?_⟩
    have e := Root.long_conj_squeeze_p i u⁻¹ t
    rw [Sp.squeeze_inv, inv_inv, inv_inv] at e
    exact e

private theorem third_mem (b : Bool) (t : ℝ) (h : (Root.long (axis i b)).sp t ∈ H i) :
    (Root.long (axis i b)).sp (t / 3) ∈ H i := by
  let u : ℝˣ := Units.mk0 (1 / 3) (by norm_num)
  obtain ⟨D, hm, he⟩ := scaler i b u (squeeze_mem i u
    (rotate_mem i u 2 18 (by norm_num [u]) (by norm_num [u])))
  rw [show t / 3 = (t + t + t) * (u : ℝ) ^ 2 by change _ = _ * (1 / 3 : ℝ) ^ 2; ring,
    ← he, Root.sp_add, Root.sp_add]
  exact (H i).mul_mem ((H i).mul_mem hm ((H i).mul_mem ((H i).mul_mem h h) h))
    ((H i).inv_mem hm)

theorem ready : Ready (val i) where
  one := ⟨(false, none), by simp only [val, time_none, Root.sp_zero]⟩
  inv := by
    rintro ⟨b, c⟩
    refine ⟨(b, c.map not), ?_⟩
    have h : time (c.map not) = -time c := by
      rcases c with (_ | _ | _) <;> simp [time_none, time_pos, time_neg]
    simp only [val, h, Root.sp_neg]
  comm := by
    rintro ⟨b, c⟩
    let u : ℝˣ := Units.mk0 2 (by norm_num)
    obtain ⟨D, hm, he⟩ := scaler i b u (squeeze_mem i u
      (rotate_mem i u 12 3 (by norm_num [u]) (by norm_num [u])))
    refine ⟨D, hm, _, third_mem i b _ (gen_mem i b c), ?_⟩
    rw [he, ← Root.sp_neg, ← Root.sp_add]
    exact congrArg (Root.long (axis i b)).sp
      (show time c = time c / 3 * 2 ^ 2 + -(time c / 3) by ring)

theorem exists_target : ∃ w : List Letter, rprod (val i) w = Sp.squeeze i (-1) := by
  have h : (Sp.rotate i (-1) : Sp d ℝ) = (Sp.turn i)⁻¹ := by
    simp [Sp.turn, Sp.rotate, Root.sp_neg, mul_assoc]
  obtain ⟨w, _, hw, _⟩ := (ready i).represent (squeeze_mem i (-1)
    (h ▸ (H i).inv_mem (turn_mem i)))
  exact ⟨w, hw⟩

def target : List Letter := (exists_target i).choose

theorem rprod_target : rprod (val i) (target i) = Sp.squeeze i (-1) :=
  (exists_target i).choose_spec

end OAI.MathematicalPhysics.NewtonianGravity.Three.ShearAlphabet

/-!
## Read instructions via a sign toggle (§CJ)

Still discrete, this is where we implement the measured read described in
the manuscript. We assume a dial table, which supplies words evaluating
an arithmetic expression by toggling the second pair. Then:

* toggle;
* an ordinary Boolean gate controlled on a sign bit;
* toggle.

Each instruction expands into requests (virtual gates) using implementation
kits for ordinary gates and dial leaves. We prove we get a route: a certificate
of correct usage, later to be interpreted by the dynamics.

The dial uses pre- and post-sensor first-pair digits of the *current* cell.
The cells can differ between toggles. An oracle fixes the post labels and bus
encoded by the digits; it will depend on the base and offset of a successful input.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

open Baker (Label Wire bit)
open NC Barrington

variable {d w : ℕ} [NeZero d]

/-! ### Sign on the second pair -/

theorem one_ne_first (hd : 2 ≤ d) : (1 : Fin d) ≠ 0 :=
  fun e => by
    have := congrArg Fin.val e
    simp [Nat.mod_eq_of_lt hd] at this

def sign (β : Bool) : Sp d ℝ :=
  if β then Sp.squeeze 1 (-1) else 1

theorem sign_apply (β : Bool) (z : Pairs d ℝ) (a : Axis d) :
    sign β z a = if β ∧ a.pair = 1 then -z a else z a := by
  cases β
  · rw [ite_eq_right (by simp)]; rfl
  change Sp.squeeze 1 (-1) _ _ = _
  split
  next h =>
    rcases a with i | i <;> rw [show i = 1 from h.2] <;> simp
  next h => exact Sp.squeeze_off _ _ _ _ (fun e => h ⟨rfl, e⟩)

theorem sign_twice (β : Bool) : sign β * sign β = (1 : Sp d ℝ) := by
  cases β
  · exact one_mul _
  · change Sp.squeeze _ _ * Sp.squeeze _ _ = _
    rw [← Sp.squeeze_mul, neg_mul_neg, one_mul, Sp.squeeze_one]

theorem norm_sign (β : Bool) : ‖(sign β : Sp d ℝ).clm‖ ≤ 1 := by
  cases β
  · exact Sp.norm_clm_one_le
  · exact Sp.norm_clm_squeeze_le _ le_rfl (by simp) (by simp)

/-- A matrix that commutes with sensors. -/
def Far (P : Sp d ℝ) : Prop :=
  ∀ (z : Pairs d ℝ) (a : Axis d), a.pair = 0 → P z a = z a

theorem Far.mul {P Q : Sp d ℝ} (h : Far P) (h' : Far Q) : Far (P * Q) :=
  fun z a ha => (h _ a ha).trans (h' z a ha)

theorem far_sign (hd : 2 ≤ d) (β : Bool) : Far (sign β : Sp d ℝ) := by
  intro z a ha
  rw [sign_apply, ite_eq_right]
  exact fun h => one_ne_first hd (h.2.symm.trans ha)

theorem Far.vec {P : Sp d ℝ} (h : Far P) (a : Axis d) (ha : a.pair = 0) :
    P a.vec = a.vec := by
  apply Sp.bracket_ext
  intro z
  obtain ⟨x, rfl⟩ := P.linear.surjective z
  rw [Sp.linear_apply, Sp.bracket_apply, Pairs.bracket_vec_left,
    Pairs.bracket_vec_left, h x a ha]

theorem Far.single {P : Sp d ℝ} (h : Far P) (c : ℝ) :
    P (Pi.single (.inl 0) c) = Pi.single (.inl 0) c := by
  have e : c • (Axis.vec (.inr 0) : Pairs d ℝ) = Pi.single (.inl 0) c := by
    simp [Axis.vec, Axis.sign, ← Pi.single_smul]
  rw [← e, map_smul, h.vec _ rfl]

def twist (β : Bool) (l : Label d w) : Label d w :=
  fun a => if β ∧ a.pair = 1 then ~~~(l a) else l a

theorem twist_false (l : Label d w) : twist false l = l := by
  funext a
  simp [twist]

theorem bit_twist (β : Bool) (l : Label d w) {t : Wire d} (ht : t.2 < w) :
    bit (twist β l) t = (bit l t ^^ decide (β ∧ t.1.pair = 1)) := by
  unfold bit twist
  split
  · rw [BitVec.getLsbD_not, decide_eq_true ht, Bool.true_and, decide_eq_true ‹_›, Bool.xor_true]
  · rw [decide_eq_false ‹_›, Bool.xor_false]

theorem toggle_twist (β : Bool) (l : Label d w) (t : Wire d) (b : Bool) :
    toggle (twist β l) t b = twist β (toggle l t b) := by
  apply label_ext
  intro s hs
  rw [bit_toggle _ _ _ hs, bit_twist _ _ hs, bit_twist _ _ hs,
    bit_toggle _ _ _ hs, Bool.xor_right_comm]

private theorem toInt_not (hw : 0 < w) (x : BitVec w) :
    (~~~x).toInt = -x.toInt - 1 := by
  rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, BitVec.msb_not,
    decide_eq_true hw, Bool.true_and, BitVec.toNat_not]
  have := x.isLt
  cases x.msb <;> simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, Bool.not_true] <;>
    omega

theorem Board.center_twist (B : Board d) (h : B.Ready) (β : Bool) (l : B.Cell) :
    B.padded.center (twist β l) = sign β (B.padded.center l) := by
  have hw : 0 < B.width := (by decide : 0 < 10).trans_le (B.wide h)
  funext a
  rw [sign_apply]
  change Baker.mid B.grid.depth (twist β l a) = if _ then -Baker.mid B.grid.depth (l a) else _
  rw [twist]
  split
  · rw [Baker.mid, Baker.mid, toInt_not hw, Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring
  · rfl

/-! ### Dial leaves -/

abbrev Probe (d : ℕ) := Bool × Wire d

def Probe.eval (x z : Label d w) (p : Probe d) : Bool :=
  bit (if p.1 then z else x) p.2

def Probe.Valid (w : ℕ) (p : Probe d) : Prop :=
  p.2.1.pair = 0 ∧ p.2.2 < w

abbrev Leaf (d : ℕ) := Probe d × ShearAlphabet.Letter

namespace Leaf

def axis (a : Leaf d) : Axis d := ShearAlphabet.axis 1 a.2.1

def coeff (a : Leaf d) : RawQ := ShearAlphabet.coeff a.2.2

def act (x z : Label d w) (a : Leaf d) : Sp d ℝ :=
  if a.1.eval x z then ShearAlphabet.val 1 a.2 else 1

theorem controlled (x z : Label d w) (a : Leaf d) :
    Baker.controlled (a.1.eval x z) a.axis a.coeff = Lift.linear (act x z a) := by
  rw [act, Baker.controlled]
  split
  · exact (ShearAlphabet.linear_val ..).symm
  · rw [map_one]

omit [NeZero d] in
theorem coeff_le (a : Leaf d) : |a.coeff.toRat| ≤ 1 := by
  have : |(a.coeff.toRat : ℝ)| ≤ 1 := ShearAlphabet.abs_time _
  exact_mod_cast this

theorem pair (a : Leaf d) : a.axis.pair = 1 :=
  ShearAlphabet.pair_axis ..

theorem far (hd : 2 ≤ d) (x z : Label d w) (a : Leaf d) : Far (act x z a) := by
  intro y i hi
  rw [act]
  split
  · have hh : a.axis.pair ≠ i.pair := by rw [pair, hi]; exact one_ne_first hd
    change (y + (_ : ℝ) • (y a.axis • a.axis.vec) : Pairs d ℝ) i = _
    simp [Axis.vec_of_ne hh]
  · rfl

end Leaf

/-! ### Dial tables and oracle -/

abbrev Sample := (ℕ × ℕ) × (ℕ × ℕ)

def readFirst (x : Label d w) : ℕ × ℕ := ((x (.inl 0)).toNat, (x (.inr 0)).toNat)

def ratio (s : ℕ × ℕ) : ℝ := (2 * s.1 + 1) / (2 * s.2 + 1)

/-- Bin of post-sensor minus pre-sensor ratio, using cell digits. -/
def vote (b : ℕ) (s : Sample) : BitVec (b + 1) :=
  Bus.bin b (ratio s.2 - ratio s.1)

def Board.voteBit (B : Board d) (x z : B.Cell) (j : ℕ) : Bool :=
  (vote B.binDepth (readFirst x, readFirst z)).getLsbD j

abbrev Dial (d : ℕ) := ℕ → List (Leaf d)

/-- For each bin bit, a word that toggles sign according to the vote. -/
structure Dial.Valid (B : Board d) (D : Dial d) (N : ℕ) : Prop where
  length (j) (hj : j ≤ B.binDepth) : (D j).length ≤ N
  leaves (j) (hj : j ≤ B.binDepth) : ∀ a ∈ D j, a.1.Valid B.width
  total (j) (hj : j ≤ B.binDepth) (x z : B.Cell) (h : B.Bright x) :
    rprod (Leaf.act x z) (D j) = sign (B.voteBit x z j)
  bound (j) (hj : j ≤ B.binDepth) (x z : B.Cell) (h : B.Bright x) (k) :
    ‖(rprod (Leaf.act x z) ((D j).take k)).clm‖ ≤ N

structure Oracle (B : Board d) where
  bus : ℕ
  post : ℕ → B.Cell → B.Cell

def Board.sensor (B : Board d) (a : ℕ) := a / (B.binDepth + 1)

def Board.place (B : Board d) (a : ℕ) := a % (B.binDepth + 1)

/-- Digit subtraction always reveals the same bus, even when the label changes. -/
structure Oracle.Valid {B : Board d} (O : Oracle B) : Prop where
  bit (a) (ha : B.sensor a < B.count) (x) (hx : B.Bright x) :
    B.voteBit x (O.post (B.sensor a) x) (B.place a) = O.bus.testBit a
  high (a) (ha : ¬ B.sensor a < B.count) : O.bus.testBit a = false

omit [NeZero d] in
theorem Board.place_le (B : Board d) (a) : B.place a ≤ B.binDepth :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

/-! ### Routes -/

def Small (w : List (VGate d)) : Prop := ∀ g ∈ w, g.Small

structure Kit (d : ℕ) where
  τ : ℕ
  tof : Flip d → List (VGate d)
  leaf : ℕ → Leaf d → List (VGate d)
  length_tof (f) : (tof f).length = τ
  length_leaf (i a) : (leaf i a).length = τ + 2
  small_tof (f) : Small (tof f)
  small_leaf (i a) : Small (leaf i a)

/-- Certified route between a pair of anchors, each specified by
a label and a linear symplectic reorientation. -/
inductive Route {B : Board d} (O : Oracle B) (K : Kit d) (N : ℕ) :
    List (VGate d) → B.Cell → Sp d ℝ → B.Cell → Sp d ℝ → Prop
  | nil (x P) : Route O K N [] x P x P
  | append {u x P y Q v z R} : Route O K N u x P y Q → Route O K N v y Q z R →
      Route O K N (u ++ v) x P z R
  | idle (x) : Route O K N [.idle] x 1 x 1
  | tof (f : Flip d) (x y) (β) : f.valid B.width → f.act (twist β x) = twist β y →
      Route O K N (K.tof f) x (sign β) y (sign β)
  | leaf (i : ℕ) (a : Leaf d) (x P Q) :
      i < B.count → a.1.Valid B.width → B.Bright x →
      Far P → ‖P.clm‖ ≤ N → ‖Q.clm‖ ≤ N → Leaf.act x (O.post i x) a * P = Q →
      Route O K N (K.leaf i a) x P x Q

/-! ### Instruction expansion -/

variable (B : Board d) (K : Kit d) (D : Dial d)

/-- XOR controlled by second-pair sign. -/
def Board.middle (s : Bool) : Flip d :=
  (B.slot s, some (.inl 1, B.width - 1), none)

def expand : Instr d → List (VGate d)
  | .inl f => K.tof f
  | .inr (s, a) =>
    let w := (D (B.place a)).flatMap (K.leaf (B.sensor a))
    if B.sensor a < B.count then w ++ K.tof (B.middle s) ++ w else []

variable {B K D} {O : Oracle B} {N : ℕ}

private theorem route_middle (hd : 2 ≤ d) (h : B.Ready) (s) (x) (hx : B.Bright x) (β) :
    Route O K N (K.tof (B.middle s)) x (sign β) (toggle x (B.slot s) β) (sign β) := by
  have hpos : 0 < B.width := (by decide : 0 < 10).trans_le (B.wide h)
  have hc : ((.inl 1, B.width - 1) : Wire d).2 < B.width :=
    Nat.sub_lt hpos Nat.zero_lt_one
  refine .tof _ _ _ _ (Flip.valid_mk (B.slot_lt h s)
    (control_some ?_ hc) (control_none _)) ?_
  · exact fun e => one_ne_first hd (congrArg (fun a : Wire d => a.1.pair) e)
  · change toggle _ _ (bit _ _ && true) = _
    rw [Bool.and_true, bit_twist β x hc, (hx _).1, Bool.false_xor, toggle_twist]
    simp [Board.middle]

private theorem route_flat (hd : 2 ≤ d) {i} (hi : i < B.count) (x) (hx : B.Bright x)
    (w : List (Leaf d)) (hv : ∀ a ∈ w, a.1.Valid B.width)
    (P) (hp : Far P)
    (hn : ∀ k, ‖(rprod (Leaf.act x (O.post i x)) (w.take k) * P).clm‖ ≤ N) :
    Route O K N (w.flatMap (K.leaf i)) x P x (rprod (Leaf.act x (O.post i x)) w * P) := by
  induction w generalizing P with
  | nil => rw [rprod_nil, one_mul]; exact .nil ..
  | cons a w ih =>
    rw [List.flatMap_cons, rprod_cons, mul_assoc]
    refine .append (.leaf _ _ _ _ _ hi (hv a List.mem_cons_self) hx hp ?_ ?_ rfl)
      (ih (fun b hb => hv b (.tail _ hb)) _ ((Leaf.far hd x _ a).mul hp) ?_)
    · simpa only [List.take_zero, rprod_nil, one_mul] using hn 0
    · simpa only [List.take_succ_cons, List.take_zero, rprod_singleton] using hn 1
    · intro k
      simpa only [List.take_succ_cons, rprod_cons, mul_assoc] using hn (k + 1)

private theorem route_dial (hd : 2 ≤ d) (hO : O.Valid) (hD : D.Valid B N)
    {a} (ha : B.sensor a < B.count) (x) (hx : B.Bright x) (β) :
    Route O K N ((D (B.place a)).flatMap (K.leaf (B.sensor a)))
      x (sign β) x (sign (O.bus.testBit a) * sign β) := by
  rw [← hO.bit a ha x hx, ← hD.total _ (B.place_le _) _ _ hx]
  refine route_flat hd ha x hx _ (hD.leaves _ (B.place_le a)) _ (far_sign hd β) ?_
  intro k
  refine (Sp.norm_clm_mul_le ..).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_sign β)).trans
    (hD.bound _ (B.place_le _) x _ hx k)

theorem route_expand (hd : 2 ≤ d) (h : B.Ready) (hO : O.Valid) (hD : D.Valid B N)
    {i x y} (hs : B.step O.bus i x y) :
    Route O K N (expand B K D i) x 1 y 1 := by
  rcases i with f | ⟨s, a⟩
  · exact Route.tof f x y false hs.1 (by rw [twist_false, twist_false]; exact hs.2)
  rcases hs with ⟨hx, hy, e⟩
  by_cases ha : B.sensor a < B.count
  · have r₁ := route_dial (K := K) hd hO hD ha x hx false
    rw [show (sign false : Sp d ℝ) = 1 from rfl, mul_one] at r₁
    have r₂ := route_dial (K := K) hd hO hD ha y hy (O.bus.testBit a)
    rw [sign_twice] at r₂
    rw [expand, ite_eq_left ha]
    subst y
    exact (r₁.append (route_middle hd h s x hx _)).append r₂
  · rw [hO.high a ha] at e
    rw [expand, ite_eq_right ha, ← e]
    exact Route.nil x _

theorem length_expand (hD : D.Valid B N) (i) :
    (expand B K D i).length ≤ 2 * (N * (K.τ + 2)) + K.τ := by
  rcases i with f | ⟨s, a⟩
  · rw [expand, K.length_tof]
    exact Nat.le_add_left ..
  rw [expand]
  split
  · rw [List.length_append, List.length_append, K.length_tof,
      UniformBlocks.length (show UniformBlocks _ (K.leaf _) _ from fun _ _ => K.length_leaf ..)]
    have := Nat.mul_le_mul_right (K.τ + 2) (hD.length _ (B.place_le a))
    omega
  · exact Nat.zero_le _

namespace Small
omit [NeZero d]

theorem nil : Small ([] : List (VGate d)) :=
  fun _ h => False.elim (List.not_mem_nil h)

theorem append {u v : List (VGate d)} (hu : Small u) (hv : Small v) : Small (u ++ v) :=
  fun g h => (List.mem_append.mp h).elim (hu g) (hv g)

theorem flatMap {α : Type} {f : α → List (VGate d)} (h : ∀ a, Small (f a)) (xs : List α) :
    Small (xs.flatMap f) := by
  intro g hg
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hg
  exact h a g ha

theorem packed {w : List (VGate d)} (h : Small w) (n) : Small (fit n .idle w) := by
  refine Small.append (fun g hg => h g (List.mem_of_mem_take hg)) ?_
  intro g hg
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hg
  exact VGate.small_idle

end Small

theorem small_expand (i) : Small (expand B K D i) := by
  rcases i with f | ⟨s, a⟩
  · exact K.small_tof f
  rw [expand]
  split
  · have hh := Small.flatMap (K.small_leaf (B.sensor a)) (D (B.place a))
    exact (hh.append (K.small_tof _)).append hh
  · exact Small.nil

/-! ### Padded packet expansion -/

variable (B K D N)

def span : ℕ := 2 * (N * (K.τ + 2)) + K.τ

def slots : ℕ := 5 + (2 * Fintype.card (Axis d)) * (B.width + 1)

def blocks (xs : List (Instr d)) : List (VGate d) :=
  xs.flatMap fun i => fit (span K N) .idle (expand B K D i)

def pack (width : ℕ) (xs : List (Instr d)) : List (VGate d) :=
  fit width .idle (blocks B K D N xs)

/-- Wrap even a single reversible gate with the scratch initialization
and its inverse, returning to the original grid at every gate boundary. -/
def Board.wrapped (g : Rev.Gate) : List (Instr d) :=
  B.prepare ++ B.packet g ++ B.prepare.reverse

def program (width : ℕ) (c : Rev.Circuit) (extra : ℕ) : List (VGate d) :=
  c.flatMap (fun g => pack B K D N width (B.wrapped g)) ++ List.replicate extra .idle

theorem small_pack (width xs) : Small (pack B K D N width xs) :=
  (Small.flatMap (fun i => (small_expand i).packed _) xs).packed _

theorem length_pack (width xs) : (pack B K D N width xs).length = width :=
  length_fit ..

theorem length_program (width c extra) :
    (program B K D N width c extra).length = c.length * width + extra := by
  have h : UniformBlocks c (fun g => pack B K D N width (B.wrapped g)) width :=
    fun _ _ => length_pack ..
  rw [program, List.length_append, h.length, List.length_replicate]

variable {B K D N}

theorem Route.replicate (x n) : Route O K N (List.replicate n .idle) x 1 x 1 := by
  induction n with
  | zero => exact Route.nil ..
  | succ n ih => rw [List.replicate_succ]; exact (Route.idle x).append ih

theorem Route.packed {w x y} (h : Route O K N w x 1 y 1) {n} (hn : w.length ≤ n) :
    Route O K N (fit n .idle w) x 1 y 1 := by
  rw [fit_of_le hn]
  exact h.append (.replicate ..)

variable (hd : 2 ≤ d) (h : B.Ready) (hO : O.Valid) (hD : D.Valid B N)
  {width : ℕ} (hw : slots B * span K N ≤ width)
include hd h hO hD

theorem route_blocks {xs x y} (ht : Trace (B.step O.bus) xs x y) :
    Route O K N (blocks B K D N xs) x 1 y 1 := by
  induction ht with
  | nil => exact Route.nil ..
  | cons hs _ ih =>
    exact ((route_expand hd h hO hD hs).packed (length_expand hD _)).append ih

include hw

theorem route_pack {xs x y} (ht : Trace (B.step O.bus) xs x y) (hl : xs.length ≤ slots B) :
    Route O K N (pack B K D N width xs) x 1 y 1 := by
  refine (route_blocks hd h hO hD ht).packed ?_
  rw [blocks, (UniformBlocks.fit xs (expand B K D) _ _).length]
  exact (Nat.mul_le_mul_right _ hl).trans hw

/-- The program meets the usage requirements and implements
the public permutation at the anchor level. -/
theorem route_program (c extra i) :
    Route O K N (program B K D N width c extra)
      (B.embed i) 1 (B.embed (B.grid.perm c O.bus i)) 1 := by
  unfold program
  induction c generalizing i with
  | nil => rw [Grid.perm_nil_apply]; exact Route.replicate ..
  | cons g c ih =>
    rw [List.flatMap_cons, List.append_assoc,
      show g :: c = [g] ++ c from rfl, Grid.perm_append_apply]
    refine (route_pack hd h hO hD hw ?_ ?_).append (ih _)
    · exact ((B.trace_prepare h _ i).append (B.trace_packet h _ _ g)).append
        ((B.trace_prepare h _ _).reverse (fun h => B.step_symm h))
    · rw [Board.wrapped, List.length_append, List.length_append,
        List.length_reverse, slots, Nat.mul_assoc]
      have := B.length_prepare
      have := B.length_packet g
      omega

end OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

/-!
### The implementation kit from Baker macros (§CJ)

Fixed-size, fixed-width version. A post-sensor leaf is wrapped in sensor gates.
Actual analysis and indexing both use this kit.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

structure Macros (d : ℕ) where
  τ : ℕ
  tob : Flip d → Baker.Word d
  read : Leaf d → Baker.Word d
  length_tob (f) : (tob f).length = τ
  length_read (a) : (read a).length = τ
  valid_tob (f) : Baker.Valid (tob f)
  valid_read (a) : Baker.Valid (read a)

variable {d : ℕ}

def call (w : Baker.Word d) : List (VGate d) := w.map .inl

theorem small_call {w : Baker.Word d} (h : Baker.Valid w) : Small (call w) := by
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  exact h e he

namespace Macros
variable (m : Macros d)

def leaf (i : ℕ) (a : Leaf d) : List (VGate d) :=
  if a.1.1 then
    [.inr (i, true)] ++ call (m.read a) ++ [.inr (i, false)]
  else
    call (m.read a) ++ [.idle, .idle]

theorem length_leaf (i a) : (m.leaf i a).length = m.τ + 2 := by
  rw [leaf]
  split
  · simp [call, length_read]
  · simp [call, length_read]

theorem small_leaf (i a) : Small (m.leaf i a) := by
  have hs (b : Bool) : Small ([.inr (i, b)] : List (VGate d)) := by
    simp [Small, VGate.Small]
  have hc := small_call (m.valid_read a)
  rw [leaf]
  split
  · exact ((hs _).append hc).append (hs _)
  · exact hc.append (by simp [Small])

def kit : Kit d where
  τ := m.τ
  tof f := call (m.tob f)
  leaf := m.leaf
  length_tof f := by rw [call, List.length_map, m.length_tob]
  length_leaf := m.length_leaf
  small_tof f := small_call (m.valid_tob f)
  small_leaf := m.small_leaf

end Macros

structure Allowance where
  gap : ℝ
  reach : ℝ
  tube : ℝ
  bound : ℝ
  error : ℝ

def Interior (B : Board d) (δ : ℝ) (z : Pairs d ℝ) (x : B.Cell) (a : Axis d) : Prop :=
  |z a - B.padded.center x a| ≤ B.grid.mesh / 2 - δ

def Path (R : Allowance) (z : Pairs d ℝ) (w : Baker.Word d) (L : Lift d ℝ) : Prop :=
  ∃ p, Baker.Path z R.tube R.bound R.error w L p

def move (u v : Pairs d ℝ) : Lift d ℝ :=
  Lift.translate v * (Lift.translate u)⁻¹

variable [NeZero d]

structure Macros.Valid (m : Macros d) (B : Board d) (R : Allowance) : Prop where
  tob (f : Flip d) (hf : f.valid B.width) (z x) :
    (∀ a, Interior B R.gap z x a) →
    Path R z (m.tob f) (move (B.padded.center x) (B.padded.center (f.act x)))
  read (a : Leaf d) (ha : a.1.Valid B.width) (z x y) :
    ‖z‖ ≤ R.reach →
    (∀ i : Axis d, i.pair = 0 → Interior B R.gap z (if a.1.1 then y else x) i) →
    Path R z (m.read a) (Lift.linear (Leaf.act x y a))

variable {s k : ℕ} (A : Baker.Compiler d s k)

def allowance (n : ℕ) : Allowance where
  gap := Baker.gap k n
  reach := Baker.qp k n
  tube := Baker.gap A.K n
  bound := Baker.qp A.K n
  error := Baker.eps n

def macros (n b : ℕ) : Macros d where
  τ := Baker.qp A.J n
  tob f := A.tob n b f.1 f.2.1 f.2.2
  read a := A.read n b a.1.2 a.axis a.coeff
  length_tob _ := A.length_tob ..
  length_read _ := A.length_read ..
  valid_tob _ := A.valid_tob _ _ _ _ _
  valid_read _ := A.valid_read _ _ _ _ _

open Filter

theorem eventually_valid_macros (hd : 2 ≤ d) : ∀ᶠ n in atTop,
    ∀ B : Board d, B.side = s → B.grid.depth ≤ k * n →
    (macros A n B.grid.depth).Valid B (allowance A n) := by
  filter_upwards [A.sound_tob, A.sound_read] with n ht hr
  intro B hs hb
  subst s
  constructor
  · intro f hf z x h
    exact ht B.grid.depth hb f.1 hf.1 _ _ hf.2.1 hf.2.2 z x h
  · intro a ha z x y hz h
    have ne : a.1.2.1.pair ≠ a.axis.pair := by
      rw [ha.1, a.pair]
      exact (one_ne_first hd).symm
    rw [← a.controlled x y]
    exact hr B.grid.depth hb a.1.2 ha.2 a.axis ne a.coeff a.coeff_le z
      (if a.1.1 then y else x) hz (fun i hi => h i (hi.trans ha.1))

end OAI.MathematicalPhysics.NewtonianGravity.Three.CJ
