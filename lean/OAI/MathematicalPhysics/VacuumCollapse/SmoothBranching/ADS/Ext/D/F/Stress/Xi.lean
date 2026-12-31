module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.StressMotion
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The resonant coefficient

Exact transaction interference at both low and high ticket
multiplicity. (e^P) denotes modulation by the road phase.
At a crossing of D beams we encounter
```
   ∏ e^{beam_i} • divided pins X,
```
where X consists of signed primaries, the twists summed over
the transaction. The coefficient at the return is given by
`Ticket.xi`, including payment phase and divided factorials.

We exploit additivity (`Books`) for decomposing such interference.
Aliasing: no identification of the resonant term by its physical
phase at one point alone; use angular Fourier charges, checking
the allowed-label budget even for interfering terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Bare Spool
open scoped Classical

section

variable [Zoom]

theorem divided_sum {α : Type*} [DecidableEq α] (s : Finset α) (x : α → KC) (n : ℕ) :
    divided n (∑ i ∈ s, x i) =
      ∑ k ∈ s.piAntidiag n, ∏ i ∈ s, divided (k i) (x i) := by
  unfold divided
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.prod_div_distrib, div_eq_div_iff _ _]
  · rw [← (Finset.mem_piAntidiag.mp hk).1, ← Nat.multinomial_spec]
    push_cast
    ring
  · exact_mod_cast Nat.factorial_ne_zero _
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => by exact_mod_cast Nat.factorial_ne_zero _

end

variable [Request] [Design] [Forecast] [Zoom]
variable (f : Gateway)

def gleam (ℓ : f.register.Label) (z : Cyl) : KC :=
  KC.phase (f.road.arg ℓ z)

variable {f}

/-- Finite superposition at fixed slow point p, tracking the
coefficient at ℓ. -/
inductive Books {V : Type} [AddCommGroup V] [Module KC V]
    (f : Gateway) (p : Place) (ℓ : f.register.Label) : (Cyl → V) → V → Prop where
  | zero : Books f p ℓ (fun _ => 0) 0
  | one {i} (h : f.pay.Allowed f.c.wall i) (x : V) :
    Books f p ℓ (fun z => gleam f i z • x) (if i = ℓ then x else 0)
  | add {x y X Y} : Books f p ℓ X x → Books f p ℓ Y y → Books f p ℓ (fun z => X z + Y z) (x + y)
  | cong {x X Y} : Books f p ℓ X x → (∀ z : Cyl, z.2.2 = p → X z = Y z) → Books f p ℓ Y x

namespace Books

variable {V : Type} [AddCommGroup V] [Module KC V] {p : Place} {ℓ : f.register.Label}

theorem sum {α : Type*} {s : Finset α} {x : α → V} {X : α → Cyl → V}
    (h : ∀ i ∈ s, Books f p ℓ (X i) (x i)) :
    Books f p ℓ (fun z => ∑ i ∈ s, X i z) (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {x : V} {X : Cyl → V}

theorem linear {W : Type} [AddCommGroup W] [Module KC W]
    (h : Books f p ℓ X x) (L : V →ₗ[KC] W) :
    Books f p ℓ (fun z => L (X z)) (L x) := by
  induction h with
  | zero => simp only [map_zero]; exact .zero
  | one h y => simp only [map_smul, apply_ite L, map_zero]; exact .one h _
  | add _ _ ih jh => simp only [map_add]; exact .add ih jh
  | cong _ he ih => exact ih.cong (fun z hz => congrArg L (he z hz))

theorem smul (h : Books f p ℓ X x) (a : KC) :
    Books f p ℓ (fun z => a • X z) (a • x) :=
  h.linear (a • LinearMap.id)

theorem neg (h : Books f p ℓ X x) :
    Books f p ℓ (fun z => -X z) (-x) :=
  h.linear (-LinearMap.id)

theorem sub {y : V} {Y : Cyl → V} (h : Books f p ℓ X x) (g : Books f p ℓ Y y) :
    Books f p ℓ (fun z => X z - Y z) (x - y) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

end Books

section
variable (h : f.Won)
include h

theorem gleam_add (i j) (z) :
    gleam f (i + j) z = gleam f i z * gleam f j z := by
  rw [gleam, h.keyed.arg_add, KC.phase_add]; rfl

theorem gleam_zero (z) : gleam f 0 z = 1 := by
  rw [gleam, h.keyed.arg_zero, KC.phase_zero]

theorem gleam_nsmul (n : ℕ) (i) (z) : gleam f (n • i) z = gleam f i z ^ n := by
  induction n with
  | zero => rw [zero_smul, gleam_zero h, pow_zero]
  | succ _ ih => rw [succ_nsmul, gleam_add h, ih, pow_succ]

theorem gleam_sum {α : Type*} (s : Finset α) (i : α → f.register.Label) (z) :
    gleam f (∑ a ∈ s, i a) z = ∏ a ∈ s, gleam f (i a) z := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, gleam_zero h]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, gleam_add h, ih]

end

/-! ## Payment phase -/

namespace Ticket

def dues (f : Gateway) (a : Bool) (τ : f.Txn) : f.register.Label :=
  orient a • .mk 0 (f.pay.coupon τ) (f.pay.coin τ)

def ping (f : Gateway) (a : Bool) (τ : f.Txn) (p : Place) : KC :=
  KC.phase (orient a * (f.whistle τ p.2.1 + f.ripple τ p.2))

theorem paid (f : Gateway) (a : Bool) (τ : f.Txn) :
    ∑ i, (Register.Label.beam (τ,i) (orient a)) =
      dues f a τ + (-(orient a • f.pay.change τ)) := by
  let L : (f.Leaf →₀ ℤ) →+ f.register.Label :=
    .mk' (fun w => .mk w 0 0) fun _ _ => Register.Label.ext rfl (zero_add _).symm (zero_add _).symm
  calc
    _ = L (orient a • Payee.full τ) := by
      rw [Payee.full, Finset.smul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl
    _ = _ := by
      apply Register.Label.ext <;> simp [dues, Payee.change, L]

theorem chirr (h : f.Won) (τ : f.Txn) (z : Cyl) :
    f.road.arg (f.pay.change τ) z = -(f.whistle τ z.2.2.2.1 + f.ripple τ z.2.2.2) := by
  have ht : f.road.tone (f.pay.change τ) = 0 := h.tone τ
  have hf : f.road.freq (f.pay.change τ) = 0 := h.keyed.balance τ
  have hs : f.road.stamp (f.pay.change τ) = 0 := by
    have he := f.pay.shift_single τ 1
    rw [one_smul] at he
    rw [Road.stamp, Road.hash, ← he, ← StampKey.hash_code, Payee.code_shift,
      h.keyed.key.hash_zero, mul_zero, zero_div]
  rw [Road.arg_def, ht, hf, hs, Gateway.ripple]
  ring

theorem gleam_paid (h : f.Won) (a : Bool) (τ : f.Txn) (z : Cyl) :
    ∏ i, gleam f (.beam (τ,i) (orient a)) z =
      gleam f (dues f a τ) z * ping f a τ z.2.2 := by
  rw [← gleam_sum h, paid, gleam_add h]
  congr 1
  cases a <;> simp [orient, gleam, ping, h.keyed.arg_neg, chirr h]

/-! ## Multinomial matching -/

structure Flags (f : Gateway) : Prop where
  crew (p j) : j ∈ (f.crew p).support → f.crew p j = 1
  aimed {a b z s} : market f (.inr (a,b)) z → f.road.InHalf s z.2.1 → f.half (f.target a) = s

variable (t : Ticket f)

def invite : Ticket f → Finset f.Glider
  | .det j => {j}
  | .emit i _ => (f.crew (f.port i)).support

def chairs : Ticket f → ℕ
  | .det _ => 1
  | .emit _ n => n.val + 1

def sit (j : f.Glider) : ℕ := if j ∈ t.invite then t.chairs else 0

def seats (b : Bool × f.Glider) : ℕ := if b.1 then t.sit b.2 else 0

@[simp] theorem D_label : t.label.D = 0 := by cases t <;> rfl

theorem pins_eq (h : Flags f) : t.pins = t.invite.card * t.chairs := by
  cases t with
  | det => simp [pins, invite, chairs]
  | emit i n =>
    rw [pins, chairs, invite, mul_comm]
    congr 1
    simpa [J.Word.len_eq] using
      Finset.sum_congr rfl (fun j hj => congrArg Int.natAbs (h.crew (f.port i) j hj))

private theorem target_eq {i j : f.Target} (h : f.carrier i = f.carrier j)
    (g : f.half i = f.half j) : i = j := by
  rcases i with i|⟨i,s⟩ <;> rcases j with j|⟨j,s⟩ <;> cases h <;> cases g <;> rfl

theorem matches_iff (h : Flags f) {a : Bool} {τ : f.Txn} {p}
    (hm : market f τ p) (ht : t.here p.2.1) :
    t.Matches a τ ↔ (dues f a τ).E = t.label.E := by
  rw [dues, Register.Label.E_zsmul, Register.Label.E_mk]
  rcases τ with d | ⟨x,b⟩
  · change _ ↔ _ • (0 : f.Carrier →₀ ℤ) = _
    rw [eq_comm]
    cases t <;> simp [label, Matches, -Finsupp.single_add]
    omega
  change _ ↔ _ • Finsupp.single (f.carrierAt x) (f.times x : ℤ) = _
  rw [Finsupp.smul_single, smul_eq_mul]
  cases t with
  | det =>
    simp [label, Matches, Press.times, orient]
    split <;> omega
  | emit i n =>
    rw [label, Register.Label.E_note, Matches]
    constructor
    · rintro ⟨rfl,he⟩
      simp [orient, Press.carrierAt, Press.target, Press.times, he]
    · intro he
      have hj := DFunLike.congr_fun he (f.carrier i)
      rw [Finsupp.single_eq_same] at hj
      have hc : f.carrierAt x = f.carrier i := by
        by_contra hne
        rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at hj
        omega
      rw [hc, Finsupp.single_eq_same] at hj

      have et : f.target x = i := target_eq hc (h.aimed hm ht)
      cases a <;> simp [orient, Press.times] at hj
      · omega
      · exact ⟨rfl, Prod.ext et (Fin.ext (by simpa using hj))⟩

theorem tab (h : Flags f) {a τ} (hm : t.Matches a τ) (j : f.Glider) :
    (dues f a τ).G j + t.sit j = t.label.G j := by
  rw [dues, Register.Label.G_zsmul, Register.Label.G_mk]
  cases t with
  | det k =>
    rcases τ with d | ⟨x,b⟩
    · rw [show f.pay.coin (.inl d) = _ from (rfl : _ = (0 : f.Glider →₀ ℤ)), smul_zero]
      simp [sit, chairs, invite, label, Finsupp.single_apply, eq_comm]
    · cases hm
  | emit i n =>
    rcases τ with d | ⟨x,b⟩
    · cases hm
    rcases hm with ⟨rfl,he⟩
    change (orient true • -(f.times x • f.crewAt x)) j + _ = 0
    rw [sit, invite, chairs]
    simp only [orient, ite_true, one_smul, Press.times, Press.crewAt, Press.portAt,
      Press.target, he, Finsupp.neg_apply, Finsupp.smul_apply, nsmul_eq_mul]
    split
    · rw [h.crew _ _ (by assumption)]
      simp
    · rename_i hj
      rw [Finsupp.notMem_support_iff.mp hj]
      simp

def pairs (u : Finset f.Glider) := Finset.univ (α := Bool) ×ˢ u

abbrev Take (f : Gateway) := Bool × f.Glider → ℕ

def taps (u : Finset f.Glider) : Finset (Take f) :=
  (pairs u).piAntidiag t.pins

theorem mem_taps {u} {k : Take f} :
    k ∈ t.taps u ↔ (pairs u).sum k = t.pins ∧ ∀ i, k i ≠ 0 → i ∈ pairs u :=
  Finset.mem_piAntidiag

theorem seats_mem (h : Flags f) {u} (hu : t.invite ⊆ u) : t.seats ∈ t.taps u := by
  rw [mem_taps, t.pins_eq h]
  constructor
  · rw [pairs, Finset.sum_product, Fintype.sum_bool]
    simp [seats, sit, show u ∩ t.invite = t.invite from inf_eq_right.mpr hu]
  · rintro ⟨a,j⟩
    simp [pairs, seats, sit]
    exact fun _ hj _ => hu hj

theorem sits (h : Flags f) {u} (hu : t.invite ⊆ u) {k}
    (hk : k ∈ t.taps u)
    (hi : ∀ j, (k (true,j) : ℤ) - k (false,j) = t.sit j) :
    k = t.seats := by
  obtain ⟨hn,hk⟩ := t.mem_taps.mp hk
  obtain ⟨hm,he⟩ := t.mem_taps.mp (t.seats_mem h hu)
  have hl i : t.seats i ≤ k i := by
    rcases i with ⟨_|_, j⟩ <;> simp [seats]
    specialize hi j
    omega
  funext i
  by_contra hi
  have lt := lt_of_le_of_ne (hl i) (Ne.symm hi)
  exact (hn.trans hm.symm).not_gt
    (Finset.sum_lt_sum (fun j _ => hl j) ⟨i,hk i (by omega),lt⟩)

variable (a : Bool) (τ : f.Txn) (u : Finset f.Glider)

/-- Label of one interference term. -/
def table (k : Take f) : f.register.Label :=
  dues f a τ + ∑ i ∈ pairs u, k i • noteOf i.1 i.2

theorem read_table {k} (hk : k ∈ t.taps u) :
    (table a τ u k).D = 0 ∧
    (table a τ u k).E = (dues f a τ).E ∧
    ∀ j, (table a τ u k).G j =
      (dues f a τ).G j + ((k (true,j) : ℤ) - k (false,j)) := by
  let L : (f.Glider →₀ ℤ) →+ f.register.Label :=
    .mk' (fun w => .mk 0 0 w) fun _ _ => Register.Label.ext (zero_add _).symm (zero_add _).symm rfl
  let wt (i : Bool × f.Glider) : f.Glider →₀ ℤ := k i • .single i.2 (orient i.1)
  have hi (i : Bool × f.Glider) :
      k i • (noteOf i.1 i.2 : f.register.Label) = L (wt i) := (L.map_nsmul ..).symm
  have he : table a τ u k = dues f a τ + L (∑ i ∈ pairs u, wt i) := by
    simp_rw [map_sum, ← hi]
    rfl
  rw [he]
  refine ⟨by simp [-map_sum, L, dues], by simp [-map_sum, L], fun j => ?_⟩
  have hi (b : Bool) :
      ∑ l ∈ u, wt (b,l) j = (k (b,j) : ℤ) * orient b := by
    rw [Finset.sum_eq_single j]
    · simp [wt]
    · intro i _ hij
      simp [wt, hij]
    · intro hj
      have h0 : k (b,j) = 0 := by
        by_contra hne
        exact hj (Finset.mem_product.mp ((t.mem_taps.mp hk).2 _ hne)).2
      simp [wt, h0]
  change (dues f a τ).G j + (∑ i ∈ pairs u, wt i) j = _
  rw [Finsupp.finsetSum_apply, pairs, Finset.sum_product, Fintype.sum_bool, hi, hi]
  simp [orient, sub_eq_add_neg]

theorem table_eq (h : Flags f) {p} (hm : market f τ p) (ht : t.here p.2.1)
    (hu : t.invite ⊆ u) {k} (hk : k ∈ t.taps u) :
    table a τ u k = t.label ↔ t.Matches a τ ∧ k = t.seats := by
  obtain ⟨hD,hE,hG⟩ := t.read_table a τ u hk
  have iff := t.matches_iff (a := a) h hm ht
  constructor
  · intro he
    rw [he] at hE hG
    have hm' := iff.mpr hE.symm
    exact ⟨hm', t.sits h hu hk (fun j =>
      add_left_cancel ((hG j).symm.trans (t.tab h hm' j).symm))⟩
  · rintro ⟨hm',rfl⟩
    refine Register.Label.ext (hD.trans t.D_label.symm) (hE.trans (iff.mp hm')) ?_
    ext j
    rw [hG j, ← t.tab h hm' j]
    simp [seats]

theorem allowed_table (h : f.Won)
    (hw : f.c.m.v 241.31 + t.pins ≤ f.c.wall) {k} (hk : k ∈ t.taps u) :
    f.pay.Allowed f.c.wall (table a τ u k) := by
  have hD := (t.read_table a τ u hk).1
  refine ⟨Register.Label.clear_of_D hD, ?_, ?_⟩
  swap
  · intro i j
    rw [Payee.code_of_D _ hD, (t.read_table a τ u hk).2.1,
      dues, Register.Label.E_zsmul, Register.Label.E_mk]
    rcases τ with d | ⟨x,b⟩
    · simp [Press.pay]
    · rw [show f.pay.coupon (.inr (x,b)) = Finsupp.single (f.carrierAt x) (f.times x : ℤ) from rfl,
        Finsupp.smul_single, Finsupp.single_apply, Finsupp.single_apply]
      split
      · split
        · exact fun _ _ => (by subst i; subst j; rfl)
        · simp
      · simp
  rw [Payee.cost_of_D _ hD]
  refine (Register.Label.size_add_le ..).trans ((Nat.add_le_add ?_ ?_).trans hw)
  · rw [dues, Register.Label.size_zsmul]
    have hb := h.bound τ
    simp [show (orient a).natAbs = 1 by cases a <;> rfl, Register.Label.size]
    omega
  · refine (Register.Label.size_sum_le ..).trans (le_of_eq ?_)
    exact (Finset.sum_congr rfl fun i _ => show Register.Label.size
        (r := f.register) (k i • noteOf i.1 i.2) = k i by
      rw [← natCast_zsmul, Register.Label.size_zsmul]
      simp [noteOf, show (orient i.1).natAbs = 1 by cases i.1 <;> rfl])
      |>.trans (t.mem_taps.mp hk).1

variable (g : Glass f)

/-- The amplitudes in interference. -/
def pour (p : Place) (i : Bool × f.Glider) : KC :=
  KC.I * orient a * g.twist i.1 τ i.2 p

def serve (p : Place) (k : Take f) : KC :=
  ping f a τ p * ∏ i ∈ pairs u, divided (k i) (pour a τ g p i)

theorem serve_seats (p : Place) (hu : t.invite ⊆ u) (hm : t.Matches a τ) :
    serve a τ u g p t.seats = t.xi g.psi a τ p := by
  have he : ∏ i ∈ pairs u, divided (t.seats i) (pour a τ g p i) =
      ∏ j ∈ t.invite, divided t.chairs (pour a τ g p (true,j)) := by
    have hs (x : KC) : divided 0 x = 1 := by simp [divided]
    rw [pairs, Finset.prod_product, Fintype.prod_bool]
    simp only [seats, Bool.false_eq_true, ite_false, ite_true, hs, Finset.prod_const_one, mul_one]
    refine (Finset.prod_subset hu ?_).symm.trans ?_
    · intro j _ hj; rw [sit, ite_eq_right hj, hs]
    · exact Finset.prod_congr rfl fun j hj => by rw [sit, ite_eq_left hj]
  rw [serve, he, xi.eq_def, ite_eq_left hm]
  congr 1
  cases t with
  | det => simp [chairs, invite, divided, pour, Glass.psi]
  | emit i n =>
    have ha : a = true := by
      rcases τ with d | ⟨x,b⟩
      · cases hm
      · exact hm.1
    simp [ha, chairs, invite, divided, pour, orient, Glass.psi]

theorem book_served (h : Flags f) (hh : f.Won) (hw : f.c.m.v 241.31 + t.pins ≤ f.c.wall)
    {p} (hm : market f τ p) (ht : t.here p.2.1) (hu : t.invite ⊆ u) :
    Books f p t.label
      (fun z => ∑ k ∈ t.taps u, gleam f (table a τ u k) z * serve a τ u g p k)
      (t.xi g.psi a τ p) := by
  have he : t.xi g.psi a τ p =
      ∑ k ∈ t.taps u, if table a τ u k = t.label then serve a τ u g p k else 0 := by
    have hs := t.seats_mem h hu
    rw [Finset.sum_eq_single_of_mem _ hs, t.table_eq a τ u h hm ht hu hs]
    · by_cases ht : t.Matches a τ
      · rw [ite_eq_left ⟨ht,rfl⟩, t.serve_seats a τ u g p hu ht]
      · rw [xi.eq_def, ite_eq_right ht, ite_eq_right (mt And.left ht)]
    · intro k hk hne
      rw [t.table_eq a τ u h hm ht hu hk, ite_eq_right (mt And.right hne)]
  rw [he]
  apply Books.sum
  exact fun k hk => Books.one (t.allowed_table a τ u hh hw hk) _

theorem feast (h : Flags f) (hh : f.Won) (hw : f.c.m.v 241.31 + t.pins ≤ f.c.wall)
    {p} (hm : market f τ p) (ht : t.here p.2.1) (hu : t.invite ⊆ u) :
    Books f p t.label
      (fun z => (∏ i, gleam f (.beam (τ,i) (orient a)) z) * divided t.pins
        (∑ j ∈ pairs u, gleam f (noteOf j.1 j.2) z * pour a τ g p j))
      (t.xi g.psi a τ p) := by
  apply (t.book_served a τ u g h hh hw hm ht hu).cong
  intro z hz
  rw [gleam_paid hh, divided_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [table, gleam_add hh, gleam_sum hh, serve, hz, mul_mul_mul_comm,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    rw [gleam_nsmul hh, divided, divided, mul_pow, mul_div_assoc]

end Ticket

/-! ## Twist waves -/

def Glass.chi (g : Glass f) (l : f.Leaf) (z : Cyl) : KC :=
  ∑ᶠ j : Bool × f.Glider, gleam f (noteOf j.1 j.2) z * g.solo j.1 l j.2 z.2.2

/-- Factor used for the twist of a lane. -/
def Glass.ink (g : Glass f) (z : Cyl) (l : f.Leaf) : KC := -KC.I * g.chi l z

/-- Total negative of the transaction twist exponent. -/
def Glass.inkpot (g : Glass f) (a : Bool) (τ : f.Txn) (z : Cyl) : KC :=
  -(orient a • ∑ i, g.ink z (τ,i))

theorem price_gleam (ℓ : f.register.Label) (z : Cyl) :
    Price 0 (gleam f ℓ z) := Price.phase _

namespace Shield
open Ticket

def choir (f : Gateway) (p : Place) : Set f.Glider :=
  {j | f.c.Halo (f.xSlot j.1) p.2.1}

theorem finite_choir (h : f.Won) (p : Place) : (choir f p).Finite :=
  (h.sparse p.1.1 p.2.1 p.2.2 le_rfl).gliders

variable {n : ℕ} {y : Primes f} {g : Glass f} (hs : Shield g n y)
include hs

theorem sings {p l} (hp : active f p) (hl : portico f l p) {b j}
    (hj : g.solo b l j p ≠ 0) : j ∈ choir f p :=
  (hs.live hp hl hj).halo (j := j) (by cases b <;> simp [noteOf, orient])

theorem chi_eq {z : Cyl} {l} (hp : active f z.2.2) (hl : portico f l z.2.2)
    {u : Finset f.Glider} (hu : choir f z.2.2 ⊆ u) :
    g.chi l z =
      ∑ j ∈ pairs u, gleam f (noteOf j.1 j.2) z * g.solo j.1 l j.2 z.2.2 :=
  finsum_eq_sum_of_support_subset _ fun _ hj =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _, hu (hs.sings hp hl (right_ne_zero_of_mul hj))⟩

theorem inkpot {z : Cyl} {τ} (hp : active f z.2.2) (hm : market f τ z.2.2)
    {u : Finset f.Glider} (hu : choir f z.2.2 ⊆ u) (a : Bool) :
    g.inkpot a τ z =
      ∑ j ∈ pairs u, gleam f (noteOf j.1 j.2) z * pour a τ g z.2.2 j := by
  unfold Glass.inkpot Glass.ink
  rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => hs.chi_eq hp (market_portico hm i) hu)]
  rw [Finset.sum_comm, zsmul_eq_mul, ← mul_assoc, ← neg_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pour, Glass.twist, ← Finset.mul_sum]
  ring

theorem ink_marketable (h : f.Won) {z : Cyl} {τ} (hp : active f z.2.2)
    (hm : market f τ z.2.2) :
    Price 0 (∑ i, g.ink z (τ,i)) := by
  have he : g.inkpot true τ z = -(∑ i, g.ink z (τ,i)) := by simp [Glass.inkpot, orient]
  rw [← neg_neg (∑ i, _), ← he,
    hs.inkpot hp hm (finite_choir h _).coe_toFinset.ge]
  apply Price.neg
  apply Price.sum
  intro j _
  rw [pour]
  simpa [orient] using
    (price_gleam (f := f) (noteOf j.1 j.2) z).mul
      (Price.I.mul (hs.twist hp hm j.1 j.2))

/-- Exact coefficient at the ticket. -/
theorem return_xi (t : Ticket f) (h : Flags f) (hh : f.Won)
    (hw : f.c.m.v 241.31 + t.pins ≤ f.c.wall)
    {p τ} (hp : active f p) (hm : market f τ p) (ht : t.here p.2.1) (a : Bool) :
    Books f p t.label
      (fun z => (∏ i, gleam f (.beam (τ,i) (orient a)) z) *
        divided t.pins (g.inkpot a τ z))
      (t.xi g.psi a τ p) := by
  let u := t.invite ∪ (finite_choir hh p).toFinset
  have hu : choir f p ⊆ (u : Set f.Glider) :=
    fun _ hj => Finset.mem_union_right _ ((finite_choir hh p).mem_toFinset.mpr hj)

  apply (t.feast a τ u g h hh hw hm ht Finset.subset_union_left).cong
  rintro z rfl
  rw [hs.inkpot hp hm hu]

end Shield

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
