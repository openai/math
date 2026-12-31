module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Material

/-!
# E packet charges

Discrete bookkeeping for E hard labels (ADS `dann`, F.D3). Free words are
digit vectors on the rays. We quotient by the invoice vectors for the scheduled
transfers. `tap` projects onto those relations with a particular choice of
section (so we can account for further charges paid in other ledgers), and `rect`
maps to canonical representatives. `wire` writes the doubled E label, allowing
recognition of a lane number. This all operates digit by digit, by integer linear
maps; in particular there's no saturation issue.

* Classification: single-ray labels and the optical half-edge labels can be recognized
  unambiguously, including which digits they came from. These recognitions ignore
  the second block. They respect shears.
* Locality: when supported in a single packet chamber, only the invoices right
  there can be involved in equality or reduction to one of the special classes.
  Even globally one has strong sparsity: if a word involving only few rays (up
  through order plus a few) maps to zero, it's a single invoice. Also for projections
  to "hot" (e.g., newly issued) nodes.
* The results respect additive bounds (`Fund`) on the digits.

Facts are provided by class `Wire`. See also `Shape` for packet data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

/-! ## Supports -/

/-- Rays incident to the center of the node: its own legs and a possible
earlier ray to which payments can be carried back. -/
def Node.wing (n : Node m) : Set (Ray m) :=
  {r | r.node = n ∨ ∃ b, n.prev? = some (r,b)}

def Node.tip (n : Node m) (i : Leg n.kind) : Set (Ray m) :=
  {r | r = n.ray i ∨ ∃ b, n.prev? = some (r,b)}

def Slate.In (y : Slate m K) (s : Set (Ray m)) : Prop :=
  ∀ r, y r ≠ 0 → r ∈ s

def Slate.Owned (y : Slate m K) (j : Job m) : Prop :=
  ∀ r, y r ≠ 0 → r.node.job = j

def Tally.Owned (z : Tally m K) (j : Job m) : Prop :=
  ∀ a, z a ≠ 0 → a.node.job = j

def Tally.At (z : Tally m K) (n : Node m) : Prop :=
  ∀ a, z a ≠ 0 → a.node = n

/-- Up-closed, even with respect to other branches dated strictly later in
the same job. -/
def Hotline (s : Set (Node m)) : Prop :=
  ∀ ⦃n n' : Node m⦄, n ∈ s → n'.job = n.job → n.date < n'.date → n' ∈ s

open Classical in
/-- Restrict to a set of nodes, e.g., the fresh issues. -/
def Slate.mint (s : Set (Node m)) : Slate m K →ₗ[K] Slate m K where
  toFun y r := if r.node ∈ s then y r else 0
  map_add' := by intros; funext r; by_cases h : r.node ∈ s <;> simp [h]
  map_smul' := by intros; funext r; by_cases h : r.node ∈ s <;> simp [h]

def Code.mint (s : Set (Node m)) : Code m K →ₗ[K] Code m K :=
  LinearMap.prodMap (Slate.mint s) (Slate.mint s)

/-! ## Funding -/

/-- A budget digit-by-digit. -/
abbrev Fund (m : Menu) := Index m → AddSubgroup K

namespace Fund
variable (F : Fund m)

def Has (x : Chit m K) : Prop := ∀ i, x i ∈ F i

def Backs (y : Slate m K) : Prop := ∀ r, F.Has (y r)

def integral (m : Menu) : Fund m := fun _ => {
  carrier := {x | IntK x}
  zero_mem' := IntK.zero
  add_mem' := IntK.add
  neg_mem' := IntK.neg
}

def fixed (m : Menu) (p : ℝ) : Fund m := fun _ => {
  carrier := {x | IntK x ∧ Price p x}
  zero_mem' := ⟨.zero, .zero⟩
  add_mem' := fun h g => ⟨h.1.add g.1, h.2.add g.2⟩
  neg_mem' := fun h => ⟨h.1.neg, h.2.neg⟩
}

lemma fixed_has {p : ℝ} {x : Chit m K} :
    (fixed m p).Has x ↔ ∀ i, IntK (x i) ∧ Price p (x i) :=
  Iff.rfl

lemma zero : F.Has 0 := fun _ => AddSubgroup.zero_mem _

variable {F} {x y : Chit m K}

lemma Has.add (hx : F.Has x) (hy : F.Has y) : F.Has (x+y) :=
  fun i => (F i).add_mem (hx i) (hy i)

lemma Has.neg (hx : F.Has x) : F.Has (-x) :=
  fun i => (F i).neg_mem (hx i)

lemma Has.sub (hx : F.Has x) (hy : F.Has y) : F.Has (x-y) :=
  fun i => (F i).sub_mem (hx i) (hy i)

lemma Has.cap (hx : F.Has x) (r : Ray m) : F.Has (r.cap x) := by
  intro i
  rw [Ray.cap_at]
  split
  · exact hx i
  · exact (F i).zero_mem

lemma Has.put (hx : F.Has x) (r : Ray m) : F.Backs (r.put x) := by
  intro s; rw [Ray.put_apply]; split; exact hx.cap r; exact F.zero

end Fund

/-! ## Projection and wire -/

/-- Root assignment: read public digits at the marked leg; contemporary
tag digits at their holders. -/
def Ask.reader (a : Ask m) (i : Index m) : Ray m :=
  a.hit ((tagAt a.node.date i).elim dims.mark (fun t => dims.badge t))

/-- Desired properties of an invoice projection. It chooses a unique preimage
on reduced tallies. `band` is localized preservation of funds. -/
structure GoodTap (t : Slate m K →ₗ[K] Tally m K) : Prop where
  reduced (y) : Tally.Reduced (t y)
  split {z : Tally m K} : z.Reduced → t (pay z) = z
  cap (y) : t (fun r => r.cap (y r)) = t y
  image (z) : pay (t (pay z)) = pay z
  band (y) (a : Ask m) (i : Index m) (G : AddSubgroup K) :
    (∀ r : Ray m, r.node.job = a.node.job →
      (r.node = a.node ∨ a.node.date < r.node.date) → y r i ∈ G) →
    t y a i ∈ G

structure MarkedTap (t : Slate m K →ₗ[K] Tally m K) : Prop extends GoodTap t where
  mark (y) (a : Ask m) (ha : a.node.kind = .cut ∨ a.node.kind = .star)
    (later : ∀ r : Ray m, r.node.job = a.node.job → a.node.date < r.node.date → y r = 0)
    (i : Index m) (live : a.node.Live i) :
    t y a i = y (a.reader i) i

/-- Accounting projection. -/
@[no_expose] def tap : Slate m K →ₗ[K] Tally m K := Classical.epsilon MarkedTap

lemma tap_spec (h : ∃ t : Slate m K →ₗ[K] Tally m K, MarkedTap t) :
    MarkedTap (tap (m := m)) :=
  Classical.epsilon_spec h

lemma Ask.carry_smul (a : Ask m) (c : K) (x : Chit m K) :
    a.carry (c • x) = c • a.carry x := by
  unfold carry
  cases a.copy? with
  | none => exact (smul_zero _).symm
  | some s => exact s.put_smul ..

lemma Ask.invoice_smul (a : Ask m) (c : K) (x : Chit m K) :
    a.invoice (c • x) = c • a.invoice x := by
  rw [invoice_eq, carry_smul, invoice_eq, smul_sub, Finset.smul_sum]
  simp only [Ray.put_smul]

lemma pay_smul (c : K) (z : Tally m K) : pay (c • z) = c • pay z := by
  rw [pay_eq, pay_eq, Finset.smul_sum]
  simp only [Pi.smul_apply, Ask.invoice_smul]

/-- Normal form: a slate equivalent modulo invoices. -/
def rect : Slate m K →ₗ[K] Slate m K where
  toFun y := y - pay (tap y)
  map_add' := by intros; simp only [map_add]; abel
  map_smul' := by intros; rw [map_smul, pay_smul, RingHom.id_apply, smul_sub]

lemma rect_eq (y : Slate m K) : rect y = y - pay (tap y) := rfl

/-- E hard label, including second block for lane identification. -/
def wire (k : K) : Slate m K →ₗ[K] Code m K :=
  rect.prod (k • rect)

lemma wire_eq (k : K) (y : Slate m K) : wire k y = (rect y, k • rect y) := rfl

lemma wire_eq_zero {k : K} {y : Slate m K} : wire k y = 0 ↔ rect y = 0 :=
  ⟨fun h => congrArg Prod.fst h, fun h => by rw [wire_eq, h, smul_zero]; rfl⟩

lemma wire_lane {k k' : K} {y y' : Slate m K} (h : wire k y = wire k' y')
    (hne : wire k y ≠ 0) : k = k' := by
  rw [wire_eq, wire_eq, Prod.mk.injEq] at h
  apply sub_eq_zero.mp
  have ht : (k-k') • rect y = 0 := by rw [sub_smul, h.2, h.1, sub_self]
  exact (smul_eq_zero.mp ht).resolve_right (fun e => hne (wire_eq_zero.mpr e))

/-! ## Charges -/

def Tally.cash : Tally m K →ₗ[K] K where
  toFun z := ∑ a : Ask m, z a (a.node.date, .cash)
  map_add' := by intros; exact Finset.sum_add_distrib
  map_smul' := by intros; symm; exact Finset.smul_sum ..

def Tally.cut (t : Target m) : Tally m K →ₗ[K] Chit m K where
  toFun z := ∑ e : Bool, z ((Node.root (.cut t)).ask e)
  map_add' := by intros; exact Finset.sum_add_distrib
  map_smul' := by intros; symm; exact Finset.smul_sum ..

/-- Total cash paid, in digit units. -/
def Slate.cash : Slate m K →ₗ[K] K :=
  Tally.cash.comp tap

/-- Recognized payments to a Cut root, used in the copy charge. -/
def Slate.cut (t : Target m) : Slate m K →ₗ[K] Chit m K :=
  (Tally.cut t).comp tap

open G.Head

namespace Target

abbrev hue (t : Target m) := t.1
abbrev pool (t : Target m) := t.2.1
abbrev vertex (t : Target m) := t.2.2.1

open Classical in
/-- Contribution at a vertex, embedded in its pool. -/
def embed (t : Target m) : K →ₗ[K] Knots m K where
  toFun c := Pi.single t.pool (Label.single t.vertex c)
  map_add' := by
    intro x y
    rw [← Pi.single_add]
    congr 1
    funext i
    simp only [Label.single, Label.ofCounts, Pi.add_apply]
    split <;> split <;> abel
  map_smul' := by
    intro c x
    funext p i
    by_cases h : p = t.pool <;>
      simp [h, Label.single, Label.ofCounts, mul_sub, mul_ite]

/-- Convert a Cut receipt to the G hard and mask charges. -/
def copy (t : Target m) : Chit m K →ₗ[K] Row m K where
  toFun x :=
    ((t.embed (x (0,.knot)), t.embed (x (0,.tick))), ∑ u, x (0,.foil u))
  map_add' := by
    intros
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]; rfl
  map_smul' := by
    intros
    simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum]; rfl

end Target

def Job.copy : Job m → Slate m K →ₗ[K] Score m K
  | .cut t => (LinearMap.single _ _ t.hue).comp (t.copy.comp (Slate.cut t))
  | _ => 0

/-- Total G charge. -/
def Slate.copy : Slate m K →ₗ[K] Score m K :=
  ∑ j : Job m, j.copy

/-! ## Lexical categories -/

/-- Partial invoice on one half; used on a star node. -/
def Ask.half (a : Ask m) : Chit m K →ₗ[K] Slate m K where
  toFun x := ∑ p ∈ dims.half, (a.hit p).put x
  map_add' := by intros; simp only [map_add, Finset.sum_add_distrib]
  map_smul' := by intros; simp only [Ray.put_smul, RingHom.id_apply, Finset.smul_sum]

namespace Code

variable (e : Code m K)

def AtRay (r : Ray m) (x : Chit m K) : Prop :=
  r.Visible x ∧ x ≠ 0 ∧ e.1 = rect (r.put x)

def AtHalf (a : Ask m) (x : Chit m K) : Prop :=
  a.node.kind = .star ∧ a.node.Dated x ∧ x ≠ 0 ∧ e.1 = rect (a.half x)

/-- Whether supported on a single ray. Excludes zero; ignores second block. -/
def Single : Prop := ∃ r x, e.AtRay r x

/-- Whether represented by a half-edge. Excludes zero; ignores second block. -/
def Pole : Prop := ∃ a x, e.AtHalf a x

/-- Ray of a single. -/
def point := Classical.epsilon fun r => ∃ x, e.AtRay r x

/-- Ask of a pole. -/
def flag := Classical.epsilon fun a => ∃ x, e.AtHalf a x

open Classical

/-- Visible digits on a single. Zero elsewhere. -/
def phrase := if e.Single then Classical.epsilon (e.AtRay e.point) else 0

/-- Dated digits on a pole. Zero elsewhere. -/
def color := if e.Pole then Classical.epsilon (e.AtHalf e.flag) else 0

/-- Owning job when available (using only the first block). -/
def job := Classical.epsilon (Slate.Owned e.1)

end Code

/-! ## Tag shears -/

section

/-- Increment on unmasked digits. -/
def Chit.bump (d : Date m) (src : Dot) (v : Tag → K) :
    Chit m K →ₗ[K] Chit m K where
  toFun x i := (tagAt d i).elim 0 fun t => v t * x (d,src)
  map_add' := by intros; funext i; cases h : tagAt d i <;> simp [h, mul_add]
  map_smul' := by intros; funext i; cases h : tagAt d i <;> simp [h, mul_left_comm]

/-- Feed a source public digit into the foil digits. -/
def Chit.shift (d : Date m) (src : Dot) (v : Tag → K) :
    Chit m K →ₗ[K] Chit m K :=
  LinearMap.id + Chit.bump d src v

/-- Chit shift with the increment restricted to visible digits. -/
def Ray.shift (r : Ray m) (d : Date m) (src : Dot) (v : Tag → K) :
    Chit m K →ₗ[K] Chit m K where
  toFun x := x + r.cap (Chit.bump d src v x)
  map_add' := by intros; rw [map_add, map_add]; abel
  map_smul' := by intros; rw [map_smul, Ray.cap_smul, RingHom.id_apply, smul_add]

def Slate.shift (d : Date m) (src : Dot) (h : Job m → Tag → K) :
    Slate m K →ₗ[K] Slate m K where
  toFun y r := r.shift d src (h r.node.job) (y r)
  map_add' := by intros; funext r; simp
  map_smul' := by intros; funext r; simp

/-- Code shift. Defined also on the *whole* ambient space. The increment
in each block is rectified. -/
def Code.shift (d : Date m) (src : Dot) (h : Job m → Tag → K) :
    Code m K →ₗ[K] Code m K :=
  let t := LinearMap.id + rect.comp (Slate.shift d src h - LinearMap.id)
  LinearMap.prodMap t t

variable (d : Date m) (src : Dot) (v : Tag → K) (h : Job m → Tag → K)

lemma Chit.shift_apply (x : Chit m K) (i) :
    Chit.shift d src v x i =
      x i + (tagAt d i).elim 0 (fun t => v t * x (d,src)) := rfl

lemma Slate.shift_apply (y : Slate m K) (r : Ray m) :
    Slate.shift d src h y r = r.shift d src (h r.node.job) (y r) := rfl

lemma Code.shift_apply (e : Code m K) :
    Code.shift d src h e =
      (e.1 + rect (Slate.shift d src h e.1 - e.1),
       e.2 + rect (Slate.shift d src h e.2 - e.2)) := rfl
end

/-! ## Facts -/

namespace Wiring

variable (m)

/-- Properties of the projection. -/
structure Basic : Prop where
  tap_ok : MarkedTap (tap (m := m))
  rect_pay (z : Tally m K) : rect (pay z) = 0
  rect_invoice (a : Ask m) (x : Chit m K) : rect (a.invoice x) = 0
  tap_rect (y : Slate m K) : tap (rect y) = 0
  rect_rect (y : Slate m K) : rect (rect y) = rect y
  pay_tap {y : Slate m K} : rect y = 0 → pay (tap y) = y
  tap_invoice (a : Ask m) (x : Chit m K) : (tap (a.invoice x)).At a.node
  cash_invoice (a : Ask m) (x : Chit m K) :
    Slate.cash (a.invoice x) = x (a.node.date,.cash)
  cut_invoice (t : Target m) (a : Ask m) (x : Chit m K) :
    Slate.cut t (a.invoice x) =
      if a.node = .root (.cut t) then a.node.dateCap x else 0
  visible_rect {y : Slate m K} : y.Visible → Slate.Visible (rect y)

  owned_tap {y : Slate m K} {j} : y.Owned j → (tap y).Owned j
  owned_rect {y : Slate m K} {j} : y.Owned j → (rect y).Owned j
  copy_owned {y : Slate m K} {j} : y.Owned j → Slate.copy y = j.copy y
  funded_tap {F : Fund m} {y} : F.Backs y → ∀ a, F.Has (tap y a)
  funded_rect {F : Fund m} {y} : F.Backs y → F.Backs (rect y)
  funded_cut {F : Fund m} {y} : F.Backs y → ∀ t, F.Has (Slate.cut t y)

  /-- At a root of one of the first two kinds, the difference between raw
  and rectified leg entries is just the payment read at the edge (cf.
  `MarkedTap.mark`), provided the job has no active descendants. -/
  rect_root {y : Slate m K} (a : Ask m)
    (kind : a.node.kind = .cut ∨ a.node.kind = .star)
    (later : ∀ r : Ray m, r.node.job = a.node.job → a.node.date < r.node.date → y r = 0)
    (p : Part) :
    rect y (a.hit p) = y (a.hit p) - (a.hit p).cap (tap y a)

/-- Coordinates of an invoice, and support properties. -/
structure Billing : Prop where
  invoice_leg (a : Ask m) (x : Chit m K) (v : Leg a.node.kind) :
    a.invoice x (a.node.ray v) =
      if dims.On a.edge v then (a.node.ray v).cap x else 0
  invoice_hit (a : Ask m) (x : Chit m K) (p) :
    a.invoice x (a.hit p) = (a.hit p).cap x
  invoice_far (a : Ask m) (x : Chit m K) (r : Ray m) (ne : r.node ≠ a.node) :
    a.invoice x r = if a.copy? = some r then -r.cap x else 0
  invoice_in (a : Ask m) (x : Chit m K) : (a.invoice x).In a.node.wing
  pay_in {z : Tally m K} {n} : z.At n → (pay z).In n.wing
  invoice_not_small {a : Ask m} {x : Chit m K} (dated : a.node.Dated x) (nz : x ≠ 0) :
    dims.order - dims.base ≤
      ({p | a.invoice x (a.hit p) ≠ 0} : Finset Part).card

  invoice_unique {a b : Ask m} {x y : Chit m K} (dx : a.node.Dated x) (dy : b.node.Dated y)
    (nz : x ≠ 0) (eq : a.invoice x = b.invoice y) :
    a = b ∧ x = y

  visible_half (a : Ask m) (x : Chit m K) : (a.half x).Visible
  half_hit (a : Ask m) (x : Chit m K) (p) :
    a.half x (a.hit p) = if p ∈ dims.half then (a.hit p).cap x else 0
  half_in (a : Ask m) (x : Chit m K) :
    (a.half x).In {r | r.node = a.node}

/-- Unambiguous recognition. -/
structure Recognition : Prop where
  single {e : Code m K} : e.Single → e.AtRay e.point e.phrase
  pole {e : Code m K} : e.Pole → e.AtHalf e.flag e.color
  unique_ray {e : Code m K} {r x} : e.AtRay r x → e.point = r ∧ e.phrase = x
  unique_half {e : Code m K} {a x} : e.AtHalf a x → e.flag = a ∧ e.color = x
  exclusive {e : Code m K} : e.Single → ¬e.Pole
  single_ne {e : Code m K} : e.Single → e.1 ≠ 0
  pole_ne {e : Code m K} : e.Pole → e.1 ≠ 0

  job_eq {e : Code m K} {j} : e.1.Owned j → e.1 ≠ 0 → e.job = j
  single_job {e : Code m K} : e.Single → e.job = e.point.node.job
  pole_job {e : Code m K} : e.Pole → e.job = e.flag.node.job

  funded_phrase {e : Code m K} {F : Fund m} : F.Backs e.1 → F.Has e.phrase
  funded_color {e : Code m K} {F : Fund m} : F.Backs e.1 → F.Has e.color

  job_neg (e : Code m K) : (-e : Code m K).job = e.job
  single_neg (e : Code m K) : (-e : Code m K).Single ↔ e.Single
  pole_neg (e : Code m K) : (-e : Code m K).Pole ↔ e.Pole
  point_neg (e : Code m K) : (-e : Code m K).point = e.point
  flag_neg (e : Code m K) : (-e : Code m K).flag = e.flag
  phrase_neg (e : Code m K) : (-e : Code m K).phrase = -e.phrase
  color_neg (e : Code m K) : (-e : Code m K).color = -e.color

/-- Classification local to a wing, or in a crossing of two rays. Also,
reduction lemmas for a wing in terms of the row and half-row tests. -/
structure Locality : Prop where
  wing_zero {y : Slate m K} {n : Node m} (hy : y.In n.wing) (h0 : rect y = 0) :
    (tap y).At n
  wing_single {y : Slate m K} {n : Node m} (hy : y.In n.wing)
    {e : Code m K} (he : e.1 = rect y) (h : e.Single) :
    e.point ∈ n.wing
  wing_pole {y : Slate m K} {n : Node m} (hy : y.In n.wing)
    {e : Code m K} (he : e.1 = rect y) (h : e.Pole) :
    e.flag.node = n

  cross_zero {y : Slate m K} {r s} (hy : y.In {r,s}) (h : rect y = 0) :
    y = 0
  cross_single {y : Slate m K} {r s} (hy : y.In {r,s})
    {e : Code m K} (he : e.1 = rect y) (h : e.Single) :
    e.point ∈ ({r,s} : Set (Ray m)) ∧ y = e.point.put e.phrase
  cross_not_pole {y : Slate m K} {r s} (hy : y.In {r,s})
    {e : Code m K} (he : e.1 = rect y) :
    ¬ e.Pole

  wing_copy {y z : Slate m K} {n : Node m} (hy : y.In n.wing) (hz : z.In n.wing)
    (eq : rect y = rect z) (hn : n.kind ≠ .cut) :
    Slate.copy y = Slate.copy z

  /-- If each digit at a node is a row combination away from a given leg,
  reduce to just that leg and a possible older ray. -/
  thin_wing {y : Slate m K} {n : Node m} {F : Fund m}
    (hy : y.In n.wing) (hv : y.Visible) (hf : F.Backs y) (v : Leg n.kind)
    (row : ∀ j, ∃ z : Edge n.kind → K,
      ∀ i ∈ ({v}ᶜ : Set (Leg n.kind)), (n.ray i).Sees j → y (n.ray i) j = dims.load z i) :
    ∃ y' : Slate m K, y'.In (n.tip v) ∧ y'.Visible ∧ F.Backs y' ∧ rect y' = rect y

  hem_wing {y : Slate m K} {n : Node m} (hy : y.In n.wing) (hv : y.Visible)
    {e : Code m K} (he : e.1 = rect y) (hn : n.kind = .star)
    (hem : ∀ j, ∃ (z : Edge n.kind → K) (c : K),
      ∀ i, (n.ray i).Sees j →
        y (n.ray i) j = dims.load z i + if n.kind = .star ∧ dims.part i ∈ dims.half then c else 0) :
    e.Pole ∨ e.1 = 0

/-- Sparsity statements, including on the fresh part of a wire. -/
structure Sparse : Prop where
  /-- Local version: count support on own legs of the node. -/
  wing_invoice {y : Slate m K} {n : Node m} (hy : y.In n.wing) (h0 : rect y = 0)
    (size : ({v | y (n.ray v) ≠ 0} : Finset (Leg n.kind)).card ≤ dims.order + 3) :
    ∃ (a : Ask m) (x : Chit m K),
      a.node = n ∧ n.Dated x ∧ y = a.invoice x ∧
      ∀ F : Fund m, F.Backs y → F.Has x

  mint_off {s : Set (Node m)} (hs : Hotline s) {y : Slate m K}
    (hy : Slate.mint s y = 0) :
    Slate.mint s (rect y) = 0

  /-- Global sparsity at the hot nodes. -/
  mint_invoice {s : Set (Node m)} (hs : Hotline s) {y : Slate m K}
    (h0 : Slate.mint s (rect y) = 0) (ne : Slate.mint s y ≠ 0)
    (size : ({r | Slate.mint s y r ≠ 0} : Finset (Ray m)).card ≤ dims.order + 3) :
    ∃ (a : Ask m) (x : Chit m K),
      a.node ∈ s ∧ a.node.Dated x ∧ Slate.mint s y = Slate.mint s (a.invoice x) ∧
      ∀ F : Fund m, F.Backs (Slate.mint s y) → F.Has x

  mint_ne {s : Set (Node m)} (hs : Hotline s) {r : Ray m} {x : Chit m K} (hr : r.node ∈ s)
    (hx : r.Visible x) (hn : x ≠ 0) :
    Slate.mint s (rect (r.put x)) ≠ 0

  mint_single {s : Set (Node m)} (hs : Hotline s) {r r' : Ray m} {x x' : Chit m K} {k k' : K}
    (hr : r.node ∈ s) (hx : r.Visible x) (hn : x ≠ 0) (hx' : r'.Visible x')
    (eq : Code.mint s (wire k (r.put x)) = Code.mint s (wire k' (r'.put x'))) :
    r = r' ∧ x = x' ∧ k = k'

  /-- Full mixed resonance: nonzero head leg from each part. Lanes could
  nominally be different but are forced to coincide. -/
  mixed {s : Set (Node m)} (hs : Hotline s)
    (r : Part → Ray m) (x : Part → Chit m K) (k : Part → K)
    (part : ∀ p, (r p).part = p)
    (hot : ∀ p, (r p).node ∈ s)
    (vx : ∀ p, (r p).Visible (x p))
    (head : ∀ p, x p ((r p).node.date,.head) ≠ 0)
    (eq : Code.mint s (∑ p, wire (k p) ((r p).put (x p))) = 0) :
    (∀ p q, k p = k q) ∧
    ∃ (a : Ask m) (z : Chit m K), a.node ∈ s ∧ a.node.Dated z ∧
      (∀ p, r p = a.hit p ∧ x p = (r p).cap z) ∧
      Slate.mint s (a.carry z) = 0


  /-- Proper piece in a packet, not requiring coherent digits at the parts.
  A single means one input, or a coherent missing-leg transaction. A pole
  requires the optical kind and one of the two halves. -/
  piece (n : Node m) (s : Finset Part) (r : Part → Ray m) (x : Part → Chit m K)
    (ne : s.Nonempty) (proper : sᶜ.Nonempty)
    (node : ∀ p ∈ s, (r p).node = n)
    (part : ∀ p ∈ s, (r p).part = p)
    (vx : ∀ p ∈ s, (r p).Visible (x p))
    (head : ∀ p ∈ s, x p (n.date,.head) ≠ 0)
    {e : Code m K} (he : e.1 = rect (∑ p ∈ s, (r p).put (x p))) :
    e.1 ≠ 0 ∧
    (e.Single → s.card = 1 ∨
      ∃ (a : Ask m) (z : Chit m K) (q : Part),
        sᶜ = {q} ∧ a.node = n ∧ n.Dated z ∧ a.carry z = 0 ∧
        (∀ p ∈ s, r p = a.hit p ∧ x p = (r p).cap z) ∧
        e.point = a.hit q ∧ e.phrase = -(a.hit q).cap z) ∧
    (e.Pole → n.kind = .star ∧ (s = dims.half ∨ s = dims.halfᶜ))

  /-- Variant for coherent transactions. -/
  piece_edge (a : Ask m) (x : Chit m K)
    (vx : a.node.Dated x) (head : x (a.node.date,.head) ≠ 0)
    (s : Finset Part) (ne : s.Nonempty) (proper : sᶜ.Nonempty)
    {e : Code m K} (he : e.1 = rect (∑ p ∈ s, (a.hit p).put x)) :
    e.1 ≠ 0 ∧
    (e.Single ↔ s.card = 1 ∨ (sᶜ.card = 1 ∧ a.carry x = 0)) ∧
    (e.Pole ↔ a.node.kind = .star ∧ (s = dims.half ∨ s = dims.halfᶜ))

/-- Shift with public source. -/
structure Shift {m : Menu} (d : Date m) (src : Dot) : Prop where
  cap (v : Tag → K) (r : Ray m) (x : Chit m K) :
    r.cap (Chit.shift d src v x) = r.shift d src v (r.cap x)
  dated (v) {n : Node m} {x} :
    n.Dated x → n.Dated (Chit.shift d src v x)
  ray_visible (v) {r : Ray m} {x} :
    r.Visible x → r.Visible (r.shift d src v x)
  slate_visible (h) {y : Slate m K} :
    y.Visible → (Slate.shift d src h y).Visible

  chit_zero (x : Chit m K) : Chit.shift d src 0 x = x
  chit_add (h h') (x : Chit m K) :
    Chit.shift d src (h + h') x = Chit.shift d src h (Chit.shift d src h' x)
  ray_zero (r : Ray m) (x : Chit m K) : r.shift d src 0 x = x
  ray_add (r : Ray m) (h h') (x : Chit m K) :
    r.shift d src (h + h') x = r.shift d src h (r.shift d src h' x)
  slate_zero (x : Slate m K) : Slate.shift d src 0 x = x
  slate_add (h h') (x : Slate m K) :
    Slate.shift d src (h + h') x = Slate.shift d src h (Slate.shift d src h' x)
  code_zero (x : Code m K) : Code.shift d src 0 x = x
  code_add (h h') (x : Code m K) :
    Code.shift d src (h + h') x = Code.shift d src h (Code.shift d src h' x)

  put (h) (r : Ray m) (x) :
    Slate.shift d src h (r.put x) =
      r.put (r.shift d src (h r.node.job) x)
  invoice (h) (a : Ask m) (x) :
    Slate.shift d src h (a.invoice x) =
      a.invoice (Chit.shift d src (h a.node.job) x)
  half (h) (a : Ask m) (x) :
    Slate.shift d src h (a.half x) =
      a.half (Chit.shift d src (h a.node.job) x)
  cash (h) (y : Slate m K) :
    Slate.cash (Slate.shift d src h y) = Slate.cash y

  tap_root (h) {y : Slate m K} (a : Ask m)
    (kind : a.node.kind = .cut ∨ a.node.kind = .star)
    (later : ∀ r : Ray m, r.node.job = a.node.job → a.node.date < r.node.date → y r = 0)
    (date : a.node.date = d) (t : Tag) :
    tap (Slate.shift d src h y) a (d,.foil t) =
      tap y a (d,.foil t) + h a.node.job t *
        (tap y a (d,src) + rect y (a.hit (dims.badge t)) (d,src))

  through (h k) (y : Slate m K) :
    Code.shift d src h (wire k y) = wire k (Slate.shift d src h y)
  single (h) (e : Code m K) :
    (Code.shift d src h e).Single ↔ e.Single
  pole (h) (e : Code m K) :
    (Code.shift d src h e).Pole ↔ e.Pole
  job (h) (e : Code m K) :
    (Code.shift d src h e).job = e.job
  point (h) (e : Code m K) :
    (Code.shift d src h e).point = e.point
  flag (h) (e : Code m K) :
    (Code.shift d src h e).flag = e.flag
  phrase (h) (e : Code m K) :
    (Code.shift d src h e).phrase = e.point.shift d src (h e.point.node.job) e.phrase
  color (h) (e : Code m K) :
    (Code.shift d src h e).color = Chit.shift d src (h e.flag.node.job) e.color

/-- Integrality and lifting. Cf. generic `LiftsOn.linear` for
linear operations. -/
structure Discrete : Prop where
  int_chit (x : Chit m K) :
    CartInt x ↔ ∀ i, IntK (x i)
  int_slate (y : Slate m K) :
    CartInt y ↔ ∀ r i, IntK (y r i)
  int_pack [E.Size] [Socket] (e : Code m K) :
    CartInt (Code.pack e) ↔ CartInt e

  int_tap {y : Slate m K} : CartInt y → CartInt (tap y)
  int_rect {y : Slate m K} : CartInt y → CartInt (rect y)
  int_wire {y : Slate m K} {k} : IntK k → CartInt y → CartInt (wire k y)
  int_phrase {e : Code m K} : CartInt e → CartInt e.phrase
  int_color {e : Code m K} : CartInt e → CartInt e.color
  int_ray_shift (r : Ray m) (d : Date m) (src : Dot) {v : Tag → K} {x : Chit m K} :
    (∀ t, IntK (v t)) → CartInt x → CartInt (r.shift d src v x)
  int_shift (d : Date m) (src : Dot) {h : Job m → Tag → K} {e : Code m K} :
    (∀ j t, IntK (h j t)) → CartInt e → CartInt (Code.shift d src h e)
  int_cash {y : Slate m K} : CartInt y → IntK (Slate.cash y)
  int_cut (t : Target m) {y : Slate m K} : CartInt y → CartInt (Slate.cut t y)
  int_copy {y : Slate m K} : CartInt y → CartInt (Slate.copy y)

  lifts_wire : Lifts fun (k : K) (y : Slate m K) => wire k y
  lifts_single : LiftsOn Code.Single {e : Code m K | CartInt e}
  lifts_pole : LiftsOn Code.Pole {e : Code m K | CartInt e}
  lifts_point : LiftsOn Code.point {e : Code m K | CartInt e}
  lifts_phrase : LiftsOn Code.phrase {e : Code m K | CartInt e}
  lifts_flag : LiftsOn Code.flag {e : Code m K | CartInt e}
  lifts_color : LiftsOn Code.color {e : Code m K | CartInt e}
  lifts_job : LiftsOn Code.job {e : Code m K | CartInt e}

  lifts_chit_shift : Lifts fun d src v (x : Chit m K) => Chit.shift d src v x
  lifts_ray_shift : Lifts fun (r : Ray m) d src v x => r.shift d src v x
  lifts_slate_shift : Lifts fun d src h (y : Slate m K) => Slate.shift d src h y
  lifts_shift : Lifts fun d src h (e : Code m K) => Code.shift d src h e

end Wiring

structure Wiring (m : Menu) : Prop extends
    Wiring.Basic m, Wiring.Billing m, Wiring.Recognition m, Wiring.Locality m,
    Wiring.Sparse m, Wiring.Discrete m where
  shift (d : Date m) {src : Dot} : src = .head ∨ src = .knot → Wiring.Shift d src

/-- Results on packet wiring. Use `Wire.law.<fact>`. -/
class Wire [Request] [Design] [Forecast] : Prop where
  law [Zoom] {m : Menu} : Wiring m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
