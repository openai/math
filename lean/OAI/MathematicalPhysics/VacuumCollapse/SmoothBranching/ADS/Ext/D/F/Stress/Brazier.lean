module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.StressTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.StressMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Charge

/-!
# Charged convolution with twists

The algebra of nonlinear forcing for transactional returns, pointwise.
The `Brazier` is the nonlinear record at a point; the charge twist
through all powers of a glider token suppresses the cumulative loss
that would otherwise affect terms with high glider multiplicity.
We single out two parts: `low`, where the twist passes through for
free; and `many`, requiring two nonzero charge inputs. On a proper
subtransaction we give an exact focusing formula for the latter,
changing the twist in a controlled way.

## Conventions

* The jets `raw q` are **positive-degree parts** of the metric jets
  with D charge `q`; thus always zero at degree zero.
* Fixed arity cutoff. This makes shifting easier since all arities
  iterate through the same degree system, and the cutoff can always be
  increased past the total degree.
* `x` is the coefficient used in the exponential, **including**
  `−i`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Bare Finset

/-! ## Helpers for splits and shifts -/

variable {σ : Type} [Finite σ]

section Splits
variable {d : MI σ} {n : ℕ} {u : Fin n → MI σ}

theorem split_le (h : u ∈ splits d n) (i) : u i ≤ d := by
  rw [← (mem_splits.mp h).1]
  exact single_le_sum (fun _ _ => bot_le) (mem_univ i)

theorem split_size (h : u ∈ splits d n) : n ≤ d.size := by
  let size : MI σ →+ ℕ := ⟨⟨_,MI.size_zero⟩,MI.size_add⟩
  rw [← (mem_splits.mp h).1]
  change n ≤ size _
  rw [map_sum]
  calc
    _ = ∑ _i : Fin n, 1 := by simp
    _ ≤ _ := sum_le_sum (fun i _ => by
      have e := MI.size_lt_size (bot_lt_iff_ne_bot.mpr ((mem_splits.mp h).2 i))
      rw [show (⊥ : MI σ) = 0 from rfl, MI.size_zero] at e
      exact e)

theorem split_lt (h : u ∈ splits d n) (hn : 2 ≤ n) (i) : u i < d := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hn)
  obtain ⟨j, ne⟩ := exists_ne i
  obtain ⟨rfl, hp⟩ := mem_splits.mp h
  rw [← add_sum_erase _ _ (mem_univ i)]
  apply lt_add_of_pos_right
  refine (show 0 < u j from bot_lt_iff_ne_bot.mpr (hp j)).trans_le ?_
  exact single_le_sum (fun _ _ => bot_le) (mem_erase.mpr ⟨ne,mem_univ j⟩)

theorem split_empty (hn : d.size < n) : splits d n = ∅ :=
  eq_empty_of_forall_notMem fun _ h => hn.not_ge (split_size h)

/-- Increase an arity cutoff. -/
theorem split_more {M : Type*} [AddCommMonoid M] (f : ∀ n, (Fin n → MI σ) → M)
    {N : ℕ} (h : d.size ≤ N) :
    ∑ n ∈ Icc 2 d.size, ∑ u ∈ splits d n, f n u = ∑ n ∈ Icc 2 N, ∑ u ∈ splits d n, f n u :=
  sum_subset (Icc_subset_Icc_right h) fun n hn hn' => by
    have e : d.size < n :=
      lt_of_not_ge fun le => hn' (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,le⟩)
    rw [split_empty e, sum_empty]

end Splits

/-- One may lower the pin multiplicity. -/
def Under (pin : σ) (c d : MI σ) : Prop := ∃ n : ℕ, d = c + n • MI.basis pin

namespace Under
omit [Finite σ]
variable {pin : σ} {d c b : MI σ}

theorem refl : Under pin d d := ⟨0, by rw [zero_smul, add_zero]⟩

theorem le (h : Under pin c d) : c ≤ d := by
  obtain ⟨_,rfl⟩ := h
  exact le_self_add

theorem trans (h : Under pin b c) (h' : Under pin c d) : Under pin b d := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := h'
  exact ⟨m+n, by rw [add_smul, add_assoc]⟩

theorem sub {j : ℕ} (hj : j ∈ range (d pin + 1)) :
    Under pin (d - j • MI.basis pin) d :=
  ⟨j, Eq.symm (tsub_add_cancel_of_le (by
    intro a
    by_cases h : a = pin
    · simpa [h] using Nat.le_of_lt_succ (mem_range.mp hj)
    · simp [MI.basis_ne h]))⟩

theorem legs [Zoom] {r : Register} (h : Under pin c d) (e : Pattern r pin) : e.legs c = e.legs d := by
  obtain ⟨n,rfl⟩ := h
  ext i; simp [MI.basis_ne (e.other i)]

end Under

variable [Zoom]

theorem price_divided {x : KC} (hx : Price 0 x) (n) : Price 0 (divided n x) := by
  simpa [divided, div_eq_mul_inv] using
    (hx.pow n).mul (Price.complex (n.factorial : ℂ)⁻¹)

section Shift
omit [Finite σ]
variable {E T : Type} [AddCommGroup E] [Module KC E] [AddCommGroup T] [Module KC T]
variable (pin : σ) (x : KC) (f : MI σ → E) (d : MI σ)

@[simp] theorem divided_zero : divided 0 x = 1 := by simp [divided]

theorem shift_sum {ι : Type*} (s : Finset ι) (F : ι → MI σ → E) :
    shift pin x (fun c => ∑ i ∈ s, F i c) d = ∑ i ∈ s, shift pin x (F i) d := by
  simp only [shift, smul_sum]; rw [sum_comm]

theorem shift_plus (g : MI σ → E) :
    shift pin x (fun c => f c + g c) d = shift pin x f d + shift pin x g d := by
  simp only [shift, smul_add, sum_add_distrib]

theorem shift_row {ι : Type*} (s : Finset ι) (F : MI σ → ι → E) :
    shift pin x (fun c => ∑ i ∈ s, F c i) d = ∑ i ∈ s, shift pin x (fun c => F c i) d :=
  shift_sum ..

theorem map_shift (L : E →ₗ[KC] T) :
    L (shift pin x f d) = shift pin x (fun c => L (f c)) d := by
  simp only [shift,map_sum,map_smul]

@[simp] theorem shift_zero : shift pin 0 f d = f d := by
  rw [shift,sum_eq_single_of_mem 0 (by simp)]
  · rw [divided_zero, one_smul, zero_smul, tsub_zero]
  · intro j _ hj
    rw [divided, zero_pow hj, zero_div, zero_smul]

variable {pin x f d}

theorem shift_base (h : d pin = 0) : shift pin x f d = f d := by simp [shift, h]

@[simp] theorem shift_init : shift pin x f 0 = f 0 := shift_base rfl

theorem shift_congr {g : MI σ → E} (h : ∀ c, Under pin c d → f c = g c) :
    shift pin x f d = shift pin x g d :=
  sum_congr rfl fun _ hj => by rw [h _ (Under.sub hj)]

theorem shift_nil (h : ∀ c, Under pin c d → f c = 0) : shift pin x f d = 0 :=
  sum_eq_zero fun _ hj => by rw [h _ (Under.sub hj), smul_zero]

/-- Concentration at the bottom. -/
theorem shift_tip (h : ∀ c, Under pin c d → c pin ≠ 0 → f c = 0) :
    shift pin x f d = divided (d pin) x • f (d - d pin • MI.basis pin) := by
  refine sum_eq_single_of_mem _ (by simp) fun j hj ne => ?_
  rw [h _ (Under.sub hj), smul_zero]
  have lt : j < d pin := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj)) ne
  simpa using Nat.sub_pos_of_lt lt |>.ne'

variable [Prices E] [PriceGroup E] [PriceSMul KC E] {p : ℝ}

theorem price_shift (hx : Price 0 x) (hf : ∀ c, Under pin c d → Price p (f c)) :
    Price p (shift pin x f d) :=
  Price.sum (fun j hj => by simpa using (price_divided hx j).smul (hf _ (Under.sub hj)))

theorem price_shift_sub (hx : Price 0 x) {g : MI σ → E}
    (hf : ∀ c, Under pin c d → Price p (f c - g c)) :
    Price p (shift pin x f d - shift pin x g d) := by
  simpa only [shift,smul_sub,sum_sub_distrib] using price_shift hx (f := fun c => f c - g c) hf

end Shift

/-! ## Tuple choices -/

/-- At least two non-soft charges. -/
def Many {ι Q : Type} [Zero Q] (q : ι → Q) : Prop := ∃ i j, i ≠ j ∧ q i ≠ 0 ∧ q j ≠ 0

section
omit [Zoom]
variable {ι Q : Type} [Fintype ι] [AddCommGroup Q] {q : ι → Q} {w : Q}

theorem not_many_zero (h : ¬Many q) (he : ∑ i, q i = 0) (i : ι) : q i = 0 := by
  by_contra hi
  apply hi
  rwa [sum_eq_single_of_mem i (mem_univ i) (fun j _ ne =>
    by_contra fun hj => h ⟨_, _, ne, hj, hi⟩)] at he

theorem not_many_one (h : ¬Many q) (he : ∑ i, q i = w) (hw : w ≠ 0) :
    ∃ i, q i = w ∧ ∀ j, j ≠ i → q j = 0 := by
  subst w
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hw
  have g j (ne : j ≠ i) : q j = 0 := by_contra fun hj => h ⟨_, _, ne, hj, hi⟩
  exact ⟨i, (sum_eq_single_of_mem i (mem_univ i) (fun _ _ => g _)).symm, g⟩

theorem sum_not_many {A : Type} [AddCommMonoid A] (f : Q → A) (hf : f 0 = 0)
    (h : ¬Many q) (he : ∑ i, q i = w) : ∑ i, f (q i) = f w := by
  by_cases hw : w = 0
  · rw [hw]
    simp [not_many_zero h (he.trans hw), hf]
  · obtain ⟨i, hi, h'⟩ := not_many_one h he hw
    rw [sum_eq_single_of_mem i (mem_univ i),hi]
    exact fun _ _ ne => by rw [h' _ ne, hf]

end

/-! ## Charged record -/

structure Brazier (r : Register) {σ : Type} (pin : σ) where
  Λ : KC
  vol : KC
  g : Jet
  stop : ℕ
  table : Finset (Charge r)
  x : r.Leaf → KC
  raw : Charge r → MI σ → Jet

namespace Brazier
open J
variable {r : Register} {pin : σ} (b : Brazier r pin)

/-- Vertex of the record. -/
def V {n : ℕ} (a : Fin n → Jet) : KM := vertex b.Λ b.vol b.g a

def twist (q : Charge r) : KC := Word.dot (look q) b.x

/-- Shift by a freely specified exponent. -/
def rotate (x : KC) (q : Charge r) : MI σ → Jet := shift pin x (b.raw q)

/-- Twist the charge's jet. -/
def fuel (q : Charge r) : MI σ → Jet := b.rotate (b.twist q) q

/-- Arity cutoff range. -/
def range : Finset ℕ := Icc 2 b.stop

open scoped Classical in
def tuples (w : Charge r) (n : ℕ) : Finset (Fin n → Charge r) :=
  (Fintype.piFinset fun _ => b.table).filter fun q => ∑ i, q i = w

open scoped Classical in
def big (w : Charge r) (n : ℕ) := (b.tuples w n).filter Many

open scoped Classical in
def small (w : Charge r) (n : ℕ) := (b.tuples w n).filter fun q => ¬Many q

/-- Twisted contribution at a tuple. -/
def block (w : Charge r) {n : ℕ} (q : Fin n → Charge r) : MI σ → KM :=
  shift pin (b.twist w) (forge b.V (fun i => b.raw (q i)))

def lowN (w : Charge r) (n : ℕ) (d : MI σ) : KM := ∑ q ∈ b.small w n, b.block w q d

def manyN (w : Charge r) (n : ℕ) (d : MI σ) : KM := ∑ q ∈ b.big w n, b.block w q d

def low (w : Charge r) (d : MI σ) : KM := ∑ n ∈ b.range, b.lowN w n d

def many (w : Charge r) (d : MI σ) : KM := ∑ n ∈ b.range, b.manyN w n d

/-- Untwisted charge. -/
def fire (w : Charge r) (d : MI σ) : KM :=
  ∑ n ∈ b.range, ∑ q ∈ b.tuples w n, forge b.V (fun i => b.raw (q i)) d

theorem shift_fire (w : Charge r) (d : MI σ) :
    shift pin (b.twist w) (b.fire w) d = b.many w d + b.low w d := by
  classical
  unfold fire
  simp only [low, many, lowN, manyN, small, big, block, shift_row]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (sum_filter_add_sum_filter_not ..).symm

/-- Invariants. Support in the table to be used through a cap. -/
structure Warm : Prop where
  metric : EE.IsMetric b.g.1
  two : 2 ≤ b.stop
  origin : (0 : Charge r) ∈ b.table
  nil (q) : b.raw q 0 = 0
  fee {n w} {q : Fin n → Charge r} : q ∈ b.tuples w n →
    Price 0 (b.twist w - ∑ i, b.twist (q i))

def Stock (d : MI σ) : Prop :=
  ∀ c, c ≤ d → ∀ q, q ∉ b.table → b.raw q c = 0

section
omit [Finite σ]

@[simp] theorem twist_zero : b.twist 0 = 0 := by simp [twist]

@[simp] theorem twist_neg (q : Charge r) : b.twist (-q) = -b.twist q := by simp [twist]

@[simp] theorem fuel_zero (d : MI σ) : b.fuel 0 d = b.raw 0 d := by simp [fuel,rotate]

variable {b} {w : Charge r} {n : ℕ} {q : Fin n → Charge r}

@[simp] theorem mem_tuples :
    q ∈ b.tuples w n ↔ (∀ i, q i ∈ b.table) ∧ ∑ i, q i = w := by simp [tuples]

theorem mem_big : q ∈ b.big w n ↔ q ∈ b.tuples w n ∧ Many q := by
  classical
  exact mem_filter

theorem mem_small : q ∈ b.small w n ↔ q ∈ b.tuples w n ∧ ¬ Many q := by
  classical
  exact mem_filter

theorem Warm.fuel_nil (h : b.Warm) : b.fuel w 0 = 0 := by simp [fuel,rotate,h.nil]

variable {c d : MI σ}

theorem Stock.mono (h : b.Stock d) (le : c ≤ d) : b.Stock c :=
  fun u hu => h u (hu.trans le)

theorem Stock.rotate (h : b.Stock d) (hq : w ∉ b.table) (x : KC) : b.rotate x w d = 0 :=
  shift_nil fun _ hc => h _ hc.le _ hq

theorem Stock.fuel (h : b.Stock d) (hq : w ∉ b.table) : b.fuel w d = 0 := h.rotate hq _

end

section
variable [Theory]

omit [Finite σ] in
theorem Warm.V_nil {b : Brazier r pin} (h : b.Warm) {n} {a : Fin n → Jet} (i)
    (hnil : a i = 0) : b.V a = 0 :=
  (vertexMap _ _ h.metric n).map_coord_zero i hnil

variable [MotionTheory]

namespace Warm
variable {b} (h : b.Warm)
include h

theorem forge_rotate {n : ℕ} (q : Fin n → Charge r) (x : Fin n → KC) (d) :
    forge b.V (fun i => b.rotate (x i) (q i)) d =
      shift pin (∑ i, x i) (forge b.V (fun i => b.raw (q i))) d :=
  forge_shift pin (vertexMap _ _ h.metric n) (fun _ => h.nil _) _ _

theorem block_fuel {n} (w : Charge r) (q : Fin n → Charge r) (d) :
    b.block w q d =
      shift pin (b.twist w - ∑ i, b.twist (q i)) (forge b.V (fun i => b.fuel (q i))) d := by
  unfold block fuel
  rw [funext (h.forge_rotate q (fun i => b.twist (q i))), ← shift_add, sub_add_cancel]

theorem lowN_eq (w : Charge r) (n) (d) :
    b.lowN w n d = ∑ q ∈ b.small w n, forge b.V (fun i => b.fuel (q i)) d :=
  sum_congr rfl fun q hq => by
    obtain ⟨hq, hn⟩ := mem_small.mp hq
    rw [h.block_fuel, sum_not_many _ b.twist_zero hn (mem_tuples.mp hq).2, sub_self, shift_zero]

theorem price_manyN {w : Charge r} {n d p}
    (hh : ∀ q ∈ b.big w n, ∀ c, Under pin c d → ∀ u ∈ splits c n,
      Price p (b.V (fun i => b.fuel (q i) (u i)))) :
    Price p (b.manyN w n d) :=
  Price.sum fun q hq => by
    rw [h.block_fuel]
    apply price_shift (h.fee (mem_big.mp hq).1)
    exact fun c hc => Price.sum (hh q hq c hc)

theorem lowN_zero (n d) :
    b.lowN 0 n d = forge b.V (fun _ : Fin n => b.fuel 0) d := by
  have hm : (fun _ => 0) ∈ b.small 0 n := by
    rw [mem_small, mem_tuples]
    exact ⟨⟨fun _ => h.origin, sum_const_zero⟩,
      fun ⟨_, _, _, ne, _⟩ => ne rfl⟩
  rw [h.lowN_eq]
  refine sum_eq_single_of_mem _ hm fun q hq ne => False.elim (ne ?_)
  obtain ⟨hq, hn⟩ := mem_small.mp hq
  exact funext (not_many_zero hn (mem_tuples.mp hq).2)

theorem shift_manyN {w : Charge r} {y : Charge r →+ KC} (n d) :
    shift pin (y w - b.twist w) (b.manyN w n) d =
      ∑ q ∈ b.big w n, forge b.V (fun i => b.rotate (y (q i)) (q i)) d := by
  unfold manyN; rw [shift_row]
  refine sum_congr rfl fun q hq => ?_
  unfold block
  rw [← shift_add, sub_add_cancel, h.forge_rotate q (fun i => y (q i)),
    ← map_sum, (mem_tuples.mp (mem_big.mp hq).1).2]

end Warm
end

/-! ## Exact focusing -/

/-- For proper subsets only we will twist according to the actual
signed legs. The extra exponent: -/
def beta (a : Bool) (τ : r.Txn) (s : Finset r.Legno) : KC :=
  Word.dot (run a τ s) b.x - b.twist (haul a τ s)

/-- The focused jet. -/
def lens (a : Bool) (τ : r.Txn) (s : Finset r.Legno) : MI σ → Jet :=
  b.rotate (Word.dot (run a τ s) b.x) (haul a τ s)

/-- Static witness and stock rules through `d` (the squarefree situation). -/
structure Has (e : Pattern r pin) (d : MI σ) : Prop where
  fit : e.Fits d
  stock : b.Stock d
  raw {c} : c ≤ d → ∀ q, ¬Paid (e.legs c) q → b.raw q c = 0

end Brazier

def Fork {ι : Type} {r : Register} (s : ι → Finset r.Legno) : Prop :=
  ∃ i j, i ≠ j ∧ (s i).Nonempty ∧ (s j).Nonempty

namespace Chop
variable {ι : Type} {r : Register} {s : ι → Finset r.Legno} {t : Finset r.Legno}

theorem proper_of_proper (h : Chop s t) (ht : t ≠ univ) (i) : s i ≠ univ :=
  fun e => ht (Finset.Subset.antisymm (subset_univ _) (e ▸ h.sub i))

theorem fork_iff_many (h : Chop s t) (ht : t ≠ univ)
    {q : ι → Charge r} (hq : ∀ i, Paid (s i) (q i)) :
    Fork s ↔ Many q := by
  simp only [Fork, Many, nonempty_iff_ne_empty, ne_eq,
    fun i => (hq i).zero_iff (h.proper_of_proper ht i)]

theorem apart (h : Chop s t) {i j} (ne : i ≠ j) (hi : (s i).Nonempty) : s i ≠ s j :=
  let ⟨_, hx⟩ := hi
  fun e => ne (h.unique hx (e ▸ hx))

theorem ssub_of_fork (h : Chop s t) (hf : Fork s) (i) : s i ⊂ t := by
  refine ⟨h.sub i, fun le => ?_⟩
  obtain ⟨j, k, ne, ⟨_, hj⟩, ⟨_, hk⟩⟩ := hf
  exact ne ((h.unique hj (le (h.sub j hj))).trans (h.unique (le (h.sub k hk)) hk))

theorem two_of_fork (h : Chop s t) (hf : Fork s) : 2 ≤ t.card :=
  let ⟨_, _, _, ha, _⟩ := hf
  lt_of_le_of_lt (card_pos.mpr ha) (card_lt_card (h.ssub_of_fork hf _))

end Chop

namespace Brazier
open J
variable {r : Register} {pin : σ} (b : Brazier r pin)

open scoped Classical in
def forks (e : Pattern r pin) (d : MI σ) (n : ℕ) : Finset (Fin n → MI σ) :=
  (splits d n).filter (fun u => Fork (fun i => e.legs (u i)))

def focusN (e : Pattern r pin) (a : Bool) (τ : r.Txn) (n : ℕ) (d : MI σ) : KM :=
  ∑ u ∈ forks e d n, b.V (fun i => b.lens a τ (e.legs (u i)) (u i))

def focus (e : Pattern r pin) (a : Bool) (τ : r.Txn) (d : MI σ) : KM :=
  ∑ n ∈ b.range, b.focusN e a τ n d

variable {e : Pattern r pin} {a : Bool} {τ : r.Txn} {s : Finset r.Legno}
variable {c d : MI σ}

theorem mem_forks {n} {u : Fin n → MI σ} :
    u ∈ forks e d n ↔ u ∈ splits d n ∧ Fork (fun i => e.legs (u i)) := by
  classical
  exact mem_filter

theorem lens_eq [MotionTheory] (a : Bool) (τ : r.Txn) (s : Finset r.Legno) :
    b.lens a τ s = shift pin (b.beta a τ s) (b.fuel (haul a τ s)) := by
  funext d
  unfold lens beta fuel rotate
  rw [← shift_add, sub_add_cancel]

omit [Finite σ] in
@[simp] theorem beta_singleton (i) : b.beta a τ {i} = 0 := by simp [beta,twist]

omit [Finite σ] in
theorem beta_coatom (i) :
    b.beta a τ {i}ᶜ = orient a • ∑ j, b.x (τ,j) := by
  rw [beta, haul_compl, twist_neg, twist, look_haul_singleton, ← run_singleton,
    sub_neg_eq_add, add_comm, run_dot, run_dot, ← smul_add, sum_add_sum_compl]

variable {b}

section
omit [Finite σ]

theorem Has.mono (h : b.Has e d) (hc : c ≤ d) : b.Has e c :=
  ⟨h.fit.mono hc, h.stock.mono hc, fun he => h.raw (he.trans hc)⟩

theorem Has.rotate (h : b.Has e d) {w} (hw : ¬ Paid (e.legs d) w) (x : KC) :
    b.rotate x w d = 0 :=
  shift_nil fun c hc => h.raw hc.le w (by rw [hc.legs]; exact hw)

theorem Has.fuel (h : b.Has e d) {w} (hw : ¬ Paid (e.legs d) w) :
    b.fuel w d = 0 :=
  h.rotate hw _

end

variable [Theory]

/-- Collapse one inner sum after additive twisting. -/
private theorem collapse (hw : b.Warm) (h : b.Has e d) (hs : e.legs d = s)
    (hp : s ≠ univ) {n} {u} (hu : u ∈ splits d n)
    (y : Charge r →+ KC)
    (hy : ∀ t, t ⊆ s → y (haul a τ t) = Word.dot (run a τ t) b.x)
    [Decidable (Fork (fun i => e.legs (u i)))] :
    (∑ q ∈ b.big (haul a τ s) n, b.V (fun i => b.rotate (y (q i)) (q i) (u i))) =
    if Fork (fun i => e.legs (u i)) then b.V (fun i => b.lens a τ (e.legs (u i)) (u i)) else 0 := by
  have hc := h.fit.chop (mem_splits.mp hu).1
  rw [hs] at hc

  let q₀ (i : Fin n) := haul a τ (e.legs (u i))
  have aux q (hq : q ∈ b.big (haul a τ s) n)
      (hne : b.V (fun i => b.rotate (y (q i)) (q i) (u i)) ≠ 0) :
      q = q₀ ∧ Fork (fun i => e.legs (u i)) := by
    obtain ⟨hq,hM⟩ := mem_big.mp hq
    have pay i : Paid (e.legs (u i)) (q i) :=
      by_contra fun np => hne (hw.V_nil i ((h.mono (split_le hu i)).rotate np _))
    exact ⟨funext (hc.proper pay hp (mem_tuples.mp hq).2), (hc.fork_iff_many hp pay).mpr hM⟩
  split
  next hf =>
    rw [sum_eq_single q₀]
    · simp only [q₀,fun i => hy _ (hc.sub i)]
      rfl
    · exact fun _ hq ne => by_contra fun hne => ne (aux _ hq hne).1
    · intro hq
      have hm : Many q₀ := (hc.fork_iff_many hp (fun i => paid_haul ..)).mp hf
      have nt : ¬∀ i, q₀ i ∈ b.table :=
        fun hall => hq (mem_big.mpr ⟨mem_tuples.mpr ⟨hall,hc.sum_haul ..⟩,hm⟩)
      obtain ⟨i,hi⟩ := not_forall.mp nt
      exact hw.V_nil i ((h.stock.mono (split_le hu i)).rotate hi _)
  next hf => exact sum_eq_zero fun _ hq => by_contra fun hne => hf (aux _ hq hne).2

variable [MotionTheory]

/-- Twist change in the many-charge nonlinear part. -/
theorem Has.focus (h : b.Has e d) (hw : b.Warm) (hs : e.legs d = s) (hp : s ≠ univ)
    (a : Bool) (τ : r.Txn) :
    b.focus e a τ d = shift pin (b.beta a τ s) (b.many (haul a τ s)) d := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
    by_contra! hh; exact hp (eq_univ_of_forall hh)
  let y := (Word.eval b.x).comp (blind i)
  have hy t (ht : t ⊆ s) : y (haul a τ t) = Word.dot (run a τ t) b.x := by
    change Word.dot (blind i _) _ = _
    rw [blind_haul a τ t i (fun him => hi (ht him))]
  unfold Brazier.focus many
  rw [shift_row]
  refine sum_congr rfl fun n _ => ?_
  rw [beta, ← hy _ (Finset.Subset.refl _), hw.shift_manyN, focusN]
  unfold forge
  rw [sum_comm, forks, sum_filter]
  exact sum_congr rfl fun _ hu => (collapse hw h hs hp hu y hy).symm

theorem Has.many_eq (h : b.Has e d) (hw : b.Warm) (hs : e.legs d = s) (hp : s ≠ univ)
    (a : Bool) (τ : r.Txn) :
    b.many (haul a τ s) d = shift pin (-b.beta a τ s) (b.focus e a τ) d := by
  have g (c) (hc : Under pin c d) :=
    (h.mono hc.le).focus hw ((hc.legs e).trans hs) hp a τ
  rw [shift_congr g, ← shift_add, neg_add_cancel, shift_zero]

omit [Theory] [MotionTheory] in
theorem Has.focus_small (h : b.Has e d) (hsmall : (e.legs d).card ≤ 1)
    (a : Bool) (τ : r.Txn) :
    b.focus e a τ d = 0 :=
  sum_eq_zero fun _ _ => sum_eq_zero fun _ hu => by
    obtain ⟨hu, hf⟩ := mem_forks.mp hu
    exact (not_le_of_gt ((h.fit.chop (mem_splits.mp hu).1).two_of_fork hf) hsmall).elim

theorem Has.many_small (h : b.Has e d) (hw : b.Warm) (hs : e.legs d = s)
    (hsmall : s.card ≤ 1) (a : Bool) (τ : r.Txn) :
    b.many (haul a τ s) d = 0 := by
  have hp : s ≠ univ := by
    rintro rfl
    rw [card_univ,Fintype.card_fin] at hsmall
    exact (show ¬3 ≤ 1 by decide) (r.three.trans hsmall)
  rw [h.many_eq hw hs hp]
  exact shift_nil fun _ hc => (h.mono hc.le).focus_small (by rw [hc.legs,hs]; exact hsmall) _ _

/-- Sparsity hypothesis holding off crossings. -/
def Lonely (b : Brazier r pin) (a : Bool) (τ : r.Txn) : Prop :=
  ∀ s t : Finset r.Legno, Thin s → Thin t → s.Nonempty → t.Nonempty →
    haul a τ s ∈ b.table → haul a τ t ∈ b.table → s = t

omit [MotionTheory] in
theorem Has.focus_lonely (h : b.Has e d) (hw : b.Warm) (hp : e.legs d ≠ univ)
    (hl : b.Lonely a τ) : b.focus e a τ d = 0 :=
  sum_eq_zero fun _ _ => sum_eq_zero fun u hu => by
    obtain ⟨hu, hf⟩ := mem_forks.mp hu
    by_contra ne
    have hc := h.fit.chop (mem_splits.mp hu).1
    have ht i := thin_of_ssub hp (hc.ssub_of_fork hf i)
    have table i : haul a τ (e.legs (u i)) ∈ b.table :=
      by_contra fun no => ne (hw.V_nil i ((h.stock.mono (split_le hu i)).rotate no _))
    obtain ⟨i,j,hij,hi,hj⟩ := hf
    exact hc.apart hij hi (hl _ _ (ht i) (ht j) hi hj (table i) (table j))

theorem Has.many_lonely (h : b.Has e d) (hw : b.Warm) (hs : e.legs d = s) (hp : s ≠ univ)
    (hl : b.Lonely a τ) : b.many (haul a τ s) d = 0 := by
  rw [h.many_eq hw hs hp]
  exact shift_nil fun _ hc => (h.mono hc.le).focus_lonely hw (by rw [hc.legs,hs]; exact hp) hl

omit [MotionTheory] in
/-- No D return before the full set of legs, at empty legs. Works without
choosing a transaction here. -/
theorem Has.many_empty (h : b.Has e d) (hw : b.Warm) (hs : e.legs d = ∅) :
    b.many 0 d = 0 := by
  refine sum_eq_zero fun n _ => sum_eq_zero fun q hq => ?_
  obtain ⟨i,_,_,hi,_⟩ := (mem_big.mp hq).2

  unfold block
  rw [twist_zero, shift_zero]
  refine sum_eq_zero fun u hu => hw.V_nil i (h.raw (split_le hu i) _ ?_)
  have he : e.legs (u i) = ∅ :=
    subset_empty.mp (hs ▸ e.legs_mono (split_le hu i))
  rw [he]
  exact fun p => hi ((p.zero_iff univ_nonempty.ne_empty.symm).mpr rfl)

end Brazier

/-! ## Quadratic vertices -/

omit [Zoom] in
theorem sum_splits_swap {T : Type} [AddCommMonoid T] (f : MI σ → MI σ → T) (d : MI σ) :
    ∑ u ∈ splits d 2, f (u 0) (u 1) = ∑ u ∈ splits d 2, f (u 1) (u 0) := by
  let e : Fin 2 → Fin 2 := Fin.rev
  have h (u) (hu : u ∈ splits d 2) : (u ∘ e) ∈ splits d 2 := by
    obtain ⟨rfl, h⟩ := mem_splits.mp hu
    exact mem_splits.mpr ⟨by rw [Fin.sum_univ_two, Fin.sum_univ_two, add_comm]; rfl, fun _ => h _⟩
  have hh (u : Fin 2 → MI σ) : (u ∘ e) ∘ e = u :=
    funext fun i => congrArg u (Fin.rev_rev i)
  exact sum_nbij' _ _ h h (fun _ _ => hh _) (fun _ _ => hh _) (fun _ _ => rfl)

omit [Zoom] in
theorem splits_two {u : Fin 2 → MI σ} {d} :
    u ∈ splits d 2 ↔ u 0 + u 1 = d ∧ u 0 ≠ 0 ∧ u 1 ≠ 0 := by
  rw [mem_splits,Fin.sum_univ_two,Fin.forall_fin_two]

omit [Zoom] in
theorem many_two {Q : Type} [Zero Q] (q : Fin 2 → Q) :
    Many q ↔ q 0 ≠ 0 ∧ q 1 ≠ 0 := by
  constructor
  · rintro ⟨i,j,ne,hi,hj⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · exact fun h => ⟨0,1,by decide,h⟩

namespace Brazier
variable {r : Register} {pin : σ} (b : Brazier r pin)

def couple (w q : Charge r) (c c' : MI σ) : KM :=
  b.V ![b.fuel w c, b.fuel q c']

omit [Finite σ] in
theorem couple_vec (q : Fin 2 → Charge r) (u : Fin 2 → MI σ) :
    b.V (fun i => b.fuel (q i) (u i)) = b.couple (q 0) (q 1) (u 0) (u 1) := by
  unfold couple; congr 1; funext i; fin_cases i <;> rfl

namespace Warm
variable [Theory] {b} (h : b.Warm)
include h

omit [Finite σ] in
theorem couple_symm (w q : Charge r) (c c') : b.couple w q c c' = b.couple q w c' c := by
  let e : Equiv.Perm (Fin 2) := Fin.revPerm
  have g : (fun i => ![b.fuel q c', b.fuel w c] (e i)) = ![b.fuel w c, b.fuel q c'] :=
    funext (fun i => by fin_cases i <;> rfl)
  unfold couple
  rw [← g]
  exact vertex_perm _ _ h.metric _ e

variable [MotionTheory] {w : Charge r} {d : MI σ}

/-- Two equal contributions (one wave and one soft). -/
theorem low_two (hw : w ≠ 0) (hs : b.Stock d) :
    b.lowN w 2 d = ∑ u ∈ splits d 2, (2 : KC) • b.couple 0 w (u 0) (u 1) := by
  classical
  rw [h.lowN_eq]
  simp only [forge,b.couple_vec]
  by_cases we : w ∈ b.table

  · have e : b.small w 2 = {![0,w],![w,0]} := by
      refine Finset.ext fun q => ?_
      rw [mem_small,mem_tuples,many_two,mem_insert,mem_singleton,Fin.forall_fin_two,
        Fin.sum_univ_two]
      constructor
      · rintro ⟨⟨_,he⟩,ne⟩
        by_cases hz : q 0 = 0
        · rw [hz,zero_add] at he
          exact .inl (funext (Fin.forall_fin_two.mpr ⟨hz,he⟩))
        · have ht : q 1 = 0 := by_contra fun no => ne ⟨hz,no⟩
          rw [ht,add_zero] at he
          exact .inr (funext (Fin.forall_fin_two.mpr ⟨he,ht⟩))
      · rintro (rfl|rfl) <;> simp [we,h.origin]
    have ne : ![0,w] ≠ ![w,0] := fun eq => hw (congrFun eq 1)
    rw [e,sum_pair ne]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sum_splits_swap (b.couple w 0)]
    simp only [h.couple_symm w 0, two_smul, sum_add_distrib]
  · have e : b.small w 2 = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨hq',hm⟩ := mem_small.mp hq
      obtain ⟨ht,he⟩ := mem_tuples.mp hq'
      obtain ⟨i,hi,_⟩ := not_many_one hm he hw
      exact we (hi ▸ ht i)
    rw [e,sum_empty]
    refine (sum_eq_zero fun u hu => ?_).symm
    rw [show b.couple 0 w (u 0) (u 1) = 0 from h.V_nil 1
      ((hs.mono (split_le hu 1)).fuel we),smul_zero]

end Warm

open scoped Classical in
/-- Eligible nonzero charges with both signs. -/
def duo : Finset (Charge r) := b.table.filter fun q => q ≠ 0 ∧ -q ∈ b.table

omit [Finite σ] in
theorem mem_duo {q : Charge r} : q ∈ b.duo ↔ q ∈ b.table ∧ q ≠ 0 ∧ -q ∈ b.table := by
  classical
  exact mem_filter

omit [Finite σ] in
theorem duo_neg {q : Charge r} (h : q ∈ b.duo) : -q ∈ b.duo := by
  obtain ⟨h,hne,h'⟩ := b.mem_duo.mp h
  exact b.mem_duo.mpr ⟨h', neg_ne_zero.mpr hne, by rwa [neg_neg]⟩

omit [Finite σ] in
theorem big_zero_two {q : Fin 2 → Charge r} :
    q ∈ b.big 0 2 ↔ q 0 ∈ b.duo ∧ q 1 = -q 0 := by
  rw [mem_big,mem_tuples,many_two,Fin.forall_fin_two,Fin.sum_univ_two,mem_duo]
  constructor
  · rintro ⟨⟨⟨ht,ht'⟩,he⟩,hne,_⟩
    have e := eq_neg_of_add_eq_zero_right he
    exact ⟨⟨ht,hne,e ▸ ht'⟩,e⟩
  · rintro ⟨⟨ht,hne,ht'⟩,e⟩
    rw [e]
    exact ⟨⟨⟨ht,ht'⟩,add_neg_cancel _⟩,hne,neg_ne_zero.mpr hne⟩

theorem Warm.many_two_zero [Theory] [MotionTheory] {b : Brazier r pin} (h : b.Warm) (d) :
    b.manyN 0 2 d = ∑ u ∈ splits d 2, ∑ w ∈ b.duo, b.couple w (-w) (u 0) (u 1) := by
  rw [sum_comm]
  unfold manyN
  refine sum_nbij' (fun q => q 0) (fun w => ![w,-w])
    (fun _ hq => (b.big_zero_two.mp hq).1)
    (fun _ hw => b.big_zero_two.mpr ⟨hw,rfl⟩)
    (fun q hq => funext (Fin.forall_fin_two.mpr ⟨rfl,(b.big_zero_two.mp hq).2.symm⟩))
    (fun _ _ => rfl) fun q hq => ?_
  obtain ⟨_,e⟩ := b.big_zero_two.mp hq
  rw [h.block_fuel, Fin.sum_univ_two, e, twist_zero, twist_neg, add_neg_cancel, sub_self, shift_zero]
  simp only [forge,b.couple_vec,e]

/-! ## Power counts -/

def Solid (p : ℝ) : Prop := Ground 0 p b.Λ b.vol b.g

namespace Solid
variable [Theory] {b} {n : ℕ} {a : Fin n → Jet} {p r₀ s : ℝ}

omit [Finite σ]
theorem price (h : b.Solid p) {c : Fin n → ℝ} (ha : ∀ i, Count p (c i) (a i)) :
    Price ((∑ i, c i) - 2*p) (b.V a) := by
  simpa only [V, mul_zero, sub_zero] using vertex_price h ha

theorem flat (h : b.Solid p) (ha : ∀ i, Count p r₀ (a i)) :
    Price (n*r₀ - 2*p) (b.V a) := by simpa using h.price ha

theorem special (h : b.Solid p) (i) (hi : Count p r₀ (a i)) (ha : ∀ j, j ≠ i → Count p s (a j)) :
    Price (r₀ + (n-1:ℝ)*s - 2*p) (b.V a) := by
  let c (j) := (if i = j then (r₀ - s) else 0) + s
  rw [show r₀ + (n-1:ℝ)*s = ∑ j, c j by simp [c,sum_add_distrib]; ring]
  apply h.price
  intro j
  by_cases e : i = j
  · subst j; simpa [c] using hi
  · simpa [c, e] using ha j (Ne.symm e)

theorem pair (h : b.Solid p) {i j} (hne : i ≠ j)
    (hi : Count p r₀ (a i)) (hj : Count p s (a j))
    (ha : ∀ k, k ≠ i → k ≠ j → Count p 0 (a k)) :
    Price (r₀ + s - 2*p) (b.V a) := by
  let c (k) := (if k = i then r₀ else 0) + (if k = j then s else 0)
  rw [show r₀ + s = ∑ k, c k by simp [c,sum_add_distrib]]
  apply h.price
  intro k
  by_cases hki : k = i
  · subst k; simpa [c,hne] using hi
  by_cases hkj : k = j
  · subst k; simpa [c,hki] using hj
  simpa [c,hki,hkj] using ha k hki hkj

theorem couple (h : b.Solid p) {w q : Charge r} {d d'}
    (hf : Count p r₀ (b.fuel w d)) (hg : Count p s (b.fuel q d')) :
    Price (r₀ + s - 2*p) (b.couple w q d d') :=
  h.pair (by decide : (0:Fin 2) ≠ 1) hf hg (fun k => by fin_cases k <;> simp)

end Solid

omit [Finite σ] in
theorem price_twice {p : ℝ} {x : KM} (hx : Price p x) : Price p ((2:KC) • x) := by
  rw [two_smul]
  exact hx.add hx

/-- In drift bounds, isolate one glider insertion. -/
def lead (w : Charge r) (d : MI σ) : KM :=
  if d pin = 0 then 0 else (2 : KC) • b.couple 0 w (MI.basis pin) (d - MI.basis pin)

namespace Warm
variable [Theory] [MotionTheory] {b}
variable {p s t u : ℝ} {w : Charge r} {d : MI σ}

theorem price_lowN (h : b.Warm) (hg : b.Solid p) (hw : w ≠ 0)
    (hs : ∀ c < d, Count p s (b.fuel 0 c)) (hu : ∀ c < d, Count p u (b.fuel w c))
    {n : ℕ} (hn : 2 ≤ n) :
    Price (u + (n-1 : ℝ)*s - 2*p) (b.lowN w n d) := by
  rw [h.lowN_eq]
  apply Price.sum
  intro q hq
  obtain ⟨hq,hm⟩ := mem_small.mp hq
  obtain ⟨i,hi,hj⟩ := not_many_one hm (mem_tuples.mp hq).2 hw
  apply Price.sum
  intro v hv
  refine hg.special i ?_ ?_
  · beta_reduce; rw [hi]; exact hu _ (split_lt hv hn i)
  exact fun j ne => by beta_reduce; rw [hj j ne]; exact hs _ (split_lt hv hn j)

theorem price_low (h : b.Warm) (hg : b.Solid p) (hw : w ≠ 0) (hs0 : 0 ≤ s)
    (hs : ∀ c < d, Count p s (b.fuel 0 c)) (hu : ∀ c < d, Count p u (b.fuel w c)) :
    Price (u + s - 2*p) (b.low w d) :=
  Price.sum fun n hn => by
    have ng := (mem_Icc.mp hn).1
    have nr : (2:ℝ) ≤ n := by exact_mod_cast ng
    exact (h.price_lowN hg hw hs hu ng).mono (by nlinarith)

theorem price_low_zero (h : b.Warm) (hg : b.Solid p) (hs0 : 0 ≤ s)
    (hs : ∀ c < d, Count p s (b.fuel 0 c)) :
    Price (2*s - 2*p) (b.low 0 d) :=
  Price.sum fun n hn => by
    have ng := (mem_Icc.mp hn).1
    have nr : (2:ℝ) ≤ n := by exact_mod_cast ng
    rw [h.lowN_zero]
    apply Price.sum
    intro v hv
    refine (hg.flat (r₀ := s) ?_).mono ?_
    · exact fun i => hs _ (split_lt hv ng i)
    · gcongr

omit [MotionTheory] in
private theorem lead_extraction (h : b.Warm) (w) (d) [DecidableEq (MI σ)] :
    b.lead w d = ∑ v ∈ splits d 2,
      if v 0 = MI.basis pin then (2 : KC) • b.couple 0 w (v 0) (v 1) else 0 := by
  rw [lead]
  split
  next hz =>
    refine (sum_eq_zero fun v hv => ite_eq_right ?_).symm
    intro e
    have hp := split_le hv 0 pin
    rw [e, MI.basis_self, hz] at hp
    exact (by decide : ¬1 ≤ (0:ℕ)) hp
  next hn =>
    have le : MI.basis pin ≤ d := MI.basis_le_iff.mpr (Nat.pos_of_ne_zero hn)
    let v := ![MI.basis pin, d - MI.basis pin]
    rw [sum_eq_single v]
    · rw [ite_eq_left (show v 0 = MI.basis pin from rfl)]
      rfl
    · intro u hu ne
      refine ite_eq_right fun e => ne ?_
      refine funext (Fin.forall_fin_two.mpr ⟨e,?_⟩)
      have he := (splits_two.mp hu).1
      change u 1 = d - MI.basis pin
      rw [← he,e,add_tsub_cancel_left]
    · intro hv
      rw [ite_eq_left (show v 0 = MI.basis pin from rfl)]
      have e : v 1 = 0 := by_contra fun no =>
        hv (splits_two.mpr ⟨add_tsub_cancel_of_le le, MI.basis_ne_zero _, no⟩)
      rw [e, show b.couple 0 w (v 0) 0 = 0 from h.V_nil 1 h.fuel_nil, smul_zero]

theorem price_low_sub (h : b.Warm) (hg : b.Solid p) (hw : w ≠ 0) (hd : b.Stock d)
    (hs0 : 0 ≤ s) (hts : t ≤ 2*s)
    (hs : ∀ c < d, Count p s (b.fuel 0 c))
    (ht : ∀ c < d, c ≠ MI.basis pin → Count p t (b.fuel 0 c))
    (hu : ∀ c < d, Count p u (b.fuel w c)) :
    Price (u + t - 2*p) (b.low w d - b.lead w d) := by
  classical
  rw [low, ← add_sum_erase _ _ (show 2 ∈ b.range from mem_Icc.mpr ⟨le_rfl,h.two⟩),
    add_sub_right_comm (b.lowN _ _ _)]
  refine Price.add ?_ (Price.sum ?_)
  · rw [h.low_two hw hd, h.lead_extraction, ← sum_sub_distrib]
    apply Price.sum
    intro v hv
    split
    · rw [sub_self]; exact .zero
    next ne =>
      rw [sub_zero, add_comm u t]
      exact price_twice (hg.couple (ht _ (split_lt hv le_rfl 0) ne)
        (hu _ (split_lt hv le_rfl 1)))
  · intro n hn
    obtain ⟨ne,hn⟩ := mem_erase.mp hn
    have ng := (mem_Icc.mp hn).1
    have nr : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    exact (h.price_lowN hg hw hs hu ng).mono (by nlinarith)

end Warm
end Brazier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
