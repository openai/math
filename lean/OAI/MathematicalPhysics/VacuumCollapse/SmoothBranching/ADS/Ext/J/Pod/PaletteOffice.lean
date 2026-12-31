module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Palette
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Shared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Salaries through the raw computation

Part of the junction price estimates in ADS jbelt.

**Office.** Pricing a paired computation in the spectral codec.

A customs office prices inputs at a basis rate depending
on degree and ink. We propagate such rates, with a small loss,
through the formulas, including the inverse and square root.
Basis rates should be subadditive and, on splitting into two
positive grades, even have some room to spare.

Used for station calls, localizing to the core if necessary,
and again for the synthetic density call for the loaded constraint response.

**Fare and Deal.** General price induction for the raw solve:

* `Fare` specifies the basic rates. At fixed target
  ink we construct a family of basis rates adapted to the
  jet calculation: use its scale throughout, and give
  an extra bonus at levels above the current run cut.
* `Deal` reconciles these with engine inputs, specifying
  the cells on which to maintain estimates. `Deal.Backed`
  specifies contributions due to loading.
* `Deal.earns`: induction on solve level for the metric;
  `Deal.settle`: price also the readouts.

**Wallets.** Supply these deals both for the unloaded
and loaded junction. This gives `PaletteTheory`, i.e.
conditional on input and shape lemmas (`Ice`, `Wax`).
E.g., to earn the load premium we already assume
qualitative support/regularity on all run cuts, making
those cuts eligible for the load-price rules. The induction
here concerns only wages.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Palette
open scoped XPay RealArith

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate Classical

set_option synthInstance.maxSize 1000

/-! ## Paying customs

The rate is decreased by a tax depending on the formal
factor count. Each convolution must account for a volume cost.
The zero-factor rate is untaxed and only used for signals
concentrated at zero beat; then convolution has no volume cost.
-/

def tax (t : ℝ) (k : ℕ) : ℝ :=
  (2*k - 1 : ℕ) * t

theorem tax_mono {t : ℝ} (ht : 0 ≤ t) : Monotone (tax t) := by
  intro k l le
  unfold tax
  gcongr

theorem tax_add (t : ℝ) (k l) :
    tax t (k+l) = tax t k + tax t l + if k = 0 ∨ l = 0 then 0 else t := by
  split_ifs with h
  · rcases h with rfl | rfl <;> simp [tax]
  · have : 2*(k+l) - 1 = (2*k-1) + (2*l-1) + 1 := by
      obtain ⟨a, b⟩ := not_or.mp h
      have pos (n : ℕ) (hn : n ≠ 0) : 1 ≤ 2*n := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hn)
      rw [mul_add, Nat.add_assoc, Nat.sub_add_cancel (pos l b), Nat.sub_add_comm (pos k a)]
    rw [tax, this, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul]
    rfl

def room {α : Type} [Zero α] (t : ℝ) (d e : α) :=
  if d = 0 ∨ e = 0 then 0 else 20*t

/-- Bundle two prices with a Lipschitz estimate, allowing a fee. -/
theorem bundle {E : Type} [Sub E] [Prices E] {z p q r : ℝ} {x y : E}
    (hx : Price (p-q) x) (hy : Price (p-q) y)
    (h : Price (p+z-q) (x-y)) (le : r ≤ p-q) :
    Twin z r x y :=
  ⟨hx.mono le, hy.mono le, h.mono (by rarith [le])⟩

variable [Zoom] [Request] [Design] [Forecast]
variable {σ : Type} [Finite σ] {s : Stage} {b : Book}

structure Office (s : Stage) (D : Degree σ) (M : Ink b.Wave) (Z : Set K4) (z t : ℝ) where
  basis : Degree σ → Ink b.Wave → ℝ
  split (d e m n) :
    basis (d+e) (m+n) + room t d e ≤ basis d m + basis e n
  origin : basis 0 0 = 0
  stage : s.Valid
  cap : D.size ≤ s.shelves
  nonneg : 0 ≤ t
  beat : s.fy (70*s.b') ≤ t

namespace Office

variable {D : Degree σ} {M : Ink b.Wave} {Z : Set K4} {z t : ℝ}
variable (o : Office s D M Z z t)

def rate : Rate₂ (Tag σ) b :=
  fun k d m F F' =>
    m ≤ M → ∀ i X, X ∈ Z →
      Twin z (o.basis d m - tax t k) (F i X) (F' i X) ∧
      (k = 0 → i ≠ 0 → F i X = 0 ∧ F' i X = 0)

theorem rate_dc (u : K4 → KC) (p : Price 0 u) :
    o.rate 0 0 0 (dc u) (dc u) := by
  intro _ i X _
  obtain rfl | hi := eq_or_ne i 0
  · simpa [o.origin, tax] using p.apply X
  · simp [dc_ne _ hi]

variable [GenericTheory]

omit [GenericTheory] in
private theorem lifts_product {F G : Bin} (h : Binned s F) (g : Binned s G) (i X) :
    LiftsOn (fun j => F j X * G (i-j) X) s.beats.set :=
  ((LiftsOn.id.pair (.const X)).post h.lifts).mul
    ((((LiftsOn.const i).sub .id).pair (.const X)).post g.lifts)

omit [GenericTheory] in
private theorem blank {f g : Beat → KC}
    (h : ∀ i ∈ s.beats.set, f i = 0 ∧ g i = 0) :
    integralZ s.beats f = 0 ∧ integralZ s.beats g = 0 := by
  rw [← integralZ_zero s.beats]
  exact ⟨integralZ_congr fun i hi => (h i hi).1, integralZ_congr fun i hi => (h i hi).2⟩

private theorem single {f g : Beat → KC} {p : ℝ} (i : Beat)
    (h : ∀ j, j ≠ i → f j = 0 ∧ g j = 0) (hi : Twin z p (f i) (g i)) :
    Twin z p (integralZ s.beats f) (integralZ s.beats g) := by
  by_cases e : i ∈ s.beats.set
  · rw [s.counts_beats.single e (fun j _ hj => (h j hj).1),
      s.counts_beats.single e (fun j _ hj => (h j hj).2)]
    exact hi
  · obtain ⟨a, b⟩ := blank fun j hj => h j (ne_of_mem_of_not_mem hj e)
    rw [a, b]
    exact .zero

theorem merge {k l p} {d e}
    (budget : tax t (k+l) ≤ tax t p + room t d e)
    (pos : p = 0 → k+l = 0) :
    Merge₂ s o.rate k l p d e := by
  intro m n F G F' G' f g _ _ bf bg bf' bg' le i X hx
  have u j := f (le_self_add.trans le) j X hx
  have v j := g (le_add_self.trans le) (i-j) X hx
  have a (hk : k = 0) (j) (h : j ≠ 0) :
      F j X * G (i-j) X = 0 ∧ F' j X * G' (i-j) X = 0 := by
    simp [(u j).2 hk h]
  have b (hl : l = 0) (j) (h : j ≠ i) :
      F j X * G (i-j) X = 0 ∧ F' j X * G' (i-j) X = 0 := by
    simp [(v j).2 hl (sub_ne_zero.mpr h.symm)]
  rw [tax_add] at budget
  constructor
  · have term j := (u j).1.mul (v j).1
    split_ifs at budget with h
    · apply Twin.mono (p := o.basis d m - tax t k + (o.basis e n - tax t l))
      · rcases h with hk | hl
        · exact single 0 (a hk) (term _)
        · exact single i (b hl) (term _)
      · rarith [budget, o.split d e m n]
    · exact (Twin.beats (lifts_product bf bg i X) (lifts_product bf' bg' i X)
        (fun j _ => term j)).mono (by rarith [budget, o.split d e m n, o.beat])
  · intro hp hi
    obtain ⟨hk, hl⟩ := Nat.add_eq_zero_iff.mp (pos hp)
    apply blank
    intro j _
    obtain rfl | ne := eq_or_ne j 0
    · exact b hl _ hi.symm
    · exact a hk _ ne

def lane : Route s σ σ b b where
  face := Face.refl _
  U := Set.Iic D
  φ := id
  q := o.rate
  stage := o.stage
  inj := Function.injective_id
  customs := {
    down := ⟨show 0 ≤ D from zero_le, fun h le => le.trans h⟩
    cap hd := (MI.size_mono hd).trans o.cap
    zero _ _ _ _ _ := ⟨.zero, fun _ _ => ⟨rfl, rfl⟩⟩
    one := o.rate_dc _ .one
    half := o.rate_dc _ (price_pi_iff.mpr fun _ => Logic.price_half)
    add _ f g le i X hx := by
      have a := f le i X hx
      have b := g le i X hx
      exact ⟨a.1.add b.1, fun e n => by simp [a.2 e n, b.2 e n]⟩
    neg _ f le i X hx := by
      have a := f le i X hx
      exact ⟨a.1.neg, fun e n => by simp [a.2 e n]⟩
    mono _ f lt le i X hx := by
      have a := f le i X hx
      exact ⟨a.1.mono (sub_le_sub_left (tax_mono o.nonneg lt) _), fun e => a.2 (by omega)⟩
    merge _ := o.merge (le_add_of_nonneg_right (by
      unfold room
      split <;> rarith [o.nonneg])) id
  }

theorem rebate : o.lane.Allows 1 :=
  fun _ nd ne => o.merge (by
    simp [room, nd, ne, tax]
    rarith [o.nonneg]) (by simp)

/-! ### Sending and receiving -/

theorem send {x y : Wick σ b}
    (h : ∀ d m, d ≤ D → m ≤ M → At Z d m z (o.basis d m - t) x y) :
    o.lane.Trades 1 x y := by
  intro d hd m hm i X hx
  refine ⟨?_, by simp⟩
  simpa [tax, lane, Face.refl] using h d m hd hm i X hx

theorem read {x y : Wick σ b} {k : ℕ} (le : k ≤ 100) (h : o.lane.Trades k x y) :
    At Z D M z (o.basis D M - 200*t) x y := by
  intro i X hx
  have f := (h D (le_refl D) M le_rfl i X hx).1
  have e : tax t k ≤ 200*t :=
    (tax_mono o.nonneg le).trans (by simp [tax]; rarith [o.nonneg])
  simpa [lane, Face.refl] using f.mono (sub_le_sub_left e _)

variable (P : Degree σ → Ink b.Wave → Wick σ b → Wick σ b → Prop)
    (p : ∀ d m, d ≤ D → m ≤ M → ∀ {x y}, P d m x y → At Z d m z (o.basis d m - t) x y)
include p

theorem turn {x y : MJ (Wick σ b)}
    (h : ∀ d m, d ≤ D → m ≤ M → x.Pairs (P d m) y) :
    x.Pairs (o.lane.Trades 1) y where
  g i j := o.send fun d m a b => p d m a b ((h d m a b).g i j)
  dg k i j := o.send fun d m a b => p d m a b ((h d m a b).dg k i j)
  ddg k l i j := o.send fun d m a b => p d m a b ((h d m a b).ddg k l i j)

theorem sheet {x y : Sheet (Wick σ b)}
    (h : ∀ d m, d ≤ D → m ≤ M → x.Pairs (P d m) y) :
    x.Pairs (o.lane.Trades 1) y where
  toPairs := o.turn P p fun d m a b => (h d m a b).toPairs
  di := o.send fun d m a b => p d m a b (h d m a b).di
  base := o.send fun d m a b => p d m a b (h d m a b).base
  lam := o.send fun d m a b => p d m a b (h d m a b).lam

theorem station [RecipeTheory] [CargoTheory]
    {R R' : Engine σ s b} {w w' : ℝ} {g g' : Spool σ b} {e}
    (hv : R.Valid w) (hv' : R'.Valid w')
    (hf : R.Fitted) (hf' : R'.Fitted)
    (h : R.Manifest w e (g e)) (h' : R'.Manifest w' e (g' e))
    (paid : ∀ d m, d ≤ D → m ≤ M →
      Sheet.Pairs (P d m) (R.slate (g e)) (R'.slate (g' e)) ∧
      ∀ l, Rot s b l → MJ.Pairs (P d m) (R.turn l (g e)) (R'.turn l (g' e))) :
    At Z D M z (o.basis D M - 200*t) (R.density (g e)) (R'.density (g' e)) ∧
    ∀ l, Rot s b l → At Z D M z (o.basis D M - 200*t) (R.bare g l e) (R'.bare g' l e) := by
  rw [hf.density, hf'.density, hf.current, hf'.current]
  have a := o.sheet P p (fun d m u v => (paid d m u v).1)
  refine ⟨fun i X hx => Twin.matrix_iff.mpr fun j k => ?_, fun l hl i X hx => Twin.pi_iff.mpr fun j => ?_⟩
  · exact o.read (by decide) (o.lane.den h.toStamped h'.toStamped o.rebate a j k) i X hx
  · exact o.read (by decide) (o.lane.theta h.toStamped h'.toStamped o.rebate a
      (hv.turn h hl) (hv'.turn h' hl)
      (o.turn P p (fun d m u v => (paid d m u v).2 l hl)) j) i X hx

end Office

/-! ## Budgets

We use the smaller strike fee as our working scale when
there is ink; otherwise we use the general token fee.
The small losses and bonuses are measured in
ten-thousandths of that scale.
-/

structure Fare (σ : Type) (s : Stage) (b : Book) where
  W : Wage b
  τ : ℝ
  T : ℝ
  moisture : ℝ
  net : Degree σ → Ink b.Wave → ℝ
  disc : discount s ≤ τ
  τ_le_T : τ ≤ T
  moisture_nonneg : 0 ≤ moisture
  net_add (d e m n) : net (d+e) (m+n) = net d m + net e n
  net_token (u) : u ≠ .venue → net (Degree.ofToken u) 0 = W.token s u - T
  net_strike (a : Atom b) :
    net (Degree.ofToken (.wave (b.weight a.2))) {a} = W.strike a - τ

namespace Fare

omit [Finite σ]
variable (f : Fare σ s b)

theorem net_zero : f.net 0 0 = 0 := by simpa using f.net_add 0 0 0 0

variable (d : Degree σ) (m : Ink b.Wave)

def scale := if m = 0 then f.T else f.τ

def t := f.scale m / 10000

def wet := if d.Dry then 0 else f.moisture

def earn := f.net d m + f.wet d + 2000*f.t m

abbrev Thin := f.scale m < overhead s

def region := if f.Thin m then Soft.core s else Set.univ

def loss := if f.Thin m then thinLoss s else thickLoss s

theorem wet_nonneg : 0 ≤ f.wet d := by
  unfold wet
  split
  · exact le_rfl
  · exact f.moisture_nonneg

theorem wet_dry {d : Degree σ} (h : d.Dry) : f.wet d = 0 := ite_eq_left h

theorem wet_add (e) : f.wet (d+e) ≤ f.wet d + f.wet e := by
  unfold wet
  rw [Degree.dry_add_iff]
  by_cases hd : d.Dry
  · simp [hd]
  · simp [hd]; split <;> rarith [f.moisture_nonneg]

theorem core : Soft.core s ⊆ f.region m := by
  unfold region
  split
  · exact Set.Subset.rfl
  · exact Set.subset_univ _

theorem zone : Zone s (f.region m) (f.loss m) := by
  unfold region loss
  split
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

theorem disc_le : discount s ≤ f.scale m := by
  unfold scale
  split
  · exact f.disc.trans f.τ_le_T
  · exact f.disc

theorem tn : 0 ≤ f.t m :=
  div_nonneg (le_trans (by xpay s.weight_pos []) (f.disc_le m)) (by norm_num)

theorem top : 10000*f.t m ≤ f.T := by
  unfold t scale
  split <;> rarith [f.τ_le_T]

theorem gain : f.net d m + 2000*f.t m ≤ f.earn d m := by
  unfold earn; rarith [f.wet_nonneg d]

theorem scale_anti : Antitone f.scale := by
  intro x y le
  obtain rfl | hne := eq_or_ne y 0
  · rw [show x = 0 from le.antisymm zero_le]
  unfold scale
  rw [ite_eq_right hne]
  split
  · exact f.τ_le_T
  · exact le_rfl

theorem t_anti : Antitone f.t :=
  fun _ _ h => div_le_div_of_nonneg_right (f.scale_anti h) (by norm_num)

theorem region_anti : Antitone f.region := by
  intro x y h
  by_cases e : f.Thin y
  · rw [region, ite_eq_left e]; exact f.core _
  · have : ¬ f.Thin x := fun h' => e ((f.scale_anti h).trans_lt h')
    rw [show f.region x = Set.univ from ite_eq_right this]
    exact Set.subset_univ _

theorem loss_nonneg : 0 ≤ f.loss m := by
  unfold loss
  split <;> xpay s.weight_pos []

theorem disc_t : discount s/10000 ≤ f.t m :=
  div_le_div_of_nonneg_right (f.disc_le m) (by norm_num)

theorem beat : s.fy (70*s.b') ≤ f.t m :=
  le_trans (by xpay s.weight_pos []) (f.disc_t m)

theorem loss_le : 2*f.loss m ≤ f.t m := by
  unfold loss
  split
  · exact le_trans (by xpay s.weight_pos []) (f.disc_t m)
  · next h =>
    exact le_trans (by xpay s.weight_pos [])
      (div_le_div_of_nonneg_right (le_of_not_gt h) (by norm_num))

end Fare

/-! ### Rates for the jet calculation

Work at run cut `k`, target ink `M` and its fixed scale and
region. Pay an extra bonus for degrees of size above `k`.
-/

namespace Fare

variable (f : Fare σ s b) (k : ℕ) (M : Ink b.Wave)
variable (d : Degree σ) (m : Ink b.Wave)

def bonus :=
  if d = 0 then 0 else
  if k < d.size then 3000*f.t M else 2000*f.t M

def basis := f.net d m + f.wet d + f.bonus k M d

theorem bonus_range : 0 ≤ f.bonus k M d ∧ f.bonus k M d ≤ 3000*f.t M := by
  unfold bonus
  split_ifs <;> constructor <;> rarith [f.tn M]

theorem bonus_ge {d} (hd : d ≠ 0) : 2000*f.t M ≤ f.bonus k M d := by
  rw [bonus, ite_eq_right hd]
  split <;> rarith [f.tn M]

theorem origin : f.basis k M 0 0 = 0 := by
  simp [basis, bonus, f.net_zero, f.wet_dry dry_zero]

theorem bonus_add (e) :
    f.bonus k M (d+e) + room (f.t M) d e ≤ f.bonus k M d + f.bonus k M e := by
  unfold room
  split_ifs with h
  · rcases h with rfl | rfl <;> simp [bonus]
  obtain ⟨a, b⟩ := not_or.mp h
  rarith [f.bonus_ge k M a, f.bonus_ge k M b, f.bonus_range k M (d+e), f.tn M]

theorem split (d e m n) :
    f.basis k M (d+e) (m+n) + room (f.t M) d e ≤ f.basis k M d m + f.basis k M e n := by
  unfold basis
  rarith [f.net_add d e m n, f.wet_add d e, f.bonus_add k M d e]

def depot (D : Degree σ) (z) (hs : s.Valid) (cap : D.size ≤ s.shelves) :
    Office s D M (f.region M) z (f.t M) where
  basis := f.basis k M
  stage := hs
  cap := cap
  nonneg := f.tn M
  beat := f.beat M
  origin := f.origin k M
  split := f.split k M

theorem basis_token (u : Token) (hu : u ≠ .venue) :
    f.basis k M (Degree.ofToken u) 0 ≤ f.W.token s u := by
  rw [basis, f.wet_dry (dry_ofToken _), f.net_token _ hu, add_zero]
  rarith [f.bonus_range k M (Degree.ofToken u), f.top M, f.tn M]

theorem quote : Quotation f.W d m (f.basis k M d m) := by
  rintro rfl
  exact ⟨by rintro rfl; exact (f.origin k M).le, by
    rintro rfl; exact f.basis_token k M _ (by decide), by
    rintro rfl; exact f.basis_token k M _ (by decide)⟩

theorem shift_token (u : Token) (hu : u.Moving) :
    f.basis k M (d + Degree.ofToken u) m ≤
      f.basis k M d m + f.W.sum s (Degree.ofToken (σ := σ) u) 0 := by
  have h := f.split k M d (Degree.ofToken u) m 0
  rw [add_zero] at h
  rw [Wage.sum_token]
  exact (le_add_of_nonneg_right (by unfold room; split <;> rarith [f.tn M])).trans
    (h.trans (by gcongr; exact f.basis_token k M u (by rintro rfl; exact hu)))

theorem shift (j : Degree σ) (hj : j = 0 ∨ TickCost j) :
    f.basis k M (d+j) m ≤ f.basis k M d m + f.W.sum s j 0 := by
  rcases hj with rfl | ⟨t, ht, rfl | ⟨u, hu, rfl⟩⟩
  · simp [Wage.sum_zero]
  · exact f.shift_token k M d m t ht
  · rw [← add_assoc]
    have add := f.W.sum_add s (Degree.ofToken (σ := σ) t) (Degree.ofToken u) 0 0
    rw [add_zero] at add
    rw [add, ← add_assoc]
    exact (f.shift_token k M _ m u hu).trans (add_le_add_left (f.shift_token k M d m t ht) _)

theorem accrued (less : d.size ≤ k) (small : m ≤ M) :
    f.basis k M d m ≤ f.earn d m := by
  rw [basis, bonus, ite_eq_right (not_lt.mpr less), earn]
  split <;> rarith [f.t_anti small, f.tn m]

theorem withholding (pos : d ≠ 0) :
    f.earn d M ≤ f.basis k M d M :=
  add_le_add_right (f.bonus_ge k M pos) _

theorem boosted (less : k < d.size) :
    f.basis k M d M = f.earn d M + 1000*f.t M := by
  have pos : d ≠ 0 := by rintro rfl; simp at less
  rw [basis, bonus, ite_eq_right pos, ite_eq_left less, earn]
  rarith

omit [Finite σ] in
/-- Extend a regional estimate, given support in the thin case. -/
theorem extend {E : Type} [AddCommGroup E] [Prices E] [PriceGroup E] {g g' : K4 → E}
    {X : K4} {z p : ℝ} (loc : X ∈ f.region m → Twin z p (g X) (g' X))
    (h : f.Thin m →
      Function.support g ⊆ Soft.core s ∧ Function.support g' ⊆ Soft.core s) :
    Twin z p (g X) (g' X) := by
  unfold region at loc
  split_ifs at loc with ht
  · by_cases hx : X ∈ Soft.core s
    · exact loc hx
    · rw [show g X = 0 from not_ne_iff.mp fun ne => hx ((h ht).1 ne),
          show g' X = 0 from not_ne_iff.mp fun ne => hx ((h ht).2 ne)]
      exact .zero
  · exact loc trivial

end Fare

/-! ## An agreement

A common induction on the level of the solve. To keep both
warming-up and cooling-down cases in the same logic:

* we specify a downward set of cells (all cells through
  the ceiling suffice in the warm case);
* this constrains where a thin or discounted scale can
  occur;
* the tinted region on which we bill can shrink with ink;
* we paint both solves and their comparison together.
-/

structure Deal (R R' : Engine σ s b) (w w' : ℝ) (n : ℕ)
    (A : Degree σ → Ink b.Wave → Prop) (z : ℝ) (f : Fare σ s b) : Prop where
  valid : R.Valid w
  valid' : R'.Valid w'
  cache : Cache R w n
  cache' : Cache R' w' n
  fit : R.Fitted
  fit' : R'.Fitted
  panel : Panel s b σ
  cap : n ≤ s.shelves
  size {d m} : A d m → d.size ≤ n
  down {D M d m} : A D M → d ≤ D → m ≤ M → A d m
  couple {d m} : A d m → Couple R.toDrive R'.toDrive f.W d z (f.region m)
  dry {d m} : A d m → f.Thin m → d.Dry
  slim {d} : A d 0 → f.Thin 0 → Slim d
  keen {d m} : A d m → f.scale m < rent s → Slim d ∧ (b.Sector s m → Strong s b m)

namespace Deal

variable {R R' : Engine σ s b} {w w' : ℝ} {n : ℕ}
variable {A : Degree σ → Ink b.Wave → Prop} {z : ℝ} {f : Fare σ s b}
variable (j : Deal R R' w w' n A z f)

/-- The invariant at run cut `k`. -/
structure Earned (_ : Deal R R' w w' n A z f) (k : ℕ) : Prop where
  height : k ≤ n
  raw {d m} : A d m → d ≠ 0 → ∀ e,
    At (f.region m) d m z (f.earn d m) (R.run k e) (R'.run k e)

/-- Charges to the induction, besides the station itself. -/
structure Backed : Prop where
  load {d m k} : A d m → d ≠ 0 → j.Earned k → ∀ e,
    Twin z (f.earn d m + 800*f.t m)
      (R.load (R.run k) e d m) (R'.load (R'.run k) e d m)
  ward {d m k} : A d m → d ≠ 0 → j.Earned k → ∀ l e, Rot s b l →
    Twin z (f.earn d m)
      (R.ward (R.run k) l e d m) (R'.ward (R'.run k) l e d m)
  mop {d m} : A d m → ¬d.Dry → j.Earned (d.size-1) →
    Twin z (f.earn d m + 700*f.t m) (R.tide d m) (R'.tide d m) →
    Twin z (f.earn d m + 600*f.t m) (R.tideCorrection d m) (R'.tideCorrection d m)

variable {D d : Degree σ} {M m : Ink b.Wave} {k : ℕ}
include j

theorem barrel (h : A d m) : R.Barrel w n d :=
  j.cache.barrel _ (j.size h)

theorem barrel' (h : A d m) : R'.Barrel w' n d :=
  j.cache'.barrel _ (j.size h)

theorem room (h : A d m) : d.size ≤ s.shelves := (j.size h).trans j.cap

/-! ### Compensation at a station

At run cut k, `call` pays the jet inputs through the current
office. On the metric run we can do this from the invariant
and the through/stub prices (the latter for higher levels
and degree zero); on the through alone from through prices.
On both, positive terms may have to fund a derivative insertion
but this is priced in (`shift`).
-/

theorem ref (k : ℕ) (h : A d M) (m e) :
    At (f.region M) d m z (f.basis k M d m - f.loss M)
      (R.through e) (R'.through e) ∧
    At (f.region M) d m z (f.basis k M d m - f.loss M)
      (R.stub e) (R'.stub e) :=
  j.panel.reference j.valid j.valid' (f.zone M) (j.couple h) (f.quote k M d m) e

theorem reference (h : A d m) (nd : d ≠ 0) (e) :
    At (f.region m) d m z (f.earn d m) (R.through e) (R'.through e) ∧
    At (f.region m) d m z (f.earn d m) (R.stub e) (R'.stub e) := by
  have le : f.earn d m ≤ f.basis 0 m d m - f.loss m := by
    rw [f.boosted _ _ _ (MI.size_pos.mpr nd)]
    rarith [f.tn m, f.loss_le m]
  obtain ⟨p, q⟩ := j.ref 0 h m e
  exact ⟨fun i X hx => (p i X hx).mono le, fun i X hx => (q i X hx).mono le⟩

theorem zero : j.Earned 0 where
  height := Nat.zero_le _
  raw h nd e := (j.reference h nd e).2

theorem input (v : j.Earned k) (h : A d M) (le : m ≤ M) (e) :
    At (f.region M) d m z (f.basis k M d m - f.loss M)
      (R.run k e) (R'.run k e) := by
  intro i X hx
  rcases lt_or_ge k d.size with ht | ht
  · rw [R.run_above e ht, R'.run_above e ht]
    exact (j.ref k h m e).2 i X hx
  obtain rfl | nd := eq_or_ne d 0
  · rw [(j.cache.cut k v.height).base e, (j.cache'.cut k v.height).base e,
      ← R.stub_zero e, ← R'.stub_zero e]
    exact (j.ref k h m e).2 i X hx
  exact (v.raw (j.down h le_rfl le) nd e i X (f.region_anti le hx)).mono
    ((sub_le_self _ (f.loss_nonneg M)).trans (f.accrued k M d m ht le))

variable [RecipeTheory] [GenericTheory] [CargoTheory]

abbrev Return (_ : Deal R R' w w' n A z f) (k : ℕ) (D : Degree σ) (M : Ink b.Wave)
    (e : ℤˣ) (g g' : Spool σ b) : Prop :=
  At (f.region M) D M z (f.basis k M D M - 200*f.t M)
    (R.density (g e)) (R'.density (g' e))
  ∧ ∀ l, Rot s b l →
    At (f.region M) D M z (f.basis k M D M - 200*f.t M)
      (R.bare g l e) (R'.bare g' l e)

theorem call (k : ℕ) (h : A D M) {e : ℤˣ} {g g' : Spool σ b}
    (p : ∀ d, Plate s R.row w e d (g e d))
    (p' : ∀ d, Plate s R'.row w' e d (g' e d))
    (c : R.Manifest w e (g e)) (c' : R'.Manifest w' e (g' e))
    (paid : ∀ d m, A d M → m ≤ M →
      At (f.region M) d m z (f.basis k M d m - f.loss M) (g e) (g' e)) :
    j.Return k D M e g g' := by
  refine (f.depot k M D z j.valid.stage (j.room h)).station
    (fun d m => At (f.region M) d m z (f.basis k M d m - f.loss M - f.loss M)) ?_
    j.valid j.valid' j.fit j.fit' c c' ?_
  · intro d m _ _ _ _ low i X hx
    apply (low i X hx).mono
    change f.basis k M d m - _ ≤ _
    rarith [f.loss_le M]
  intro d m hd hm
  have u := j.down h hd le_rfl
  refine j.panel.jet j.valid j.valid' (f.zone _) (j.room u) (j.couple u) ?_ p p' ?_
  · rintro rfl rfl
    rw [f.origin]
    exact sub_le_self _ (f.loss_nonneg M)
  · rintro a b rfl move i X hx
    exact (paid a m (j.down u le_self_add le_rfl) hm i X hx).mono
      (by rarith [f.shift k M a m b move])

theorem station (h : A D M) (v : j.Earned k) (e) :
    j.Return k D M e (R.run k) (R'.run k) := by
  have u := j.cache.cut k v.height
  have u' := j.cache'.cut k v.height
  exact j.call k h (u.fine e) (u'.fine e) (u.manifest j.valid e) (u'.manifest j.valid' e)
    fun _ _ a le => j.input v a le e

theorem station_ref (k : ℕ) (h : A D M) (e) :
    j.Return k D M e R.through R'.through :=
  j.call k h (j.valid.through e) (j.valid'.through e)
    (j.valid.through_manifest e) (j.valid'.through_manifest e)
    fun _ m a _ => (j.ref k a m e).1

theorem source_region (support : j.Backed)
    (h : A d m) (nd : d ≠ 0) (v : j.Earned (d.size-1)) (e) :
    At (f.region m) d m z (f.earn d m + 800*f.t m) (R.source e) (R'.source e) := by
  intro i X hx
  have rate := f.boosted (d.size-1) m d (Nat.sub_one_lt (MI.size_pos.mpr nd).ne')
  exact (((j.station h v e).1 i X hx).sub ((j.station_ref _ h e).1 i X hx)).mono
      (by rarith [rate]) |>.add (((support.load h nd v e).apply i).apply X)

theorem current_region (support : j.Backed)
    (h : A d m) (v : j.Earned n) {l} (hl : Rot s b l) (e) :
    At (f.region m) d m z (f.net d m + 1800*f.t m)
      ((R.solve n).theta l e) ((R'.solve n).theta l e) := by
  intro i X hx
  obtain rfl | nd := eq_or_ne d 0
  · rw [j.cache.theta_zero l e hl, j.cache'.theta_zero l e hl]
    exact .zero
  have le := f.withholding n m d nd
  have gain := f.gain d m
  exact (((j.station h v e).2 l hl i X hx).mono (by rarith [gain, le])).add
    ((((support.ward h nd v l e hl).apply i).apply X).mono (by rarith [gain, f.tn m]))

/-! ### Prism response

Whenever either response contributes we have:

* a positive degree;
* if on the thinner tariff, nonempty ink;
* adequate tariff even in the keen case, by slowness
  in the inventory.

Hence we can price both responses along with the
comparison, or all are zero.
-/

section
omit [RecipeTheory] [GenericTheory] [CargoTheory]

theorem strike (h : A d m) (a : Atom b) :
    Twin z (f.W.strike a) (R.row.strike a) (R'.row.strike a) :=
  let g := j.couple h
  ⟨by simpa using g.first.strike a, by simpa using g.second.strike a, g.diff.strike a⟩

theorem goal (h : A d m) (e i) :
    Twin z (f.earn d m + 800*f.t m) (R.goal e d m i) (R'.goal e d m i) := by
  unfold Drive.goal
  cases hm : prescriber b e d m with
  | none => exact .zero
  | some a =>
    apply (((j.strike h a).apply i)).mono
    obtain ⟨rfl, rfl, _⟩ := prescriber_some.mp hm
    have s : f.τ = 10000*f.t {a} := by simp [Fare.t, Fare.scale]; rarith
    unfold toll Fare.earn
    rw [f.net_strike, f.wet_dry (dry_ofToken _)]
    rarith [s, f.tn {a}]

variable [PrismTheory]

theorem eligible (h : A d m) {Q : Engine σ s b} {w₀}
    (v : Q.Valid w₀) (cache : Cache Q w₀ n)
    {e i} (ne : Q.casted e d m i ≠ 0) :
    d ≠ 0 ∧ (f.Thin m → (lens s d).Brief b m) ∧
      Prism.Pays s b (lens s d) m i (f.scale m) := by
  have need (p : Q.source e d m i = 0) : Q.goal e d m i ≠ 0 := by
    intro q
    apply ne
    rw [Engine.casted_eq, p, q]
    exact (v.laws.casting (lens_valid ..)).cast_zero ..
  have inv : Inventory s Q.row w₀ e d m i := by
    obtain p|p := eq_or_ne (Q.source e d m i) 0
    · exact v.goal_inventory (need p)
    · exact ((cache.barrel _ (j.size h)).source e).stock _ _ p
  have nonempty (hd : d.Dry) (sl : Slim d) : m ≠ 0 := by
    rintro rfl
    have p := cache.source_slim d (j.size h) hd sl e
    rcases Q.goal_cases e d 0 with q|⟨a, q, _⟩
    · exact need (congrFun p i) (congrFun q i)
    · simp at q
  have br (ht : f.Thin m) : (lens s d).Brief b m := by
    refine ⟨j.dry h ht, ?_⟩
    rintro rfl
    exact nonempty (j.dry h ht) (j.slim h ht) rfl
  refine ⟨?_, br, ?_⟩
  · rintro rfl
    exact nonempty dry_zero slim_zero inv.count.empty
  by_cases ht : f.Thin m
  · refine .inr ⟨br ht, ?_⟩
    rcases le_or_gt (rent s) (f.scale m) with r | r
    · exact .inl r
    · obtain ⟨sl, strong⟩ := j.keen h r
      exact .inr ⟨f.disc_le m, fun l => ⟨inv.slow (j.dry h ht) (.inl sl), strong l.sector⟩⟩
  · exact .inl (le_of_not_gt ht)
end

theorem source (support : j.Backed)
    (h : A d m) (nd : d ≠ 0) (br : f.Thin m → (lens s d).Brief b m)
    (v : j.Earned (d.size-1)) (e i) :
    Twin z (f.earn d m + 800*f.t m) (R.source e d m i) (R'.source e d m i) := by
  refine Twin.pi_iff.mpr fun X => ?_
  exact f.extend m (j.source_region support h nd v e i X) fun ht =>
    ⟨((j.barrel h).entry e m i).core (br ht), ((j.barrel' h).entry e m i).core (br ht)⟩

variable [PrismTheory] (back : j.Backed)
include back

theorem response (h : A d m) (v : j.Earned (d.size-1)) (e i) :
    Twin z (f.earn d m + 700*f.t m) (R.casted e d m i) (R'.casted e d m i) := by
  by_cases zero : R.casted e d m i = 0 ∧ R'.casted e d m i = 0
  · rw [zero.1, zero.2]
    exact .zero
  obtain ⟨nd, br, pay⟩ := (not_and_or.mp zero).elim
    (j.eligible h j.valid j.cache) (j.eligible h j.valid' j.cache')
  have twin : Twin z _ (_, _) (_, _) := Twin.prod_iff.mpr ⟨j.source back h nd br v e i, j.goal h e i⟩
  have a := j.valid.laws.casting (lens_valid s d)
  have a' := j.valid'.laws.casting (lens_valid s d)
  have b := (j.barrel h).entry e m i
  have b' := (j.barrel' h).entry e m i
  exact bundle (a.price_cast e pay b twin.left) (a'.price_cast e pay b' twin.right)
    (a.lip_cast e j.valid'.toValid (j.couple h).close pay b b' twin.left twin.gap)
    (by change _ ≤ _ - f.t m; rarith [f.tn m])

theorem draft (h : A d m) (v : j.Earned (d.size-1)) (e i) :
    Twin z (f.earn d m + 600*f.t m)
      (R.draft (R.prior d) e d m i) (R'.draft (R'.prior d) e d m i) := by
  have resp e i := (Twin.prod_iff.mp (j.response back h v e i)).1
  have main := (resp e i).mono (q := f.earn d m + 600*f.t m) (by rarith [f.tn m])
  by_cases hd : d.Dry
  · rw [(j.barrel h).dry e hd, (j.barrel' h).dry e hd]; exact main
  · unfold Engine.draft
    split_ifs with he
    · subst e
      exact main.add ((back.mop h hd v (Twin.pi_iff.mpr (resp 1))).apply i)
    · exact main

theorem bind (h : A d m) (v : j.Earned (d.size-1)) (e i) :
    Twin z (f.earn d m)
      (R.bind (lens s d) m i (R.draft (R.prior d) e d m i))
      (R'.bind (lens s d) m i (R'.draft (R'.prior d) e d m i)) := by
  have a := ((j.barrel h).draft e).tine j.valid.row.width (j.room h) m i
  have a' := ((j.barrel' h).draft e).tine j.valid'.row.width (j.room h) m i
  have t := j.draft back h v e i
  exact bundle (j.valid.laws.price_bind _ a t.left) (j.valid'.laws.price_bind _ a' t.right)
    (j.valid.laws.lip_bind _ j.valid'.toValid (j.couple h).close.1 a a' t.left t.gap)
    (by rarith [f.disc_t m, f.tn m])

omit back [RecipeTheory] [GenericTheory] [CargoTheory] in
theorem stitch (h : A d m) (e i) :
    Twin z (f.earn d m) (R.stitch e d m i) (R'.stitch e d m i) := by
  unfold Drive.stitch
  split
  · next eq =>
    have a := j.valid.row.thread i
    have a' := j.valid'.row.thread i
    have g := j.couple h
    have t : Twin z f.W.needle (R.row.needle i) (R'.row.needle i) :=
      ⟨by simpa using g.first.needle.apply i, by simpa using g.second.needle.apply i, g.diff.needle.apply i⟩
    refine bundle (j.valid.laws.price_needle e a t.left) (j.valid'.laws.price_needle e a' t.right)
      (j.valid.laws.lip_needle e j.valid'.toValid g.close.1 a a' t.left t.gap) ?_
    obtain ⟨rfl, rfl⟩ := eq
    have le : overhead s ≤ f.scale 0 := le_of_not_gt fun ht => by
      have sl := (j.slim h ht).2
      simp at sl
    rw [Fare.earn, f.net_token _ (by decide), Wage.token, f.wet_dry (dry_ofToken _)]
    have toll : overhead s / 10000 ≤ f.t 0 := by unfold Fare.t; gcongr
    rarith [toll, f.top 0, f.tn 0]
  · exact .zero

/-! ### Induction -/

theorem top (h : A d m) (nd : d ≠ 0) (v : j.Earned (d.size-1)) (e) :
    At (f.region m) d m z (f.earn d m) (R.run d.size e) (R'.run d.size e) := by
  intro i X hx
  rw [R.run_top e nd, R'.run_top e nd]
  exact ((j.reference h nd e).2 i X hx).add
    (((j.bind back h v e i).add (j.stitch h e i)).apply X)

theorem earns (hk : k ≤ n) : j.Earned k := by
  induction k with
  | zero => exact j.zero
  | succ k ih =>
    have prev := ih (Nat.le_of_succ_le hk)
    refine ⟨hk, ?_⟩
    intro d m h nd e
    by_cases level : d.size = k+1
    · rw [← level]
      exact j.top back h nd (by simpa [level] using prev) e
    intro i X hx
    rw [Engine.run_step, Engine.run_step, ite_eq_right level, ite_eq_right level]
    exact prev.raw h nd e i X hx

/-! ### Settling readouts

Besides meeting the target on readings, there is
room to spare on the fields. The positive margin is used
for the integration fees.
-/

theorem sec (h : A d m) (i) :
    Twin z (f.net d m) ((R.solve n).sec d m i) ((R'.solve n).sec d m i) := by
  have le := (Nat.sub_le _ 1).trans (j.size h)
  exact (Twin.prod_iff.mp (j.response back h (j.earns back le) (reader s b m i) i)).2.mono
    (by rarith [f.gain d m, f.tn m])

theorem pay (h : A d m) (i a) :
    Twin z (f.net d m) ((R.solve n).pay d m i a) ((R'.solve n).pay d m i a) := by
  change Twin _ _
    (R.pay (R.solve n).sec a d m i)
    (R'.pay (R'.solve n).sec a d m i)
  unfold Drive.pay
  split
  · next ok =>
    have lt := j.down h (tsub_le_self (a := d) (b := toll b a))
        (tsub_le_self (a := m) (b := {a}))
    have term k := ((j.strike h a).apply k).mul (j.sec back lt (i-k))
    have pack := j.barrel lt
    have pack' := j.barrel' lt
    let left : LiftsOn (fun k => (a, k)) s.beats.set := (LiftsOn.const a).pair .id
    let right : LiftsOn (fun k => (m-{a}, i-k)) s.beats.set :=
      (LiftsOn.const _).pair ((LiftsOn.const i).sub .id)
    have g := f.net_add (d-toll b a) (toll b a) (m-{a}) {a}
    rw [tsub_add_cancel_of_le ok.2.1, tsub_add_cancel_of_le (Multiset.singleton_le.mpr ok.1),
        f.net_strike] at g
    have le : s.fy (70*s.b') ≤ f.τ := le_trans (by xpay s.weight_pos []) f.disc
    exact (Twin.beats
      ((left.post j.valid.row.lifts_strike).mul (right.post pack.lifts_sec))
      ((left.post j.valid'.row.lifts_strike).mul (right.post pack'.lifts_sec))
      (fun k _ => term k)).mono (by rarith [g, le])
  · exact .zero

theorem ww [IntegrationTheory] (h : A d m) (i) {l} (hl : Rot s b l) :
    Twin z (f.net d m) ((R.solve n).ww d m i l) ((R'.solve n).ww d m i l) := by
  have paid e X (hx : X ∈ Soft.core s) :=
    j.current_region back h (j.earns back le_rfl) hl e i X (f.core m hx)
  let lift : Lifts (fun X : K4 => (m, i, X)) :=
    (LiftsOn.const m).pair ((LiftsOn.const i).pair .id)
  have h₁ e : Lifts ((R.solve n).theta l e d m i) :=
    lift.post ((j.barrel h).theta l e hl).lifts
  have h₂ e : Lifts ((R'.solve n).theta l e d m i) :=
    lift.post ((j.barrel' h).theta l e hl).lifts
  have s := j.valid.stage
  exact bundle (Drive.ww_fee s h₁ fun e X hx => (paid e X hx).left)
    (Drive.ww_fee s h₂ fun e X hx => (paid e X hx).right)
    (Drive.ww_sub_fee s (fun e => (h₁ e).sub (h₂ e)) fun e X hx => (paid e X hx).gap)
    (by rarith [f.disc_t m, f.tn m])

theorem jump [BarkTheory] (h : A d m) (i) :
    Twin z (f.net d m) ((R.solve n).jump d m i) ((R'.solve n).jump d m i) := by
  have c := j.cache.cut n le_rfl
  have c' := j.cache'.cut n le_rfl
  rw [Engine.solve_jump, Engine.solve_jump]
  split
  · have t := c.diff_tine j.valid (j.room h) m i
    have t' := c'.diff_tine j.valid' (j.room h) m i
    have loc (X) (hx : X ∈ Soft.core s) : Twin z (f.earn d m)
        ((R.run n 1 d m i - R.run n (-1) d m i) X)
        ((R'.run n 1 d m i - R'.run n (-1) d m i) X) := by
      obtain rfl | nd := eq_or_ne d 0
      · simp [c.base, c'.base, Drive.constant]
      have paid e := (j.earns back le_rfl).raw h nd e i X (f.core m hx)
      exact (paid _).sub (paid _)
    exact bundle
      (j.valid.laws.price_mark t (fun X hx => (loc X hx).left))
      (j.valid'.laws.price_mark t' (fun X hx => (loc X hx).right))
      (j.valid.laws.lip_mark j.valid'.toValid (j.couple h).close.1 t t'
        (fun X hx => (loc X hx).left)
        (fun X hx => (loc X hx).gap))
      (by rarith [f.gain d m, f.disc_t m, f.tn m])
  · exact .zero

omit j back [RecipeTheory] [PrismTheory] [CargoTheory] [GenericTheory] in
theorem core_metric (c : Cache R w n) (hd : d.Dry) (ne : m ≠ 0) (e i) :
    Function.support (R.run n e d m i) ⊆ Soft.core s := by
  have loc := ((c.cut n le_rfl).short e d m i).core ⟨hd, ne⟩
  simpa [Drive.through, Drive.constant_def, Drive.active_def, Drive.exterior, ne] using loc

theorem metric (h : A d m) (nd : d ≠ 0) (e i) {X : K4}
    (hx : m = 0 → X ∈ f.region m) :
    Twin z (f.net d m) ((R.solve n).g e d m i X) ((R'.solve n).g e d m i X) := by
  refine Twin.mono ?_ (le_trans (by rarith [f.tn m]) (f.gain d m))
  have loc := (j.earns back le_rfl).raw h nd e i X
  by_cases ne : m = 0
  · exact loc (hx ne)
  exact f.extend m loc fun ht =>
    ⟨core_metric j.cache (j.dry h ht) ne e i, core_metric j.cache' (j.dry h ht) ne e i⟩

theorem current (h : A d m) {l} (hl : Rot s b l) (e i) {X : K4}
    (hx : m = 0 → X ∈ f.region m) :
    Twin z (f.net d m) ((R.solve n).theta l e d m i X) ((R'.solve n).theta l e d m i X) := by
  refine Twin.mono (p := f.net d m + 1800*f.t m) ?_ (by rarith [f.tn m])
  have loc := j.current_region back h (j.earns back le_rfl) hl e i X
  by_cases ne : m = 0
  · exact loc (hx ne)
  exact f.extend m loc fun ht =>
    ⟨j.cache.theta_core hl e d m (j.size h) (j.dry h ht) ne i,
     j.cache'.theta_core hl e d m (j.size h) (j.dry h ht) ne i⟩

variable [IntegrationTheory] [BarkTheory]

theorem read (h : A d m) (i x) (hx : Path.Allowed s x) :
    Twin z (f.net d m) ((R.solve n).read d m i x) ((R'.solve n).read d m i x) := by
  cases x with
  | ww _ => exact j.ww back h i hx
  | jump a => exact (j.jump back h i).apply a
  | pay a => exact j.pay back h i a

theorem settle (h : A d m) {U : Set K4} (u : m = 0 → U ⊆ f.region m) :
    (R.solve n).Paid s U d m (f.net d m) ∧
      (R.solve n - R'.solve n).Paid s U d m (f.net d m + z) := by
  have g e i X nd (hx : X ∈ U ∨ m ≠ 0) :=
    j.metric back h nd e i (fun eq => u eq (hx.resolve_right (not_not.mpr eq)))
  have t l e i X hl (hx : X ∈ U) :=
    j.current back h (l := l) hl e i (fun eq => u eq hx)
  exact
    ⟨{ read i x hx := (j.read back h i x hx).left
       g e i X nd hx := (g e i X nd hx).left
       sec i := (j.sec back h i).left
       theta l e i X hl hx := (t l e i X hl hx).left },
     { read i x hx := (j.read back h i x hx).gap
       g e i X nd hx := (g e i X nd hx).gap
       sec i := (j.sec back h i).gap
       theta l e i X hl hx := (t l e i X hl hx).gap }⟩

end Deal

/-! ## Cold tree

Here there is no backing cost, but we want cheap
rates for favorable targets. The general induction
can simply be run on their downward set.
-/

variable {R R' : Drive s b} {w w' z : ℝ} {W : Wage b}

theorem pays_refl {U : Set K4} :
    W.Pays (R.row - R.row) U z where
  strike a := by change Price _ (R.row.strike a - R.row.strike a); simp
  pace a := by change Price _ (R.row.pace a - R.row.pace a); simp
  reset X _ := by change Price _ (R.row.reset X - R.row.reset X); simp
  thru := by change Price _ (R.row.thru - R.row.thru); simp
  needle := by change Price _ (R.row.needle - R.row.needle); simp

namespace Ice

open Cold
variable {D : Degree Empty} {M : Ink b.Wave} {τ T : ℝ} {U : Set K4}
variable (fee : Tariff s b D M τ T U)

include fee

theorem range : discount s ≤ τ ∧ τ < overhead s := by
  rcases fee.wave with rfl | ⟨rfl, _⟩ <;> xpay s.weight_pos []

variable (W)

def fare : Fare Empty s b where
  W := W
  τ := τ
  T := T
  moisture := 0
  net d m := W.sum s d m - chargeFee τ T d m
  disc := (range fee).1
  τ_le_T := by
    rcases fee.token with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
    · exact (range fee).2.le
    · exact le_rfl
  moisture_nonneg := le_rfl
  net_add d e m n := by rw [Wage.sum_add, chargeFee_add]; rarith
  net_token u _ := by rw [Wage.sum_token, chargeFee_token]
  net_strike a := by rw [Wage.sum_strike, chargeFee_strike]

theorem region : (fare W fee).region 0 = U := by
  simp only [Fare.region, Fare.Thin, Fare.scale, ite_true, fare]
  have ht := (range fee).2
  rcases fee.token with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact ite_eq_right (lt_irrefl _)
  · exact ite_eq_left ht

variable {W}

theorem reduce {r : Row b} {m : Ink b.Wave} (h : W.Pays r U z) :
    W.Pays r ((fare W fee).region m) z :=
  have incl : (fare W fee).region m ⊆ U := ((fare W fee).region_anti zero_le).trans (region W fee).le
  { h with reset := fun X hx => h.reset X (incl hx) }

variable (ice : Ice s b)
include ice

theorem deal (size : D.size ≤ s.shelves) (v : R.Valid w) (v' : R'.Valid w')
    (p : W.Pays R.row U) (p' : W.Pays R'.row U)
    (near : Near R.toPrism R'.toPrism D z) (diff : W.Pays (R.row-R'.row) U z) :
    Deal R.kiln R'.kiln w w' s.shelves (fun d m => d ≤ D ∧ m ≤ M) z (fare W fee) where
  valid := v
  valid' := v'
  cache := ice.cache v
  cache' := ice.cache v'
  fit := R.kiln_fitted
  fit' := R'.kiln_fitted
  panel := ice.panel
  cap := le_rfl
  size h := (MI.size_mono h.1).trans size
  down h a b := ⟨a.trans h.1, b.trans h.2⟩
  couple {d} _ h := {
    close := ⟨near.pilot, near.rho, near.delta⟩
    shift := fun ne => near.shift (fun e => ne <|
      Nat.eq_zero_of_le_zero ((h.1 (.inl .shift)).trans e.le))
    first := reduce fee p
    second := reduce fee p'
    diff := reduce fee diff }
  dry _ _ := Degree.dry_empty _
  slim h ht := by
    rcases fee.token with ⟨rfl, _⟩ | ⟨sl, _⟩
    · simp [Fare.Thin, Fare.scale, fare] at ht
    · exact sl.smaller h.1
  keen {d m} h lt := by
    rcases fee.wave with rfl | ⟨_, sl, hk⟩
    · unfold Fare.scale at lt
      split at lt
      · exact (not_lt_of_ge (fare W fee).τ_le_T lt).elim
      · exact (lt_irrefl _ lt).elim
    · exact ⟨sl.smaller h.1, hk m h.2⟩

variable [RecipeTheory] [GenericTheory] [CargoTheory]
variable [PrismTheory] [BarkTheory] [IntegrationTheory]

theorem settle (size : D.size ≤ s.shelves) (v : R.Valid w) (v' : R'.Valid w')
    (p : W.Pays R.row U) (p' : W.Pays R'.row U)
    (near : Near R.toPrism R'.toPrism D z) (diff : W.Pays (R.row-R'.row) U z) :
    (R.brew R.row).Paid s U D M ((fare W fee).net D M) ∧
    (R.brew R.row - R'.brew R'.row).Paid s U D M ((fare W fee).net D M + z) :=
  (ice.deal fee size v v' p p' near diff).settle
    { load := fun _ _ _ _ => .zero
      ward := fun _ _ _ _ _ _ => .zero
      mop := fun _ nd => (nd (Degree.dry_empty _)).elim }
    ⟨le_rfl, le_rfl⟩
    (by rintro rfl; exact (region W fee).ge)

omit fee in
theorem wallet (v : R.Valid w) : Cold.Wallet R.toPrism R.row where
  paid _ _ size _ _ _ fee _ p :=
    (ice.settle (z := 0) fee size v v p p
      ⟨by simp [Soft.ClosePilot], by simp, by simp, fun _ => by simp⟩ pays_refl).1
  lip _ _ size _ _ _ fee _ _ _ _ _ v' row' p p' near diff :=
    (ice.settle (R' := ⟨_, _⟩) fee size v ⟨v', row'⟩ p p' near diff).2

end Ice

/-! ## Warming up

Take one, higher fee for all ink and tokens.
There is now also a per-wet-cell premium to earn,
twice `eta`. To protect it through the radial
constraint correction we have to do another
codec estimate, for the load lamp.
-/

variable {c : Chamber}

structure Hearth (R R' : Drive s b) (c : Chamber) (w z : ℝ) (W : Wage b) : Prop where
  wax : Wax s b c
  warm : R.Warm c w
  warm' : R'.Warm c w
  near : Warm.Near R R' z
  left : W.Pays R.row
  right : W.Pays R'.row
  diff : W.Pays (R.row-R'.row) Set.univ z

namespace Hearth

variable (s c W)

def fare : Fare (Stamp c) s b where
  W := W
  T := hotFee s
  τ := hotFee s
  moisture := 2*c.eta
  net := W.net s c
  disc := by xpay s.weight_pos []
  τ_le_T := le_rfl
  moisture_nonneg := by xpay c.z.pos []
  net_add := W.net_add s c
  net_token t h := by simp [W.net_token, Wage.bill, h]
  net_strike := W.net_strike s c

abbrev chip := hotFee s / 10000

variable (d : Degree (Stamp c)) (m : Ink b.Wave)

theorem scale : (fare s W c).scale m = hotFee s := by simp [Fare.scale, fare]
theorem t : (fare s W c).t m = chip s := by rw [Fare.t, scale]

theorem cn : 0 ≤ chip s := by xpay s.weight_pos []

theorem thick : ¬(fare s W c).Thin m := by
  rw [Fare.Thin, scale]
  exact not_lt_of_ge (by xpay s.weight_pos [])

theorem region : (fare s W c).region m = Set.univ := ite_eq_right (thick s W c m)

theorem lower :
    W.net s c d m + hotFee s / 8 ≤ (fare s W c).earn d m := by
  refine le_trans ?_ ((fare s W c).gain d m)
  rw [t]
  exact add_le_add_right (by xpay s.weight_pos []) _

theorem upper :
    (fare s W c).earn d m ≤ W.net s c d m + 2*c.eta + 2000*chip s := by
  rw [Fare.earn, t]
  refine add_le_add_left (add_le_add_right ?_ _) _
  unfold Fare.wet
  split
  · exact (fare s W c).moisture_nonneg
  · exact le_rfl

variable {s c W d m} (h : Hearth R R' c w z W)
include h

theorem ample : 10000*chip s ≤ c.eta := by
  obtain ⟨_, _, v⟩ := h.warm.ticket
  xpay s.weight_pos [v.currency.future, v.currency.advance]

theorem cache : WarmCache R c w := h.wax.cache h.warm
theorem cache' : WarmCache R' c w := h.wax.cache h.warm'
theorem bulb : Bulb R c R' := h.wax.bulb h.warm h.warm' h.near.fixed

theorem deal :
    Deal (R.stove c) (R'.stove c) w w (cap c)
      (fun d _ => d.size ≤ cap c) z (fare s W c) where
  valid := h.warm.valid
  valid' := h.warm'.valid
  cache := h.cache.toCache
  cache' := h.cache'.toCache
  panel := h.wax.panel
  fit := R.stove_fitted c
  fit' := R'.stove_fitted c
  cap := h.wax.shelves
  size := id
  down hd a _ := (MI.size_mono a).trans hd
  couple _ := by
    rw [region]
    refine ⟨?_, ?_, h.left, h.right, h.diff⟩
    · change R.Close R'.toPrism _
      rw [h.near.fixed]
      simp [Prism.Close, Soft.ClosePilot]
    · intro _
      change Price _ (R.delta-R'.delta)
      simp [h.near.fixed]
  dry {d m} _ ht := (thick s W c m ht).elim
  slim _ ht := (thick s W c 0 ht).elim
  keen _ lt := by
    rw [scale] at lt
    exact (not_lt_of_ge (by xpay s.weight_pos []) lt).elim

/-! ### Returns from loading -/

theorem phase [FaintTheory] (m) : Chamber.PhaseNear s R.speed R'.speed m z := by
  let motion := FaintTheory.motion h.warm.stage h.warm.speed h.warm.row.width.full
  have dc : R.speed.dc m.word = R'.speed.dc m.word := by
    simp [Speed.dc, Speed.part, Drive.speed, h.near.pace, h.near.fixed]
  have p (a i) : Price (z + s.fy (s.v 235.52)) (R.speed.entry a i - R'.speed.entry a i) := by
    simp only [Drive.speed, h.near.fixed, add_sub_add_right_eq_sub]
    exact (h.near.price.apply a).apply i
  have low : s.fy (s.v 235.51) ≤ s.fy (s.v 235.52) := by xpay s.weight_pos []
  exact fun t => (motion.lip h.warm'.speed _ dc p t).mono (by rarith [low])

variable {k : ℕ}

theorem coal (v : h.deal.Earned k) (e d m) (hd : d.size ≤ cap c) :
    Twin z ((fare s W c).earn d m) (coalAt R c k e d m) (coalAt R' c k e d m) := by
  obtain rfl | nd := eq_or_ne d 0
  · rw [(h.cache.bundle k v.height).zero e, (h.cache'.bundle k v.height).zero e]
    exact .zero
  refine Twin.pi_iff.mpr fun i => Twin.pi_iff.mpr fun X => ?_
  have hx : X ∈ (fare s W c).region m := by rw [region]; trivial
  exact (v.raw hd nd e i X hx).sub ((h.deal.reference hd nd e).1 i X hx)

theorem amber (v : h.deal.Earned k) :
    Amber.Pay s c W (hotFee s / 8) (coalAt R c k) ∧
    Amber.Pay s c W (hotFee s / 8) (coalAt R' c k) ∧
    Amber.Pay s c W (hotFee s / 8 + z) (coalAt R c k - coalAt R' c k) := by
  have t e d m hd := (h.coal v e d m hd).mono (lower s W c d m)
  refine ⟨fun e d m hd => (t e d m hd).left, fun e d m hd => (t e d m hd).right,
    fun e d m hd => ?_⟩
  rw [← add_assoc]
  exact (t e d m hd).gap

theorem supplies [FaintTheory] (v : h.deal.Earned k) (e d m) (hd : d.size ≤ cap c) :
    Twin z (W.net s c d m + 10*c.eta)
      (spillAt R c k e d m) (spillAt R' c k e d m) ∧
    ∀ l, Rot s b l →
      Twin z (W.net s c d m + 10*c.eta)
        (R.rotor c (coalAt R c k) l e d m) (R'.rotor c (coalAt R' c k) l e d m) := by
  obtain ⟨p, q, r⟩ := h.amber v
  have clear := h.cache.amber k v.height
  have t := clear.earns p
  have u := (h.cache'.amber k v.height).earns q
  have lip := clear.lip h.warm' (h.cache'.bundle k v.height) p q r (fun m _ => h.phase m)
  refine ⟨⟨t.spill e d m hd, u.spill e d m hd, ?_⟩,
    fun l hl => ⟨t.rotor l hl e d m hd, u.rotor l hl e d m hd, ?_⟩⟩
  · rw [add_assoc]
    exact lip.spill e d m hd
  · rw [add_assoc]
    exact lip.rotor l hl e d m hd

/-! ### The lamp calculation

Use another office, with a different basis:
two units of eta in *all* positive degrees,
still higher (3.5) for levels above the current run cut.
This is affordable because:

* the lamp, unlike the station jet, can ignore dry
  terms in the metric correction;
* wet terms above the run cut are zero;
* density loads are paid even more generously (ten).
-/

section
omit h
variable (c)

def light (k : ℕ) (d : Degree (Stamp c)) :=
  if d = 0 then 0 else if k < d.size then 7*c.eta/2 else 2*c.eta

theorem light_le (d : Degree (Stamp c)) : light c k d ≤ 7*c.eta/2 := by
  unfold light; split_ifs <;> xpay c.z.pos []

theorem light_ge {d : Degree (Stamp c)} (nd : d ≠ 0) : 2*c.eta ≤ light c k d := by
  rw [light, ite_eq_right nd]
  split <;> xpay c.z.pos []

theorem dark (R : Drive s b) {d : Degree (Stamp c)} (wet : ¬ d.Dry)
    (above : k < d.size) :
    coalAt R c k 1 d = 0 := by
  have ne : d ≠ Degree.ofToken .thru := by rintro rfl; exact wet (dry_ofToken _)
  change (R.stove c).run k 1 d - R.through 1 d = 0
  rw [Engine.run_above _ _ above]
  change R.stub 1 d - _ = _
  ext m i X : 3
  simp [Drive.stub, Drive.exterior, ne]
end

theorem light_add (d e : Degree (Stamp c)) :
    light c k (d+e) + room (chip s) d e ≤ light c k d + light c k e := by
  unfold room
  split_ifs with q
  · rcases q with rfl | rfl <;> simp [light]
  obtain ⟨nd, ne⟩ := not_or.mp q
  rarith [light_le c (k := k) (d+e), light_ge c (k := k) nd, light_ge c (k := k) ne, h.ample, cn s]

def tower (k : ℕ) {D : Degree (Stamp c)} (capD : D.size ≤ cap c) (M : Ink b.Wave) :
    Office s D M Set.univ z (chip s) where
  basis d m := W.net s c d m + light c k d
  split d e m n := by rarith [W.net_add s c d e m n, h.light_add (k := k) d e]
  origin := by simp [W.net_zero, light]
  stage := h.warm.stage
  cap := capD.trans h.wax.shelves
  nonneg := cn s
  beat := by xpay s.weight_pos []

variable {D : Degree (Stamp c)} {M : Ink b.Wave} (capD : D.size ≤ cap c)

theorem finance (v : h.deal.Earned k)
    (hd : d.size ≤ cap c) (wet : ¬ d.Dry) :
    Twin z (W.net s c d m + light c k d)
      (coalAt R c k 1 d m) (coalAt R' c k 1 d m) := by
  by_cases above : k < d.size
  · rw [dark c _ wet above, dark c _ wet above]
    exact .zero
  apply (h.coal v 1 d m hd).mono
  have nd : d ≠ 0 := by rintro rfl; exact wet dry_zero
  rw [Fare.earn, t, Fare.wet, ite_eq_right wet, light, ite_eq_right nd, ite_eq_right above]
  exact le_add_of_nonneg_right (by rarith [cn s])

variable [GenericTheory]

theorem lamp (v : h.deal.Earned k) :
    Sheet.Pairs ((h.tower k capD M).lane.Trades 1)
      (R.lamp c (coalAt R c k)) (R'.lamp c (coalAt R' c k)) := by
  refine (h.tower k capD M).sheet
    (fun d m x y => Twin z (W.net s c d m + light c k d - thickLoss s) (x d m) (y d m)) ?_ ?_
  · intro d m _ _ _ _ t i X _
    exact ((t.apply i).apply X).mono (sub_le_sub le_rfl (by xpay s.weight_pos []))
  · intro d m hd _
    have small := (MI.size_mono hd).trans capD
    exact h.bulb.lamp v.height small (by rintro rfl rfl; simp [W.net_zero, light]) (h.finance v small)

variable [FaintTheory]

theorem gas (v : h.deal.Earned k) (i j) :
    (h.tower k capD M).lane.Trades 1
      (Drive.gas c (spillAt R c k) i j) (Drive.gas c (spillAt R' c k) i j) := by
  apply (h.tower k capD M).send
  intro d m le _ a X _
  have small := (MI.size_mono le).trans capD
  simp only [Drive.gas, cord, Matrix.of_apply, ite_eq_left small]
  apply ((((h.supplies v 1 d m small).1.apply a).apply X).entry i j).mono
  change W.net s c d m + light c k d - _ ≤ _
  rarith [light_le c (k := k) d, h.ample, cn s]

variable [RecipeTheory]

include capD in
theorem meter (v : h.deal.Earned k) (above : k < D.size) (j) :
    Twin z ((fare s W c).earn D M + 700*(fare s W c).t M + c.eta)
      (meterAt R c k j D M) (meterAt R' c k j D M) := by
  let o := h.tower k capD M
  have g := o.read (by decide) (o.lane.meter
    (h.cache.flare k v.height) (h.cache'.flare k v.height) o.rebate (h.lamp capD v) (h.gas capD v) j)
  have nd : D ≠ 0 := MI.size_pos.mp ((Nat.zero_le k).trans_lt above)
  refine Twin.pi_iff.mpr fun i => Twin.pi_iff.mpr fun X => (g i X trivial).mono ?_
  change _ ≤ W.net s c D M + light c k D - _
  rw [t, light, ite_eq_right nd, ite_eq_left above]
  rarith [upper s W c D M, h.ample, cn s]

theorem backed : h.deal.Backed where
  load {d m _} hd _ v e := (h.supplies v e d m hd).1.mono (by
    rw [t]; rarith [upper s W c d m, h.ample, cn s])
  ward {d m _} hd _ v l e hl := ((h.supplies v e d m hd).2 l hl).mono
    (by rarith [upper s W c d m, h.ample, cn s])
  mop {d m} hd wet v p := by
    have nd : d ≠ 0 := by rintro rfl; exact wet dry_zero
    have above := Nat.sub_one_lt (MI.size_pos.mpr nd).ne'
    apply (h.bulb.mop hd wet p (h.meter hd v above)).mono
    have le : Soft.toll s ≤ chip s := by xpay s.weight_pos []
    rw [t]; rarith [le, cn s]

variable [CargoTheory] [PrismTheory] [BarkTheory] [IntegrationTheory]

theorem settle :
    Warm.Paid s c W (R.tree c) (R.coal c) 0 ∧
    Warm.Paid s c W (R.tree c - R'.tree c) (R.coal c - R'.coal c) z := by
  have rate d m (hd : d.size ≤ cap c) :=
    h.deal.settle (d := d) (m := m) h.backed hd (fun _ => (region s W c m).ge)
  obtain ⟨a, _, b⟩ := h.amber (h.deal.earns h.backed le_rfl)
  exact ⟨⟨fun d m hd => by rw [add_zero]; exact (rate d m hd).1,
          by rw [add_zero]; exact a⟩,
         ⟨fun d m hd => (rate d m hd).2, b⟩⟩

end Hearth

/-! ### Conclusion -/

theorem wallet [RecipeTheory] [GenericTheory] [CargoTheory]
    [PrismTheory] [BarkTheory] [IntegrationTheory] [FaintTheory]
    (wax : Wax s b c) (v : R.Warm c w) : Warm.Wallet R c w where
  paid p :=
    (Hearth.settle ⟨wax, v, v, ⟨rfl, fun _ => rfl, by simp⟩, p, p, pays_refl (z := 0)⟩).1
  lip v' p p' near diff := (Hearth.settle ⟨wax, v, v', near, p, p', diff⟩).2

end Palette
end

open ZoomCalc

/-! ## Assembly -/

public theorem makePaletteTheory [Request] [Design] [Forecast]
    [∀ [Zoom], RecipeTheory] [CargoTheory] [PrismTheory]
    [GenericTheory] [IntegrationTheory] [FaintTheory] [BarkTheory] :
    PaletteTheory where
  cold ice _ _ v := ice.wallet v
  warm wax _ _ v := Palette.wallet wax v

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Pod.makePaletteTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
