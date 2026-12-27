module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Caliber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Prices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cost


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

open Real

/-- Standard normalization base U − 1. -/
abbrev tare {I : Type*} (T : I → ℝ) := fun i => 2 * T i + 4

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable [Linear ℂ C] [CostLinear ℂ C] {I I' : Type*}

/-! ### Common bounds -/

structure Fares (r : C → ℝ≥0∞) (T S K : I → ℝ)
    {X : I → EntCat C} (W : ∀ i, X i ⟶ X i) : Prop where
  large : ∀ i, 20 ≤ T i
  one_le : ∀ i, 1 ≤ K i
  nonneg : ∀ i, (X i).seq.toShape.Nonneg
  caliber : Caliber r S (fun i => (X i).seq.base)
  prices : Prices T S K (tare T) W

/-- Requests for the sharper price at depth zero, in the range where
size is at most a fixed multiple of horizon. -/
abbrev Special (T S : I → ℝ) (X : I → EntCat C) (c : ℝ) :=
  {s : Sample X X // s.dx = 0 ∧ s.dy = 0 ∧ s.i.size S ≤ c * pace (T s.i.i)}

def Discount (T S : I → ℝ) {X : I → EntCat C} (W : ∀ i, X i ⟶ X i) : Prop :=
  ∀ c : ℝ, SubQ (fun s : Special T S X c => T s.val.i.i)
    (fun s => fee T (tare T) W s.val)

/-- Fine estimates: depth price **and** sharp estimate through a given cut
(collected to depth zero). -/
structure Sale (r : C → ℝ≥0∞) (T S K : I → ℝ) (j : I → ℤ)
    {X : I → EntCat C} (W : ∀ i, X i ⟶ X i) : Prop extends Fares r T S K W where
  gap : ∀ i (x : (X i).seq.ι), 0 < (X i).seq.d x → j i ≤ (X i).seq.d x
  discount : Discount T S W

section

variable {r : C → ℝ≥0∞} {T S K : I → ℝ} {X : I → EntCat C} {W : ∀ i, X i ⟶ X i}

theorem Fares.reindex (h : Fares r T S K W) (e : I' → I) :
    Fares r (fun i => T (e i)) (fun i => S (e i)) (fun i => K (e i))
      (fun i => W (e i)) where
  large i := h.large (e i)
  one_le i := h.one_le (e i)
  nonneg i := h.nonneg (e i)
  caliber := h.caliber.reindex e
  prices := h.prices.reindex e

theorem Fares.mono (h : Fares r T S K W) {S'} (le : Lin S' S) :
    Fares r T S' K W :=
  { h with caliber := h.caliber.mono le, prices := h.prices.mono le.poly }

omit [Linear ℂ C] [CostLinear ℂ C] in
theorem Special.small (c : ℝ) :
    Lin (fun s : Special T S X c => T s.val.i.i) (fun s => S s.val.i.i) :=
  ⟨|c|,abs_nonneg _,fun s => le_trans (le_add_of_nonneg_right (ell_nonneg _))
    (s.property.2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pace_pos _).le))⟩

omit [Linear ℂ C] [CostLinear ℂ C] in
theorem Special.height (c : ℝ) :
    ExpLin (fun s : Special T S X c => T s.val.i.i)
      (fun s => slopeHeight s.val.i.z) :=
  ⟨|c|,abs_nonneg _,fun s => by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _))
      (s.property.2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pace_pos _).le))⟩

theorem Discount.subQ (h : Discount T S W)
    (f : I' → Sample X X) (hx : ∀ i, (f i).dx = 0) (hy : ∀ i, (f i).dy = 0)
    (hs : Lin (fun i => T (f i).i.i) (fun i => S (f i).i.i))
    (hz : ExpLin (fun i => T (f i).i.i) (fun i => slopeHeight (f i).i.z)) :
    SubQ (fun i => T (f i).i.i) (fun i => fee T (tare T) W (f i)) := by
  obtain ⟨c,_,g⟩ := hs.abs.add hz.ell
  exact (h c).reindex fun i => ⟨f i,hx i,hy i,(le_abs_self _).trans (g i)⟩

theorem Discount.reindex (h : Discount T S W) (e : I' → I) :
    Discount (fun i => T (e i)) (fun i => S (e i)) (fun i => W (e i)) :=
  fun c => (h c).reindex (
    fun s : Special (T ∘ e) (S ∘ e) (X ∘ e) c => ⟨Entry.map (OrderForm.map e) s.val,s.property⟩)

theorem Discount.mono (h : Discount T S W) {S'} (le : Lin S' S) :
    Discount T S' W :=
  fun c => h.subQ (Subtype.val : Special T S' X c → _)
    (fun s => s.property.1) (fun s => s.property.2.1)
    ((Special.small c).trans (le.comp (fun s : Special T S' X c => s.val.i.i))) (Special.height c)

variable {j : I → ℤ}

theorem Sale.reindex (h : Sale r T S K j W) (e : I' → I) :
    Sale r (fun i => T (e i)) (fun i => S (e i)) (fun i => K (e i)) (fun i => j (e i))
      (fun i => W (e i)) where
  toFares := h.toFares.reindex e
  gap i := h.gap (e i)
  discount := h.discount.reindex e

theorem Sale.mono (h : Sale r T S K j W) {S'} (le : Lin S' S) :
    Sale r T S' K j W :=
  { h with toFares := h.toFares.mono le, discount := h.discount.mono le }

theorem Sale.widen (h : Sale r T S K j W) {K'} (le : ∀ i, K i ≤ K' i) :
    Sale r T S K' j W :=
  { h with one_le i := (h.one_le i).trans (le i)
           prices := h.prices.widen (fun i => zero_lt_one.trans_le (h.one_le i)) le }

end

/-! ### Coarse estimates -/

/-- Coarse estimates on a family indexed by i (horizon T, degree N),
with price at size T + N. The budget is bounded on the smaller scale
T + log(1 + N). -/
structure Coach (r : C → ℝ≥0∞) (T N : I → ℝ)
    {X : I → EntCat C} (W : ∀ i, X i ⟶ X i) where
  K : I → ℝ
  fares : Fares r T (fun i => T i + N i) K W
  degree : ∀ i, 0 ≤ N i
  budget : ExpLin (fun i => T i + ell (N i)) K

section

variable {r : C → ℝ≥0∞} {T N : I → ℝ} {X : I → EntCat C} {W : ∀ i, X i ⟶ X i}
  (h : Coach r T N W)

namespace Coach

def reindex (e : I' → I) :
    Coach r (fun i => T (e i)) (fun i => N (e i)) (fun i => W (e i)) where
  K i := h.K (e i)
  fares := h.fares.reindex e
  degree i := h.degree (e i)
  budget := h.budget.comp e

include h

lemma horizon (i : I) : 1 ≤ T i := (by norm_num : (1:ℝ) ≤ 20).trans (h.fares.large i)

lemma one_le (i : I) : 1 ≤ h.K i := h.fares.one_le i

lemma nonneg (i : I) : (X i).seq.toShape.Nonneg := h.fares.nonneg i

lemma format : Format (fun i => T i + N i) (fun i => (X i).seq.toShape) :=
  h.fares.caliber.format

end Coach

end

/-! ### Fine estimates in low degree -/

structure Runway where
  c : ℝ
  pos : 0 < c

namespace Runway

variable (a : Runway)

def K (T : ℝ) := exp (a.c * T)

def star (T : ℝ) : ℤ := ⌈exp ((a.c + 2) * T)⌉

theorem one_le {T : ℝ} (h : 0 ≤ T) : 1 ≤ a.K T :=
  one_le_exp (mul_nonneg a.pos.le h)

theorem gap (T : ℝ) : exp (2 * T) * a.K T ≤ a.star T := by
  rw [K, ← exp_add, ← add_mul, add_comm 2]
  exact Int.le_ceil _

theorem budget (T : I → ℝ) : ExpLin T (fun i => a.K (T i)) :=
  ((Lin.refl T).const_mul _).exp

theorem cut (T : I → ℝ) : ExpLin T (fun i => (a.star (T i) : ℝ)) := by
  refine ((((Lin.refl T).const_mul (a.c + 2)).exp).add (.const T 1)).of_le' fun i => ?_
  rw [star, abs_of_pos ((exp_pos _).trans_le (Int.le_ceil _))]
  exact (Int.ceil_lt_add_one _).le

/-- Choosing the runway to dominate some fixed bound (already at K). -/
theorem above {T g : I → ℝ} (h : ∀ i, 1 ≤ T i) (hg : ExpLin T g) :
    ∃ a : Runway, ∀ i, g i ≤ a.K (T i) := by
  obtain ⟨d,p,b⟩ := hg.bound
  refine ⟨⟨2*d+1,by positivity⟩,fun i => (le_abs_self _).trans ((b i).trans
    (exp_le_exp.mpr ?_))⟩
  dsimp
  rw [abs_of_pos (zero_lt_one.trans_le (h i))]
  linarith [h i,mul_nonneg p (sub_nonneg.mpr (h i))]

end Runway

/-- Working before choice of the cutoff factor.
Thus N can go as high as T²; ordinary estimates will have size T + N;
sharp cost will only be requested when N = O(T). -/
abbrev Early (T N : I → ℝ) (t₀ : ℝ) :=
  {i // t₀ ≤ T i ∧ N i ≤ T i ^ 2}

/-- Request for a cut, at least the minimum. -/
structure Board (T : I → ℝ) (a : Runway) where
  i : I
  j : ℤ
  ge : a.star (T i) ≤ j

abbrev Board.map {T : I → ℝ} {a : Runway} (e : I' → I)
    (q : Board (fun i => T (e i)) a) : Board T a :=
  ⟨e q.i,q.j,q.ge⟩

/-- Sale for a choice of enlargements for all such cuts,
with cut also adjoined to size. -/
abbrev Offer (r : C → ℝ≥0∞) (T u : I → ℝ) {X : I → EntCat C}
    (W : ∀ i, X i ⟶ X i) {a : Runway} (g : ∀ q : Board T a, Grow (X q.i)) :=
  Sale r (fun q => T q.i) (fun q => u q.i + ell q.j) (fun q => a.K (T q.i)) Board.j
    (fun q => (g q).enlarge (W q.i))

/-- Availability via all-budget enlargements. -/
def Access (r : C → ℝ≥0∞) (T u : I → ℝ) {X : I → EntCat C}
    (W : ∀ i, X i ⟶ X i) : Prop :=
  ∃ a : Runway, ∃ g : ∀ q : Board T a, Grow (X q.i),
    Offer r T u W g ∧ ∀ q, PinnedPlus (g q).s ∧ PinnedPlus (g q).r

/-- Instead via enlargements compatible with a given projector. -/
def Upgrade (r : C → ℝ≥0∞) (T u : I → ℝ) {X : I → EntCat C}
    (W b : ∀ i, X i ⟶ X i) : Prop :=
  ∃ a : Runway, ∃ g : ∀ q : Board T a, Grow (X q.i),
    ∃ b' : ∀ q, (g q).Y ⟶ (g q).Y,
      Offer r T u W g ∧ ∀ q, Widen (g q) (b q.i) (b' q)

def Bonus (r : C → ℝ≥0∞) (T N : I → ℝ) {X : I → EntCat C}
    (W : ∀ i, X i ⟶ X i) : Prop :=
  ∃ t₀, Access r (fun i : Early T N t₀ => T i.val) (fun i => T i.val + N i.val)
    (fun i => W i.val)

structure Itinerary (r : C → ℝ≥0∞) (T N : I → ℝ)
    {X : I → EntCat C} (W b : ∀ i, X i ⟶ X i) : Prop where
  coach : Nonempty (Coach r T N W)
  mask : ∀ i, Mask (b i) (W i)
  widen : ∃ t₀, Upgrade r (fun i : Early T N t₀ => T i.val)
    (fun i => T i.val + N i.val) (fun i => W i.val) (fun i => b i.val)

variable {r : C → ℝ≥0∞} {T N u : I → ℝ} {X : I → EntCat C}
  {W b : ∀ i, X i ⟶ X i}

theorem Access.reindex (h : Access r T u W) (e : I' → I) :
    Access r (fun i => T (e i)) (fun i => u (e i)) (fun i => W (e i)) :=
  let ⟨a,g,p,w⟩ := h
  ⟨a,fun q => g (q.map e), p.reindex (Board.map e), fun q => w (q.map e)⟩

theorem Upgrade.reindex (h : Upgrade r T u W b) (e : I' → I) :
    Upgrade r (fun i => T (e i)) (fun i => u (e i)) (fun i => W (e i)) (fun i => b (e i)) :=
  let ⟨a,g,b',p,w⟩ := h
  ⟨a,fun q => g (q.map e), fun q => b' (q.map e),
    p.reindex (Board.map e), fun q => w (q.map e)⟩

abbrev Early.map {t : ℝ} (e : I' → I)
    (q : Early (fun i => T (e i)) (fun i => N (e i)) t) : Early T N t :=
  ⟨e q.val,q.property⟩

theorem Bonus.reindex (h : Bonus r T N W) (e : I' → I) :
    Bonus r (fun i => T (e i)) (fun i => N (e i)) (fun i => W (e i)) :=
  let ⟨t,p⟩ := h
  ⟨t,p.reindex (Early.map e)⟩

theorem Itinerary.reindex (h : Itinerary r T N W b) (e : I' → I) :
    Itinerary r (fun i => T (e i)) (fun i => N (e i)) (fun i => W (e i))
      (fun i => b (e i)) where
  coach := ⟨h.coach.some.reindex e⟩
  mask i := h.mask (e i)
  widen :=
    let ⟨t,p⟩ := h.widen
    ⟨t,p.reindex (Early.map e)⟩

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
