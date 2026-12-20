module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Shell

/-!
# Bookkeeping of positive heights and bisection
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Down

open Filter MeasureTheory OAI.NumberTheory.RankCircuits Spectrum Momentum Topology
open scoped RealInnerProductSpace

@[expose] public section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

@[ext] structure Height where
  fn : E → ℝ
  nn (u) : 0 ≤ fn u
  int : Integrable fn (Λ _)

namespace Height
variable {E}
instance : CoeFun (Height E) (fun _ => E → ℝ) := ⟨fn⟩

variable (h g b : Height E) (c : ℝ) (u : E)

@[simp] lemma pos_eq : (h u)⁺ = h u := posPart_eq_self.mpr (h.nn _)
lemma lic : Licit h := .of_int h.int

def ofPos {f : E → ℝ} (i : Licit f) : Height E :=
  ⟨fun u => (f u)⁺, fun _ => posPart_nonneg _, i⟩

def up : Height E :=
  ⟨fun u => max (h u) (g u), fun u => (h.nn u).trans (le_max_left ..), h.int.sup g.int⟩

def low : Height E :=
  ⟨fun u => min (h u) (g u), fun u => le_min (h.nn u) (g.nn u), h.int.inf g.int⟩

def sub : Height E :=
  ofPos (.of_int (h.int.sub g.int))


def cut : Height E where
  fn u := min (h u) c⁺
  nn u := le_min (h.nn u) (posPart_nonneg _)
  int := h.int.mono' (h.int.aestronglyMeasurable.inf aestronglyMeasurable_const)
    (.of_forall fun u => (Real.norm_of_nonneg (le_min (h.nn u) (posPart_nonneg _))).trans_le
      (min_le_left ..))

def mass := ∫ u, h u ∂Λ _
def gap := (h.sub g).mass
def spill := h.gap (h.cut c)

lemma int_gap : Integrable (fun u => (h u - g u)⁺) (Λ _) := (h.sub g).int

lemma gap_eq : h.gap g = ∫ u, (h u - g u)⁺ ∂Λ _ := rfl

lemma low_gap : h.gap (g.low h) = h.gap g := by
  apply integral_congr_ae
  filter_upwards with u
  change (h u - min _ _)⁺ = (h u - g u)⁺
  simp only [posPart_def]
  grind

lemma split_gap (a : Height E) (ha : ∀ u, a u ≤ h u) :
    h.gap g = a.gap g + h.gap (g.up a) := by
  rw [gap_eq,gap_eq,gap_eq, ← integral_add (a.int_gap _) (h.int_gap _)]
  refine integral_congr_ae ?_
  filter_upwards with u
  have t := ha u
  simp only [up,posPart_def]
  grind

lemma cut_gap :
    h.gap (g.up (b.low (h.cut c))) ≤ h.gap (g.up b) + h.spill c := by
  rw [spill,gap_eq,gap_eq,gap_eq, ← integral_add (h.int_gap _) (h.int_gap _)]
  refine integral_mono (h.int_gap _) ((h.int_gap _).add (h.int_gap _)) ?_
  intro u
  simp only [up,low,posPart_def]
  grind

lemma spill_limit {d : ℕ → ℝ} (td : Tendsto d atTop atTop) :
    Tendsto (fun n => h.spill (d n)) atTop (𝓝 0) := by
  rw [← integral_zero (μ := Λ E) _ ℝ]
  refine tendsto_integral_of_dominated_convergence h.fn
    (fun n => (h.int_gap (h.cut (d n))).aestronglyMeasurable) h.int ?_ ?_
  · exact fun n => .of_forall fun u =>
      (Real.norm_of_nonneg (posPart_nonneg _)).trans_le
        (max_le (sub_le_self _ ((h.cut _).nn _)) (h.nn _))
  · filter_upwards with u
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [td.eventually (eventually_ge_atTop (h u))] with n hn
    simp [cut,sub,ofPos,min_eq_left (hn.trans (le_posPart _))]


variable {p : Nat.Primes} [BorelSpace E] {Ω : Set E} (sh : Shell p Ω)

def aim (v : E) : Height E := ofPos (sh.arrow_ok v)
def mask : Height E :=
  ⟨Ω.indicator h, fun u => Set.indicator_nonneg (fun _ _ => h.nn _) u, h.int.indicator sh.meas⟩

def remains (v : E) : Height E :=
  (g.sub (aim sh v)).mask sh

lemma remains_le (v : E) : g.remains sh v u ≤ ((g u)⁺ - ⟪v,u⟫)⁺ := by
  by_cases e : u ∈ Ω
  · simp only [remains,mask,Set.indicator_of_mem e,sub,aim,ofPos,Pi.sub_apply,
      arrow, g.pos_eq]
    exact posPart_mono (sub_le_sub_left (le_posPart _) _)
  · simpa only [remains,mask,Set.indicator_of_notMem e] using posPart_nonneg _

variable (v : E)

lemma remains_up :
    (g.up b).remains sh v = (g.remains sh v).up (b.remains sh v) := by
  ext z
  by_cases e : z ∈ Ω
  · simp only [remains,mask,Set.indicator_of_mem e,up,sub,ofPos,Pi.sub_apply,posPart_def]
    grind
  · simp [remains,mask,e,up]

lemma aim_zero (e : u ∉ Ω) : aim sh v u = 0 := by simp [aim,ofPos,arrow,e]

lemma aim_double : aim sh (v+v) u = aim sh v u + aim sh v u := by
  simp only [aim,ofPos,arrow,Set.indicator,inner_add_left,posPart_def]
  split
  · grind
  · simp

lemma march_gap :
    (aim sh (v+v)).gap g =
      (aim sh v).gap g + (aim sh v).gap (g.remains sh v) := by
  rw [gap_eq, gap_eq, gap_eq, ← integral_add (int_gap ..) (int_gap ..)]
  refine integral_congr_ae ?_
  filter_upwards with z
  rw [aim_double]
  have nn := (aim sh v).nn z
  have gn := g.nn z
  by_cases e : z ∈ Ω
  · simp only [remains,mask,Set.indicator_of_mem e,sub,ofPos,Pi.sub_apply,posPart_def]
    grind
  · simp [aim_zero _ _ _ e, remains,mask,e]

lemma march_spill :
    (aim sh (v+v)).spill (c+c) =
      (aim sh v).spill c + (aim sh v).spill c := by
  rw [spill, spill, gap_eq, gap_eq, ← integral_add (int_gap ..) (int_gap ..)]
  refine integral_congr_ae ?_
  filter_upwards with z
  simp only [cut,aim_double,posPart_def]
  grind

def rent (G q : ℝ) (h g b : Height E) := G * h.gap g + q * h.gap (g.up b)
def rate (G q c : ℝ) (h g b : Height E) := rent G q h g b + q * h.spill c

lemma march (G q : ℝ) :
    rate G q (c+c) (aim sh (v+v)) g b = rate G q c (aim sh v) g b +
      rate G q c (aim sh v) (g.remains sh v) (b.remains sh v) := by
  unfold rate rent
  rw [march_gap, march_gap (g.up b), remains_up, march_spill]
  ring

lemma rent_integral (G q : ℝ) :
    rent G q (aim sh v) g b =
      ∫ z in Ω, G * (⟪v,z⟫ - g z)⁺ + q * (⟪v,z⟫ - max (g z) (b z))⁺ ∂Λ _ := by
  classical
  unfold rent
  rw [gap_eq,gap_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((int_gap _ _).const_mul _) ((int_gap _ _).const_mul _),
    ← integral_indicator sh.meas]
  refine integral_congr_ae ?_
  filter_upwards with z
  have e (r : Height E) : (aim sh v z - r z)⁺ =
      if z ∈ Ω then (⟪v,z⟫ - r z)⁺ else 0 := by

    have nn := r.nn z
    simp only [aim,ofPos,arrow,Set.indicator,posPart_def]
    split <;> grind
  rw [e,e]
  split
  next hz => rw [Set.indicator_of_mem hz]; rfl
  next hz => rw [Set.indicator_of_notMem hz, mul_zero,mul_zero,add_zero]

end Height


/-! We use a few lemmas to conduct liquid transactions. -/

variable {A : Type*} [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A] [Purse A]

/-- From `x` we can get `y` at price `r`. -/
def Deal (x y : A) (r : ℝ) := y ≤ x + cash r

namespace Deal
variable {x y z x' y' : A} {r s : ℝ}

lemma before (d : Deal x y r) (b : x ≤ x') : Deal x' y r :=
  le_trans d (add_le_add_left b _)

omit [IsOrderedAddMonoid A] in
lemma after (d : Deal x y r) (b : y' ≤ y) : Deal x y' r :=
  le_trans b d

lemma more (d : Deal x y r) (b : r ≤ s) : Deal x y s :=
  le_trans d (add_le_add_right (cash_le_cash b) _)

lemma add (d : Deal x y r) (e : Deal x' y' s) :
    Deal (x+x') (y+y') (r+s) := by
  rw [Deal, map_add, add_add_add_comm x]
  exact add_le_add d e

lemma pair [Token x] (d : Deal x y r) (e : Deal x z s) : Deal x (y+z) (r+s) :=
  (d.add e).before (token_sq _).le

lemma keep [Token x] (d : Deal x y r) : Deal x (x+y) r := by
  simpa using pair (show Deal x x 0 by simp [Deal]) d

lemma trans (d : Deal x y r) (e : Deal y z s) : Deal x z (r+s) := by
  rw [Deal,map_add, ← add_assoc]
  exact e.before d

end Deal
end
end OAI.NumberTheory.BSD.RADCOM.Dusk.Down
