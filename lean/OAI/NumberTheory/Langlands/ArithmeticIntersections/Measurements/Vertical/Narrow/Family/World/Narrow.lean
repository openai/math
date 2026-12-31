module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Policy.Shop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Club
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ops

/-!
# Narrow voucher

The allowance is exact on resident purchases.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World

open Oscillator Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {A : Family p N κ} (w : A.World)

open Exposure Assembly

def wallet : A.Cargo :=
  fun n i => (A.policy n i).shelf (A.pins n) (w.k n)

/-- From a state's wallet to another cargo: does it fit? -/
def Funds (z : A.Cargo) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in A.U, ∀ i, (w.wallet n i).gap (z n i) ≤ ENNReal.ofReal ε

theorem funds_iff [Process] [Literal.Helpers] {z : A.Cargo}
    (h : ∀ n i, Resident _ (z n i)) :
    w.Funds z ↔ w.Allows z :=
  forall₂_congr fun _ he => eventually_congr (Eventually.of_forall fun _ =>
    forall_congr' fun _ => Policy.tariff _ _ _ (h _ _) he.le)

variable {w} {y z : A.Cargo}

theorem Funds.mono (h : w.Funds z) (hy : y ≤ z) : w.Funds y :=
  fun _ he => (h _ he).mono fun _ g i => (State.gap_mono le_rfl (hy _ i)).trans (g i)

theorem Funds.sup (h : w.Funds z) (k : w.Funds y) : w.Funds (z ⊔ y) := by
  intro ε he
  filter_upwards [h _ (half_pos he),k _ (half_pos he)] with n a b
  intro i
  simpa [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le] using
    (State.gap_sup_le ..).trans (add_le_add (a i) (b i))

theorem funds_bot : w.Funds ⊥ := by
  intro ε _
  exact Eventually.of_forall fun _ _ => (State.gap_eq_zero.mpr bot_le).trans_le zero_le


theorem funds_iSup {I : Type} [Finite I] (x : I → A.Cargo) :
    w.Funds (⨆ i, x i) ↔ ∀ i, w.Funds (x i) := by
  refine ⟨fun h i => h.mono (le_iSup x i),fun h => ?_⟩
  let := Fintype.ofFinite I
  suffices w.Funds (Finset.univ.sup x) by simpa [Finset.sup_eq_iSup]
  exact Finset.sup_induction funds_bot (fun _ h _ => Funds.sup h) (fun i _ => h i)

variable {X : Type} [Finite X] (x : L → X)

def buy (z : ShopItem p N X) : A.Cargo :=
  fun n i => (z (A.scene n i)).pull (x ∘ κ n)

variable [Process] [Literal.Helpers] (w)

theorem funds_buy {z : ShopItem p N X} (h : ∀ c, Resident c (z c)) :
    w.Funds (buy x z) ↔ w.Allows (buy x z) :=
  w.funds_iff fun _ _ => (h _).pull _

variable [VerticalSystem] [ResidentAPI] [Nontrivial N] [Sound A] [Club A]

theorem voucher (M : Model A.data) [M.Good] :
    Voucher M w x (fun z => w.Funds (buy x z)) where
  all z := by
    rw [← funds_iSup]
    exact iff_of_eq (congrArg _ (funext fun n => funext fun i =>
      by simp [buy, iSup_apply, State.pull_iSup]))
  approx h ε he := by
    obtain ⟨y,hy,g⟩ := h _ (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
    filter_upwards [hy _ (half_pos he)] with n gn i
    refine (State.gap_triangle ..).trans ((add_le_add (gn i)
      ((State.gap_pull ..).trans (g _))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le, add_halves]
  upgrade a t P r b := by
    rw [funds_buy _ _ (fun _ => resident_upgrade _ P a t r b)]
    change w.Allows (A.raise P a t x r b) ↔ _
    rw [Club.raise _ M, grade_proper]; rfl
  bit b V := by
    rw [funds_buy _ _ (fun _ => resident_record _ b (bitOf V))]
    unfold buy
    simp_rw [Scene.pull_record]
    change w.Allows (A.card b (bitOf V ∘ x)) ↔ _
    rw [Club.card]
    change (∀ u, A.data.Holds w b ((bitOf V ∘ x) ⁻¹' u)) ↔ A.data.Holds w b (x ⁻¹' V)
    refine ⟨fun h => ?_, fun h u => ?_⟩
    · convert h {true} using 1
      ext; simp [bitOf]
    · by_cases t : true ∈ u <;> by_cases f : false ∈ u
      · convert Law.holds_univ (d := A.data) using 1
        ext l; by_cases g : x l ∈ V <;> simp [bitOf,g,t,f]
      · convert h using 1
        ext l; by_cases g : x l ∈ V <;> simp [bitOf,g,t,f]
      · convert Law.holds_compl h using 1
        ext l; by_cases g : x l ∈ V <;> simp [bitOf,g,t,f]
      · convert Law.holds_empty (d := A.data) using 1
        ext l; by_cases g : x l ∈ V <;> simp [bitOf,g,t,f]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World
