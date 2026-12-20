module

public import OAI.NumberTheory.BSD.C08.Sync.Align

/-!
# Borel readout

The output is a function of the tests on a configuration (`Plate`) of
two candidate lists and one reserve. Its key property: in the countably
infinite array, the output is given by potentials on candidate lists.
(This in particular gives the cycle equations.)
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split.Sync
open MeasureTheory Filter

variable {K : Type} [MeasurableSpace K]

@[expose] public section
namespace Plate

/-- `none` tags the reserve; `some false` the left candidates; `some true`
the right candidates. -/
abbrev Node := Option Bool × ℕ

abbrev candidate (b : Bool) (n : ℕ) : Node := (some b, n)

def Needed (x y : Node) : Prop :=
  x ≠ y ∧ (x.1 = none ∨ y.1 = none ∨
    (x = candidate false 0 ∧ y = candidate true 0))

/-- Edges to test: those touching the reserve, plus a direct edge for
comparison. -/
abbrev Edge := {p : Node × Node // Needed p.1 p.2}

def direct : Edge :=
  ⟨(candidate false 0, candidate true 0), by unfold Needed; decide⟩

def feed (f : Node → ℕ) (ω : Arr K) (e : Edge) : K :=
  ω (f e.val.1, f e.val.2)

end Plate
end

open Plate

public structure Readout [Group K] [MetricSpace K] (μ : Measure (Arr K)) (δ : ℝ)
    (F : (Edge → K) → K) : Prop where
  meas : Measurable F
  potentials : ∃ B : Arr K → (ℕ → ℕ) → K, ∀ f : Node ↪ ℕ,
    ∀ᵐ ω ∂μ, F (feed f ω) =
      B ω (f ∘ candidate false) * (B ω (f ∘ candidate true))⁻¹
  close : ∀ f : Node ↪ ℕ,
    ∫ ω, dist (F (feed f ω)) (feed f ω direct) ∂μ ≤ 10000 * δ

namespace Reader

open Classical

section first
theorem can_find (s : Set ℕ) : ∃ n, s.Nonempty → n ∈ s := by
  by_cases h : s.Nonempty
  · exact ⟨_, fun _ => h.some_mem⟩
  · exact ⟨0, fun h' => (h h').elim⟩

/-- First index in a set (or 0 if none). -/
def first (s : Set ℕ) := Nat.find (can_find s)

theorem first_mem {s : Set ℕ} (h : s.Nonempty) : first s ∈ s :=
  Nat.find_spec (can_find s) h

theorem first_zero {s : Set ℕ} (h : 0 ∈ s) : first s = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (can_find s) (fun _ => h))

variable {X : Type} [MeasurableSpace X] {s : X → Set ℕ}

theorem meas_nonempty (h : ∀ i, MeasurableSet {x | i ∈ s x}) :
    MeasurableSet {x | (s x).Nonempty} :=
  (MeasurableSet.iUnion h).congr (by ext; simp [Set.Nonempty])

theorem meas_first (h : ∀ i, MeasurableSet {x | i ∈ s x}) :
    Measurable (first ∘ s) :=
  measurable_find (fun x => can_find (s x)) (fun i => (meas_nonempty h).imp (h i))

theorem meas_lookup (f : ℕ → X → K) (mf : ∀ i, Measurable (f i))
    {n : X → ℕ} (mn : Measurable n) : Measurable fun x => f (n x) x := by
  have h : Measurable (fun p : X × ℕ => f p.2 p.1) :=
    measurable_from_prod_countable_left mf
  exact h.comp (measurable_id.prodMk mn)
end first

/-- A chart with one candidate and all reserves. -/
def chart (b : Bool) (n : ℕ) : ℕ ↪ Node where
  toFun i := Nat.casesOn i (candidate b n) (fun k => (none, k))
  inj' := by
    rintro (_|_) (_|_) h
    · rfl
    · cases h
    · cases h
    · exact congrArg Nat.succ (congrArg Prod.snd h)

theorem need (b : Bool) (n : ℕ) {i j : ℕ} (h : i ≠ j) :
    Needed (chart b n i) (chart b n j) := by
  refine ⟨(chart b n).injective.ne h, ?_⟩
  cases i with
  | succ => exact .inl rfl
  | zero =>
    cases j with
    | succ => exact .inr (.inl rfl)
    | zero => exact (h rfl).elim

variable [Group K]

def sub (b : Bool) (n : ℕ) (d : Edge → K) : Arr K :=
  fun ij => if h : ij.1 ≠ ij.2 then d ⟨(_, _), need b n h⟩ else 1

theorem meas_sub (b n) : Measurable (sub (K := K) b n) := by
  unfold sub
  apply Measurable.of_eval
  intro ij
  split
  · exact measurable_pi_apply _
  · exact measurable_const

omit [MeasurableSpace K] in
theorem sub_feed (f : Node ↪ ℕ) {ω : Arr K} (diag : ∀ i, ω (i,i) = 1) (b n) :
    sub b n (feed f ω) = restrict ((chart b n).trans f) ω := by
  funext ij
  unfold sub restrict
  split
  · rfl
  · rename_i h
    rw [not_ne_iff.mp h, diag]

variable (U : Arr K → Set ℕ) (Z : Arr K → ℕ → ℕ → K)

def success (b : Bool) (d : Edge → K) := {n | 0 ∈ U (sub b n d)}
def reserves (d : Edge → K) := {k | k+1 ∈ U (sub false 0 d)}

def side (b : Bool) (d : Edge → K) :=
  Z (sub b (first (success U b d)) d) 0 (first (reserves U d) + 1)

def read (d : Edge → K) :=
  if (reserves U d).Nonempty then side U Z false d * (side U Z true d)⁻¹ else 1

/-- The potential: to the first good vertex globally. -/
def potential (ω : Arr K) (x : ℕ → ℕ) :=
  if (U ω).Nonempty then Z ω (x (first (x ⁻¹' U ω))) (first (U ω)) else 1

variable {U Z} [MetricSpace K] {μ : Measure (Arr K)} {δ : ℝ}
  (a : Alignment μ δ U Z)
include a

theorem meas [BorelSpace K] [CompactSpace K] [IsTopologicalGroup K] :
    Measurable (read U Z) := by
  have ms b n : MeasurableSet {d | n ∈ success U b d} :=
    (a.flags.meas _).preimage (meas_sub ..)
  have mr k : MeasurableSet {d | k ∈ reserves U d} :=
    (a.flags.meas _).preimage (meas_sub ..)
  have mside b : Measurable (side U Z b) :=
    meas_lookup (fun n d => Z (sub b n d) 0 (first (reserves U d) + 1))
      (fun n => meas_lookup (fun k d => Z (sub b n d) 0 (k+1))
        (fun k => (a.stat.meas ..).comp (meas_sub ..)) (meas_first mr))
      (meas_first (ms b))
  exact Measurable.ite (meas_nonempty mr) ((mside _).mul (mside _).inv) measurable_const

variable [IsProbabilityMeasure μ] (ex : Exchangeable μ)
  (diag : ∀ᵐ ω ∂μ, ∀ i, ω (i,i) = 1)
include ex diag

theorem spec (f : Node ↪ ℕ) :
    let x b := f ∘ candidate b
    ∀ᵐ ω ∂μ,
      read U Z (feed f ω) =
        potential U Z ω (x false) * (potential U Z ω (x true))⁻¹ ∧
      (x false 0 ∈ U ω → x true 0 ∈ U ω →
        read U Z (feed f ω) = Z ω (x false 0) (x true 0)) := by
  intro x
  let list (t : Option Bool) : ℕ ↪ ℕ := {
    toFun := fun n => f (t, n)
    inj' := fun _ _ e => congrArg Prod.snd (f.injective e)
  }
  let r := list none
  let emb b n := (chart b n).trans f
  filter_upwards [diag, a.cocycle,
    ae_all_iff.mpr fun t => a.flags.hits ex (list t),
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun n => a.flags.natural (emb b n),
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun n => a.stat.natural (emb b n)]
    with ω dg coc hits flags stat
  have es (b) : success U b (feed f ω) = x b ⁻¹' U ω := by
    ext n
    change 0 ∈ U (sub b n (feed f ω)) ↔ _
    rw [sub_feed f dg]
    exact flags b n 0
  have er : reserves U (feed f ω) = r ⁻¹' U ω := by
    ext k
    change k+1 ∈ U (sub false 0 (feed f ω)) ↔ _
    rw [sub_feed f dg]
    exact flags false 0 (k+1)
  let y b := x b (first (x b ⁻¹' U ω))
  let pivot := r (first (r ⁻¹' U ω))
  have ed (b) : side U Z b (feed f ω) = Z ω (y b) pivot := by
    rw [side, es, er, sub_feed f dg]
    exact stat b _ _ _
  unfold read potential
  rw [er, ed, ed]
  by_cases h : (U ω).Nonempty
  · have hn : (r ⁻¹' U ω).Nonempty := hits none h
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left hn]
    have hy b : y b ∈ U ω :=
      first_mem (s := x b ⁻¹' U ω) (hits (some b) h)
    have via {k} (hk : k ∈ U ω) :
        Z ω (y false) k * (Z ω (y true) k)⁻¹ = Z ω (y false) (y true) := by
      rw [← coc (hy false) (hy true) hk, mul_inv_cancel_right]
    rw [via (k := pivot) (first_mem hn)]
    refine ⟨(via (first_mem h)).symm, fun hl hr => ?_⟩
    unfold y
    rw [first_zero (s := x false ⁻¹' U ω) hl, first_zero (s := x true ⁻¹' U ω) hr]
  · have hn : ¬ (r ⁻¹' U ω).Nonempty := fun ⟨_, hi⟩ => h ⟨_, hi⟩
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right hn, inv_one, mul_one]
    exact ⟨rfl, fun hi => (h ⟨_, hi⟩).elim⟩

end Reader

open Reader

public theorem exists_readout
    [Group K] [MetricSpace K] [BorelSpace K] [CompactSpace K] [IsTopologicalGroup K]
    (hK : IsUnitary K)
    {μ : Measure (Arr K)} [IsProbabilityMeasure μ] (ex : Exchangeable μ)
    (diag : ∀ᵐ ω ∂μ, ∀ i, ω (i,i) = 1)
    {δ : ℝ} (hδ : 0 < δ) (hd : SmallDefect μ (δ ^ 2)) :
    ∃ F, Readout μ δ F := by
  obtain ⟨U, Z, a⟩ := align hK ex hδ hd
  refine ⟨read U Z, meas a, ⟨potential U Z, fun f =>
    (spec a ex diag f).mono fun _ h => h.1⟩, fun f => ?_⟩
  exact a.close (f.injective.ne direct.property.1) (fun ω => read U Z (feed f ω))
    ((spec a ex diag f).mono fun _ h => h.2)

end OAI.NumberTheory.BSD.C08.Split.Sync
