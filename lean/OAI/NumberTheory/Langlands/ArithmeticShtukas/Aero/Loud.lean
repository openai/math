module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Caliper
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Reception
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Reception at a pair of calipers

To get a station whose finite sensor list exhibits a gap, we will:
choose shape and bound the two costs, and obtain an ink lower bound;
choose a target error ratio; then pick a budget per pair of mosaic
points; then pick sensors and a partition good enough; finally set
a common award (gap targeting the given error ratio).
This file packages the last numerical steps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
open LatticeModifications Pair
open scoped Ac

universe v
variable {d : ℕ}

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
variable {p : Plate d 0} {x y : Hall.{v} S}
variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
variable {I : Type} [Finite I]

/-- Station inputs before specifying sensors. -/
structure Tune (bank : Bank S) (D : Deal x y M)
    (a : Caliper p x) (b : Caliper p y) (χ : x.cat → ℂ) (ψ : y.cat → ℂ)
    (Ω : M) (K c : ℝ) : Prop where
  plays : D.Plays bank
  natural : x.toBase.Natural
  left : a.Quotes bank χ K
  right : b.Quotes bank ψ K
  ink : c ≤ ‖D.color bank Ω χ ψ‖

/-- Uniform bound B also set after partition and sensor count. -/
structure Volume (b : Caliper p y) (I : Type) (r : Finpartition Ω)
    (B : ℝ) : Prop where
  count : Nat.card I ≤ B
  seat : len S (b.stand.station.box ⊗ₒ reg S r.parts) ≤ B

/-- Sensor geometry through one mesh. -/
def Net (D : Deal x y M) (a : Caliper p x) (b : Caliper p y)
    (u : I → Sensor x.toBase) (r : Finpartition Ω) (e : ℝ) : Prop :=
  ∃ (U : ∀ i, I → Sb (x.wire (a.tile i)))
    (V : ∀ j, r.parts → I → Sb (y.wire (b.tile j))),
    (∀ i s, (x.atom (a.tile i)).Sees (u s) (U i s)) ∧
    ∀ i j, D.Heard (a.tile i) (b.tile j) r (U i) (V j) e

/-- Slots cost (depends on shape, not on the caliper). -/
def slots (p : Plate d 0) : ℝ :=
  ∑ᶠ i : p.panel.Label, (Nat.card (Panel.Index p.budget i) : ℝ)

lemma slots_eq (a : Caliper p x) : a.stand.slots = slots p := rfl

/-- At this survey budget, these volume bounds and this award,
sufficient conditions for transmission. -/
def Loud (p : Plate d 0) (K c δ e B award : ℝ) : Prop :=
  ∀ {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S] [AllLengths S]
    {x y : Hall.{v} S} {M : Type} [GeneralizedBooleanAlgebra M] {I : Type} [Finite I]
    {bank : Bank S} {D : Deal x y M} {a : Caliper p x} {b : Caliper p y}
    {χ ψ} {u : I → Sensor x.toBase} {Ω : M} {r : Finpartition Ω},
    Tune bank D a b χ ψ Ω K c → Volume b I r B → Net D a b u r e →
    Transmits u a.price χ award (δ * award)

private lemma surveyed {D : Deal x y M} {a : Caliper p x} {b : Caliper p y}
    {u : I → Sensor x.toBase} {r : Finpartition Ω} {e}
    (h : Net D a b u r e) : D.Surveyed a.stand b.stand u r e := by
  obtain ⟨U,V,see,hear⟩ := h
  let point := Panel.entry (p := p.panel) p.budget
  exact ⟨fun i k => U (point i k), fun j l => V (point j l),
    fun i k => see (point i k),
    fun i j k l => hear (point i k) (point j l)⟩

theorem loud [TransmitterAPI.{max v 1,max v 1}] [ValueAPI.{max v 1,max v 1}]
    [PlotAPI.{max v 1,max v 1,max v 1}]
    (p : Plate d 0) {K c δ} (hK : 0 < K) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ e, 0 < e ∧ ∀ B, ∃ award, 0 < award ∧ Loud.{v} p K c δ e B award := by
  let g := p.panel.format p.budget
  obtain ⟨ε,hε,signal⟩ :=
    TransmitterAPI.transmit.{max v 1,max v 1} g g hK hc hδ
  let e := ε / (slots p ^ 2 + 1)
  have he : 0 < e := by unfold e; positivity
  have cost : slots p * (slots p * e) ≤ ε := by
    have : e * (slots p ^ 2 + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨e,he,fun B => ?_⟩
  obtain ⟨award,ha,emit⟩ := signal B
  refine ⟨award,ha,?_⟩
  intro S _ _ _ _ _ x y M _ I _ bank D a b χ ψ u Ω r h size net
  have acct := h.plays.accounts
  obtain ⟨ga,k,hk,left⟩ := h.left
  obtain ⟨gb,l,hl,right⟩ := h.right
  obtain ⟨error,receives⟩ := (surveyed net).reception (acct.law _ _ ga gb) ga gb
    cost
  refine emit (g := a.stand) (h := b.stand) (p := r) rfl rfl
    ⟨acct,ga,gb,h.natural,h.plays.left.shift,?_,⟨k,l,hk,hl,left,right⟩,
      h.ink,size.seat,size.count,error,receives⟩
  intro s
  exact a.stand.price.high_mono (ga.projects.phases
    (X := x.cat.unpack (x.w s)) (ga.pos s)).1 (by norm_num)

/-- Volume limit computed from a length limit per atom. -/
def volumeBound (p : Plate d 0) (lenLimit : p.Point → ℝ)
    (I : Type) (r : Finpartition Ω) : ℝ :=
  max (Nat.card I) ((∑ᶠ i : p.Pin, lenLimit (p.pin i)) * Nat.card r.parts)

omit [Finite I] in
lemma volume [TensorMeasured S] {b : Caliper p y} {lenLimit : p.Point → ℝ}
    {r : Finpartition Ω}
    (h : ∀ j, len S (y.wire (b.tile j)) ≤ lenLimit j) :
    Volume b I r (volumeBound p lenLimit I r) := by
  refine ⟨le_max_left .., le_trans ?_ (le_max_right ..)⟩
  rw [len_tObj, reg, Length.apply_bipro]
  have hr : (∑ _ : r.parts, len S (tUnit S)) = (Nat.card r.parts : ℝ) := by
    simp [Nat.card_eq_fintype_card]
  rw [hr]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  let := Fintype.ofFinite p.Pin
  change len S (bipro fun j : p.Pin => y.wire (b.tile (p.pin j))) ≤ _
  rw [Length.apply_bipro, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun j _ => h _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
