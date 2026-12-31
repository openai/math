module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.BTaylor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill

/-!
# Exponent layouts

Package a slate as a rectangle whose exponent grid is identified
with some axes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

structure Slate (g : ℕ) (μ : Type) [Finite μ] where
  card : Nat.card μ = g
  lo : μ → ℝ
  hi : μ → ℝ
  m : (frame g).Axes
  ix (n : ℕ) : m.ι n → μ →₀ ℕ
  inj (n) : Function.Injective (ix n)
  lays : ∀ᶠ n in U.f, Set.range (ix n) = ↑(grid lo hi n)

lemma grid_density (e : Nat.card μ = g) (l h : μ → ℝ) :
    Tendsto (fun n => ((grid l h n).card : ℝ) / (frame g).M n) U.f (𝓝 (breadth l h)) := by
  refine ((grid_limit l h).mono_left UFrame.omega_le_atTop).congr fun n => ?_
  rw [e, ← Nat.cast_pow]; rfl

namespace Slate

def custom (e : Nat.card μ = g) (l h : μ → ℝ) : Slate g μ where
  card := e
  lo := l
  hi := h
  m := {
    ι n := grid l h n
    ρ := breadth l h
    tends := (grid_density e l h).congr fun _ => by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] }
  ix _ := Subtype.val
  inj _ := Subtype.val_injective
  lays := .of_forall fun n => Set.ext fun _ =>
    ⟨by rintro ⟨j,rfl⟩; exact j.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩

@[instance_reducible] def basic (e : μ ≃ Fin g) {a : Vec g} (ha : Pos a)
    (hr : ∀ i, ∃ q : ℚ, (q : ℝ) = a i) : Slate g μ where
  card := (Nat.card_congr e).trans (Nat.card_fin _)
  lo := 0
  hi := a ∘ e
  m := axes a
  ix := slotIx e a
  inj := slotIx_inj e a
  lays := slotIx_grid e ha hr

variable (R : Slate g μ)

lemma rho : R.m.ρ = breadth R.lo R.hi := by
  apply tendsto_nhds_unique R.m.tends
  apply (grid_density R.card R.lo R.hi).congr'
  filter_upwards [R.lays] with n hn
  rw [Nat.card_congr (Equiv.ofInjective _ (R.inj n)), hn]
  simp

abbrev pad (F : GField) (W : (frame g).Width) :=
  book U.ultra F (sky W.w) R.lo R.hi

def FitsHere (n : ℕ) (f : Poly μ) : Prop :=
  (f.support : Set _) ⊆ Set.range (R.ix n)

lemma mem_rect_iff (x : ℕ → Poly μ) :
    (↑x : Raw μ U.ultra) ∈ rect U.ultra R.lo R.hi ↔ ∀ᶠ n in U.f, R.FitsHere n (x n) := by
  rw [mem_rect]
  refine eventually_congr (R.lays.mono fun n hn => ?_)
  rw [rectAt_iff_grid,FitsHere,hn]
  rfl

def pack (n) : (R.m.ι n → K) →+ Poly μ :=
  AddMonoidHom.mk' (scroll (R.ix n)) (scroll_add _)

lemma pack_inj (n) : Function.Injective (R.pack n) := scroll_injective (R.inj n)

lemma fits_pack (n v) : R.FitsHere n (R.pack n v) := scroll_support

def sample (n) : Poly μ →+ (R.m.ι n → K) := by
  exact AddMonoidHom.mk' (fun f j => f.coeff (R.ix n j))
    (fun _ _ => funext fun _ => Finsupp.add_apply ..)

lemma sample_pack (n v) : R.sample n (R.pack n v) = v :=
  funext (scroll_coeff (R.inj n) v)

lemma pack_sample {n f} (h : R.FitsHere n f) : R.pack n (R.sample n f) = f :=
  scroll_eq (R.inj n) h (fun _ => rfl)

lemma coeff_pack {n v} {P : K → Prop} (h0 : P 0) (hv : ∀ j, P (v j)) (z) :
    P ((R.pack n v).coeff z) := by
  by_cases h : z ∈ Set.range (R.ix n)
  · obtain ⟨j,rfl⟩ := h
    change P ((R.sample n (R.pack n v)) j)
    rw [sample_pack]
    exact hv j
  · rw [show (R.pack n v).coeff z = 0 from scroll_off h]
    exact h0

lemma over_pack {F : GField} {n v} (hv : ∀ j, v j ∈ F.subfield) :
    overAt F (R.pack n v) :=
  R.coeff_pack F.subfield.zero_mem hv

lemma bound_pack {n v p ε} (hv : ∀ x : PinPoint, ∀ j, x.abv (v j) ≤ cap n p ε x) :
    boundAt n p ε (R.pack n v) :=
  fun x => R.coeff_pack (P := fun z => x.abv z ≤ cap n p ε x)
     (by rw [map_zero]; exact (cap_pos ..).le) (hv x)

lemma over_lift {F : GField} {n f} (h : overAt F f) (hf : R.FitsHere n f) :
    ∃ v, R.pack n (F.emb ∘ v) = f := by
  choose v hv using fun j => LField.mem_subfield.mp (h (R.ix n j))
  exact ⟨v,(congrArg (R.pack n) (funext hv)).trans (R.pack_sample hf)⟩

end Slate

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
