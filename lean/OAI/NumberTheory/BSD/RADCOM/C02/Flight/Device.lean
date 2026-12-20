module

public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Basic
public import OAI.NumberTheory.RankCircuits.Bose.Device

/-!
# Devices and trim convergence

For the ordinary (RC) sector price, trimming a Flight converges to its
device price. Also a constructor for a Flight for any device with countable
alphabet and finite site support.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Bose OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM.Flight

variable {S A B C : Type} (D : Flight S A)

/-- Unbounded Device. -/
abbrev device : Device S A :=
  ⟨D.X, D.loc, D.w, D.isScore, D.val⟩

lemma device_map (f : A → B) : (D.map f).device = D.device.map f := rfl

lemma device_join (E : Flight S B) (f : A → B → C) :
    (D.join E f).device = D.device.join E.device f := rfl

lemma device_prod [Mul A] (E : Flight S A) :
    (D.prod E).device = D.device.prod E.device := rfl

lemma device_bonus (c : ℝ) : (D.bonus c).device = D.device.bonus c := rfl

lemma device_atom {X : Type} [Finite X] (s : S) (w : X → ℝ) (f : X → A) :
    (atom s w f).device = Device.atom s w f := rfl

lemma device_pi [CommMonoid A] {I : Type} [Fintype I] (D : I → Flight S A) :
    (pi D).device = Device.pi (fun i => (D i).device) := rfl

/-- Finite trim Device. -/
abbrev trim (k : ℕ) : Device S A :=
  ⟨D.Y k, D.locY k, (D.w <| D.inc k ·), D.isScore_Y k, (D.val <| D.inc k ·)⟩

variable {K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (P : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v)

lemma price_trim_le (D : Flight S K) (k : ℕ) :
    (D.trim k).price P ≤ D.device.price P :=
  P.sector_pull_le D.w D.val (f := D.inc k) (fun _ _ _ => id)

lemma tendsto_price_trim (D : Flight S K) :
    Tendsto (fun k => (D.trim k).price P) atTop (𝓝 (D.device.price P)) := by
  refine tendsto_order.2 ⟨fun b h => ?_, fun b h => .of_forall ?_⟩
  · by_contra he
    apply h.not_ge
    apply P.sector_le_of_cofinal
    intro s hs _
    have h₁ : ∀ᶠ k in atTop, ∀ x ∈ s, x ∈ Set.range (D.inc k) :=
      (eventually_all_finite hs).mpr fun x _ => D.exhaust x
    obtain ⟨k, hk, hinc⟩ := ((not_eventually.mp he).and_eventually h₁).exists
    exact ⟨_, D.locY k, D.inc k, (fun _ _ _ => id), (fun _ hx => hinc _ hx), le_of_not_gt hk⟩
  · exact fun k => (D.price_trim_le P k).trans_lt h

lemma exists_exhaustion {X : Type} [Countable X] {L : Layout S X}
    (h : L.supp.Finite) :
    ∃ F : ℕ → Set X, (∀ k, L.Rectangle (F k) ∧ (F k).Finite) ∧
      ∀ x, ∀ᶠ k in atTop, x ∈ F k := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
  choose F sub prop using fun k : ℕ => Layout.exists_rectangle h ((Set.finite_Iic k).preimage
    (f := f) (hf.injOn))
  exact ⟨F, prop, fun x => (eventually_ge_atTop (f x)).mono fun k hk => sub k hk⟩

/-- Add arbitrary finite trims to a device on a countable alphabet. -/
def ofCountable (D : Device S A) [Countable D.X] (h : D.loc.supp.Finite) : Flight S A where
  X := D.X
  loc := D.loc
  w := D.w
  val := D.val
  isScore := D.isScore
  Y k := (exists_exhaustion h).choose k
  fin k := ((exists_exhaustion h).choose_spec.1 k).2
  inc _ := Subtype.val
  good k := ⟨((exists_exhaustion h).choose_spec.1 k).1.layout, rfl⟩
  exhaust x := ((exists_exhaustion h).choose_spec.2 x).mono fun _ h => ⟨⟨x,h⟩,rfl⟩

lemma device_ofCountable (D : Device S A) [Countable D.X] (h : D.loc.supp.Finite) :
    (ofCountable D h).device = D := rfl

end OAI.NumberTheory.BSD.RADCOM.Flight
