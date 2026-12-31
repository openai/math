module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Pebble.Pebbles
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Critical unary patching

Existence and uniqueness (no gauge needed). Only the rectangular rank is used.
On an axis based at width zero, spaces for disjoint increments are in direct sum.
To patch at mark p we take the p-component of the given datum, then sum over marks.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open RR Grid

section Axis

variable {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable {R A : Type} [Ring R] [AddCommGroup A] [Module R A]

private structure Axis (X : P → Submodule R A) : Prop where
  mono : Monotone X
  zero : X 0 = ⊥
  inf : ∀ a b, Off a b → X a ⊓ X b = ⊥
  sup : ∀ a b, Off a b → X (a+b) = X a ⊔ X b

variable {X : P → Submodule R A} (h : Axis X)
include h

private lemma Axis.span {g : Finset P} (hg : Apart g) :
    X (whole g) = ⨆ p ∈ g, X p := by
  classical
  induction g using Finset.induction_on with
  | empty => simp [whole, h.zero]
  | @insert p g hp ih =>
    have hm : p ∈ insert p g := Finset.mem_insert_self ..
    have hoff := (hg.rest hm).symm
    rw [Apart.sub_whole hm, Finset.erase_insert hp] at hoff
    rw [show whole _ = p + whole g from Finset.sum_insert hp, h.sup _ _ hoff,
        ih (hg.mono (Finset.subset_insert ..)), Finset.iSup_insert]

private lemma Axis.patch {g : Finset P} (hg : Apart g)
    (a : g → P) (ha : ∀ p, Off (a p) p.val)
    (y : g → A) (hy : ∀ p, y p ∈ X (whole g + a p)) :
    ∃! x, x ∈ X (whole g) ∧ ∀ p : g, x - y p ∈ X (whole g - p.val + a p) := by
  classical
  let b (p : g) := whole g - p.val + a p
  have hoff p : Off p.val (b p) := ((hg.rest p.property).add (ha p)).symm
  have part (p : g) : ∃ u : X p.val, (u : A) - y p ∈ X (b p) := by
    have mem := hy p
    rw [show whole g + a p = p.val + b p by unfold b; abel, h.sup _ _ (hoff p)] at mem
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp mem
    refine ⟨⟨u, hu⟩, ?_⟩
    simpa only [← he, Subtype.coe_mk, sub_add_cancel_left] using (X (b p)).neg_mem hv
  choose u hu using part
  have rest (v : ∀ p : g, X p.val) (p : g) :
      (∑ q, (v q : A)) - (v p : A) ∈ X (b p) := by
    rw [← Finset.sum_erase_eq_sub (h := Finset.mem_univ p)]
    refine Submodule.sum_mem _ fun q hq => h.mono
      ((hg.le_rest q.property p.property ?_).trans (le_add_of_nonneg_right (ha p).left))
      (v q).property
    exact fun e => (Finset.mem_erase.mp hq).1 (Subtype.ext e)
  have span : X (whole g) = ⨆ p : g, ⨆ (_ : p ∈ Finset.univ), X p.val := by
    rw [h.span hg]
    simp [iSup_subtype]
  simp_rw [span, Submodule.mem_iSup_finset_iff_exists_sum]
  refine ⟨_, ⟨⟨u, rfl⟩, fun p => ?_⟩, ?_⟩
  · simpa only [sub_add_sub_cancel] using (X (b p)).add_mem (rest u p) (hu p)
  rintro _ ⟨⟨v, rfl⟩, hv⟩
  refine Finset.sum_congr rfl fun p _ => sub_eq_zero.mp ?_
  have hmem : (v p : A) - u p ∈ X (b p) := by
    have h1 := (X (b p)).sub_mem (hv p) (rest v p)
    simpa only [sub_sub_sub_cancel_left, sub_sub_sub_cancel_right] using
      (X (b p)).sub_mem h1 (hu p)
  exact (h.inf _ _ (hoff p)).le ⟨(X _).sub_mem (v p).property (u p).property, hmem⟩

end Axis

section

variable {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma rectAxis {E : Point} {X : Rectangular K E} (h : X.Rect)
    (i : ℕ) {d} (hd : (X.weight d).w i = 0) :
    Axis (fun a => X.W (d + Finsupp.single i a)) := by
  have := h.clear
  let P : Pole K → Pebble E X.A := fun a =>
    ⟨X.W (d + Finsupp.single i a), h.stone _, h.finite _⟩
  have rank {a} (ha : 0 ≤ a) : rk (P a) = Pole.width a * (X.weight d).coeff {i} := by
    rw [Pebble.rk_eq]
    dsimp only [P]
    rw [h.length, ENNReal.toReal_ofReal (show 0 ≤ (X.weight _).vol from Weight.coeff_nn ..),
        Weight.vol_one _ i]
    congr 1
    · rw [X.weight_w, Finsupp.add_apply, Finsupp.single_eq_same, map_add,
          ← add_assoc, ← X.weight_w, hd, zero_add, max_eq_left (Pole.width_nonneg ha)]
    · refine X.t.atBox_congr fun j hj => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simpa using hj), add_zero]
  have zero : P 0 = ⊥ :=
    (eq_of_le_of_rk_ge bot_le (by rw [rank le_rfl, map_zero, zero_mul, Valley.zero])).symm
  have meet {a b} (ho : Off a b) : P a ⊓ P b = ⊥ := by
    have e : Finsupp.single i a ⊓ Finsupp.single i b = Finsupp.single i 0 := by
      ext j : 1; obtain rfl|n := eq_or_ne i j
      · simpa using (show a ⊓ b = 0 from ho)
      · simp [n]
    rw [← zero]
    apply Pebble.ext_sub
    dsimp only [Pebble.sub_inf, P]
    rw [← h.inf, ← add_inf, e]
  have mono : Monotone P := fun _ _ hab => Pebble.sub_le.mp
    (h.mono (add_le_add le_rfl (Finsupp.single_le_single.mpr hab)))
  refine ⟨fun _ _ ha => mono ha, congrArg Pebble.sub zero,
    fun _ _ ho => congrArg Pebble.sub (meet ho), fun a b ho => ?_⟩
  suffices P a ⊔ P b = P (a+b) from congrArg Pebble.sub this.symm
  apply eq_of_le_of_rk_ge (sup_le
    (mono (le_add_of_nonneg_right ho.right)) (mono (le_add_of_nonneg_left ho.left)))
  have e := rk_sup_add_rk_inf (P a) (P b)
  rw [meet ho, Valley.zero, add_zero] at e
  rw [e, rank (add_nonneg ho.left ho.right), rank ho.left, rank ho.right, map_add, add_mul]

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

public lemma Cadre.Equipped.patch {D : Cadre K} {U : Coef} {R : Rates K} (h : D.Equipped R)
    {d : ℕ →₀ Pole K} (i : ℕ)
    {g} (hg : Grid.Apart g) (hc : Pole.width (Grid.whole g) = boxWidth D.b d i)
    (a : g → Pole K) (ha : ∀ p, a p ⊓ p.val = 0)
    (y : g → D.M U) (hy : ∀ p, y p ∈ D.X U (d + Finsupp.single i (a p))) :
    ∃! x, x ∈ D.X U d ∧
      ∀ p, x - y p ∈ D.X U (d + Finsupp.single i (a p) - Finsupp.single i p.val) := by
  let d₀ := d - Finsupp.single i (whole g)
  have ax : Axis (fun t => D.X U (d₀ + Finsupp.single i t)) := rectAxis
    (h.rect U).toRect i (by
      change D.b i + Pole.width (d₀ i) = 0
      dsimp only [d₀]
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, map_sub, hc, boxWidth]
      abel)
  have e := ax.patch hg a ha y
  have ew : d₀ + Finsupp.single i (whole g) = d := sub_add_cancel ..
  simp only [Finsupp.single_add, Finsupp.single_sub, ← add_assoc, ew,
    ← add_sub_assoc, sub_add_eq_add_sub] at e
  exact e hy

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
