module

public import OAI.NumberTheory.ABC.Cost.UpperDefs
import OAI.NumberTheory.ABC.Cost.UpperCold
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# The one-sided residue upper price

We construct a residue upper price from a sufficiently hot sample. Compare
`prices:residue` in §9 of ABC. Here we work before completion,
use globally integral lifts, and replace the o(1) comparison error by
width times log 2. For upper bounds we don't choose canonical lifts:
an upper price certifies that *some* cheap lift exists, and all operations
are done on the lifts, avoiding any comparison cost!

In two places we need to compare lifts of a nonzero tensor. Under width
and format bounds, all these costs are nonnegative (the lifts have a unit
entry), and the difference tensor of any two lifts costs ≤ 0 (we take
the temperature high enough to offset width times log of total size).
Thus they agree up to width times log 2 by pricing one lift as the other
plus the difference tensor.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.Lift

open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ### Lifting through a surjective coefficient map -/

variable {X Y : Type}

section

variable {R F : Type} [CommRing R] [CommRing F] (f : R →+* F)

lemma comp_tmul (T : X → R) (U : Y → R) :
    f ∘ tmul T U = tmul (f ∘ T) (f ∘ U) :=
  funext fun _ => map_mul ..

lemma comp_tpi {I : Type} [Fintype I] {X : I → Type} (T : ∀ i, X i → R) :
    f ∘ tpi T = tpi (fun i => f ∘ T i) :=
  funext fun _ => map_prod ..

lemma comp_wire :
    f ∘ wire X R = wire X F := by
  funext x
  simp [wire]

lemma comp_sum {I : Type} [Fintype I] (T : I → X → R) :
    f ∘ (∑ i, T i) = ∑ i, f ∘ T i := by
  funext x
  simp

variable {f}

lemma lift_pure (surj : Function.Surjective f)
    {S : Type} {L : Layout S X} {T : X → F} (h : L.Pure T) :
    ∃ U : X → R, L.Pure U ∧ f ∘ U = T := by
  choose g hg using surj
  obtain ⟨s, c, a, ha, e⟩ := h
  refine ⟨fun x => g c * ∏ i ∈ s, g (a i x),
    ⟨s, g c, fun i => g ∘ a i, fun i => (ha i).then_apply g, fun _ => rfl⟩, ?_⟩
  ext
  simp [e, hg]

end

/-! ### The one-sided upper price -/

variable {K F : Type} [Field K] [NumberField K] [Field F]
variable {H : ColdPrice K} {t : ℝ} {v : FinPlace K} {red : 𝓞 K →+* F}
variable (P : H.Sample (RingHom.id K) t v) (surj : Function.Surjective red)

local notation:max "ιₐ" K:max => algebraMap (𝓞 K) K

lemma av_le_one (x : 𝓞 K) : P.av (ιₐ K x) ≤ 1 :=
  abv_le_one_of_isIntegral P.price.ultra x.property

include surj in
def upperPrice : UpperPrice F where
  Cheap {X} _ L T c := ∃ U, red ∘ U = T ∧ P.price.val L (ιₐ K ∘ U) ≤ ↑c
  mono' h hb := by
    obtain ⟨T, rfl, hT⟩ := h
    exact ⟨T, rfl, hT.trans (WithBot.coe_le_coe.mpr hb)⟩
  zero L b := ⟨0, by simp, by simp⟩
  tmul' h h' := by
    obtain ⟨T, rfl, hT⟩ := h
    obtain ⟨U, rfl, hU⟩ := h'
    refine ⟨tmul T U, comp_tmul .., ?_⟩
    rw [comp_tmul, P.price.val_tmul, WithBot.coe_add]
    exact add_le_add hT hU
  tpi h := by
    choose T he hT using h
    cases funext he
    refine ⟨tpi T, comp_tpi .., ?_⟩
    rw [comp_tpi, P.price.val_tpi, WithBot.coe_sum]
    exact Finset.sum_le_sum (fun i _ => hT i)
  sum hs hL _ h := by
    choose T he hT using h
    cases funext he
    refine ⟨_, comp_sum red T, ?_⟩
    rw [comp_sum, WithBot.coe_add]
    exact P.price.val_sum_le hs hL hT
  wire a b X := by
    refine ⟨wire _ _, comp_wire .., ?_⟩
    rw [comp_wire]
    exact price_val_wire_le ..
  res' := by
    intro X Y _ _ L M _ _ _ h hr
    obtain ⟨T, rfl, hT⟩ := h
    let := Fintype.ofFinite X
    obtain ⟨_, hp, e⟩ := (Layout.res_iff ..).mp hr
    obtain ⟨g, hg, rfl⟩ := lift_pure surj hp
    refine ⟨fun y => ∑ x, T x * g (x, y), ?_, le_trans ?_ hT⟩
    · ext; simp [e]
    · exact P.price.mono_kernel (hg.hom (ιₐ K)) (fun _ => av_le_one P _) (by simp)

/-! ### Comparing lifts -/

variable {w : ℝ} {n : ℕ}
variable (unit : ∀ x, red x ≠ 0 → P.av (ιₐ K x) = 1)
variable (small : ∀ x, red x = 0 → logBot (P.av (ιₐ K x)) ≤ ↑(-(w * Real.log n)))

section Comparison

variable [Finite X] {L : Layout Plane X} {s : Finset Plane}

include unit in
lemma val_nonneg (L : Layout Plane X) {T : X → 𝓞 K} (h : red ∘ T ≠ 0) :
    0 ≤ P.price.val L (ιₐ K ∘ T) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (P.price.entry_le_val L (ιₐ K ∘ T) x)
  rw [Function.comp_apply, unit _ hx, logBot_one]

include small in
lemma val_sub_nonpos (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : Flat.width s ≤ w) (hn : Nat.card X ≤ n)
    {T U : X → 𝓞 K} (he : red ∘ T = red ∘ U) :
    P.price.val L ((ιₐ K ∘ T) - (ιₐ K ∘ U)) ≤ 0 := by
  have logle : Real.log (Nat.card X) ≤ Real.log n := by
    by_cases hz : Nat.card X = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    exact Real.log_le_log (by positivity) (by exact_mod_cast hn)
  refine le_trans (P.price.val_le_of_entry_le (b := ↑(-(w * Real.log n))) hs hL ?_) ?_
  · intro x
    rw [Pi.sub_apply, Function.comp_apply, Function.comp_apply, ← map_sub]
    exact small _ (by rw [map_sub, sub_eq_zero]; exact congrFun he x)
  rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe, add_comm,
    ← sub_eq_add_neg, sub_nonpos]
  exact mul_le_mul hw logle (Real.log_natCast_nonneg _) ((P.price.width_nonneg _ hs).trans hw)

include unit small in
/-- If a nonzero residue tensor is Cheap, *any* lift has cost at most
that plus width times log 2. -/
lemma val_lift_le {c : ℝ} {T : X → 𝓞 K} (h : red ∘ T ≠ 0)
    (hc : (upperPrice P surj).Cheap L (red ∘ T) c)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hw : Flat.width s ≤ w) (hn : Nat.card X ≤ n) :
    P.price.val L (ιₐ K ∘ T) ≤ ↑(c + Flat.width s * Real.log 2) := by
  obtain ⟨U, he, hU⟩ := hc
  have hu := val_nonneg P unit L (he.symm ▸ h : red ∘ U ≠ 0)
  have herr := (val_sub_nonpos P small hs hL hw hn he.symm).trans hu
  have hadd := P.price.val_add_le hs hL ((ιₐ K ∘ T) - (ιₐ K ∘ U)) (ιₐ K ∘ U)
  rw [sub_add_cancel, max_eq_right herr] at hadd
  rw [WithBot.coe_add]
  exact hadd.trans (add_le_add hU le_rfl)

end Comparison

/-! ### The two comparisons -/

include unit small

/-- Use the lift from the first endpoint, compare at the second. -/
lemma hasMid : (upperPrice P surj).HasMid w n := by
  intro X I _ L a b U u v ha hb s hs hL hw hn
  rcases eq_or_ne U 0 with rfl | h
  · exact (upperPrice P surj).zero ..
  obtain ⟨T, rfl, ha⟩ := ha
  have hb' := val_lift_le P surj unit small h hb hs hL hw hn
  refine ⟨T, rfl, ?_⟩
  by_cases hz : ιₐ K ∘ T = 0
  · simp [hz]
  rw [P.price.val_eq_real _ hz, WithBot.coe_le_coe] at ha hb' ⊢
  have h2 : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  refine le_trans ((P.price.convexOn_real L (ιₐ K ∘ T)).2
    (Set.mem_univ a) (Set.mem_univ b) h2 h2 (by norm_num)) ?_
  dsimp only [smul_eq_mul]
  linarith only [ha, hb']

include surj in
/-- A hot sample yields an upper price recovering on a chosen integral
tensor. Here:
* `P` is a sample of cold price `H`;
* `surj` says reduction is onto;
* `unit` handles elements with nonzero residue;
* `small` expresses that the temperature is high enough to make
  elements with zero residue cheap enough (-width bound times log of
  format size bound);
* `hnz` means `T`, if nonzero upstairs, remains nonzero on reduction;
* `close` bounds the price gap of `T` by 1.
-/
public theorem exists_recovers [Finite X] {L : Layout Plane X} {T : X → 𝓞 K}
    (hnz : ιₐ K ∘ T ≠ 0 → red ∘ T ≠ 0)
    (close : H.val L (ιₐ K ∘ T) ≤ P.price.val L (ιₐ K ∘ T) + 1) :
    ∃ R : UpperPrice F, R.Recovers w n H red L T := by
  refine ⟨upperPrice P surj, hasMid P surj unit small, ?_, ?_⟩
  · intro Y _ M U _ h
    exact ⟨U, rfl, (P.upper M (fun _ => av_le_one P _)).trans h⟩
  intro Y _ _ a b c hc s hs hL ha hb hw hn
  by_cases hz : ιₐ K ∘ T = 0
  · simp [hz]
  -- Compare the canonical lift T ⊗ wire with the cheap lift.
  have hnzw : tmul (red ∘ T) (wire Y F) ≠ 0 := by
    refine tmul_ne_zero (hnz hz) ?_
    exact Function.ne_iff.mpr ⟨(Classical.ofNonempty, Classical.ofNonempty), by simp [wire]⟩
  have hsupp : (L.prod (Layout.wire a b Y)).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset hL <|
      (Layout.supp_prod ..).trans <| Set.union_subset
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb)))
  rw [← comp_wire red, ← comp_tmul] at hc hnzw
  have h := val_lift_le P surj unit small hnzw hc hs hsupp hw
    (by simpa [Nat.card_prod, sq] using hn)
  rw [comp_tmul, comp_wire, P.price.val_tmul, price_val_wire] at h
  refine le_trans (add_le_add close le_rfl) ?_
  rw [add_right_comm, WithBot.coe_add, WithBot.coe_one]
  exact add_le_add h le_rfl

end OAI.NumberTheory.ABC.Cost.Lift
