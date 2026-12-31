module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBeatLaws
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Summation over inks and beats

A counting criterion for reindexing, and price bounds. For inhomogeneous
price estimates over `Ink` we can pay the volume cost only for the actual
number of letters of the summand (rather than the maximum).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

section
namespace ZoomCalc.MeasureZ

open scoped Tablet
variable [Zoom]

open Classical in
@[expose] def Counts {A : Type} (μ : MeasureZ A) : Prop :=
  ∀ a ∈ μ.set, (∫ᶻ i, if i = a then (1 : K) else 0 ∂μ) = 1

namespace Counts

variable {A B V : Type} {μ : MeasureZ A} {ν : MeasureZ B}
variable [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]

theorem single (hm : μ.Counts) {f : A → V} {a : A} (ha : a ∈ μ.set)
    (h : ∀ x ∈ μ.set, x ≠ a → f x = 0) :
    (∫ᶻ i, f i ∂μ) = f a := by
  classical
  calc
    _ = ∫ᶻ i, (if i = a then (1 : K) else 0) • f a ∂μ := by
      apply integralZ_congr
      intro i hi
      dsimp only
      by_cases e : i = a
      · rw [ite_eq_left e, one_smul, e]
      rw [ite_eq_right e, zero_smul, h i hi e]
    _ = _ := by rw [integralZ_smul_const, hm _ ha, one_smul]

theorem map (hm : μ.Counts) {U : Set B} {e : A → B} (he : Set.BijOn e μ.set U) :
    (μ.map U e he.mapsTo).Counts := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := he.surjOn hb
  rw [integralZ_map, hm.single ha]
  · simp only [↓reduceIte]
  · exact fun x hx h => ite_eq_right (fun g => h (he.injOn hx ha g))

variable [GenericTheory] {R S W : Type}
variable [Reps A R] [Reps B S] [DiscreteZ B]
variable [Reps V W] [AddCommGroup W] [Module ℝ W] [RepsCart V W]
variable [μ.Finite] [ν.Finite]

/-- Reindexing along an injection, with zeros apportioned flexibly. -/
theorem reindex (hm : μ.Counts) (hn : ν.Counts)
    {f : A → V} {g : B → V} {e : A → B}
    (hf : LiftsOn f μ.set) (he : LiftsOn e μ.set) (hi : μ.set.InjOn e)
    (hfg : ∀ a ∈ μ.set, e a ∈ ν.set → f a = g (e a))
    (hs : ∀ a ∈ μ.set, e a ∉ ν.set → f a = 0)
    (ht : ∀ b ∈ ν.set, b ∉ e '' μ.set → g b = 0) :
    (∫ᶻ i, f i ∂μ) = ∫ᶻ j, g j ∂ν := by
  classical
  let d a b := if e a = b then f a else 0
  have he' : LiftsOn (fun p => e p.1) (μ.set ×ˢ ν.set) :=
    he.comp (.fst .id) (fun _ h => h.1)

  have hd : LiftsOn (Function.uncurry d) (μ.set ×ˢ ν.set) :=
    (he'.eq (.snd .id)).if_then_else (hf.comp (.fst .id) (fun _ h => h.1)) (.const _)
  calc
    _ = ∫ᶻ a, ∫ᶻ b, d a b ∂ν ∂μ := by
      apply integralZ_congr
      intro a ha
      dsimp only
      by_cases h : e a ∈ ν.set
      · exact ((hn.single h (fun b hb hh => ite_eq_right (Ne.symm hh))).trans (ite_eq_left rfl)).symm
      rw [hs a ha h]
      exact ((integralZ_congr (fun b hb => ite_eq_right (fun E : e a = b => h (E.symm ▸ hb)))).trans
        (integralZ_zero ν)).symm
    _ = ∫ᶻ b, ∫ᶻ a, d a b ∂μ ∂ν := integralZ_swap_finite hd
    _ = _ := by
      apply integralZ_congr
      intro b hb
      dsimp only
      by_cases h : b ∈ e '' μ.set
      · obtain ⟨a,ha,rfl⟩ := h
        exact ((hm.single ha (fun x hx hh =>
          ite_eq_right (fun E => hh (hi hx ha E)))).trans (ite_eq_left rfl)).trans (hfg _ ha hb)
      rw [ht b hb h]
      exact (integralZ_congr (fun a ha => ite_eq_right (fun E => h ⟨a,ha,E⟩))).trans (integralZ_zero μ)

theorem bijOn (hm : μ.Counts) (hn : ν.Counts)
    {f : A → V} {g : B → V} {e : A → B}
    (hf : LiftsOn f μ.set) (he : LiftsOn e μ.set) (hi : Set.BijOn e μ.set ν.set)
    (hfg : ∀ a ∈ μ.set, f a = g (e a)) :
    (∫ᶻ i, f i ∂μ) = ∫ᶻ j, g j ∂ν :=
  hm.reindex hn hf he hi.injOn (fun a ha _ => hfg a ha)
    (fun _ ha h => (h (hi.mapsTo ha)).elim)
    (fun _ hb h => (h (hi.surjOn hb)).elim)

theorem change (hm : μ.Counts) (hn : ν.Counts)
    {g : B → V} {e : A → B}
    (hg : LiftsOn g ν.set) (he : LiftsOn e μ.set) (hi : Set.BijOn e μ.set ν.set) :
    (∫ᶻ i, g (e i) ∂μ) = ∫ᶻ j, g j ∂ν :=
  hm.bijOn hn (hg.comp he hi.mapsTo) he hi (fun _ _ => rfl)

end Counts
end ZoomCalc.MeasureZ
end

section
namespace ZoomCalc

open scoped Tablet
variable [Zoom] [GenericTheory] {A B R S : Type} [Reps A R] [Reps B S]

theorem counts_tabZ [Tabular A] : (tabZ A).Counts := by
  classical
  exact fun a _ => tabInt_ite_eq' a (fun _ => 1)

theorem MeasureZ.finite_image (μ : MeasureZ A) [μ.Finite] {t : Set B} {e : A → B}
    (h : Set.MapsTo e μ.set t) (he : LiftsOn e μ.set) (hs : Set.SurjOn e μ.set t) :
    (μ.map t e h).Finite :=
  finite_map _ he ((h.image_subset.antisymm hs) ▸ (MeasureZ.Finite.compact_set (μ := μ)).image he)

namespace MeasureZ.Counts

variable {μ : MeasureZ A} [μ.Finite] [DiscreteZ A]
variable {V W : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
variable [Reps V W] [AddCommGroup W] [Module ℝ W] [RepsCart V W]

theorem restrict (hm : μ.Counts) {U : Set A} [Tabular U] (hu : U ⊆ μ.set)
    {f : A → V} (hf : LiftsOn f U) (hs : ∀ i ∈ μ.set, i ∉ U → f i = 0) :
    (∫ᶻ i, f i ∂μ) = ∫ᶻ i : U, f i ∂tabZ U := by
  symm
  have g : Set.MapsTo Subtype.val (tabZ U).set U := fun i _ => i.property
  refine counts_tabZ.reindex hm (hf.comp (.val .id) g) (.val .id) Subtype.val_injective.injOn
    (fun _ _ _ => rfl) ?_ ?_

  · exact fun i hi h => (h (hu (g hi))).elim
  · exact fun i hi h => hs _ hi (fun hu' => h ⟨⟨i,hu'⟩,trivial,rfl⟩)

theorem price_restrict (hm : μ.Counts) {U : Set A} (hu : U ⊆ μ.set)
    {f : A → V} (hf : LiftsOn f U) (hs : ∀ i ∈ μ.set, i ∉ U → f i = 0)
    {c : K} {p q : ℝ} (hc : TabBound U c) (hp : Price p c) (hq : ∀ i ∈ U, Price q (f i)) :
    Price (p+q) (∫ᶻ i, f i ∂μ) := by
  let := hc.tabular
  rw [hm.restrict hu hf hs]
  refine price_integralZ_finite ?_ (hf.comp (.val .id) (fun i _ => i.property))
    (fun i _ => hq _ i.property)
  rw [tabZ_mass]
  exact hp.of_le tabCard_nonneg hc.bound

end MeasureZ.Counts
end ZoomCalc
end

namespace Ext.J

open ZoomCalc
open scoped ZoomCalc.Tablet
variable [Zoom] [GenericTheory]
variable {V W : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]

namespace Stage

variable [Request] [Design] [Forecast] (s : Stage)

private def cut : s.topBeat.set × s.topBeat.set → Beat :=
  fun z => (z.1,z.2)

omit [GenericTheory] in
private theorem cut_bij : Set.BijOn s.cut Set.univ s.beats.set := by
  refine ⟨fun z _ => ⟨z.1.property, z.2.property⟩,
    fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)), ?_⟩
  exact fun z h => ⟨(⟨z.1,h.1⟩,⟨z.2,h.2⟩),trivial,rfl⟩

instance : s.beats.Finite :=
  MeasureZ.finite_image (tabZ _) s.cut_bij.mapsTo
    (.pair (.val (.fst .id)) (.val (.snd .id))) s.cut_bij.surjOn

theorem counts_beats : s.beats.Counts :=
  counts_tabZ.map s.cut_bij

theorem beats_mass :
    s.beats.mass = tabCard s.topBeat.set * tabCard s.topBeat.set :=
  (tabZ_mass (A := s.topBeat.set × s.topBeat.set)).trans tabCard_prod

instance : s.beats.Pos :=
  pos_of_mass_nonneg (by rw [beats_mass]; exact mul_nonneg tabCard_nonneg tabCard_nonneg)

theorem price_beats_mass : Price (-s.fy (70*s.b')) s.beats.mass := by
  have h : Price (s.fy (-35*s.b')) (tabCard s.topBeat.set) :=
    Zed.count_floor_price (by eprice [s.weight_pos])
  rw [beats_mass]
  exact (h.mul h).mono (by eprice [s.weight_pos])

variable [Reps V W] [AddCommGroup W] [Module ℝ W] [RepsCart V W] {s}
variable {f : Beat → V}

theorem price_beats (hf : LiftsOn f s.beats.set) {p : ℝ}
    (hp : ∀ i ∈ s.beats.set, Price p (f i)) :
    Price (p - s.fy (70*s.b')) (∫ᶻ i, f i ∂s.beats) := by
  rw [sub_eq_add_neg, add_comm]
  exact price_integralZ_finite s.price_beats_mass hf hp

theorem beats_neg (hf : LiftsOn f s.beats.set) :
    (∫ᶻ i, f (-i) ∂s.beats) = ∫ᶻ i, f i ∂s.beats :=
  s.counts_beats.change s.counts_beats hf (.neg .id)
    ⟨fun _ h => Beat.neg_mem_box.mpr h, neg_injective.injOn,
     fun i h => ⟨_, Beat.neg_mem_box.mpr h, neg_neg i⟩⟩

theorem beats_add {j : Beat} (hj : s.Allows s.fullWidth j)
    (hf : LiftsOn f s.beats.set)
    (hs : ∀ i, f i ≠ 0 → s.Allows s.fullWidth i) :
    (∫ᶻ i, f (i+j) ∂s.beats) = ∫ᶻ i, f i ∂s.beats := by
  symm
  refine s.counts_beats.reindex s.counts_beats (e := (· - j)) hf (.sub .id (.const _))
    (fun _ _ _ _ h => sub_left_inj.mp h) (fun i _ _ => congrArg f (sub_add_cancel i j).symm) ?_ ?_
  · intro i _ h
    by_contra g
    exact h (((hs i g).sub hj).mem_beats le_rfl)
  · intro i _ h
    by_contra g
    exact h ⟨i+j, (hs _ g).mem_beats le_rfl, add_sub_cancel_right _ _⟩

end Stage

namespace Ink

variable {A R : Type} [Reps A R] [Tabular A] {n : ℕ}

omit [GenericTheory] in
private theorem val_bij :
    Set.BijOn (Subtype.val : {m : Ink A // m.card ≤ n} → Ink A) Set.univ (countZ A n).set :=
  ⟨fun i _ => i.property, Subtype.val_injective.injOn, fun i h => ⟨⟨i,h⟩,trivial,rfl⟩⟩

instance : (countZ A n).Finite :=
  MeasureZ.finite_image (tabZ _) val_bij.mapsTo (.val .id) val_bij.surjOn

theorem counts_countZ : (countZ A n).Counts := counts_tabZ.map val_bij

theorem countZ_mass : (countZ A n).mass = tabCard {m : Ink A // m.card ≤ n} :=
  tabZ_mass

instance : (countZ A n).Pos :=
  pos_of_mass_nonneg (by rw [countZ_mass]; exact tabCard_nonneg)

variable {w : ℝ}

theorem price_mass (hw : 0 ≤ w) (h : Price (-w) (tabCard A)) :
    Price (-(n*w)) (countZ A n).mass := by
  have hu : Price 0 (tabCard ℤˣ) := by rw [tabCard_fintype]; exact .natCast _
  have hv : Price (-w) (tabCard (ℤˣ × A)) := by
    rw [tabCard_prod]
    simpa only [zero_add] using hu.mul h
  rw [countZ_mass, ← mul_neg]
  exact ((hv.add (.mono .one (neg_nonpos.mpr hw))).pow n).of_le tabCard_nonneg
    (((TabBound.exact (ℤˣ × A)).ms n).bound)

variable [Reps V W] [AddCommGroup W] [Module ℝ W] [RepsCart V W] {f : Ink A → V}

theorem countZ_flip (hf : LiftsOn f (countZ A n).set) :
    (∫ᶻ m : Ink A, f m.flip ∂countZ A n) = ∫ᶻ m, f m ∂countZ A n := by
  have hm : Set.MapsTo flip (countZ A n).set (countZ A n).set :=
    fun i h => by rw [mem_countZ, card_flip]; exact h
  exact counts_countZ.change counts_countZ hf (.ink_flip .id)
    ⟨hm, (show Function.Involutive (flip (A := A)) from flip_flip).injective.injOn,
     fun i h => ⟨_, hm h, flip_flip i⟩⟩

theorem limit_countZ {k : ℕ} (hk : k ≤ n)
    (hf : LiftsOn f (countZ A k).set)
    (hs : ∀ m, m.card ≤ n → k < m.card → f m = 0) :
    (∫ᶻ m, f m ∂countZ A n) = ∫ᶻ m, f m ∂countZ A k :=
  (counts_countZ.reindex counts_countZ hf .id Function.injective_id.injOn (fun _ _ _ => rfl)
    (fun _ h g => (g ((mem_countZ.mp h).trans hk)).elim)
    (fun m h g => hs _ h (not_le.mp (fun t => g ⟨m,t,rfl⟩)))).symm

/-- The volume allowance is only needed for the actual number of letters. -/
theorem price_countZ (hw : 0 ≤ w) (h : Price (-w) (tabCard A))
    (hf : LiftsOn f (countZ A n).set)
    {p : ℝ} (hp : ∀ m, m.card ≤ n → Price (p + m.card*w) (f m)) :
    Price p (∫ᶻ m, f m ∂countZ A n) := by
  let g (k : ℕ) (m : Ink A) := if m.card = k then f m else 0
  have hg {k} (hk : k ≤ n) : LiftsOn (g k) (countZ A k).set :=
    (.if_then_else ((LiftsOn.id.ms_card).eq (.const k))
      (hf.mono (fun _ hh => (mem_countZ.mp hh).trans hk)) (.const 0))

  have eq : (∫ᶻ m, f m ∂countZ A n) =
      ∑ k ∈ Finset.range (n+1), ∫ᶻ m, g k m ∂countZ A n := by
    rw [← integralZ_sum]
    apply integralZ_congr
    intro m hm
    simp [g, Nat.lt_succ_of_le (mem_countZ.mp hm)]
  rw [eq]
  refine Price.sum ?_
  intro k hk0
  have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk0)
  rw [limit_countZ hk (hg hk) (fun _ _ h => ite_eq_right h.ne')]
  rw [show p = -(k*w) + (p + k*w) by rw [add_comm p, neg_add_cancel_left]]
  refine price_integralZ_finite (price_mass hw h) (hg hk) ?_
  intro m hm
  by_cases hh : m.card = k
  · rw [← hh, show g m.card m = f m from ite_eq_left rfl]
    exact hp m (hh.trans_le hk)
  · rw [show g k m = 0 from ite_eq_right hh]
    exact .zero

end Ink
end Ext.J

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
