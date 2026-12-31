module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Tap
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Saturated tap scenes

Abstract a price a > 0 and a saturated scene into a `World`.
For the saturation construction, we also prepare some basic signal algebra.

Part of spectral extension for P9 TP after Synthetic I §48.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact

open Tap

/-- A saturated scene (without costs). -/
structure World (ι A Row : Type) [Ring A] [Algebra ℚ A] where
  a : ℝ
  pos : 0 < a
  scene : Scene ι A Row
  legal : Legal scene
  free : ∀ {P t}, Free a P t → P ⊆ scene → t ∈ scene
  split : ∀ (B : Bundle ι) (f), B.taps f ⊆ scene →
    ∀ d b, ∃ i : Row, B.split f i d b ⊆ scene

variable {ι A Row : Type} [Ring A]

lemma taps_iff {B : Bundle ι} {f : Signal A Row} {S : Scene ι A Row} :
    B.taps f ⊆ S ↔ (f, .mark 0, B.base) ∈ S ∧ (f, .mark B.c, B.h) ∈ S ∧
      ∀ d b, (d, b) ∈ B.plot.tests → (f, .edge (d.key B.plot.page), -b) ∈ S := by
  simp only [Bundle.taps, Set.insert_subset_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun h d b m => h ⟨d, b, m, rfl⟩
  · rintro h _ ⟨d, b, m, rfl⟩
    exact h d b m

lemma fst_tap {B : Bundle ι} {f : Signal A Row} {t} (h : t ∈ B.taps f) : t.1 = f := by
  rcases h with rfl | rfl | ⟨_, _, _, rfl⟩ <;> rfl

lemma taps_finite (B : Bundle ι) (f : Signal A Row) : (B.taps f).Finite := by
  let X := {p | p ∈ B.plot.tests}
  let g : Dir ι × ℝ → Entry ι A Row :=
    fun p => (f, .edge (p.1.key B.plot.page), -p.2)
  have h : X.Finite := B.plot.tests.finite_toSet
  unfold Bundle.taps
  refine Set.Finite.insert _ (Set.Finite.insert _ ((h.image g).subset ?_))
  rintro _ ⟨d, b, m, rfl⟩
  exact ⟨(d, b), m, rfl⟩

open AddMonoidAlgebra

def augmentation : Signal A Row →+* A where
  toFun f := f.coeff 0
  map_zero' := by simp
  map_add' := by simp
  map_one' := by simp
  map_mul' f g := by
    rw [coeff_mul_antidiag _ _ _ {(0, 0)}, Finset.sum_singleton]
    rintro ⟨x, y⟩
    simp

def apex : Signal A Row →+* Signal A Row :=
  singleZeroRingHom.comp augmentation

lemma apex_zero_iff (f : Signal A Row) : apex f = 0 ↔ f.coeff 0 = 0 := by
  change single 0 (f.coeff 0) = (0 : Signal A Row) ↔ _
  simp

@[simp] lemma apex_single (x : A) :
    apex (single 0 x : Signal A Row) = single 0 x := by
  change single 0 ((single 0 x : Signal A Row).coeff 0) = _
  simp

@[simp] lemma apex_apex (f : Signal A Row) : apex (apex f) = apex f := apex_single _

@[simp] lemma apex_scalar [Algebra ℚ A] (q : ℚ) :
    apex (algebraMap ℚ (Signal A Row) q) = algebraMap ℚ (Signal A Row) q :=
  apex_single _

@[simp] lemma apex_X (i : Row) : apex (X i : Signal A Row) = 0 := by
  simp [apex_zero_iff, X]

lemma commute_X (i : Row) (g : Signal A Row) : Commute (X i) g :=
  single_commute (add_comm _) Commute.one_left _

lemma apex_world [Algebra ℚ A] {W : World ι A Row}
    {f : Signal A Row} {s h} (m : (f, s, h) ∈ W.scene) : apex f = 0 :=
  (apex_zero_iff f).mpr (W.legal.positive _ m)

/-- Subring avoiding a row. -/
def avoid (i : Row) : Subring (Signal A Row) where
  carrier := {f | ∀ m ∈ f.coeff.support, m i = 0}
  add_mem' {f g} hf hg m hm := by
    classical
    rw [coeff_add] at hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
    · exact hf m h
    · exact hg m h
  mul_mem' {f g} hf hg m hm := by
    classical
    obtain ⟨m, hm', n, hn, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ hm)
    simp [hf m hm', hg n hn]
  zero_mem' := by simp
  neg_mem' {f} hf m hm := by
    exact hf m (by simpa using hm)
  one_mem' m hm := by
    change m ∈ (coeff (single 0 1 : Signal A Row)).support at hm
    rw [coeff_single] at hm
    obtain rfl : m = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
    rfl

lemma avoid_single {m : Row →₀ ℕ} {i} (h : m i = 0) (x : A) :
    single m x ∈ avoid i := by
  intro n hn
  rw [coeff_single] at hn
  obtain rfl : n = m := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
  exact h

lemma avoid_X {i j : Row} (hne : i ≠ j) : (X i : Signal A Row) ∈ avoid j :=
  avoid_single (by simp [hne]) _

namespace World

open NNReal

variable [Algebra ℚ A] (W : World ι A Row)
  {s : Spot ι} {c : ℝ≥0} {h k : ℝ} {f g : Signal A Row}

lemma tap_zero (s h) : (0, s, h) ∈ W.scene :=
  W.free (.zero s h) (Set.empty_subset _)

lemma weaker (m : (f, s, h) ∈ W.scene) (le : k ≤ h) : (f, s, k) ∈ W.scene :=
  W.free (.weaken f s le) (Set.singleton_subset_iff.mpr m)

lemma tap_smul (q : ℚ) (m : (f, s, h) ∈ W.scene) : (q • f, s, h) ∈ W.scene :=
  W.free (.smul q f s h) (Set.singleton_subset_iff.mpr m)

lemma tap_neg (m : (f, s, h) ∈ W.scene) : (-f, s, h) ∈ W.scene := by
  simpa using W.tap_smul (-1) m

lemma tap_add (m : (f, s, h) ∈ W.scene) (n : (g, s, h) ∈ W.scene) : (f + g, s, h) ∈ W.scene :=
  W.free (.add f g s h) (by simp [Set.insert_subset_iff, m, n])

lemma tap_mul (m : (f, s, h) ∈ W.scene) (n : (g, s, k) ∈ W.scene) : (f * g, s, h + k) ∈ W.scene :=
  W.free (.mul f g s h k) (by simp [Set.insert_subset_iff, m, n])

def Based (f : Signal A Row) : Prop :=
  ∃ h, (f, .mark 0, h) ∈ W.scene

lemma based_zero : W.Based 0 := ⟨0, W.tap_zero ..⟩

variable {W}

lemma Based.apex_zero (m : W.Based f) : apex f = 0 := apex_world m.choose_spec

lemma Based.comm (m : W.Based f) (n : W.Based g) : Commute f g :=
  W.legal.commute _ m.choose_spec _ n.choose_spec

lemma Based.neg (m : W.Based f) : W.Based (-f) := ⟨_, W.tap_neg m.choose_spec⟩

lemma Based.smul (m : W.Based f) (q : ℚ) : W.Based (q • f) := ⟨_, W.tap_smul q m.choose_spec⟩

lemma Based.add (m : W.Based f) (n : W.Based g) : W.Based (f + g) := by
  obtain ⟨h, m⟩ := m
  obtain ⟨k, n⟩ := n
  exact ⟨_, W.tap_add (W.weaker m (min_le_left h k)) (W.weaker n (min_le_right ..))⟩

lemma Based.mul (m : W.Based f) (n : W.Based g) : W.Based (f * g) :=
  ⟨_, W.tap_mul m.choose_spec n.choose_spec⟩

/-- A default page. -/
def lane : Page ι where
  ray _ b := if b then 1 else 0
  distinct _ := by rintro (_ | _) (_ | _) <;> decide

variable (W)

/-- Base implies other marks. -/
lemma raise (m : (f, .mark 0, h) ∈ W.scene) (c : ℝ≥0) : (f, .mark c, h) ∈ W.scene := by
  apply W.free (.mark f ⟨⟨lane, []⟩, h, 0, h⟩ c h ?_)
  · simpa [taps_iff]
  · intro ξ m
    have : 0 < rad ξ := W.pos.trans m.1
    simp [mul_nonneg (coe_nonneg c) this.le]

lemma tap_root {n : ℕ} (hn : 0 < n) (b : W.Based f)
    (m : (f ^ n, .mark c, n * h) ∈ W.scene) : (f, .mark c, h) ∈ W.scene := by
  obtain ⟨k, mk⟩ := b
  apply W.free (.root f c hn (min_le_right k h))
  exact Set.insert_subset_iff.mpr
    ⟨W.weaker (W.raise mk c) (min_le_left ..), Set.singleton_subset_iff.mpr m⟩

end World

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact
