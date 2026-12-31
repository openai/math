module

public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Growth
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.Magnitude


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField
open Filter Set

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- The points represented by members of the internal set. The point type usually must
be provided (`Model` determines `X₀` from `X`, but not vice versa). -/
def shadow (s : ∀ i, Set (X₀ i)) : Set X :=
  {x | ∃ u, (Ev i, u i ∈ s i) ∧ Represents u x}

/-- Shadow of an internal set. -/
def CSet (S : Set X) : Prop :=
  ∃ s, S = shadow s

/-- A shadow presented so that *all* members of the internal set represent points. -/
def KSet (S : Set X) : Prop :=
  ∃ s, (∀ u, (Ev i, u i ∈ s i) → ∃ x : X, Represents u x) ∧ S = shadow s

theorem KSet.cSet {S : Set X} : KSet S → CSet S
  | ⟨s, _, h⟩ => ⟨s, h⟩

/-! ## Shadow operations -/

@[simp] theorem shadow_empty : shadow (fun _ => ∅) = (∅ : Set X) := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨_, h, _⟩
  obtain ⟨_, hi⟩ := h.exists
  exact hi

@[simp] theorem shadow_univ : shadow (fun _ => univ) = (univ : Set X) := by
  refine eq_univ_of_forall fun x => ?_
  exact ⟨_, Eventually.of_forall (fun _ => trivial), represents_reprSeq x⟩

theorem shadow_union (s t : ∀ i, Set (X₀ i)) :
    shadow (fun i => s i ∪ t i) = (shadow s : Set X) ∪ shadow t := by
  ext x
  constructor
  · rintro ⟨u, h, r⟩
    change ∀ᶠ i in ultra, u i ∈ s i ∨ u i ∈ t i at h
    rcases ultra.eventually_or.1 h with h | h
    · exact Or.inl ⟨u, h, r⟩
    · exact Or.inr ⟨u, h, r⟩
  · rintro (⟨u, h, r⟩ | ⟨u, h, r⟩)
    · exact ⟨u, h.mono (fun _ hi => Or.inl hi), r⟩
    · exact ⟨u, h.mono (fun _ hi => Or.inr hi), r⟩

theorem shadow_prod (s : ∀ i, Set (X₀ i)) (t : ∀ i, Set (Y₀ i)) :
    shadow (fun i => s i ×ˢ t i) = (shadow s : Set X) ×ˢ (shadow t : Set Y) := by
  ext x
  constructor
  · rintro ⟨u, h, r⟩
    exact ⟨⟨fun i => (u i).1, h.mono fun _ hi => hi.1, r.1⟩,
      ⟨fun i => (u i).2, h.mono fun _ hi => hi.2, r.2⟩⟩
  · rintro ⟨⟨u, h, r⟩, ⟨v, g, p⟩⟩
    exact ⟨fun i => (u i, v i), h.and g, r, p⟩

theorem cSet_univ : CSet (univ : Set X) := ⟨_, shadow_univ.symm⟩

theorem CSet.prod {S : Set X} {T : Set Y} (hS : CSet S) (hT : CSet T) :
    CSet (S ×ˢ T) := by
  obtain ⟨s, rfl⟩ := hS
  obtain ⟨t, rfl⟩ := hT
  exact ⟨_, (shadow_prod ..).symm⟩

theorem kSet_empty : KSet (∅ : Set X) :=
  ⟨_, fun _ h => h.exists.elim fun _ hi => hi.elim, shadow_empty.symm⟩

theorem KSet.union {S T : Set X} (hS : KSet S) (hT : KSet T) : KSet (S ∪ T) := by
  obtain ⟨s, hs, rfl⟩ := hS
  obtain ⟨t, ht, rfl⟩ := hT
  refine ⟨_, ?_, (shadow_union ..).symm⟩
  intro u h
  change ∀ᶠ i in ultra, u i ∈ s i ∨ u i ∈ t i at h
  exact (ultra.eventually_or.1 h).elim (hs _) (ht _)

theorem KSet.iUnion {ι : Type*} [Finite ι] {s : ι → Set X}
    (h : ∀ i, KSet (s i)) : KSet (⋃ i, s i) :=
  SupClosed.iSup_mem (s := {U | KSet U}) (fun _ h _ => KSet.union h) kSet_empty h

theorem KSet.prod {S : Set X} {T : Set Y} (hS : KSet S) (hT : KSet T) :
    KSet (S ×ˢ T) := by
  obtain ⟨s, hs, rfl⟩ := hS
  obtain ⟨t, ht, rfl⟩ := hT
  refine ⟨_, ?_, (shadow_prod ..).symm⟩
  intro u h
  obtain ⟨x, hx⟩ := hs (fun i => (u i).1) (h.mono fun _ hi => hi.1)
  obtain ⟨y, hy⟩ := ht (fun i => (u i).2) (h.mono fun _ hi => hi.2)
  exact ⟨(x, y), hx, hy⟩

variable [Scale]

/-- The target is a vector model; more precisely it's invariance of `Represents`
under eventual equality there that we'll need. -/
theorem KSet.image [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {S : Set X} {f : X → Y} (hS : KSet S) (hf : NearlyInternalOn f S) : KSet (f '' S) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · rw [image_empty]
    exact kSet_empty
  have : ∀ i, Nonempty (X₀ i) := fun i => ⟨reprSeq x₀ i⟩
  obtain ⟨s, hs, rfl⟩ := hS
  obtain ⟨F, hF⟩ := hf
  have lift v (h : Ev i, v i ∈ F i '' s i) :
      ∃ x ∈ shadow s, Represents v (f x) := by
    -- Any sequence in the internal image lifts, up to eventual equality.
    change Ev i, ∃ x ∈ s i, F i x = v i at h
    nonstandard at h
    obtain ⟨u, hu, he⟩ := h
    obtain ⟨x, r⟩ := hs _ hu
    have hx : x ∈ shadow s := ⟨u, hu, r⟩
    exact ⟨x, hx, (hF hx r).congr he⟩
  refine ⟨fun i => F i '' s i, ?_, ?_⟩
  · intro v h
    obtain ⟨x, _, r⟩ := lift v h
    exact ⟨_, r⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, ⟨u, h, r⟩, rfl⟩
      exact ⟨_, h.mono (fun _ hi => ⟨_, hi, rfl⟩), hF ⟨u, h, r⟩ r⟩
    · rintro _ ⟨v, h, q⟩
      obtain ⟨x, hx, r⟩ := lift v h
      exact ⟨x, hx, r.eq q⟩

end

/-! ## Parameterized extrema -/

section
variable [Scale]

theorem represents_microstep : Represents microstep (0 : 𝓡) := represents_zero_iff.mpr rapid_microstep

omit [Scale] in
/-- Elementary approximate minimization step used to prove extrema
and to select with respect to distance. -/
theorem exists_approx_minimizer {A : Type*} {s : Set A} (f : A → ℝ)
    (hne : s.Nonempty) (hb : BddBelow (f '' s)) {d : ℝ} (hd : 0 < d) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y + d := by
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ :=
    exists_lt_of_csInf_lt (hne.image f) (lt_add_of_pos_right _ hd)
  exact ⟨x, hx, fun y hy => h.le.trans (add_le_add_left (csInf_le hb ⟨_, hy, rfl⟩) d)⟩

/-!
Approximate selection picks independently at each raw index. The
concrete choice doesn't matter; what matters is that it only sees
the objective data at that index, so it also works with parameters.
-/

/-- Maximize with a rapidly decaying tolerance. -/
def nearMax {A : Type} [Nonempty A] (i) (s : Set A) (f : A → ℝ) :=
  Classical.epsilon fun x => x ∈ s ∧ ∀ y ∈ s, f y ≤ f x + microstep i

theorem ev_nearMax {X : ℕ → Type} [∀ i, Nonempty (X i)]
    {s : ∀ i, Set (X i)} (f : ∀ i, X i → ℝ) (hs : Ev i, (s i).Nonempty)
    (h : ∀ u : ∀ i, X i, (Ev i, u i ∈ s i) → PolyGrowth (fun i => f i (u i))) :
    Ev i, nearMax i (s i) (f i) ∈ s i ∧
      ∀ y ∈ s i, f i y ≤ f i (nearMax i (s i) (f i)) + microstep i := by
  -- Polynomial growth at every internal point, so surely the values
  -- are uniformly bounded above by a superpolynomial sequence.
  have b : Ev i, ∀ y ∈ s i, f i y ≤ scalePower (Scale.n i) i := by
    nonstandard
    intro u hu
    obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp (h u hu)
    filter_upwards [ha, Scale.huge a] with i k g
    exact (abs_le.mp (k.trans (scalePower_mono g _))).2
  filter_upwards [hs, b] with i hi g
  let F y := -(f i y)
  have lower : BddBelow (F '' s i) :=
    ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (g y hy)⟩
  obtain ⟨x, hx, ok⟩ := exists_approx_minimizer F hi lower (microstep_pos i)
  apply Classical.epsilon_spec (p := fun x => x ∈ s i ∧
    ∀ y ∈ s i, f i y ≤ f i x + microstep i)
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [← sub_le_iff_le_add', ← neg_sub_neg, sub_le_iff_le_add']
  exact ok y hy

variable {X P Z : Type} {X₀ P₀ Z₀ : ℕ → Type}
variable [Model X X₀] [Model P P₀] [Model Z Z₀]
variable {S : Set X} {D : Set P}

-- Rapid tolerance disappears upstairs, giving an exact maximum.
private theorem lift_nearMax [∀ i, Nonempty (X₀ i)] {s : ∀ i, Set (X₀ i)}
    (hs : ∀ u, (Ev i, u i ∈ s i) → ∃ x : X, Represents u x) (hne : (shadow (X := X) s).Nonempty)
    {f : X → 𝓡} {F} (hf : RepOn F f (shadow s)) :
    ∃ x ∈ shadow s, Represents (fun i => nearMax i (s i) (F i)) x ∧ IsMaxOn f (shadow s) x := by
  obtain ⟨_, _, h, _⟩ := hne
  have pick := ev_nearMax F (h.mono fun _ hi => ⟨_, hi⟩) (fun u hu => by
    obtain ⟨x, r⟩ := hs u hu
    exact (hf ⟨u, hu, r⟩ r).poly)
  have mem := pick.mono fun _ hi => hi.1
  obtain ⟨x, r⟩ := hs _ mem
  have hx : x ∈ shadow s := ⟨_, mem, r⟩
  refine ⟨x, hx, r, ?_⟩
  intro y hy
  obtain ⟨v, hv, q⟩ := hy
  rw [← add_zero (f x)]
  apply (hf ⟨v, hv, q⟩ q).le ((hf hx r).add represents_microstep)
  filter_upwards [hv, pick] with i hi k using k.2 _ hi

/-- A nearly-internal scalar function attains its maximum on a nonempty KSet. -/
theorem KSet.exists_isMaxOn {f : X → 𝓡} (hS : KSet S) (hne : S.Nonempty)
    (hf : NearlyInternalOn f S) : ∃ x ∈ S, IsMaxOn f S x := by
  have : ∀ i, Nonempty (X₀ i) := fun i => ⟨reprSeq hne.some i⟩
  obtain ⟨s, hs, rfl⟩ := hS
  obtain ⟨_, hf⟩ := hf
  obtain ⟨x, hx, -, m⟩ := lift_nearMax hs hne hf
  exact ⟨x, hx, m⟩

theorem KSet.exists_isMinOn {f : X → 𝓡} (hS : KSet S) (hne : S.Nonempty)
    (hf : NearlyInternalOn f S) : ∃ x ∈ S, IsMinOn f S x := by
  obtain ⟨x, hx, h⟩ := hS.exists_isMaxOn hne hf.neg
  exact ⟨x, hx, by simpa only [neg_neg] using h.neg⟩

/-- Common value at every maximizer. No nearly-internal choice of maximizer is required. -/
private theorem KSet.ni_argmax (hS : KSet S) (hne : S.Nonempty)
    {f : P × X → 𝓡} (hf : NearlyInternalOn f (D ×ˢ S))
    {g : P × X → Z} (hg : NearlyInternalOn g (D ×ˢ S)) {v : P → Z}
    (hv : ∀ p ∈ D, ∀ x ∈ S, IsMaxOn (fun y => f (p, y)) S x → g (p, x) = v p) :
    NearlyInternalOn v D := by
  have : ∀ i, Nonempty (X₀ i) := fun i => ⟨reprSeq hne.some i⟩
  obtain ⟨s, hs, rfl⟩ := hS
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨fun i p => G i (p, nearMax i (s i) (fun x => F i (p, x))), ?_⟩
  intro u p hp r
  have m : RepOn (fun i x => F i (u i, x)) (fun x => f (p, x)) (shadow s) :=
    fun _ _ hx q => hF ⟨hp, hx⟩ (r.prod q)
  obtain ⟨x, hx, q, ok⟩ := lift_nearMax hs hne m
  rw [← hv p hp x hx ok]
  exact hG ⟨hp, hx⟩ (r.prod q)

/-- Common value at every minimizer. -/
theorem KSet.ni_argmin (hS : KSet S) (hne : S.Nonempty)
    {f : P × X → 𝓡} (hf : NearlyInternalOn f (D ×ˢ S))
    {g : P × X → Z} (hg : NearlyInternalOn g (D ×ˢ S)) {v : P → Z}
    (hv : ∀ p ∈ D, ∀ x ∈ S, (∀ y ∈ S, f (p, x) ≤ f (p, y)) → g (p, x) = v p) :
    NearlyInternalOn v D :=
  hS.ni_argmax hne hf.neg hg fun p hp x hx k =>
    hv p hp x hx (fun _ hy => neg_le_neg_iff.mp (k hy))

/-- Greatest value on a nonempty KSet. -/
def colMax (S : Set X) (f : X → 𝓡) :=
  Classical.epsilon (IsGreatest (f '' S))

theorem KSet.colMax_spec (hS : KSet S) (hne : S.Nonempty)
    {f : X → 𝓡} (hf : NearlyInternalOn f S) : IsGreatest (f '' S) (colMax S f) := by
  obtain ⟨x, hx, m⟩ := hS.exists_isMaxOn hne hf
  apply Classical.epsilon_spec
  exact ⟨_, mem_image_of_mem _ hx, by rintro _ ⟨_, hy, rfl⟩; exact m hy⟩

/-- Maximum over the second factor. -/
theorem KSet.ni_colMax (hS : KSet S) (hne : S.Nonempty)
    {f : P × X → 𝓡} (hf : NearlyInternalOn f (D ×ˢ S)) :
    NearlyInternalOn (fun p => colMax S (fun x => f (p, x))) D := by
  apply hS.ni_argmax hne hf hf
  intro p hp x hx k
  refine IsGreatest.unique ?_ (hS.colMax_spec hne
    (hf.comp ((NearlyInternalOn.const p).prod NearlyInternalOn.id) (fun _ hy => ⟨hp, hy⟩)))
  exact ⟨⟨x, hx, rfl⟩, by rintro _ ⟨_, hy, rfl⟩; exact k hy⟩

end

/-! ## Extreme values of norms -/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

variable [Scale]

section
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- A scalar lifting of the norm. -/
theorem exists_norm_form :
    ∃ N : Y → 𝓡, NearlyInternal N ∧ (∀ y, 0 ≤ N y) ∧ ∀ y, ‖N y‖ = ‖y‖ := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  exact ⟨cmag, ni_cmag, cmag_nonneg, norm_cmag⟩

private theorem exists_increasing_form {S : Set X} {f : X → Y} (hf : NearlyInternalOn f S) :
    ∃ g : X → 𝓡, NearlyInternalOn g S ∧ ∀ x y, g x ≤ g y → ‖f x‖ ≤ ‖f y‖ := by
  obtain ⟨N, hN, hp, he⟩ := exists_norm_form (Y := Y)
  refine ⟨_, hN.after hf, ?_⟩
  intro x y h
  rw [← he, ← he (f y)]
  exact norm_mono (hp _) h

theorem KSet.exists_max_norm {S : Set X} {f : X → Y} (hS : KSet S) (hne : S.Nonempty)
    (hf : NearlyInternalOn f S) : ∃ x ∈ S, ∀ y ∈ S, ‖f y‖ ≤ ‖f x‖ := by
  obtain ⟨g, hg, he⟩ := exists_increasing_form hf
  obtain ⟨x, hx, h⟩ := hS.exists_isMaxOn hne hg
  exact ⟨x, hx, fun y hy => he _ _ (h hy)⟩

theorem KSet.exists_min_norm {S : Set X} {f : X → Y} (hS : KSet S) (hne : S.Nonempty)
    (hf : NearlyInternalOn f S) : ∃ x ∈ S, ∀ y ∈ S, ‖f x‖ ≤ ‖f y‖ := by
  obtain ⟨g, hg, he⟩ := exists_increasing_form hf
  obtain ⟨x, hx, h⟩ := hS.exists_isMinOn hne hg
  exact ⟨x, hx, fun y hy => he _ _ (h hy)⟩

/-! ## Closed, bounded and abundant -/

theorem KSet.isClosed {S : Set Y} (hS : KSet S) : IsClosed S := by
  refine isClosed_iff_frequently.mpr fun x hx => ?_
  obtain ⟨y, hy, h⟩ := hS.exists_min_norm hx.exists (NearlyInternalOn.id.sub (.const x))
  by_cases e : y = x
  · exact e ▸ hy
  · have near : ∀ᶠ z in nhds x, dist z x < dist y x := Metric.ball_mem_nhds x (dist_pos.mpr e)
    obtain ⟨z, hz, hz'⟩ := (hx.and_eventually near).exists
    rw [dist_eq_norm, dist_eq_norm] at hz'
    exact False.elim (hz'.not_ge (h z hz))

theorem KSet.isBounded {S : Set Y} (hS : KSet S) : Bornology.IsBounded S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Bornology.isBounded_empty
  obtain ⟨x, _, h⟩ := hS.exists_max_norm hne NearlyInternalOn.id
  rw [Metric.isBounded_iff_subset_closedBall (0 : Y)]
  exact ⟨‖x‖, fun y hy => mem_closedBall_zero_iff.mpr (h y hy)⟩

open Metric

/-- Insert a compact between concentric open and closed balls of the same radius;
likewise after restricting to a `CSet`. -/
theorem CSet.cut {S : Set Y} (hS : CSet S) (x : Y) (r : ℝ) :
    ∃ K, KSet K ∧ S ∩ ball x r ⊆ K ∧ K ⊆ S ∩ closedBall x r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.mpr hr, inter_empty]
    exact ⟨_, kSet_empty, .rfl, empty_subset _⟩
  obtain ⟨a, rfl⟩ : ∃ a, Real.exp a = r := ⟨_, Real.exp_log hr⟩
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  obtain ⟨s, rfl⟩ := hS
  obtain ⟨v, p⟩ := exists_represents x
  refine ⟨shadow (fun i => s i ∩ {z | ‖z - v i‖ ≤ scalePower a i}), ⟨_, ?_, rfl⟩, ?_, ?_⟩
  · intro u hu
    have : PolyGrowth (u - v) := polyGrowth_iff_le_scalePower.mpr ⟨a, hu.mono fun _ hi => hi.2⟩
    exact poly_iff_represents.mp (sub_add_cancel u v ▸ this.add p.poly)
  · rintro y ⟨⟨u, hu, q⟩, hy⟩
    rw [mem_ball, dist_eq_norm] at hy
    exact ⟨u, hu.and (((q.sub p).eventually_lt hy).mono fun _ hi => hi.le), q⟩
  · rintro y ⟨u, hu, q⟩
    refine ⟨⟨u, hu.mono (fun _ hi => hi.1), q⟩, ?_⟩
    rw [mem_closedBall, dist_eq_norm, (q.sub p).norm_le_exp_iff]
    exact Growth.of_le (hu.mono fun _ hi => hi.2.trans (le_abs_self _))

theorem exists_kSet_between_balls (x : Y) {r R : ℝ} (h : r < R) :
    ∃ K, KSet K ∧ closedBall x r ⊆ K ∧ K ⊆ ball x R := by
  obtain ⟨s, hrs, hsR⟩ := exists_between h
  obtain ⟨K, hK, h₁, h₂⟩ := cSet_univ.cut x s
  rw [univ_inter] at h₁ h₂
  exact ⟨K, hK, (closedBall_subset_ball hrs).trans h₁, h₂.trans (closedBall_subset_ball hsR)⟩

/-- Truncate a CSet to a KSet preserving any bounded portion. -/
theorem CSet.truncate {S B : Set Y} (hS : CSet S) (hb : Bornology.IsBounded B) :
    ∃ T, KSet T ∧ S ∩ B ⊆ T ∧ T ⊆ S := by
  obtain ⟨r, hr⟩ := hb.subset_ball 0
  obtain ⟨K, hK, h₁, h₂⟩ := hS.cut 0 r
  exact ⟨K, hK, (inter_subset_inter_right S hr).trans h₁, h₂.trans inter_subset_left⟩

theorem exists_kSet_superset {B : Set Y} (h : Bornology.IsBounded B) : ∃ K, KSet K ∧ B ⊆ K := by
  obtain ⟨K, hK, h₁, _⟩ := cSet_univ.truncate h
  rw [univ_inter] at h₁
  exact ⟨K, hK, h₁⟩

/-- Bounded retracts by nearly-internal maps are compact. -/
theorem kSet_of_retract {S : Set Y} (h : Bornology.IsBounded S)
    {f : Y → Y} (hf : NearlyInternal f) (hu : ∀ x, f x ∈ S) (hs : EqOn f id S) : KSet S := by
  obtain ⟨K, hK, h₁⟩ := exists_kSet_superset h
  have : S = f '' K := Subset.antisymm (fun x hx => ⟨x, h₁ hx, hs hx⟩)
    (image_subset_iff.mpr (fun x _ => hu x))
  rw [this]
  exact hK.image (hf.mono (subset_univ _))

theorem kSet_singleton {y : Y} : KSet ({y} : Set Y) :=
  kSet_of_retract Bornology.isBounded_singleton (.const y) (fun _ => rfl) (fun _ => Eq.symm)

end

theorem kSet_Icc {a b : 𝓡} : KSet (Icc a b) := by
  rcases lt_or_ge b a with h | h
  · rw [Icc_eq_empty h.not_ge]
    exact kSet_empty
  refine kSet_of_retract ?_ ?_ (fun x => (projIcc a b h x).property)
    (fun x hx => congrArg Subtype.val (projIcc_of_mem h hx))
  · rw [Metric.isBounded_iff_subset_closedBall a]
    refine ⟨‖b - a‖, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_mono (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 _)
  · exact (NearlyInternalOn.const a).max ((NearlyInternalOn.const b).min NearlyInternalOn.id)

theorem kSet_uIcc {a b : 𝓡} : KSet (uIcc a b) := kSet_Icc

end

/-! ## Bounds and uniform continuity -/

section
open Set Function Metric

variable [Scale] {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {P : Type} {P₀ : ℕ → Type} [Model P P₀] {S : Set P}

theorem KSet.exists_bound (h : KSet S) {f : P → Y} (hf : NearlyInternalOn f S) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ S, ‖f x‖ ≤ B := by
  obtain ⟨B, p, hB⟩ := (h.image hf).isBounded.exists_pos_norm_le
  exact ⟨B, p.le, fun _ hx => hB _ (mem_image_of_mem _ hx)⟩

theorem NearlyInternal.exists_bound {f : X → Y}
    (hf : NearlyInternal f) {T : Set X} (ht : Bornology.IsBounded T) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ T, ‖f x‖ ≤ B := by
  obtain ⟨K, k, i⟩ := exists_kSet_superset ht
  obtain ⟨_, nn, h⟩ := k.exists_bound (hf.mono (subset_univ _))
  exact ⟨_, nn, fun _ hx => h _ (i hx)⟩

theorem NearlyInternal.ball_bound {f : X → Y} (hf : NearlyInternal f) (r : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ B := by
  simpa only [mem_closedBall_zero_iff] using
    hf.exists_bound (isBounded_closedBall (x := 0) (r := r))

theorem KSet.tube_bound (h : KSet S) {f : P → X → Y}
    (hf : NearlyInternalOn (uncurry f) (S ×ˢ univ)) (r : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ p ∈ S, ∀ x, ‖x‖ ≤ r → ‖f p x‖ ≤ B := by
  obtain ⟨K, k, i⟩ := exists_kSet_superset (isBounded_closedBall (x := (0 : X)) (r := r))
  obtain ⟨_, nn, b⟩ := (h.prod k).exists_bound (hf.mono (prod_mono Subset.rfl (subset_univ _)))
  exact ⟨_, nn, fun p hp x hx => b (p, x) ⟨hp, i (mem_closedBall_zero_iff.mpr hx)⟩⟩

end

section
open Metric
variable [Scale] {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀] [Model Z Z₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]
  {S K : Set X}

/-- Uniform continuity near a KSet. -/
theorem NearlyInternalOn.kuniform {f : X → Y} (hf : NearlyInternalOn f S) (hK : KSet K) (hs : K ⊆ S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ S, dist y x < δ → dist (f y) (f x) < ε := by
  obtain ⟨k, h, rfl⟩ := hK
  obtain ⟨δ, hδ, g⟩ := hf.dc_uniform k (fun u hu =>
    let ⟨x, r⟩ := h u hu
    ⟨x, hs ⟨u, hu, r⟩, r⟩) he
  refine ⟨δ, hδ, ?_⟩
  rintro x ⟨u, hu, r⟩
  exact g u hu x r

theorem KSet.uniformContinuousOn {f : X → Y} (hK : KSet K) (hf : NearlyInternalOn f K) :
    UniformContinuousOn f K := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε he
  obtain ⟨δ, hδ, g⟩ := hf.kuniform hK Subset.rfl he
  exact ⟨δ, hδ, fun _ hx _ hy => g _ hy _ hx⟩

omit [Model Y Y₀] [Model Z Z₀] [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀] in
theorem copNorm_le_of_unit {L : Y →L[𝓡] Z} {M : ℝ}
    (hm : 0 ≤ M) (h : ∀ y, ‖y‖ = 1 → ‖L y‖ ≤ M) : ‖L‖ ≤ M := by
  refine L.opNorm_le_bound' hm fun y e => ?_
  have yp := (norm_nonneg y).lt_of_ne e.symm
  obtain ⟨r, _, hr⟩ := exists_col_pos yp
  have hy := h (r⁻¹ • y) (by rw [norm_smul, norm_inv, hr, inv_mul_cancel₀ e])
  rwa [L.map_smul, norm_smul, norm_inv, hr, inv_mul_le_iff₀ yp, mul_comm] at hy

variable {L : X → Y →L[𝓡] Z}

/-- Uniform continuity near a KSet, in operator norm, assuming NI evaluation.
We can work on a product KSet covering all unit vectors, independent of dimension. -/
theorem NearlyInternalOn.op_kuniform (hL : NearlyInternalOn (fun p => L p.1 p.2) (S ×ˢ univ))
    (hK : KSet K) (hs : K ⊆ S) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ S, dist y x < δ → ‖L y - L x‖ < ε := by
  obtain ⟨T, hT, h⟩ := exists_kSet_superset (B := sphere (0 : Y) 1) isBounded_sphere
  obtain ⟨δ, hδ, g⟩ := hL.kuniform (hK.prod hT) (prod_mono hs (subset_univ _)) (half_pos he)
  refine ⟨δ, hδ, fun x hx y hy d => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  refine copNorm_le_of_unit (half_pos he).le fun z hz => ?_
  rw [sub_apply, ← dist_eq_norm]
  refine (g (x, z) ⟨hx, h (mem_sphere_zero_iff_norm.mpr hz)⟩ (y, z) ⟨hy, trivial⟩ ?_).le
  rwa [dist_prod_same_right]

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] in
theorem KSet.op_bound (hK : KSet K) (hL : NearlyInternalOn (fun p => L p.1 p.2) (K ×ˢ univ)) :
    ∃ C ≥ 0, ∀ x ∈ K, ‖L x‖ ≤ C := by
  obtain ⟨C, hC, g⟩ := hK.tube_bound (f := fun x y => L x y) hL 1
  exact ⟨C, hC, fun x hx => copNorm_le_of_unit hC (fun y hy => g x hx y hy.le)⟩

end

/-! ## Intermediate value theorem and continuity arguments

NI restores the intermediate value property. There is even a (weak) first
hitting time: on the way from below to above some level, there is a prefix
ending at that level and not exceeding it. We don't claim an exact first
time of equality (the shadow can have e.g. an interval of zeros starting
at some gap).

For norm bootstraps see `NearlyInternalOn.norm_hit` and `NearlyInternalOn.bootstrap`.
-/

variable [Scale]

/-- Insert a compact between the strict and weak superlevel sets. -/
theorem KSet.superlevel {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {S : Set X} (hS : KSet S) {f : X → 𝓡} (hf : NearlyInternalOn f S) (c : 𝓡) :
    ∃ K, KSet K ∧ {x ∈ S | c < f x} ⊆ K ∧ K ⊆ {x ∈ S | c ≤ f x} := by
  obtain ⟨s, r, rfl⟩ := hS
  obtain ⟨F, hF⟩ := hf
  obtain ⟨C, rC⟩ := exists_represents c
  let k := fun i => {x ∈ s i | C i ≤ F i x}
  refine ⟨shadow k, ⟨k, fun _ h => r _ (h.mono fun _ hi => hi.1), rfl⟩, ?_, ?_⟩
  · rintro x ⟨hx, h⟩
    obtain ⟨u, hu, r⟩ := hx
    exact ⟨u, hu.and ((rC.lt (hF ⟨_, hu, r⟩ r) h).mono fun _ hi => hi.le), r⟩
  · rintro x ⟨u, hu, r⟩
    have hx : x ∈ shadow s := ⟨_, hu.mono (fun _ hi => hi.1), r⟩
    exact ⟨hx, rC.le (hF hx r) (hu.mono fun _ hi => hi.2)⟩

namespace NearlyInternalOn

variable {a b c : 𝓡} {f : 𝓡 → 𝓡}

/-- Intermediate value theorem with prefix control. -/
theorem hit (hf : NearlyInternalOn f (uIcc a b)) (ha : f a ≤ c) (hb : c ≤ f b) :
    ∃ t ∈ uIcc a b, f t = c ∧ ∀ s ∈ uIcc a t, f s ≤ c := by
  by_cases h : ∀ t ∈ uIcc a b, f t ≤ c
  · exact ⟨b, right_mem_uIcc, le_antisymm (h b right_mem_uIcc) hb, h⟩
  -- Minimize distance along the segment to an approximate superlevel set.
  obtain ⟨K, hK, h₁, h₂⟩ := kSet_uIcc.superlevel hf c
  push Not at h
  obtain ⟨r, hr, h⟩ := h
  have hn : NearlyInternalOn (fun t => |t - a|) K :=
    (NearlyInternalOn.id.sub (.const a)).abs
  obtain ⟨t, ht, m⟩ := hK.exists_isMinOn ⟨r, h₁ ⟨hr, h⟩⟩ hn
  obtain ⟨ht, ct⟩ := h₂ ht
  -- The earliest such point must hit exactly (continuity from below).
  suffices MapsTo f (uIcc a t) (Iic c) from
    ⟨t, ht, le_antisymm (this right_mem_uIcc) ct, fun _ hs => this hs⟩
  obtain rfl | ne := eq_or_ne a t
  · simpa [uIcc_self] using ha
  have sub := uIcc_subset_uIcc_left ht
  rw [← closure_Iic, ← closure_uIoo ne]
  apply MapsTo.closure_of_continuousOn _ (by rw [closure_uIoo ne]; exact hf.continuousOn.mono sub)
  intro s hs
  apply le_of_not_gt
  have lt : |s - a| < |t - a| := by
    rw [uIoo_eq_union] at hs
    rcases hs with ⟨l, r⟩ | ⟨l, r⟩
    · rw [abs_of_pos (sub_pos.mpr l)]
      exact (sub_lt_sub_right r a).trans_le (le_abs_self _)
    · rw [abs_sub_comm s a, abs_of_pos (sub_pos.mpr r), abs_sub_comm t a]
      exact (sub_lt_sub_left l a).trans_le (le_abs_self _)
  exact fun l => lt.not_ge (m (h₁ ⟨sub (uIoo_subset_uIcc_self hs), l⟩))

/-- The NI crossing lemma, for trajectories meeting prescribed seal levels.
Cf. `NearlyInternalOn.hit` to go only as far as a single first (weak) crossing. -/
theorem crosses {f : 𝓡 → 𝓡} (h : NearlyInternalOn f (uIcc a b)) {c d : 𝓡}
    (ha : f a ≤ c) (hcd : c ≤ d) (hb : d ≤ f b) :
    ∃ t ∈ uIcc a b, ∃ s ∈ uIcc a t, f s = c ∧ f t = d ∧
      ∀ r ∈ uIcc s t, f r ∈ Icc c d := by
  obtain ⟨t, ht, et, m⟩ := h.hit (ha.trans hcd) hb
  have n := (h.mono (uIcc_subset_uIcc_left ht)).neg
  rw [uIcc_comm] at n
  have ft : -(f t) ≤ -c := neg_le_neg (et.symm ▸ hcd)
  obtain ⟨s, hs, es, m'⟩ := n.hit ft (neg_le_neg ha)
  rw [uIcc_comm] at hs m'
  exact ⟨t, ht, s, hs, neg_injective es, et,
    fun r hr => ⟨neg_le_neg_iff.mp (m' r hr), m r (uIcc_subset_uIcc_right hs hr)⟩⟩

theorem ivt (hf : NearlyInternalOn f (uIcc a b)) :
    uIcc (f a) (f b) ⊆ f '' uIcc a b := by
  intro c hc
  rcases mem_uIcc.mp hc with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · obtain ⟨t, ht, h, _⟩ := hf.hit ha hb
    exact ⟨t, ht, h⟩
  · rw [uIcc_comm] at hf ⊢
    obtain ⟨t, ht, h, _⟩ := hf.hit hb ha
    exact ⟨t, ht, h⟩

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] {y : 𝓡 → X} {R : ℝ}

theorem norm_hit (hy : NearlyInternalOn y (uIcc a b)) (ha : ‖y a‖ ≤ R) (hb : R ≤ ‖y b‖) :
    ∃ t ∈ uIcc a b, ‖y t‖ = R ∧ ∀ s ∈ uIcc a t, ‖y s‖ ≤ R := by
  obtain he | ha := ha.eq_or_lt
  · exact ⟨a, left_mem_uIcc, he, by simp [he]⟩
  obtain ⟨N, hN, p, e⟩ := exists_norm_form (Y := X)
  rw [← e] at ha hb
  obtain ⟨c, hc, c₀, ec⟩ : ∃ c ≤ N (y b), 0 ≤ c ∧ ‖c‖ = R := by
    obtain he | hb := hb.eq_or_lt
    · exact ⟨_, le_rfl, p _, he.symm⟩
    obtain ⟨c, c₀, eq⟩ := exists_col_pos ((norm_nonneg _).trans_lt ha)
    exact ⟨c, (col_lt (p _) (eq.trans_lt hb)).le, c₀.le, eq⟩
  subst R
  obtain ⟨t, ht, h, m⟩ := (hN.after hy).hit (col_lt c₀ ha).le hc
  refine ⟨t, ht, by rw [← e, h], fun s hs => ?_⟩
  rw [← e]
  exact norm_mono (p _) (m s hs)

theorem bootstrap (hy : NearlyInternalOn y (uIcc a b)) (ha : ‖y a‖ ≤ R)
    (h : ∀ t ∈ uIcc a b, (∀ s ∈ uIcc a t, ‖y s‖ ≤ R) → ‖y t‖ < R) :
    ∀ t ∈ uIcc a b, ‖y t‖ < R := by
  intro t ht
  by_contra! big
  have sub := uIcc_subset_uIcc_left ht
  obtain ⟨r, hr, e, m⟩ := (hy.mono sub).norm_hit ha big
  exact (h r (sub hr) m).ne e

end NearlyInternalOn
end AsymptoticField

end

end OAI.Analysis
