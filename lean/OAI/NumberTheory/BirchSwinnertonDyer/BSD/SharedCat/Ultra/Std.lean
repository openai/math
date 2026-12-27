module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Bounded
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Rank ultralimits: standard and scaled real lengths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

lemma tendsto_real {a : ℝ} (ha : 0 ≤ a) {g : I → ℝ≥0∞}
    (hg : Tendsto g U.u (𝓝 (ENNReal.ofReal a))) {f : I → ℝ}
    (h : ∀ᶠ i in U.u, 0 ≤ f i ∧ g i = ENNReal.ofReal (f i)) :
    Tendsto f U.u (𝓝 a) := by
  have k := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hg
  rw [ENNReal.toReal_ofReal ha] at k
  apply k.congr'
  filter_upwards [h] with i hi
  simp [hi.2, ENNReal.toReal_ofReal hi.1]

lemma bounded_iff_real (X : ∀ i, C i) (f : I → ℝ)
    (h : ∀ᶠ i in U.u, U.L i (X i) = ENNReal.ofReal (f i)) :
    U.Bounded X ↔ ∃ a : ℝ, ∀ᶠ i in U.u, f i ≤ a := by
  constructor
  · intro hX
    obtain ⟨a, ha, k⟩ := hX.exists_bound
    use a.toReal
    filter_upwards [h, k] with i hi ki
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← hi, ENNReal.ofReal_toReal ha]
    exact ki
  · rintro ⟨a, k⟩
    apply Bounded.of_bound (a := ENNReal.ofReal a) ENNReal.ofReal_ne_top
    filter_upwards [h, k] with i hi ki
    rw [hi]
    exact ENNReal.ofReal_le_ofReal ki

/-! ### Real weights -/

variable [∀ i, Length (C i)]

/-- Eventually the input lengths are weight multiples of the standard lengths. -/
def ScaledBy (w : I → ℝ) : Prop :=
  ∀ᶠ i in U.u, 0 ≤ w i ∧ ∀ A : C i, U.L i A = ENNReal.ofReal (w i * len A)

namespace ScaledBy

variable {U} {w : I → ℝ} (h : U.ScaledBy w)
include h

lemma bounded_iff (A : ∀ i, C i) :
    U.Bounded A ↔ ∃ a : ℝ, ∀ᶠ i in U.u, w i * len (A i) ≤ a :=
  U.bounded_iff_real A _ (h.mono fun _ hi => hi.2 _)

lemma bounded_of_tendsto {A : ∀ i, C i} {a : ℝ}
    (ha : Tendsto (fun i => w i * len (A i)) U.u (𝓝 a)) : U.Bounded A :=
  (h.bounded_iff A).mpr ⟨a+1, ha.eventually (ge_mem_nhds (lt_add_one a))⟩

variable (X Y : U.UL)

lemma tendsto_len :
    Tendsto (fun i => w i * len (X.rep i)) U.u (𝓝 (len X)) :=
  U.tendsto_real (len_nonneg _) (U.tendsto_len X)
    (h.mono fun _ hi => ⟨mul_nonneg hi.1 (len_nonneg _), hi.2 _⟩)

lemma tendsto_size (S : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => w i * size (S i)) U.u (𝓝 (size (U.cut X S))) :=
  U.tendsto_real (size_nonneg _) (U.tendsto_size X S)
    (h.mono fun i hi => ⟨mul_nonneg hi.1 (size_nonneg _), hi.2 (S i)⟩)

lemma tendsto_rk (f : ∀ i, X.rep i ⟶ Y.rep i) :
    Tendsto (fun i => w i * rk (f i)) U.u (𝓝 (rk (U.arrow X Y f))) := by
  rw [← size_imageSubobject, ← cut_image]
  exact h.tendsto_size Y _

lemma tendsto_dirDist (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => w i * dirDist (S i) (T i)) U.u
      (𝓝 (dirDist (U.cut X S) (U.cut X T))) := by
  refine U.tendsto_real (dirDist_nonneg ..) (U.tendsto_dirDist X S T) ?_
  filter_upwards [h] with i hi
  refine ⟨mul_nonneg hi.1 (dirDist_nonneg ..), ?_⟩
  rw [dirDist_eq_defect]
  exact hi.2 ((T i).grade (S i))

lemma tendsto_dist (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => w i * dist (S i) (T i)) U.u
      (𝓝 (dist (U.cut X S) (U.cut X T))) := by
  simp_rw [dist_eq_dirDist_add, mul_add]
  exact (h.tendsto_dirDist X S T).add (h.tendsto_dirDist X T S)

end ScaledBy

variable {U} {u : Ultrafilter I}

lemma scaled_scaledBy {w : I → ℝ} (hw : ∀ᶠ i in u, 0 ≤ w i) :
    (scaled C u w).ScaledBy w :=
  hw.mono fun i hi => ⟨hi, scaled_L C u w i⟩

lemma std_scaledBy : (std C u).ScaledBy (fun _ => 1) :=
  Eventually.of_forall fun _ => ⟨zero_le_one, fun _ => by rw [one_mul, std_L]⟩

section Scaled

variable {w : I → ℝ} (hw : ∀ᶠ i in u, 0 ≤ w i)

lemma scaled_bounded_iff (A : ∀ i, C i) :
    (scaled C u w).Bounded A ↔ ∃ a : ℝ, ∀ᶠ i in u, w i * len (A i) ≤ a :=
  (scaled C u w).bounded_iff_real A _
    (Eventually.of_forall fun i => scaled_L C u w i (A i))

lemma scaled_bounded {A : ∀ i, C i} {a : ℝ} (ha : ∀ᶠ i in u, w i * len (A i) ≤ a) :
    (scaled C u w).Bounded A :=
  (scaled_bounded_iff _).mpr ⟨a, ha⟩

lemma scaled_bounded_of_tendsto {A : ∀ i, C i} {a : ℝ}
    (ha : Tendsto (fun i => w i * len (A i)) u (𝓝 a)) : (scaled C u w).Bounded A :=
  scaled_bounded (ha.eventually (ge_mem_nhds (lt_add_one a)))

include hw

variable (X Y : (scaled C u w).UL)

lemma scaled_tendsto_len :
    Tendsto (fun i => w i * len (X.rep i)) u (𝓝 (len X)) :=
  (scaled_scaledBy hw).tendsto_len X

lemma scaled_tendsto_size (S : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => w i * size (S i)) u (𝓝 (size ((scaled C u w).cut X S))) :=
  (scaled_scaledBy hw).tendsto_size X S

lemma scaled_tendsto_rk (f : ∀ i, X.rep i ⟶ Y.rep i) :
    Tendsto (fun i => w i * rk (f i)) u (𝓝 (rk ((scaled C u w).arrow X Y f))) :=
  (scaled_scaledBy hw).tendsto_rk X Y f

lemma scaled_tendsto_dirDist (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => w i * dirDist (S i) (T i)) u
      (𝓝 (dirDist ((scaled C u w).cut X S) ((scaled C u w).cut X T))) :=
  (scaled_scaledBy hw).tendsto_dirDist X S T

lemma scaled_tendsto_dist (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => w i * dist (S i) (T i)) u
      (𝓝 (dist ((scaled C u w).cut X S) ((scaled C u w).cut X T))) :=
  (scaled_scaledBy hw).tendsto_dist X S T

end Scaled

section Std

lemma std_bounded_iff (A : ∀ i, C i) :
    (std C u).Bounded A ↔ ∃ a : ℝ, ∀ᶠ i in u, len (A i) ≤ a :=
  (std C u).bounded_iff_real A _
    (Eventually.of_forall fun i => std_L C u i (A i))

lemma std_bounded {A : ∀ i, C i} {a : ℝ} (ha : ∀ᶠ i in u, len (A i) ≤ a) :
    (std C u).Bounded A :=
  (std_bounded_iff _).mpr ⟨a, ha⟩

lemma std_bounded_of_tendsto {A : ∀ i, C i} {a : ℝ}
    (ha : Tendsto (fun i => len (A i)) u (𝓝 a)) : (std C u).Bounded A :=
  std_bounded (ha.eventually (ge_mem_nhds (lt_add_one a)))

variable (X Y : (std C u).UL)

lemma std_tendsto_len :
    Tendsto (fun i => len (X.rep i)) u (𝓝 (len X)) := by
  simpa only [one_mul] using! std_scaledBy.tendsto_len X

lemma std_tendsto_size (S : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => size (S i)) u (𝓝 (size ((std C u).cut X S))) := by
  simpa only [one_mul] using! std_scaledBy.tendsto_size X S

lemma std_tendsto_rk (f : ∀ i, X.rep i ⟶ Y.rep i) :
    Tendsto (fun i => rk (f i)) u (𝓝 (rk ((std C u).arrow X Y f))) := by
  simpa only [one_mul] using! std_scaledBy.tendsto_rk X Y f

lemma std_tendsto_dirDist (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => dirDist (S i) (T i)) u
      (𝓝 (dirDist ((std C u).cut X S) ((std C u).cut X T))) := by
  simpa only [one_mul] using! std_scaledBy.tendsto_dirDist X S T

lemma std_tendsto_dist (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => dist (S i) (T i)) u
      (𝓝 (dist ((std C u).cut X S) ((std C u).cut X T))) := by
  simpa only [one_mul] using! std_scaledBy.tendsto_dist X S T

end Std

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra
