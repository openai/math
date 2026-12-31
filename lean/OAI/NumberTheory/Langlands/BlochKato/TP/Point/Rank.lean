module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Rank calculus at a point

Real-valued rank `E.rk f` of a linear map (typically on finite-length modules).
Rank inequalities for addition, composition, orthogonal families, and triangles.
Usually finiteness premise is LAST (`E.length X ≠ ⊤`). If elaboration is
slow/error-prone due to point-action instance diamonds on your particular
types, try wrapping this proof argument in `(by exact h)`. Also prefer to
save such finiteness facts before applying the rank lemmas, rather than
using nested calls (so expected proof type is not propagated too early).

See also Point.RankStone (rank detects zero etc).
-/

@[expose] public section

noncomputable section

open Function (Injective Surjective injective_id)
open LinearMap

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable (E : Point) {W X Y Z : Type}
  [AddCommGroup W] [Module E.R W] [AddCommGroup X] [Module E.R X]
  [AddCommGroup Y] [Module E.R Y] [AddCommGroup Z] [Module E.R Z]

/-- Rank (used on maps with finite-length range; returns zero if infinite). -/
def rk (f : X →ₗ[E.R] Y) : ℝ :=
  (E.length (range f)).toReal

theorem rk_nonneg (f : X →ₗ[E.R] Y) : 0 ≤ E.rk f := ENNReal.toReal_nonneg

@[simp] theorem rk_zero : E.rk (0 : X →ₗ[E.R] Y) = 0 := by
  rw [rk, range_zero, E.length_bot, ENNReal.toReal_zero]

theorem rk_of_injective (f : X →ₗ[E.R] Y) (h : Injective f) :
    E.rk f = (E.length X).toReal := by
  rw [rk, E.length_range_of_injective f h]

theorem rk_of_surjective (f : X →ₗ[E.R] Y) (h : Surjective f) :
    E.rk f = (E.length Y).toReal := by
  rw [rk, range_eq_top.mpr h, E.length_top]

@[simp] theorem rk_id : E.rk (LinearMap.id : X →ₗ[E.R] X) = (E.length X).toReal :=
  E.rk_of_injective _ injective_id

@[simp] theorem rk_one : E.rk (1 : Module.End E.R X) = (E.length X).toReal :=
  E.rk_id

theorem rk_range_le (f : X →ₗ[E.R] Y) : E.length (range f) ≤ E.length X :=
  le_self_add.trans (E.length_range_add_length_ker f).le

theorem rk_fin (f : X →ₗ[E.R] Y) (h : E.length X ≠ ⊤) : E.length (range f) ≠ ⊤ :=
  ne_top_of_le_ne_top h (E.rk_range_le f)

theorem rk_le_source (f : X →ₗ[E.R] Y) (h : E.length X ≠ ⊤) :
    E.rk f ≤ (E.length X).toReal :=
  ENNReal.toReal_mono h (E.rk_range_le f)

theorem rk_le_target (f : X →ₗ[E.R] Y) (h : E.length Y ≠ ⊤) :
    E.rk f ≤ (E.length Y).toReal := ENNReal.toReal_mono h (E.length_submodule_le _)

private theorem toReal_two {a b c : ENNReal} (h : c ≠ ⊤) (e : a + b = c) :
    a.toReal + b.toReal = c.toReal := by
  subst c
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.mp h
  exact (ENNReal.toReal_add ha hb).symm

theorem rk_add_length_ker (f : X →ₗ[E.R] Y) (h : E.length X ≠ ⊤) :
    E.rk f + (E.length (ker f)).toReal = (E.length X).toReal :=
  toReal_two h (E.length_range_add_length_ker f)

theorem rk_le_of_range {f : X →ₗ[E.R] Y} {g : Z →ₗ[E.R] Y} (hfg : range f ≤ range g)
    (h : E.length Z ≠ ⊤) : E.rk f ≤ E.rk g :=
  ENNReal.toReal_mono (E.rk_fin g h) (E.length_mono hfg)

theorem rk_le_of_ker {f : X →ₗ[E.R] Y} {g : X →ₗ[E.R] Z} (hfg : ker g ≤ ker f)
    (h : E.length X ≠ ⊤) : E.rk f ≤ E.rk g := by
  apply ENNReal.toReal_mono (E.rk_fin g h)
  rw [E.length_range, E.length_range]
  exact E.h_mono Set.Subset.rfl hfg

theorem rk_eq_of_ker {f : X →ₗ[E.R] Y} {g : X →ₗ[E.R] Z}
    (hfg : ker f = ker g) : E.rk f = E.rk g := by
  rw [rk, rk, E.length_range, E.length_range, hfg]

theorem rk_eq_of_range {f : X →ₗ[E.R] Y} {g : Z →ₗ[E.R] Y}
    (hfg : range f = range g) : E.rk f = E.rk g := by
  rw [rk, rk, hfg]

@[simp] theorem rk_neg (f : X →ₗ[E.R] Y) : E.rk (-f) = E.rk f :=
  E.rk_eq_of_ker (ker_neg _)

/-! ### Composition -/

theorem rk_range_comp_left (g : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) :
    E.length (range (g ∘ₗ f)) ≤ E.length (range g) :=
  E.length_mono (range_comp_le_range f g)

theorem rk_range_comp_right (g : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) :
    E.length (range (g ∘ₗ f)) ≤ E.length (range f) := by
  rw [range_comp]
  exact E.length_map_le _ _

theorem rk_comp_le_left (g : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) (h : E.length Y ≠ ⊤) :
    E.rk (g ∘ₗ f) ≤ E.rk g :=
  ENNReal.toReal_mono (E.rk_fin g h) (E.rk_range_comp_left g f)

theorem rk_comp_le_right (g : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) (h : E.length X ≠ ⊤) :
    E.rk (g ∘ₗ f) ≤ E.rk f :=
  ENNReal.toReal_mono (E.rk_fin f h) (E.rk_range_comp_right g f)

theorem rk_range_factor (b : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) (a : W →ₗ[E.R] X) :
    E.length (range (b ∘ₗ f ∘ₗ a)) ≤ E.length (range f) :=
  (E.rk_range_comp_right _ _).trans (E.rk_range_comp_left _ _)

theorem rk_factor (b : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) (a : W →ₗ[E.R] X) (h : E.length X ≠ ⊤) :
    E.rk (b ∘ₗ f ∘ₗ a) ≤ E.rk f :=
  ENNReal.toReal_mono (E.rk_fin f h) (E.rk_range_factor b f a)

theorem rk_comp_injective (g : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) (h : Injective g) :
    E.rk (g ∘ₗ f) = E.rk f :=
  E.rk_eq_of_ker (ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr h))

theorem rk_comp_surjective (g : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) (h : Surjective f) :
    E.rk (g ∘ₗ f) = E.rk g :=
  E.rk_eq_of_range (by rw [range_comp, range_eq_top.mpr h, Submodule.map_top])

/-- Restriction along mono square. -/
theorem rk_subsquare {f : W →ₗ[E.R] Y}
    {g : X →ₗ[E.R] Z} (i : W →ₗ[E.R] X) (j : Y →ₗ[E.R] Z) (sq : g ∘ₗ i = j ∘ₗ f)
    (hj : Injective j) (hx : E.length X ≠ ⊤) :
    E.rk f ≤ E.rk g := by
  rw [← E.rk_comp_injective j f hj, ← sq]
  exact E.rk_comp_le_left _ _ hx

/-- Descent along epi square. -/
theorem rk_quot_square {f : W →ₗ[E.R] Y}
    {g : X →ₗ[E.R] Z} (i : W →ₗ[E.R] X) (j : Y →ₗ[E.R] Z) (sq : g ∘ₗ i = j ∘ₗ f)
    (hi : Surjective i) (hw : E.length W ≠ ⊤) :
    E.rk g ≤ E.rk f := by
  rw [← E.rk_comp_surjective g i hi, sq]
  exact E.rk_comp_le_right _ _ hw

theorem rk_eq_square
    {f : W →ₗ[E.R] Y} {g : X →ₗ[E.R] Z} (i : W →ₗ[E.R] X) (j : Y →ₗ[E.R] Z)
    (sq : g ∘ₗ i = j ∘ₗ f) (hi : Surjective i) (hj : Injective j) :
    E.rk g = E.rk f := by
  rw [← E.rk_comp_surjective g i hi, sq, E.rk_comp_injective j f hj]

theorem rk_mul_le_left (f g : Module.End E.R X) (h : E.length X ≠ ⊤) :
    E.rk (f * g) ≤ E.rk f :=
  E.rk_comp_le_left _ _ h

theorem rk_mul_le_right (f g : Module.End E.R X) (h : E.length X ≠ ⊤) :
    E.rk (f * g) ≤ E.rk g :=
  E.rk_comp_le_right _ _ h

theorem rk_comp_add' (g : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) (h : E.length (range f) ≠ ⊤) :
    E.rk (g ∘ₗ f) + (E.length ↥(range f ⊓ ker g)).toReal = E.rk f := by
  apply toReal_two h
  rw [range_comp, E.length_map_add_length]

theorem rk_comp_add (g : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) (h : E.length X ≠ ⊤) :
    E.rk (g ∘ₗ f) + (E.length ↥(range f ⊓ ker g)).toReal = E.rk f :=
  E.rk_comp_add' g f (E.rk_fin f h)

theorem rk_sylvester (g : Y →ₗ[E.R] Z) (f : X →ₗ[E.R] Y) (h : E.length Y ≠ ⊤) :
    E.rk g + E.rk f ≤ E.rk (g ∘ₗ f) + (E.length Y).toReal := by
  have hf := ne_top_of_le_ne_top h (E.length_submodule_le (range f))
  have hk := ne_top_of_le_ne_top h (E.length_submodule_le (ker g))
  rw [← E.rk_comp_add' g f hf, add_left_comm, ← E.rk_add_length_ker g h]
  exact add_le_add le_rfl (add_le_add le_rfl
    (ENNReal.toReal_mono hk (E.length_mono inf_le_right)))

theorem rk_frobenius (c : Y →ₗ[E.R] Z)
    (b : X →ₗ[E.R] Y) (a : W →ₗ[E.R] X) (h : E.length X ≠ ⊤) :
    E.rk (c ∘ₗ b) + E.rk (b ∘ₗ a) ≤ E.rk (c ∘ₗ b ∘ₗ a) + E.rk b := by
  have hba := ne_top_of_le_ne_top (E.rk_fin b h) (E.rk_range_comp_left b a)
  rw [← E.rk_comp_add' c _ hba, add_left_comm, ← E.rk_comp_add c b h]
  exact add_le_add le_rfl (add_le_add le_rfl
    (ENNReal.toReal_mono (ne_top_of_le_ne_top (E.rk_fin b h) (E.length_mono inf_le_left))
      (E.length_mono (inf_le_inf_right _ (range_comp_le_range a b)))))

/-! ### Addition -/

theorem rk_range_add (f g : X →ₗ[E.R] Y) :
    E.length (range (f + g)) ≤ E.length (range f) + E.length (range g) :=
  (E.length_mono (range_add_le f g)).trans (E.length_sup_le _ _)

theorem rk_add_le' {f g : X →ₗ[E.R] Y}
    (hf : E.length (range f) ≠ ⊤) (hg : E.length (range g) ≠ ⊤) :
    E.rk (f + g) ≤ E.rk f + E.rk g :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (E.rk_range_add f g)).trans
    (ENNReal.toReal_add hf hg).le

theorem rk_add_le (f g : X →ₗ[E.R] Y) (h : E.length X ≠ ⊤) :
    E.rk (f + g) ≤ E.rk f + E.rk g :=
  E.rk_add_le' (E.rk_fin f h) (E.rk_fin g h)

theorem rk_sub_le (f g : X →ₗ[E.R] Y) (h : E.length X ≠ ⊤) :
    E.rk (f - g) ≤ E.rk f + E.rk g := by
  rw [sub_eq_add_neg]
  exact (E.rk_add_le f (-g) h).trans (by rw [E.rk_neg])

theorem rk_sub_comm (f g : X →ₗ[E.R] Y) : E.rk (f - g) = E.rk (g - f) := by
  rw [← E.rk_neg, neg_sub]

theorem rk_triangle (f g k : X →ₗ[E.R] Y) (h : E.length X ≠ ⊤) :
    E.rk (f - k) ≤ E.rk (f - g) + E.rk (g - k) := by
  simpa only [sub_add_sub_cancel] using E.rk_add_le (f - g) (g - k) h

theorem rk_sum_le {ι : Type*} (s : Finset ι) (f : ι → X →ₗ[E.R] Y) (h : E.length X ≠ ⊤) :
    E.rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, E.rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, E.rk_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (E.rk_add_le _ _ h).trans (add_le_add le_rfl ih)

/-! ### Exact sequences -/

theorem rk_pair (f : X →ₗ[E.R] Y) (a : W →ₗ[E.R] X)
    (b : Y →ₗ[E.R] Z) (h : b ∘ₗ f ∘ₗ a = 0)
    (hx : E.length X ≠ ⊤) :
    E.rk (f ∘ₗ a) + E.rk (b ∘ₗ f) ≤ E.rk f := by
  rw [add_comm]
  exact (E.rk_frobenius b f a hx).trans (by rw [h, E.rk_zero, zero_add])

/-- Rank is super-additive for filtered maps. Only the essential halves
of exactness are needed. -/
theorem rk_filtered
    {X' Y' Z' : Type}
    [AddCommGroup X'] [Module E.R X'] [AddCommGroup Y'] [Module E.R Y']
    [AddCommGroup Z'] [Module E.R Z']
    (i : X →ₗ[E.R] Y)
    (q : Y →ₗ[E.R] Z) (i' : X' →ₗ[E.R] Y')
    (q' : Y' →ₗ[E.R] Z') {f : X →ₗ[E.R] X'}
    {g : Y →ₗ[E.R] Y'} {k : Z →ₗ[E.R] Z'} (hi : Injective i')
    (hq : Surjective q) (hz : q' ∘ₗ i' = 0) (sqi : g ∘ₗ i = i' ∘ₗ f)
    (sqq : k ∘ₗ q = q' ∘ₗ g) (hy : E.length Y ≠ ⊤) :
    E.rk f + E.rk k ≤ E.rk g := by
  rw [← E.rk_comp_injective i' f hi, ← sqi, ← E.rk_comp_surjective k q hq, sqq]
  exact E.rk_pair g i q' (by rw [sqi, ← comp_assoc, hz, zero_comp]) hy

/-- Rank is additive for a filtered idempotent. -/
theorem rk_filtered_idem (i : X →ₗ[E.R] Y)
    (q : Y →ₗ[E.R] Z) {f : Module.End E.R X}
    {g : Module.End E.R Y} {k : Module.End E.R Z} (hi : Injective i)
    (hq : Surjective q) (hex : range i = ker q) (sqi : g ∘ₗ i = i ∘ₗ f)
    (sqq : k ∘ₗ q = q ∘ₗ g) (hg : g * g = g) (hy : E.length Y ≠ ⊤) :
    E.rk g = E.rk f + E.rk k := by
  have haux : range g ⊓ ker q = range (g ∘ₗ i) := by
    rw [← hex]
    apply le_antisymm
    · rintro _ ⟨⟨y, rfl⟩, x, hx⟩
      refine ⟨x, ?_⟩
      rw [comp_apply, hx]
      exact congr($hg y)
    · exact le_inf (range_comp_le_range _ _) (by rw [sqi]; exact range_comp_le_range _ _)
  rw [← E.rk_comp_add q g hy, haux, sqi, ← sqq, E.rk_comp_surjective k q hq, add_comm]
  rw [← E.rk_comp_injective i f hi]
  rfl

theorem rk_add_compl (p : Module.End E.R X) (hp : p * p = p) (h : E.length X ≠ ⊤) :
    E.rk p + E.rk (1 - p) = (E.length X).toReal := by
  have hz : p ∘ₗ (1 - p) = 0 := by
    change p * (1 - p) = 0
    rw [mul_sub, mul_one, hp, sub_self]
  exact le_antisymm
    ((E.rk_sylvester p (1 - p) h).trans (by rw [hz, E.rk_zero, zero_add]))
    (by simpa only [add_sub_cancel, E.rk_one] using E.rk_add_le p (1 - p) h)

/-! ### Triangular packing -/

section

variable {ι κ : Type*} [LinearOrder κ]
variable {U V : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module E.R (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module E.R (V i)]

theorem rk_pack_sub (s : Finset ι) (key : ι → κ) (C : Submodule E.R Y) (a : ∀ i, U i →ₗ[E.R] Y)
    (b : ∀ i, Y →ₗ[E.R] V i) (ha : ∀ i ∈ s, range (a i) ≤ C)
    (hz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → key i ≤ key j → b i ∘ₗ a j = 0)
    (hc : E.length C ≠ ⊤) :
    ∑ i ∈ s, E.rk (b i ∘ₗ a i) ≤ (E.length C).toReal := by
  classical
  induction s using Finset.strongInductionOn generalizing C with
  | _ s ih =>
    obtain hs | hs := s.eq_empty_or_nonempty
    · rw [hs, Finset.sum_empty]
      exact ENNReal.toReal_nonneg
    obtain ⟨i, hi, hi'⟩ := Finset.exists_min_image s key hs
    have hs' := Finset.erase_ssubset hi
    rw [← Finset.add_sum_erase _ _ hi,
      ← toReal_two hc (E.length_map_add_length C (b i))]
    refine add_le_add ?_ ?_
    · apply ENNReal.toReal_mono (ne_top_of_le_ne_top hc (E.length_map_le _ _))
      rw [range_comp]
      exact E.length_mono (Submodule.map_mono (ha i hi))
    · refine ih _ hs' _ ?_ ?_ (ne_top_of_le_ne_top hc (E.length_mono inf_le_left))
      · intro j hj
        obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
        refine le_inf (ha j hj') (range_le_ker_iff.mpr ?_)
        exact hz i hi j hj' hne.symm (hi' j hj')
      · exact fun j hj k hk => hz j (hs'.1 hj) k (hs'.1 hk)

/-- Lower bound rank by sum of diagonal ranks of a triangular matrix obtained
by pre- and post-composition. Within blocks (same key) require diagonal matrix. -/
theorem rk_pack_triangular (s : Finset ι)
    (key : ι → κ) (f : X →ₗ[E.R] Y) (a : ∀ i, U i →ₗ[E.R] X)
    (b : ∀ i, Y →ₗ[E.R] V i) (hz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → key i ≤ key j → b i ∘ₗ f ∘ₗ a j = 0)
    (h : E.length X ≠ ⊤) :
    ∑ i ∈ s, E.rk (b i ∘ₗ f ∘ₗ a i) ≤ E.rk f :=
  E.rk_pack_sub s key _ (fun i => f ∘ₗ a i) b (fun _ _ => range_comp_le_range _ _)
    hz (E.rk_fin f h)

theorem rk_pack (s : Finset ι) (f : X →ₗ[E.R] Y) (a : ∀ i, U i →ₗ[E.R] X)
    (b : ∀ i, Y →ₗ[E.R] V i) (hz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ∘ₗ f ∘ₗ a j = 0)
    (h : E.length X ≠ ⊤) :
    ∑ i ∈ s, E.rk (b i ∘ₗ f ∘ₗ a i) ≤ E.rk f :=
  E.rk_pack_triangular s (fun _ => 0) f a b (fun i hi j hj hne _ => hz i hi j hj hne) h

/-- Rank restricted along orthogonal projections. -/
theorem rk_masks_le (s : Finset ι) (f : X →ₗ[E.R] Y) (p : ι → Module.End E.R X)
    (q : ι → Module.End E.R Y) (idem : ∀ i ∈ s, p i * p i = p i)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0)
    (sq : ∀ i ∈ s, f ∘ₗ p i = q i ∘ₗ f)
    (h : E.length X ≠ ⊤) :
    ∑ i ∈ s, E.rk (f ∘ₗ p i) ≤ E.rk f := by
  have rewr (i : ι) (hi : i ∈ s) (j : ι) : q i ∘ₗ f ∘ₗ p j = f ∘ₗ (p i * p j) := by
    rw [← comp_assoc, ← sq i hi]
    rfl
  refine le_trans ?_ (E.rk_pack (U := fun _ => X) (V := fun _ => Y) s f p q ?_ h)
  · exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [rewr i hi, idem i hi])
  · exact fun i hi j hj hne => by rw [rewr i hi, orth i hi j hj hne, comp_zero]

theorem rk_masks (s : Finset ι) (f : X →ₗ[E.R] Y) (p : ι → Module.End E.R X)
    (q : ι → Module.End E.R Y) (total : ∑ i ∈ s, p i = 1)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0)
    (sq : ∀ i ∈ s, f ∘ₗ p i = q i ∘ₗ f)
    (h : E.length X ≠ ⊤) :
    E.rk f = ∑ i ∈ s, E.rk (f ∘ₗ p i) := by
  have idem (i) (hi : i ∈ s) : p i * p i = p i := by
    calc
      _ = ∑ j ∈ s, p i * p j :=
        (Finset.sum_eq_single_of_mem i hi (fun j hj hji => orth i hi j hj hji.symm)).symm
      _ = _ := by rw [← Finset.mul_sum, total, mul_one]
  apply le_antisymm _ (E.rk_masks_le s f p q idem orth sq h)
  have upper := E.rk_sum_le s (fun i => f ∘ₗ p i) h
  have step : (∑ i ∈ s, f ∘ₗ p i) = f := by
    ext x
    rw [sum_apply]
    simp only [comp_apply, ← map_sum, ← sum_apply, total]
    rfl
  rwa [step] at upper

theorem rk_sum_orthogonal (s : Finset ι) (p : ι → Module.End E.R X)
    (idem : ∀ i ∈ s, p i * p i = p i)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0)
    (h : E.length X ≠ ⊤) :
    E.rk (∑ i ∈ s, p i) = ∑ i ∈ s, E.rk (p i) := by
  let f := ∑ i ∈ s, p i
  have right (i) (hi : i ∈ s) : f ∘ₗ p i = p i := by
    change (∑ j ∈ s, p j) * p i = p i
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi, idem i hi]
    exact fun j hj hji => orth j hj i hi hji
  have sq (i) (hi : i ∈ s) : f ∘ₗ p i = p i ∘ₗ f := by
    rw [right i hi]
    change p i = p i * ∑ j ∈ s, p j
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi, idem i hi]
    exact fun j hj hji => orth i hi j hj hji.symm
  refine le_antisymm (E.rk_sum_le s p h)
    (le_trans ?_ (E.rk_masks_le s f p p idem orth sq h))
  exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [right i hi])

end

/-! ### Products -/

theorem rk_prodMap (f : W →ₗ[E.R] Y) (g : X →ₗ[E.R] Z)
    (hw : E.length W ≠ ⊤) (hx : E.length X ≠ ⊤) :
    E.rk (f.prodMap g) = E.rk f + E.rk g := by
  let a := f.rangeRestrict.prodMap g.rangeRestrict
  let b := (range f).subtype.prodMap (range g).subtype
  have ha : Surjective a := f.surjective_rangeRestrict.prodMap g.surjective_rangeRestrict
  have hb : Injective b := (range f).subtype_injective.prodMap (range g).subtype_injective
  change E.rk (b ∘ₗ a) = _
  rw [E.rk_comp_surjective b a ha, E.rk_of_injective b hb, E.length_prod]
  exact ENNReal.toReal_add (E.rk_fin f hw) (E.rk_fin g hx)

theorem rk_prod_fin (hx : E.length X ≠ ⊤) (hy : E.length Y ≠ ⊤) :
    E.length (X × Y) ≠ ⊤ := by
  rw [E.length_prod]
  exact ENNReal.add_ne_top.mpr ⟨hx, hy⟩

theorem rk_prod_le (f : X →ₗ[E.R] Y) (g : X →ₗ[E.R] Z) (hx : E.length X ≠ ⊤) :
    E.rk (f.prod g) ≤ E.rk f + E.rk g := by
  rw [← E.rk_prodMap f g hx hx]
  exact E.rk_comp_le_left (f.prodMap g) (LinearMap.id.prod LinearMap.id) (E.rk_prod_fin hx hx)

theorem rk_coprod_le (f : X →ₗ[E.R] Z) (g : Y →ₗ[E.R] Z)
    (hx : E.length X ≠ ⊤) (hy : E.length Y ≠ ⊤) :
    E.rk (f.coprod g) ≤ E.rk f + E.rk g := by
  rw [← E.rk_prodMap f g hx hy]
  have fac : f.coprod g = (LinearMap.id.coprod LinearMap.id) ∘ₗ (f.prodMap g) := rfl
  rw [fac]
  have hf := E.rk_prod_fin hx hy
  exact E.rk_comp_le_right _ _ (by exact hf)

variable {ι : Type} [Fintype ι] {U V : ι → Type}
  [∀ i, AddCommGroup (U i)] [∀ i, Module E.R (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module E.R (V i)]

theorem rk_pi_fin (h : ∀ i, E.length (U i) ≠ ⊤) : E.length (∀ i, U i) ≠ ⊤ := by
  rw [E.length_pi]
  exact ENNReal.sum_ne_top.mpr fun i _ => h i

theorem rk_piMap (f : ∀ i, U i →ₗ[E.R] V i) (h : ∀ i, E.length (U i) ≠ ⊤) :
    E.rk (piMap f) = ∑ i, E.rk (f i) := by
  let a := piMap (fun i => (f i).rangeRestrict)
  let b := piMap (fun i => (range (f i)).subtype)
  have ha : Surjective a := by
    intro y
    choose x hx using fun i => (f i).surjective_rangeRestrict (y i)
    exact ⟨x, funext hx⟩
  have hb : Injective b := by
    intro x y heq
    exact funext fun i => Subtype.ext (congrFun heq i)
  change E.rk (b ∘ₗ a) = _
  rw [E.rk_comp_surjective b a ha, E.rk_of_injective b hb, E.length_pi]
  exact ENNReal.toReal_sum fun i _ => E.rk_fin (f i) (h i)

theorem rk_pi_le (f : ∀ i, X →ₗ[E.R] V i) (h : E.length X ≠ ⊤) :
    E.rk (pi f) ≤ ∑ i, E.rk (f i) := by
  rw [← E.rk_piMap (U := fun _ => X) f (fun _ => h)]
  exact E.rk_comp_le_left (piMap f) (pi fun _ => LinearMap.id)
    (E.rk_pi_fin (U := fun _ => X) (fun _ => h))

theorem rk_sum_proj_le (f : ∀ i, U i →ₗ[E.R] Y) (h : ∀ i, E.length (U i) ≠ ⊤) :
    E.rk (∑ i, f i ∘ₗ proj (φ := U) i) ≤ ∑ i, E.rk (f i) :=
  (E.rk_sum_le _ (fun i => f i ∘ₗ proj (φ := U) i) (E.rk_pi_fin h)).trans
    (Finset.sum_le_sum fun i _ => E.rk_comp_le_left _ _ (h i))

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
