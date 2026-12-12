module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# Price bounds for sums and products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y : Type} [Field K]
variable {s u : Finset S} {p : Price K S} {x y : Obj K S} {c d : ℝ}

section lot
variable [Finite X]

@[simp]
lemma lot_zero {L : Layout S X} {t : X → K} : lot L t = 0 ↔ t = 0 := Raw.obj_zero
lemma lot_ne {L : Layout S X} {t : X → K} : lot L t ≠ 0 ↔ t ≠ 0 := Raw.obj_ne

lemma lot_supp {L : Layout S X} {t : X → K} : (lot L t).supp ⊆ L.supp :=
  Obj.supp_obj_le _

lemma lot_prod [Finite Y] (L : Layout S X) (M : Layout S Y) (t : X → K) (v : Y → K) :
    lot (L.prod M) (tmul t v) = lot L t * lot M v := rfl

lemma lot_pi {D : I → Type} [Fintype I] [∀ i, Finite (D i)]
    (L : ∀ i, Layout S (D i)) (t : ∀ i, D i → K) :
    lot (Layout.pi L) (tpi t) = ∏ i, lot (L i) (t i) :=
  Raw.pi_obj (fun i => Raw.of (L i) (t i))

lemma lot_power (L : Layout S X) (t : X → K) (n : ℕ) :
    lot (L.pow n) (tpow t n) = lot L t ^ n :=
  (Raw.of L t).power_obj n

lemma lot_map (f : S → T) (L : Layout S X) (t : X → K) :
    lot (L.map f) t = Obj.map f (lot L t) := rfl

end lot

lemma pull_extend {i : S → T} (hi : Function.Injective i) [Nonempty S]
    (p : Price K S) : ∃ q : Price K T, q.pull i = p := by
  obtain ⟨f,h⟩ := hi.hasLeftInverse
  refine ⟨p.pull f, ?_⟩
  ext
  rw [←Price.pull_comp, h.comp_eq_id, Price.pull_apply, Obj.map_id]

/-! ## Width and distance -/

lemma wid_nonneg (p : Price K S) (s : Finset S) : 0 ≤ wid p s := p.width_nonneg _

lemma wid_mono (p : Price K S) (hs : s ⊆ u) : wid p s ≤ wid p u := by
  apply p.width_mono
  simpa using (show (s : Set S) ⊆ u from hs)

lemma width_value (p : Price K S) [Finite I] {g : I → S} {s : Finset S}
    (h : Set.range g = s) : p.width g = wid p s := by
  apply le_antisymm <;> apply p.width_mono <;> simp [h]

lemma wid_pair [DecidableEq S] (p : Price K S) (a b : S) : wid p {a,b} = p.d a b := by
  rw [Price.d, Raw.edge_label]
  exact (width_value p (by ext; simp [eq_comm])).symm

lemma d_self (p : Price K S) (a : S) : p.d a a = 0 := by
  have h := p.colocate (Raw.edge K a a (Fin 2)).obj a
  rw [← Raw.map_obj, Raw.map_edge] at h
  exact h

lemma wid_single (p : Price K S) (a : S) : wid p {a} = 0 := by
  simpa [d_self] using wid_pair p a a

lemma wid_empty (p : Price K S) : wid p ∅ = 0 := by
  cases isEmpty_or_nonempty S with
  | inl _ => exact p.empty_sites _
  | inr h =>
    obtain ⟨a⟩ := h
    exact (wid_nonneg p ∅).antisymm' <| (wid_mono p (Finset.empty_subset _)).trans
      (wid_single p a).le

/-! ## Sums and products -/

lemma fits_self (p : Price K S) (x : Obj K S) : Fits p x (p x) := fun _ => le_rfl
lemma fits_zero (p : Price K S) (c : ℝ) : Fits p 0 c := fun h => (h rfl).elim

namespace Fits

lemma mono (h : Fits p x c) (he : c ≤ d) : Fits p x d := fun z => (h z).trans he

lemma res (h : Fits p x c) (g : x.Res y) : Fits p y c :=
  fun z => (p.res g).trans (h (g.ne z))

lemma mul (h : Fits p x c) (g : Fits p y d) : Fits p (x*y) (c+d) :=
  fun z => (p.mul_le x y).trans <| add_le_add (h (left_ne_zero_of_mul z))
    (g (right_ne_zero_of_mul z))

lemma cancel {y : Obj K S} (h : Fits p (x*y) c) (hy : y ≠ 0) :
    Fits p x (c - p y) :=
  fun z => le_sub_iff_add_le.mpr (p.mul z hy ▸ h (mul_ne_zero z hy))

lemma apply (h : Fits p x c) (he : 0 ≤ c) : p x ≤ c := by
  by_cases z : x = 0
  · simpa [z]
  · exact h z

lemma pow (h : Fits p x c) (n : ℕ) : Fits p (x^n) (n*c) := by
  intro z
  cases n with
  | zero => simp
  | succ n =>
    rw [p.pow]
    gcongr
    exact h (right_ne_zero_of_mul (pow_succ x n ▸ z))

lemma prod [Fintype I] {x : I → Obj K S} {c : I → ℝ}
    (h : ∀ i, Fits p (x i) (c i)) :
    Fits p (∏ i, x i) (∑ i, c i) :=
  fun z => (p.prod_le _ _).trans (Finset.sum_le_sum fun i hi =>
    h i (Finset.prod_ne_zero_iff.mp z i hi))

lemma sum [Finite X] [Fintype I] {L : Layout S X} {t : I → X → K}
    (h : ∀ i, Fits p (lot L (t i)) c) (hL : L.supp ⊆ s) :
    Fits p (lot L (∑ i, t i)) (c + wid p s * bits I) := by
  intro z
  have : Nonempty I := by
    by_contra! hi
    simp at z
  obtain ⟨i,zi,g⟩ := p.sum_hit L t ((↑) : s → S) (by simpa) z
  exact g.trans (add_le_add_left (h i zi) _)

lemma scale (h : Fits p x c) (r) (hr : 0 ≤ r) : Fits (p.scale r hr) x (r*c) :=
  fun z => mul_le_mul_of_nonneg_left (h z) hr

lemma unscale {r} (hr : 0 < r) (h : Fits (p.scale r hr.le) x (r*c)) :
    Fits p x c :=
  fun z => le_of_mul_le_mul_left (h z) hr

end Fits

lemma fits_pull {f : S → T} {p : Price K T} :
    Fits (p.pull f) x c ↔ Fits p (Obj.map f x) c := by simp [Fits]

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy
