module

public import OAI.Geometry.Langlands.EF.TagDefs
public import OAI.Geometry.Langlands.EF.Word
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.DSLOps
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# A calculus for contractions with tag tensors

Part of the Euclidean flats proof.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF.Split

variable {u w n m v d : ℕ} {A B : Type} [Bits A] [Bits B] {P Q D E : A → Prop}

/-- The truth tensor of `P` can be realized with `n` tag holes and extra
volume `v` (besides one unit for each bit on a hole). Optional promise `D`. -/
def Can (u w n v : ℕ) (P : A → Prop) (D : A → Prop := fun _ => True) : Prop :=
  ∃ F : A × (Fin n → TagPins u w) → ℤ,
    TV (v + n * width (TagPins u w)) F ∧
    ∀ x, D x → iv (P x) = ∑ᶠ y, F (x, y) * ∏ᶠ i, tag (y i)

namespace Can

theorem of {ι : Type} [Finite ι] (hn : Nat.card ι = n) (F : A × (ι → TagPins u w) → ℤ)
    (hv : TV (v + n * width (TagPins u w)) F)
    (h : ∀ x, D x → iv (P x) = ∑ᶠ y, F (x, y) * ∏ᶠ i, tag (y i)) :
    Can u w n v P D := by
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin n) := Finite.card_eq.mp (by simpa)
  refine ⟨fun x => F (x.1, fun i => x.2 (e i)), hv.rewire ?_, fun x hx => ?_⟩
  · exact .pair .fst (.pi fun i => (.eval (e i) : Rewire _).comp .snd)
  · rw [h x hx]
    symm
    refine FS.sum_equiv (e.symm.arrowCongr (.refl _)) fun y => congrArg (_ * ·) ?_
    symm
    exact FS.prod_equiv e (fun _ => rfl)

theorem monoV (h : Can u w n v P D) (le : v ≤ d) : Can u w n d P D := by
  obtain ⟨F, hv, h⟩ := h
  exact ⟨F, hv.mono (by omega), h⟩

theorem congrD (h : Can u w n v P D) (he : ∀ x, E x → D x) (eq : ∀ x, E x → (P x ↔ Q x)) :
    Can u w n v Q E := by
  obtain ⟨F, hv, h⟩ := h
  exact ⟨F, hv, fun x hx => by rw [← eq x hx, h x (he x hx)]⟩

theorem weaken (h : Can u w n v P D) (he : ∀ x, E x → D x) :
    Can u w n v P E :=
  h.congrD he (fun _ _ => Iff.rfl)

theorem restrict (h : Can u w n v P) : Can u w n v P D :=
  h.weaken (fun _ _ => trivial)

theorem congr (h : Can u w n v P) (eq : ∀ x, P x ↔ Q x) : Can u w n v Q :=
  h.congrD (fun _ _ => trivial) (fun x _ => eq x)

theorem comp {f : B → A} (h : Can u w n v P D) (hf : TC d f) :
    Can u w n (v + d) (fun x => P (f x)) (fun x => D (f x)) := by
  obtain ⟨F, hv, h⟩ := h
  refine ⟨fun x => F (f x.1, x.2), ?_, fun x => h (f x)⟩
  tvolume [hv, hf]
  omega

theorem both (hP : Can u w n v P D) (hQ : Can u w m d Q D) :
    Can u w (n + m) (v + d) (fun x => P x ∧ Q x) D := by
  obtain ⟨F, hv, hF⟩ := hP
  obtain ⟨G, hd, hG⟩ := hQ
  refine of (ι := Fin n ⊕ Fin m) (by simp)
    (fun x => F (x.1, fun i => x.2 (.inl i)) * G (x.1, fun j => x.2 (.inr j))) ?_ ?_
  · tvolume [hv, hd]
    simp only [finsum_zero, add_zero, add_mul]
    omega
  · intro x hx
    rw [iv_and, hF x hx, hG x hx, FS.sum_mul]
    simp_rw [FS.mul_sum]
    rw [← FS.sum_prod_type (fun p => (F (x,p.1) * ∏ᶠ i, tag (p.1 i)) *
      (G (x,p.2) * ∏ᶠ i, tag (p.2 i)))]
    symm
    apply FS.sum_equiv (.sumArrowEquivProdArrow ..)
    intro y
    rw [FS.prod_sum_type, mul_mul_mul_comm]
    rfl

theorem pi {ι : Type} [Finite ι] {R : A → ι → Prop}
    (h : ∀ i, Can u w n v (fun x => R x i) D) :
    Can u w (Nat.card ι * n) (Nat.card ι * v) (fun x => ∀ i, R x i) D := by
  choose F hv hF using h
  refine of (ι := ι × Fin n) (by simp [Nat.card_prod])
    (fun x => ∏ᶠ i, F i (x.1, fun j => x.2 (i, j))) ?_ ?_
  · tvolume [hv]
    simp [FS.sum_const, mul_add, mul_assoc]
  · intro x hx
    simp_rw [iv_forall, hF _ x hx]
    rw [FS.prod_sum]
    symm
    apply FS.sum_equiv (.curry ..)
    intro y
    rw [FS.prod_prod_type, ← FS.prod_mul]
    rfl

theorem guessD {R : A × B → Prop}
    (h : Can u w n v R (fun x => D x.1))
    (un : ∀ x, D x → ∀ y z, R (x, y) → R (x, z) → y = z) :
    Can u w n (v + width B) (fun x => ∃ y, R (x, y)) D := by
  obtain ⟨F, hv, hF⟩ := h
  refine ⟨fun x => ∑ᶠ y, F ((x.1, y), x.2), ?_, ?_⟩
  · tvolume [hv]
    omega
  · intro x hx
    simp_rw [FS.sum_mul]
    rw [FS.sum_comm]
    simp_rw [← hF (x, _) hx]
    by_cases hx' : ∃ y, R (x, y)
    · rw [iv, ite_eq_left hx']
      obtain ⟨y, hy⟩ := hx'
      rw [finsum_eq_single _ y]
      · simp [hy]
      · intro z hz
        have : ¬ R (x, z) := fun h => hz (un x hx z y h hy)
        simp [this]
    · simp [not_exists.mp hx']

theorem guess {R : A × B → Prop}
    (h : Can u w n v R)
    (un : ∀ x y z, R (x, y) → R (x, z) → y = z) :
    Can u w n (v + width B) (fun x => ∃ y, R (x, y)) :=
  guessD h (fun x _ => un x)

theorem basic (h : TV v (fun x => iv (P x))) : Can u w 0 v P := by
  refine ⟨fun x => iv (P x.1), (h.rewire .fst).mono (by omega), fun x _ => ?_⟩
  rw [finsum_unique, finprod_of_isEmpty, mul_one]

theorem gate :
    Can u w 1 0 (fun x : TagPins u w =>
      Function.Bijective (fun i => (x i).1) ∧ ∀ i, (x i).2.1 = (x (x i).1).2.2) := by
  refine ⟨fun x => iv (x.2 default = x.1), ?_, ?_⟩
  · tvolume
    simp
  · intro x _
    rw [finsum_eq_single _ (fun _ => x)]
    · rw [finprod_unique]
      simp [tag]
    · intro y hy
      have : y 0 ≠ x := fun h => hy (funext fun i => Subsingleton.elim (α := Fin 1)
        0 i ▸ h)
      simp [this]

theorem mono (h : Can u w n v P D) (hn : n ≤ m) (hv : v ≤ d) : Can u w m d P D := by
  apply monoV _ hv
  induction m, hn using Nat.le_induction with
  | base => assumption
  | succ m _ ih =>
    have hg := gate (u := u) (w := w) |>.comp
      (B := A) (.rewire (.const (fun i => (i, 0, 0))))
    apply (ih.both hg.restrict).congrD (fun _ hx => hx)
    exact fun _ _ => and_iff_left ⟨Function.bijective_id, fun _ => rfl⟩

end Can

end OAI.Geometry.Langlands.EF.Split
