module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Estimates

/-!
# Restriction and transport of coordinate legs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y Z : Type} [Field K]

namespace Copy

/-! ## Working with Raw and Obj -/

section
variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
  {x : X → K} {y : Y → K}

lemma lot_equiv (e : X ≃ Y) (he : L.Local M e) (h : ∀ i, x i = y (e i)) :
    lot L x = lot M y := Raw.obj_eq.mpr (.inl ⟨e,he,h⟩)

lemma res_pull {f : Y → X} (hf : M.Local L f) (h : ∀ j, y j = x (f j)) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  exact Layout.res_pull x hf

lemma res_mask {f : Y → X} (hf : M.Local L f) {m : Y → K}
    (hm : M.Pure m) (h : ∀ j, y j = x (f j) * m j) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  exact Layout.res_pull_mul x hf hm

lemma res_sum [Fintype Z] {N : Layout S Z}
    {f : Y × Z → X} (hf : (M.prod N).Local L f)
    (h : ∀ j, y j = ∑ z, x (f (j,z))) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  change L.Res x M _
  simpa only [mul_one] using Layout.res_pull_contract x hf ((M.prod N).pure_const 1)

end

/-- Moving all coordinates. -/
lemma dep_relay [Finite X] [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)] (t : X → K)
    (L M : Layout S X)
    (c : ∀ i, X → Y i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) (Y i)).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) (Y i)
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)

lemma Fits.relay [Finite X] [Fintype I] {D : I → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {p : Price K S} {r} {t : X → K} {L M : Layout S X} (h : Fits p (lot L t) r)
    (c : ∀ i, X → D i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    Fits p (lot M t) (r + ∑ i, p.d (a i) (b i) * bits (D i)) :=
  (h.mul (Fits.prod (fun _ _ => (p.edge ..).le))).res
    (dep_relay t _ _ c a b hold hnew hsep)

section legs
variable {D : I → Type}

lemma legs_at (x : I → S) (i : I) : (legs D x).At (x i) (fun u => u i) :=
  fun _ _ h => h i rfl

lemma legs_supp {x : I → S} {s : Set S} (h : ∀ i, x i ∈ s) : (legs D x).supp ⊆ s := by
  rintro z ⟨_,_,g⟩
  by_contra n
  exact g (fun i e => (n (e ▸ h i)).elim)

lemma legs_map (x : I → S) (f : S → T) :
    (legs D x).map f = legs D (f ∘ x) := by simp [legs]

lemma Fits.move [Fintype I] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {x : I → S} {p : Price K S} {r} {t : (∀ i, D i) → K}
    (h : Fits p (lot (legs D x) t) r) (y : I → S) :
    Fits p (lot (legs D y) t) (r + ∑ i, p.d (y i) (x i) * bits (D i)) :=
  h.relay _ y x (legs_at _) (legs_at _) (fun _ _ => funext)

end legs

end Copy

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
