module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor

/-!
# Tagging a family of tensors

Here a “tag” is simply a branch label copied to a set of controls, as in
`TensorRate.stamp`; it has nothing to do with the tags of the arithmetic
bound.

We set up calculus for such tensors. We will use this representation for
twists (tag = choice of permutation) as well as controlled vectors: at each
tag value there is an ordinary tensor (the payload). This is useful e.g. for
products: combine payloads and pair the tags.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K S B X Y I J : Type} [Field K]

/-- Tagged tensor coefficients. `t i` is the payload tensor of branch `i`; append copies of
`i` indexed by `B`. -/
def tag (B : Type) (t : I → X → K) : X × (B → I) → K :=
  fun z => ∑ᶠ i, if z.2 = fun _ => i then t i z.1 else 0

lemma tag_formula (t : I → X → K) (x : X) (r : B → I) (b : B) :
    tag B t (x, r) =
      if ∀ a, r a = r b then t (r b) x else 0 := by
  rw [tag, finsum_eq_single _ (r b)]
  · simp only [funext_iff]
  · intro j hj
    exact ite_eq_right fun h => hj (congrFun h b).symm

lemma tag_at_const [Nonempty B] (t : I → X → K) (x : X) (i : I) :
    tag B t (x, fun _ => i) = t i x := by
  simp [tag_formula _ _ _ (Classical.arbitrary B)]

section

variable [Finite X] [Finite Y] [Finite I] [Finite J] [Finite B]

/-- Tag a family of payload tensors located on a common layout `L`, placing the tag
at the sites `b`. -/
def tagObj (b : B → S) (L : Layout S X) (t : I → X → K) : Obj K S :=
  (Raw.of (L.prod (Layout.shared b I)) (tag B t)).obj

variable [Nonempty B] (b : B → S) (L : Layout S X) (M : Layout S Y)

lemma tagObj_ne (t : I → X → K) :
    tagObj b L t ≠ 0 ↔ ∃ i, t i ≠ 0 := by
  rw [tagObj, Raw.obj_ne]
  constructor
  · intro h
    by_contra! hn
    apply h
    funext (x, r)
    change tag B t (x, r) = 0
    simp [tag_formula _ _ _ (Classical.arbitrary B), hn]
  · rintro ⟨i, hi⟩ h
    apply hi
    funext x
    simpa [tag_at_const] using show tag B t (x, fun _ => i) = 0 from congrFun h _

section
variable {b L M} {t : I → X → K} {u : I → Y → K}

/-- Change payload coordinates, allowed to depend on the tag at each site holding it.
`e` gives the reindexing even for incoherent assignments of the tag copies. -/
lemma tagObj_control (e : (B → I) → X ≃ Y)
    (hloc : ∀ s r r' x x', (∀ c, s = b c → r c = r' c) →
      L.rel s x x' → M.rel s (e r x) (e r' x'))
    (hval : ∀ i x, t i x = u i (e (fun _ => i) x)) :
    tagObj b L t = tagObj b M u := by
  rw [tagObj, tagObj, Raw.obj_eq]
  let f : X × (B → I) ≃ Y × (B → I) :=
    { toFun z := (e z.2 z.1, z.2)
      invFun z := ((e z.2).symm z.1, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  refine Or.inl ⟨f, fun s _ _ h => ⟨hloc s _ _ _ _ h.2 h.1, h.2⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B t (x, r) = tag B u (e r x, r)
  let c := Classical.arbitrary B
  rw [tag_formula _ _ _ c, tag_formula _ _ _ c]
  split
  · next h => rw [hval, show (fun _ => r c) = r from (funext h).symm]
  · rfl

lemma tagObj_congr (e : X ≃ Y) (hloc : L.Local M e)
    (hval : ∀ i x, t i x = u i (e x)) :
    tagObj b L t = tagObj b M u :=
  tagObj_control (fun _ => e) (fun s _ _ _ _ _ h => hloc s h) hval

end

lemma tagObj_reindex (u : J → X → K) (e : I ≃ J) :
    tagObj b L (fun i => u (e i)) = tagObj b L u := by
  rw [tagObj, tagObj, Raw.obj_eq]
  refine Or.inl ⟨(Equiv.refl X).prodCongr (Equiv.arrowCongr (Equiv.refl B) e),
    fun _ _ _ h => ⟨h.1, fun _ hb => congrArg e (h.2 _ hb)⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun i => u (e i)) (x, r) = tag B u (x, fun c => e (r c))
  simp [tag_formula _ _ _ (Classical.arbitrary B)]

lemma tagObj_const (t : X → K) :
    tagObj b L (fun _ : I => t) =
      (Raw.of L t).obj * (Raw.label K b I).obj := by
  rw [tagObj, ← Raw.prod_obj]
  refine congrArg (fun f => (Raw.of (L.prod (Layout.shared b I)) f).obj)
    (show tag B (fun _ : I => t) = tmul t (shared B I K) from ?_)
  funext (x, r)
  let c := Classical.arbitrary B
  have : (∀ i j, r i = r j) ↔ ∀ i, r i = r c :=
    ⟨fun h i => h i c, fun h i j => (h i).trans (h j).symm⟩
  simp [tag_formula _ _ _ c, shared, this]

lemma tagObj_factor (t : I → X → K) (u : Y → K) :
    tagObj b (L.prod M) (fun i => tmul (t i) u) =
      tagObj b L t * (Raw.of M u).obj := by
  rw [tagObj, tagObj, ← Raw.prod_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1.1, z.2), z.1.2)
    invFun z := ((z.1.1, z.2), z.1.2)
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, ?_⟩
  rintro ⟨⟨x, y⟩, r⟩
  change tag B (fun i => tmul (t i) u) ((x, y), r) = tag B t (x, r) * u y
  simp [tag_formula _ _ _ (Classical.arbitrary B), ite_mul]

lemma tagObj_prod (t : I → X → K) (u : J → Y → K) :
    tagObj b (L.prod M) (fun ij : I × J => tmul (t ij.1) (u ij.2)) =
      tagObj b L t * tagObj b M u := by
  unfold tagObj
  rw [← Raw.prod_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1.1, fun c => (z.2 c).1), (z.1.2, fun c => (z.2 c).2))
    invFun z := ((z.1.1, z.2.1), fun c => (z.1.2 c, z.2.2 c))
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1.1, fun _ e => congrArg Prod.fst (h.2 _ e)⟩,
      ⟨h.1.2, fun _ e => congrArg Prod.snd (h.2 _ e)⟩⟩, ?_⟩
  rintro ⟨⟨x, y⟩, r⟩
  change tag B (fun ij : I × J => tmul (t ij.1) (u ij.2)) ((x, y), r) =
    tag B t (x, fun c => (r c).1) * tag B u (y, fun c => (r c).2)
  simp [tag_formula _ _ _ (Classical.arbitrary B), Prod.ext_iff, forall_and,
    ite_mul, mul_ite, ← ite_and, and_comm]

/-- Group branches by first tag component. -/
lemma tagObj_group (t : I → J → X → K) :
    tagObj b L (fun ij : I × J => t ij.1 ij.2) =
      tagObj b (L.prod (Layout.shared b J)) (fun i => tag B (t i)) := by
  rw [tagObj, tagObj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1, fun c => (z.2 c).2), fun c => (z.2 c).1)
    invFun z := (z.1.1, fun c => (z.2 c, z.1.2 c))
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1, fun _ e => congrArg Prod.snd (h.2 _ e)⟩,
      fun _ e => congrArg Prod.fst (h.2 _ e)⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun ij : I × J => t ij.1 ij.2) (x, r) =
    tag B (fun i => tag B (t i)) ((x, fun c => (r c).2), fun c => (r c).1)
  simp [tag_formula _ _ _ (Classical.arbitrary B), Prod.ext_iff, forall_and, ← ite_and]

lemma tagObj_pow (t : I → X → K) (N : Type) [Fintype N] :
    tagObj b (Layout.pi (fun _ : N => L)) (fun σ : N → I => tpi (fun n => t (σ n))) =
      (tagObj b L t) ^ Fintype.card N := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  unfold tagObj
  rw [← Raw.pi_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z n := (z.1 n, fun c => z.2 c n)
    invFun z := (fun n => (z n).1, fun c n => (z n).2 c)
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h n => ⟨h.1 n, fun _ e => congrFun (h.2 _ e) n⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun σ : N → I => tpi (fun n => t (σ n))) (x, r) =
    ∏ n, tag B t (x n, fun c => r c n)
  let c := Classical.arbitrary B
  rw [tag_formula _ _ _ c]
  split
  · next h =>
      apply Finset.prod_congr rfl
      intro n _
      rw [tag_formula _ _ _ c, ite_eq_left (fun c' => congrFun (h c') n)]
  · next h =>
      simp only [funext_iff, not_forall] at h
      obtain ⟨a, n, h⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ n)
      rw [tag_formula _ _ _ c, ite_eq_right (fun he => h (he a))]

end

variable [Finite Y] [Finite I] [Finite B] [Nonempty B]
variable (b : B → S) (L : Layout S X) (M : Layout S Y)

/-- Apply a restriction independent of the tag. -/
lemma tagObj_res [Fintype X] {t : I → X → K} {u : I → Y → K}
    {f : X × Y → K} (hf : (L.prod M).Pure f)
    (h : ∀ i y, u i y = ∑ x, t i x * f (x, y)) :
    (tagObj b L t).Res (tagObj b M u) := by
  let E := Layout.shared b I
  change (L.prod E).Res (tag B t) (M.prod E) (tag B u)
  have he : tag B u = fun z => ∑ x, tag B t (x, z.2) * f (x, z.1) := by
    funext ⟨y, r⟩
    simp only [tag_formula _ _ _ (Classical.arbitrary B)]
    split
    · exact h _ _
    · simp
  rw [he]
  let g (p : (Y × (B → I)) × X) := (p.2, p.1.2)
  let i (p : (Y × (B → I)) × X) := (p.2, p.1.1)
  have hg : ((M.prod E).prod L).Local (L.prod E) g :=
    fun _ _ _ e => ⟨e.2, e.1.2⟩
  have hi : ((M.prod E).prod L).Local (L.prod M) i :=
    fun _ _ _ e => ⟨e.2, e.1.1⟩
  exact Layout.res_pull_contract (tag B t) hg (hf.pull hi)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
