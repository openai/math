module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistSpec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistShuffle

/-!
# Twisted tensor on the plane

For a tensor `U` on two pages and any list of permutations `π`, take
a lane-shuffled power for each member of the list (shuffling at the
second-page unshared sites), then tag by list position on the controls.
Place on the plane.

Here we give the algebra underlying `t:twist`, in particular
* page factors: a tensor factor on either page contributes a plain
  tensor power; for the second page this uses a controlled permutation
  to undo the twist;
* relative permutations: grouping pairs of list choices by their
  relative permutation;
* lane change and block sums.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv

variable {K N I : Type} [Field K] {S : Finset Plane}

/-- Control sites. -/
abbrev ctr (S : Finset Plane) : S → Plane := Subtype.val

/-- Apply a permutation at second-page unshared sites only. -/
def action (S : Finset Plane) (σ : Perm N) : Pages S → Perm N :=
  Sum.elim (fun _ => 1) (fun _ => σ)

lemma action_mul (σ τ : Perm N) : action S (σ * τ) = action S σ * action S τ := by
  funext s
  cases s
  · exact (one_mul _).symm
  · rfl

lemma action_page1 (σ : Perm N) (x : Plane) : action S σ (page1 S x) = 1 := rfl

lemma action_page2 (σ : Perm N) (x : Plane) :
    action S σ (page2 S x) = if x ∈ S then 1 else σ := by
  split_ifs with h
  · rw [← page_eq h, action_page1]
  · rw [page2_of_notMem h]; rfl

/-- Payload layout after placing on the plane. -/
abbrev placed (U : Raw K (Pages S)) (N : Type) : Layout Plane (N → U.X) :=
  (repeated U.lay N).map foldPages

lemma placed_page (f : Plane → Pages S) (hf : Function.LeftInverse foldPages f)
    (V : Raw K Plane) :
    placed (V.map f) N = repeated V.lay N := by
  change (Layout.pi (fun _ : N => V.lay.map f)).map foldPages = _
  simp only [Layout.map_pi, ← Layout.map_comp, hf.id, Layout.map_id]

variable [Fintype N] [Finite I] (π : I → Perm N)

/-- Payload for a single permutation. -/
abbrev packet (U : Raw K (Pages S)) (σ : Perm N) : (N → U.X) → K :=
  shuffle U.lay U.val (action S σ)

/-- Twist: packets tagged by list position, placed on the plane. -/
def twist (π : I → Perm N) (U : Raw K (Pages S)) : Obj K Plane :=
  tagObj (ctr S) (placed U N) (fun i => packet U (π i))

lemma packet_shift (U : Raw K (Pages S)) (σ τ : Perm N) (x) :
    packet U (σ * τ) x = packet U τ (pullLanes U.lay (action S σ) x) := by
  rw [packet, action_mul, shuffle_shift]

lemma packet_map (f : Plane → Pages S) (V : Raw K Plane) (σ : Perm N) :
    packet (V.map f) σ = shuffle V.lay V.val (action S σ ∘ f) :=
  shuffle_map V.lay _ _ _

variable [Nonempty ↥S]

lemma twist_ne [Nonempty I] {U : Raw K (Pages S)} (h : U.obj ≠ 0) :
    twist π U ≠ 0 :=
  (tagObj_ne _ _ _).mpr ⟨Classical.arbitrary I, shuffle_ne _ (Raw.obj_ne.mp h) _⟩

lemma twist_res {U V : Raw K (Pages S)} (h : U.obj.Res V.obj) :
    (twist π U).Res (twist π V) :=
  shuffle_res _ _ (Obj.res_obj.mp h) _ _ _

lemma twist_prod (U V : Raw K (Pages S)) :
    twist π (U.prod V) =
      tagObj (ctr S) ((placed U N).prod (placed V N))
        (fun i => tmul (packet U (π i)) (packet V (π i))) :=
  shuffle_prod U.lay V.lay _ _ _ _ _

lemma twist_one :
    twist π (Raw.one K (Pages S)) = (Raw.label K (ctr S) I).obj := by
  let V := Raw.one K Plane
  rw [← Raw.map_one (page1 S), twist, placed_page _ (fun _ => fold_page1)]
  simp_rw [packet_map, show ∀ σ : Perm N, action S σ ∘ page1 S = fun _ => 1 from fun _ => rfl,
    shuffle_const]
  rw [tagObj_const]
  change (Raw.pi (fun _ : N => V)).obj * _ = _
  simp [V]

lemma twist_factor1 (U : Raw K (Pages S)) (V : Raw K Plane) :
    twist π (U.prod (V.map (page1 S))) = twist π U * V.obj ^ Fintype.card N := by
  rw [twist_prod, placed_page _ (fun _ => fold_page1)]
  simp_rw [packet_map, show ∀ σ : Perm N, action S σ ∘ page1 S = fun _ => 1 from fun _ => rfl,
    shuffle_const]
  rw [tagObj_factor]
  congr 1
  change (Raw.pi (fun _ : N => V)).obj = _
  simp

lemma twist_factor2 (U : Raw K (Pages S)) (V : Raw K Plane) :
    twist π (U.prod (V.map (page2 S))) = twist π U * V.obj ^ Fintype.card N := by
  let τ (r : S → I) (s : Plane) := if h : s ∈ S then π (r ⟨s,h⟩) else 1
  rw [twist_prod, placed_page _ (fun _ => fold_page2)]
  symm
  rw [show V.obj ^ Fintype.card N = (Raw.pi (fun _ : N => V)).obj by simp]
  change tagObj (ctr S) (placed U N) (fun i => packet U (π i)) *
    (Raw.of (repeated V.lay N) (tpi (fun _ : N => V.val))).obj = _
  rw [← tagObj_factor]
  -- Controlled permutation at shared sites completes to a simultaneous permutation.
  apply tagObj_control (fun r => (Equiv.refl _).prodCongr (pullEquiv V.lay (τ r)))
  · intro s r r' x x' hr h
    have e : τ r s = τ r' s := by
      unfold τ
      split
      · exact congrArg π (hr _ rfl)
      · rfl
    exact ⟨h.1, pull_related _ e h.2⟩
  · intro i z
    refine congrArg (_ * ·) (show tpi _ z.2 =
      packet (V.map (page2 S)) (π i) (pullLanes _ (τ (fun _ => i)) z.2) from ?_)
    rw [packet_map, ← shuffle_shift]
    have e : τ (fun _ => i) * (action S (π i) ∘ page2 S) = fun _ => π i := by
      funext; simp [τ, action_page2]; split <;> simp
    rw [e, shuffle_const]

/-- The full permutation list. -/
abbrev full (N : Type) : Perm N → Perm N := id

/-- Product of a list twist and a full twist, regrouped by relative permutation.
Each group is isomorphic to the list twist of the product. -/
lemma twist_pair (U V : Raw K (Pages S)) :
    ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (t : Perm N → X → K),
      twist π U * twist (full N) V = tagObj (ctr S) L t ∧
      ∀ σ, (Raw.of L (t σ)).obj = twist π (U.prod V) := by
  let L := (placed U N).prod (placed V N)
  let t (σ : Perm N) (i : I) := tmul (packet U (π i)) (packet V (σ * π i))
  let e : Perm N × I ≃ I × Perm N := {
    toFun z := (z.2, z.1 * π z.2)
    invFun z := (z.2 * (π z.1)⁻¹, z.1)
    left_inv _ := by simp
    right_inv _ := by simp }
  refine ⟨_, inferInstanceAs (Finite (_ × (S → I))), L.prod (Layout.shared (ctr S) I),
    fun σ => tag S (t σ), ?_, ?_⟩
  · rw [← tagObj_group, twist, twist, ← tagObj_prod, ← tagObj_reindex _ _ _ e]; rfl
  · intro σ
    change tagObj (ctr S) L (t σ) = _
    rw [twist_prod]
    refine tagObj_congr
      ((Equiv.refl _).prodCongr (pullEquiv V.lay (action S σ)))
      (fun s _ _ h => ⟨h.1, ((pull_local V.lay _).map foldPages) s h.2⟩)
      (fun i z => congrArg (_ * ·) (packet_shift V σ (π i) z.2))

variable {M : Type} [Fintype M]

lemma twist_congr (U : Raw K (Pages S)) (e : N ≃ M) :
    twist (full N) U = twist (full M) U := by
  symm
  rw [twist, ← tagObj_reindex _ _ _ e.permCongr, twist]
  refine tagObj_congr (Equiv.arrowCongr e.symm (Equiv.refl _))
    (fun _ _ _ h _ hs n => h _ hs (e n)) ?_
  intro σ x
  have h (s n) :
      action S (e.permCongr σ) s (e n) = e (action S σ s n) := by
    cases s
    · rfl
    · simp [action, Equiv.permCongr_apply]
  symm
  exact Fintype.prod_equiv e _ _ (fun n => congrArg U.val (pull_intertwine _ e h x n).symm)

/-- Permutations within blocks. -/
def blocks (N M : Type) : Perm N × Perm M → Perm (N ⊕ M) :=
  fun z => sumCongr z.1 z.2

lemma twist_blocks (U : Raw K (Pages S)) :
    twist (blocks N M) U = twist (full N) U * twist (full M) U := by
  unfold twist
  rw [← tagObj_prod]
  refine tagObj_congr (Equiv.sumArrowEquivProdArrow N M U.X)
    (fun _ _ _ h => ⟨fun _ hs n => h _ hs (.inl n), fun _ hs m => h _ hs (.inr m)⟩) ?_
  intro σ x
  rw [packet, shuffle, Fintype.prod_sum_type, tmul_apply]
  congr 1
  · have h (s n) :
        action S (blocks N M σ) s (.inl n) = .inl (action S σ.1 s n) := by
      cases s <;> rfl
    exact Finset.prod_congr rfl (fun n _ => congrArg U.val (pull_intertwine _ Sum.inl h x n))
  · have h (s m) :
        action S (blocks N M σ) s (.inr m) = .inr (action S σ.2 s m) := by
      cases s <;> rfl
    exact Finset.prod_congr rfl (fun m _ => congrArg U.val (pull_intertwine _ Sum.inr h x m))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
