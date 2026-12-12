import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.UnitInterval

/-!
A pushout of two closed embeddings joins two collars of the common subspace into an open bicollar.
-/

/-! ## Sewing along a closed subspace of two bodies -/

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology

variable {A B C X Y Z : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

noncomputable section
structure ClosedSpan (A B C : Type*) [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] where
  a : A → B
  b : A → C
  closed_left : IsClosedEmbedding a
  closed_right : IsClosedEmbedding b

namespace ClosedSpan

variable (S : ClosedSpan A B C)

def rev : ClosedSpan A C B := ⟨S.b, S.a, S.closed_right, S.closed_left⟩

/-- Witness of a closed pushout. -/
structure IsPushout (i : B → X) (j : C → X) : Prop where
  closed_left : IsClosedEmbedding i
  closed_right : IsClosedEmbedding j
  eq_iff : ∀ u v, i u = j v ↔ ∃ s, S.a s = u ∧ S.b s = v
  onto : ∀ x, x ∈ range i ∨ x ∈ range j

def Pushout : Type _ := B ⊕ {v : C // v ∉ range S.b}

def inl : B → S.Pushout := Sum.inl

def inr (v : C) : S.Pushout := by
  classical
  exact if h : v ∈ range S.b then S.inl (S.a h.choose) else Sum.inr ⟨v, h⟩

lemma inl_injective : Function.Injective S.inl := Sum.inl_injective

lemma inr_eq_inl (s : A) : S.inr (S.b s) = S.inl (S.a s) := by
  erw [inr, dite_eq_left (mem_range_self s)]
  exact congrArg (S.inl ∘ S.a) (S.closed_right.injective (mem_range_self _).choose_spec)

lemma inl_eq_inr_iff (u : B) (v : C) : S.inl u = S.inr v ↔ ∃ s, S.a s = u ∧ S.b s = v := by
  constructor
  · intro h
    by_cases k : v ∈ range S.b
    · obtain ⟨t, rfl⟩ := k; rw [S.inr_eq_inl] at h; exact ⟨_, S.inl_injective h.symm, rfl⟩
    erw [inr, dite_eq_right k] at h; contradiction
  rintro ⟨s, rfl, rfl⟩; exact (S.inr_eq_inl s).symm

lemma inr_injective : Function.Injective S.inr := by
  intro a b h
  by_cases k : a ∈ range S.b
  · obtain ⟨a, rfl⟩ := k; rw [S.inr_eq_inl, S.inl_eq_inr_iff] at h
    obtain ⟨z, e, e'⟩ := h; exact S.closed_left.injective e ▸ e'
  by_cases k' : b ∈ range S.b
  · obtain ⟨b, rfl⟩ := k'; rw [S.inr_eq_inl, eq_comm, S.inl_eq_inr_iff] at h
    obtain ⟨z, -, e⟩ := h; exact (k ⟨z, e⟩).elim
  erw [inr, inr, dite_eq_right k, dite_eq_right k'] at h; exact congrArg Subtype.val (Sum.inr_injective h)

lemma covers (p : S.Pushout) : p ∈ range S.inl ∨ p ∈ range S.inr := by
  rcases p with u|⟨v,h⟩
  · exact Or.inl ⟨u, rfl⟩
  exact Or.inr ⟨v, by erw [inr, dite_eq_right h]⟩

instance : TopologicalSpace S.Pushout :=
  coinduced S.inl inferInstance ⊔ coinduced S.inr inferInstance

lemma isOpen_iff (U : Set S.Pushout) : IsOpen U ↔ IsOpen (S.inl ⁻¹' U) ∧ IsOpen (S.inr ⁻¹' U) :=
  isOpen_sup.trans (and_congr isOpen_coinduced isOpen_coinduced)

lemma isClosed_iff (U : Set S.Pushout) :
    IsClosed U ↔ IsClosed (S.inl ⁻¹' U) ∧ IsClosed (S.inr ⁻¹' U) := by
  rw [← isOpen_compl_iff, S.isOpen_iff]
  simp only [preimage_compl, isOpen_compl_iff]

lemma isClosedMap_inl : IsClosedMap S.inl := by
  intro U h
  refine (S.isClosed_iff _).2 ⟨by rwa [preimage_image_eq _ S.inl_injective], ?_⟩
  rw [show S.inr ⁻¹' (S.inl '' U) = S.b '' (S.a ⁻¹' U) by
    ext v; constructor
    · rintro ⟨u, H, h⟩; obtain ⟨s, rfl, rfl⟩ := (S.inl_eq_inr_iff u v).1 h; exact ⟨_, H, rfl⟩
    · rintro ⟨s, H, rfl⟩; exact ⟨_, H, (S.inr_eq_inl s).symm⟩]
  exact S.closed_right.isClosedMap _ (h.preimage S.closed_left.continuous)

lemma isClosedMap_inr : IsClosedMap S.inr := by
  intro U h
  refine (S.isClosed_iff _).2 ⟨?_, by rwa [preimage_image_eq _ S.inr_injective]⟩
  rw [show S.inl ⁻¹' (S.inr '' U) = S.a '' (S.b ⁻¹' U) by
    ext u; constructor
    · rintro ⟨v, H, h⟩; obtain ⟨s, rfl, rfl⟩ := (S.inl_eq_inr_iff u v).1 h.symm; exact ⟨_, H, rfl⟩
    · rintro ⟨s, H, rfl⟩; exact ⟨_, H, S.inr_eq_inl s⟩]
  exact S.closed_left.isClosedMap _ (h.preimage S.closed_right.continuous)

theorem isPushout : S.IsPushout S.inl S.inr where
  closed_left := .of_continuous_injective_isClosedMap
    (continuous_def.mpr fun U h => ((S.isOpen_iff U).1 h).1) S.inl_injective S.isClosedMap_inl
  closed_right := .of_continuous_injective_isClosedMap
    (continuous_def.mpr fun U h => ((S.isOpen_iff U).1 h).2) S.inr_injective S.isClosedMap_inr
  eq_iff := S.inl_eq_inr_iff
  onto := S.covers

def prod (Y : Type*) [TopologicalSpace Y] : ClosedSpan (A × Y) (B × Y) (C × Y) where
  a := Prod.map S.a id
  b := Prod.map S.b id
  closed_left := S.closed_left.prodMap .id
  closed_right := S.closed_right.prodMap .id

variable {S} {i : B → X} {j : C → X} (P : S.IsPushout i j)
namespace IsPushout
include P
lemma flip : S.rev.IsPushout j i where
  closed_left := P.closed_right
  closed_right := P.closed_left
  eq_iff u v := by simpa only [eq_comm (a := j u), ClosedSpan.rev, and_comm] using P.eq_iff v u
  onto x := (P.onto x).symm

lemma commutes (s : A) : i (S.a s) = j (S.b s) := (P.eq_iff ..).2 ⟨s, rfl, rfl⟩

lemma mem_right_iff (u : B) : i u ∈ range j ↔ u ∈ range S.a :=
  ⟨fun ⟨v, e⟩ => let ⟨s, H, _⟩ := (P.eq_iff u v).1 e.symm; ⟨_, H⟩, by
    rintro ⟨s, rfl⟩; exact ⟨_, (P.commutes s).symm⟩⟩

lemma image_preimage_union (Q : Set X) : i '' (i ⁻¹' Q) ∪ j '' (j ⁻¹' Q) = Q := by
  rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
    show range i ∪ range j = univ from eq_univ_iff_forall.2 P.onto]; exact inter_univ _

lemma isClosed_iff (Q : Set X) : IsClosed Q ↔ IsClosed (i ⁻¹' Q) ∧ IsClosed (j ⁻¹' Q) := by
  constructor
  · intro h; exact ⟨h.preimage P.closed_left.continuous, h.preimage P.closed_right.continuous⟩
  rintro ⟨h, k⟩; rw [← P.image_preimage_union Q]; exact (P.closed_left.isClosedMap _ h).union (P.closed_right.isClosedMap _ k)

lemma isOpen_iff (U : Set X) : IsOpen U ↔ IsOpen (i ⁻¹' U) ∧ IsOpen (j ⁻¹' U) := by
  rw [← isClosed_compl_iff, P.isClosed_iff]
  simp only [preimage_compl, isClosed_compl_iff]

lemma continuous_iff {f : X → Y} : Continuous f ↔ Continuous (f ∘ i) ∧ Continuous (f ∘ j) := by
  constructor
  · intro h; exact ⟨h.comp P.closed_left.continuous, h.comp P.closed_right.continuous⟩
  rintro ⟨h, k⟩
  exact continuous_def.mpr (fun U hU => (P.isOpen_iff _).2 ⟨hU.preimage h, hU.preimage k⟩)

theorem hausdorff [T2Space B] [T2Space C] : T2Space X := by
  rw [t2_iff_isClosed_diagonal]
  rw [show diagonal X = Prod.map i i '' (diagonal B) ∪ Prod.map j j '' (diagonal C) by
    ext ⟨x, y⟩; constructor
    · intro h; replace h : x = y := h; subst y; rcases P.onto x with ⟨u,rfl⟩|⟨v,rfl⟩
      · exact Or.inl ⟨(u, u), rfl, rfl⟩
      exact Or.inr ⟨(v, v), rfl, rfl⟩
    rintro (⟨⟨u,v⟩, e,h⟩|⟨⟨u,v⟩,e,h⟩) <;> rw [← h] <;> exact congrArg _ (show u = v from e)]
  exact ((P.closed_left.prodMap P.closed_left).isClosedMap _ isClosed_diagonal).union
    ((P.closed_right.prodMap P.closed_right).isClosedMap _ isClosed_diagonal)

theorem compact [CompactSpace B] [CompactSpace C] : CompactSpace X := ⟨by
  rw [show (univ : Set X) = range i ∪ range j from (eq_univ_iff_forall.2 P.onto).symm]
  exact (isCompact_range P.closed_left.continuous).union (isCompact_range P.closed_right.continuous)⟩

theorem product (Y : Type*) [TopologicalSpace Y] :
    (S.prod Y).IsPushout (Prod.map i id) (Prod.map j id) where
  closed_left := P.closed_left.prodMap .id
  closed_right := P.closed_right.prodMap .id
  eq_iff x y := by
    rcases x with ⟨u, x⟩; rcases y with ⟨v, y⟩; constructor
    · intro h; obtain ⟨s, rfl, rfl⟩ := (P.eq_iff ..).1 (congrArg Prod.fst h)
      exact ⟨(s, x), rfl, congrArg (fun t => (S.b s, t)) (congrArg Prod.snd h)⟩
    rintro ⟨⟨s, z⟩, h, k⟩; rw [← h, ← k]; exact congrArg (fun x => (x, z)) (P.commutes s)
  onto x := by
    rcases x with ⟨x, y⟩
    rcases P.onto x with ⟨z,rfl⟩|⟨z,rfl⟩
    exact Or.inl ⟨(z, y), rfl⟩; exact Or.inr ⟨(z, y), rfl⟩

variable {f : B → Y} {g : C → Y}

variable (f g) in
def desc (x : X) : Y := by
  classical
  exact if h : x ∈ range i then f h.choose else g (((P.onto x).resolve_left h).choose)

omit [TopologicalSpace Y] in
lemma desc_left (x) : P.desc f g (i x) = f x := by
  rw [desc, dite_eq_left (mem_range_self x)]
  exact congrArg f (P.closed_left.injective (mem_range_self _).choose_spec)

omit [TopologicalSpace Y] in
lemma desc_right (h : ∀ s : A, f (S.a s) = g (S.b s)) (x) : P.desc f g (j x) = g x := by
  by_cases k : j x ∈ range i
  · obtain ⟨y, e⟩ := k; obtain ⟨s, rfl, rfl⟩ := (P.eq_iff ..).1 e; rw [← e, P.desc_left, h]
  rw [desc, dite_eq_right k]
  exact congrArg g (P.closed_right.injective ((P.onto _).resolve_left k).choose_spec)

def lift (r : C(B, Y)) (s : C(C, Y)) (h : ∀ t, r (S.a t) = s (S.b t)) : C(X, Y) :=
  ⟨P.desc r s, P.continuous_iff.2 (by
    have l : P.desc r s ∘ i = r := funext fun x => P.desc_left x
    have r' : P.desc r s ∘ j = s := funext fun x => P.desc_right h x
    rw [l, r']; exact ⟨r.continuous, s.continuous⟩)⟩

omit [TopologicalSpace Y] in
lemma unique {F G : X → Y} (h : ∀ b, F (i b) = G (i b)) (k : ∀ c, F (j c) = G (j c)) : F = G := by
  funext x; rcases P.onto x with ⟨z,rfl⟩|⟨z,rfl⟩; exact h z; exact k z

lemma lift_left (r : C(B, Y)) (s : C(C, Y)) (h x) : P.lift r s h (i x) = r x := P.desc_left _

lemma lift_right (r : C(B, Y)) (s : C(C, Y)) (h x) : P.lift r s h (j x) = s x := P.desc_right h _

end IsPushout
variable (S)

instance [T2Space B] [T2Space C] : T2Space S.Pushout := S.isPushout.hausdorff

instance [CompactSpace B] [CompactSpace C] : CompactSpace S.Pushout := S.isPushout.compact

end ClosedSpan
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing.ClosedSpan

open Set Function TopologicalSpace _root_.Topology
variable {A A' B B' C C' X X' : Type*} [TopologicalSpace A] [TopologicalSpace A']
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace C] [TopologicalSpace C']
  [TopologicalSpace X] [TopologicalSpace X'] (S : ClosedSpan A B C) (T : ClosedSpan A' B' C')

/-- A map of spans which is *locally* just a selection of parts of pieces (no new overlaps on
images). Need assume topological properties separately. -/
structure Embedding (s : A → A') (i : B → B') (j : C → C') : Prop where
  left_injective : Injective i
  right_injective : Injective j
  commutes_left : ∀ x, i (S.a x) = T.a (s x)
  commutes_right : ∀ x, j (S.b x) = T.b (s x)
  preimage_left : ∀ x, i x ∈ range T.a → x ∈ range S.a
  preimage_right : ∀ x, j x ∈ range T.b → x ∈ range S.b

namespace Embedding
variable {S T} {s : A → A'} {i : B → B'} {j : C → C'} (D : S.Embedding T s i j)
  {p : B → X} {q : C → X} {p' : B' → X'} {q' : C' → X'} {f : X → X'}

include D
lemma flip : S.rev.Embedding T.rev s j i :=
  ⟨D.right_injective, D.left_injective, D.commutes_right, D.commutes_left, D.preimage_right,
      D.preimage_left⟩

lemma intersection_iff (P' : T.IsPushout p' q') (x y) :
    p' (i x) = q' (j y) ↔ ∃ z, S.a z = x ∧ S.b z = y := by
  rw [P'.eq_iff]; constructor
  · rintro ⟨z, h, k⟩; obtain ⟨u, rfl⟩ := D.preimage_left x ⟨z, h⟩
    obtain rfl := T.closed_left.injective (h.trans (D.commutes_left u)); exact ⟨u, rfl, D.right_injective ((D.commutes_right u).trans k)⟩
  rintro ⟨z, rfl, rfl⟩; exact ⟨_, (D.commutes_left z).symm, (D.commutes_right z).symm⟩

variable (P : S.IsPushout p q) (P' : T.IsPushout p' q')
  (h : ∀ x, f (p x) = p' (i x)) (k : ∀ y, f (q y) = q' (j y))

include P P' h k

lemma injective : Injective f := by
  intro x y e
  rcases P.onto x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases P.onto y with ⟨y,rfl⟩|⟨y,rfl⟩ <;> simp only [h,k] at e
  · exact congrArg p (D.left_injective (P'.closed_left.injective e))
  · exact (P.eq_iff ..).2 ((D.intersection_iff P' x y).1 e)
  · exact ((P.eq_iff ..).2 ((D.intersection_iff P' y x).1 e.symm)).symm
  exact congrArg q (D.right_injective (P'.closed_right.injective e))

omit D in
lemma continuous (a : Continuous i) (b : Continuous j) : Continuous f := by
  refine P.continuous_iff.2 ⟨?_, ?_⟩
  · rw [show f ∘ p = p' ∘ i from funext h]; exact P'.closed_left.continuous.comp a
  rw [show f ∘ q = q' ∘ j from funext k]; exact P'.closed_right.continuous.comp b

lemma preimage_image_left (U : Set X) : p' ⁻¹' (f '' U) = i '' (p ⁻¹' U) := by
  ext x; constructor
  · rintro ⟨y, hy, e⟩
    rcases P.onto y with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [h] at e; exact ⟨t, hy, P'.closed_left.injective e⟩
    obtain ⟨z, rfl⟩ := D.preimage_right t ((P'.flip.mem_right_iff (j t)).1 ⟨x, e.symm.trans (k t)⟩)
    rw [← P.commutes z] at hy e
    exact ⟨S.a z, hy, P'.closed_left.injective ((h _).symm.trans e)⟩
  rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, h x⟩

lemma preimage_image_right (U : Set X) : q' ⁻¹' (f '' U) = j '' (q ⁻¹' U) :=
  D.flip.preimage_image_left P.flip P'.flip k h U

theorem isOpenEmbedding (a : IsOpenEmbedding i) (b : IsOpenEmbedding j) : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap (continuous P P' h k a.continuous b.continuous)
    (D.injective P P' h k)
    (fun U hU => (P'.isOpen_iff _).2 (by
      rw [D.preimage_image_left P P' h k, D.preimage_image_right P P' h k]
      exact ⟨a.isOpenMap _ (hU.preimage P.closed_left.continuous), b.isOpenMap _ (hU.preimage P.closed_right.continuous)⟩))

omit P h k in
lemma commutes (x) : p' (i (S.a x)) = q' (j (S.b x)) := by
  rw [D.commutes_left, D.commutes_right, P'.commutes]

end Embedding

variable {S T} {p : B → X} {q : C → X} (P : S.IsPushout p q)

include P
lemma IsPushout.isOpenEmbedding_off_seam {f : X' → B} (h : IsOpenEmbedding f)
    (k : ∀ x, f x ∉ range S.a) :
    IsOpenEmbedding (p ∘ f) := by
  refine ⟨P.closed_left.isEmbedding.comp h.isEmbedding, (P.isOpen_iff _).2 ?_⟩
  rw [range_comp, preimage_image_eq (range f) P.closed_left.injective,
    show q ⁻¹' (p '' range f) = ∅ by
      apply eq_empty_of_subset_empty
      rintro x ⟨y, ⟨z, rfl⟩, e⟩; exact (k z ((P.mem_right_iff _).1 ⟨_, e.symm⟩)).elim]
  exact ⟨h.isOpen_range, isOpen_empty⟩

end OAI.Geometry.Manifold.Gluing.ClosedSpan

namespace OAI.Geometry.Manifold.Gluing

open Set _root_.Topology TopologicalSpace

abbrev Half := Ico (0 : ℝ) 1

abbrev Band := Ioo (-1 : ℝ) 1

abbrev OpenUnit := Ioo (0 : ℝ) 1

namespace Half

instance : Zero (Half) := ⟨⟨0, le_refl _, zero_lt_one⟩⟩

@[simp] lemma val_eq_zero (x : Half) : (↑x : ℝ) = 0 ↔ x = (0 : Half) := by
  change x.1 = ((0 : Half) : ℝ) ↔ _; exact Subtype.ext_iff.symm

lemma coe_gt_of_ne_zero {t : Half} (h : t ≠ 0) : (0 : ℝ) < t.val :=
  lt_of_le_of_ne t.property.1 fun e => h ((val_eq_zero t).1 e.symm)

end Half

def toHalf (t : OpenUnit) : Half := ⟨t.1, t.property.1.le, t.property.2⟩

lemma toHalf_ne_zero (t : OpenUnit) : toHalf t ≠ 0 :=
  fun h => t.property.1.ne' (Half.val_eq_zero _ |>.2 h)

lemma isOpenEmbedding_toHalf : IsOpenEmbedding toHalf := by

  have : toHalf = Set.inclusion (show Ioo (0 : ℝ) 1 ⊆ Ico 0 1 from Ioo_subset_Ico_self) := rfl
  rw [this]
  exact .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)

namespace Band

def pos (t : Half) : Band := ⟨t.1, lt_of_lt_of_le (by norm_num) t.2.1, t.2.2⟩

def reflect : (Band : Type) ≃ₜ Band where
  toFun t := ⟨-t.1, neg_lt_neg t.2.2, by linarith only [t.2.1]⟩
  invFun t := ⟨-t.1, neg_lt_neg t.2.2, by linarith only [t.2.1]⟩
  left_inv t := Subtype.ext <| neg_neg t.1
  right_inv t := Subtype.ext <| neg_neg t.1
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def neg (t : Half) : Band := reflect (pos t)

@[simp] lemma pos_val (t : Half) : (↑(pos t) : ℝ) = t.1 := rfl

@[simp] lemma neg_val (t : Half) : (↑(neg t) : ℝ) = -t.1 := rfl

instance : Zero (Band) := ⟨pos 0⟩

lemma zero_val : (↑(0 : Band) : ℝ) = 0 := rfl

@[simp] lemma pos_zero : pos 0 = 0 := rfl

@[simp] lemma neg_zero : neg 0 = 0 := Subtype.ext <| _root_.neg_zero

lemma neg_eq_pos_iff {t v : Half} : neg t = pos v ↔ t = 0 ∧ v = 0 := by
  rw [Subtype.ext_iff]
  constructor
  · intro h
    have r : -t.1 = v.1 := h
    have := t.property.1; have := v.property.1
    exact ⟨(Half.val_eq_zero _).1 (by linarith),
      (Half.val_eq_zero _).1 (by linarith)⟩
  rintro ⟨rfl, rfl⟩; rw [pos_zero, neg_zero]

lemma closed_pos : IsClosedEmbedding pos where
  toIsEmbedding := by
    refine (IsEmbedding.of_comp_iff (show IsEmbedding ((↑) : Band →
            ℝ) from IsEmbedding.subtypeVal)).mp ?_
    exact IsEmbedding.subtypeVal
  isClosed_range := by
    rw [show range pos = (fun x : Band => x.val) ⁻¹' (Ici 0) by
      ext x; constructor
      · rintro ⟨w, rfl⟩; exact w.property.1
      · intro H; exact ⟨⟨x, H, x.property.2⟩, rfl⟩]
    exact isClosed_Ici.preimage continuous_subtype_val

lemma closed_neg : IsClosedEmbedding neg := reflect.isClosedEmbedding.comp closed_pos

-- Positive & negative interiors open.
lemma open_pos : IsOpenEmbedding (pos ∘ toHalf) := by
  rw [show pos ∘ toHalf = Set.inclusion (show Ioo (0 : ℝ) 1 ⊆ Ioo (-1) 1 from
    Ioo_subset_Ioo_left (by norm_num)) from rfl]
  exact .inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)

lemma open_neg : IsOpenEmbedding (neg ∘ toHalf) := reflect.isOpenEmbedding.comp open_pos

lemma pos_or_neg (t : Band) : (∃ u, pos u = t) ∨ ∃ v, neg v = t := by
  rcases le_total 0 t.1 with h|h
  · exact Or.inl ⟨⟨t, h, t.property.2⟩, rfl⟩
  refine Or.inr ⟨⟨- t.val, neg_nonneg.mpr h, by linarith only [t.2.1]⟩, ?_⟩
  exact Subtype.ext <| neg_neg t.val

end Band

variable {A B C X : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace X]
noncomputable section

def zeroSection (x : A) : A × Half := (x, 0)

lemma isClosedEmbedding_zeroSection : IsClosedEmbedding (zeroSection : A → A × Half) where
  toIsEmbedding := isEmbedding_prodMkLeft _
  isClosed_range := by
    rw [show range zeroSection = (univ : Set A) ×ˢ ({(0 : Half)} : Set Half) by
      ext ⟨x, t⟩; constructor
      · rintro ⟨s, e⟩; rw [← e]; exact ⟨mem_univ _, rfl⟩
      · rintro ⟨-, h : t = 0⟩; exact ⟨x, Prod.ext rfl h.symm⟩]
    exact IsClosed.prod isClosed_univ isClosed_singleton

def halfSpan (A : Type*) [TopologicalSpace A] : ClosedSpan A (A × Half) (A × Half) :=
  ⟨zeroSection, zeroSection, isClosedEmbedding_zeroSection, isClosedEmbedding_zeroSection⟩

def intoL (x : A × Half) : A × Band := Prod.map id Band.neg x

def intoR (x : A × Half) : A × Band := Prod.map id Band.pos x

lemma bandPushout : (halfSpan A).IsPushout intoL intoR where
  closed_left := Topology.IsClosedEmbedding.id.prodMap Band.closed_neg
  closed_right := Topology.IsClosedEmbedding.id.prodMap Band.closed_pos
  eq_iff := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    change ((x, Band.neg u) = (y, Band.pos v)) ↔ _
    rw [Prod.mk.injEq, Band.neg_eq_pos_iff]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨_, rfl, rfl⟩
    · rintro ⟨s, e, h⟩; simp only [halfSpan, zeroSection, Prod.mk.injEq] at e h; grind
  onto := by
    rintro ⟨x,u⟩; rcases Band.pos_or_neg u with ⟨y,rfl⟩|⟨y,rfl⟩
    exact Or.inr ⟨(x, y), rfl⟩; exact Or.inl ⟨(x, y), rfl⟩

/-- Collar embedding. Often the boundary `A` compact, always require closedness of the foot. -/
structure Collar (A M : Type*) [TopologicalSpace A] [TopologicalSpace M] where
  map : A × Half → M
  emb : IsOpenEmbedding map
  closed : IsClosed (range (map ∘ zeroSection))

namespace Collar
variable {M : Type*} [TopologicalSpace M]
variable (F : Collar A M)

def boundary (x : A) : M := F.map (x, 0)

theorem isClosedEmbedding_boundary : IsClosedEmbedding F.boundary :=
  ⟨F.emb.isEmbedding.comp isClosedEmbedding_zeroSection.isEmbedding, F.closed⟩

lemma mem_boundary_iff {x : A} {t} : F.map (x, t) ∈ range F.boundary ↔ t = 0 := by
  constructor
  · rintro ⟨y, h⟩; exact (congrArg Prod.snd (F.emb.injective h)).symm
  rintro rfl; exact ⟨x, rfl⟩

def inside : A × OpenUnit → M := F.map ∘ Prod.map id toHalf

lemma inner_emb : IsOpenEmbedding F.inside :=
  F.emb.comp (IsOpenEmbedding.id.prodMap isOpenEmbedding_toHalf)

lemma inside_away (x : A × OpenUnit) : F.inside x ∉ range F.boundary := by
  intro h; exact toHalf_ne_zero x.2 (F.mem_boundary_iff.1 h)

/-! ## Manifolds glued with known collars -/
variable (L : Collar A B) (R : Collar A C)

def span : ClosedSpan A B C :=
  ⟨L.boundary, R.boundary, L.isClosedEmbedding_boundary, R.isClosedEmbedding_boundary⟩

lemma preimage_boundary {x : A × Half} :
    F.map x ∈ range F.boundary → x ∈ range (zeroSection : A → A × Half) :=
  fun ⟨y, h⟩ => ⟨y, F.emb.injective h⟩

lemma halfSpanEmbedding : (halfSpan A).Embedding (L.span R) id L.map R.map :=
  ⟨L.emb.injective, R.emb.injective, fun _ => rfl, fun _ => rfl, fun _ => L.preimage_boundary,
      fun _ => R.preimage_boundary⟩

variable {i : B → X} {j : C → X} (P : (L.span R).IsPushout i j)

def collarBridge : A × Band → X := bandPushout.desc (i ∘ L.map) (j ∘ R.map)

omit [TopologicalSpace X] in
@[simp] lemma collarBridge_neg (x : A × Half) :
    collarBridge L R (i := i) (j := j) (intoL x) = i (L.map x) := bandPushout.desc_left x
include P
lemma collarBridge_pos (x : A × Half) :
    collarBridge L R (i := i) (j := j) (intoR x) = j (R.map x) :=
  bandPushout.desc_right (fun s => P.commutes s) x

lemma tube_open : IsOpenEmbedding (collarBridge L R (i := i) (j := j)) :=
  (halfSpanEmbedding L R).isOpenEmbedding bandPushout P (collarBridge_neg L R)
    (collarBridge_pos L R P) L.emb R.emb

end Collar
end

end OAI.Geometry.Manifold.Gluing
