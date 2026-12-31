module

public import OAI.NumberTheory.Langlands.AG.Rep
public import OAI.NumberTheory.Langlands.AG.Cohomology
public import OAI.NumberTheory.Langlands.AG.Op.Post
public import OAI.NumberTheory.Langlands.SpacePullback
public import OAI.NumberTheory.Langlands.AG.Pullback

/-! # Cross product of supported Chow operations -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.SupMul

open Space locus

variable {k : Type} [Field k] {X Y : Space k}
variable {s s' t t' u v : Set X.Pt}

/-- Locus of intersection as pullback. -/
lemma interPB (hu : u = s ∩ t) :
    IsPullback (sub (hu ▸ Set.inter_subset_right)) (sub (hu ▸ Set.inter_subset_left))
      (incl t) (incl s) := by
  subst u
  refine isPullback_of_app (by rfl)
    (fun _ _ _ a _ ↦ by have h := congrArg Subtype.val a; exact Subtype.ext h) ?_
  rintro A ⟨x, hx⟩ ⟨y, hy⟩ (h : x=y)
  subst y
  exact ⟨⟨x, fun p ↦ ⟨hy p, hx p⟩⟩, rfl, rfl⟩

variable [ChowBM k] [Biv (Space k)]

/-- Extend support. -/
abbrev wide (h : s ⊆ t) : Op (incl s) →ₗ[ℚ] Op (incl t) :=
  Op.postₗ (sub h) (sub_incl h)

/-- Forget support. -/
abbrev erase : Op (incl s) →ₗ[ℚ] A X :=
  Op.postₗ (incl s) (Category.comp_id _)

/-- Supported product, exact support passed by equality. -/
def pair (h : u = s ∩ t) : Op (incl s) →ₗ[ℚ] Op (incl t) →ₗ[ℚ] Op (incl u) :=
  ((Op.thenAsₗ (sub_incl _)).flip.comp (Op.baseₗ (interPB h))).flip

/-- Supported product. -/
def cross (h : s ∩ t ⊆ u) : Op (incl s) →ₗ[ℚ] Op (incl t) →ₗ[ℚ] Op (incl u) :=
  (pair rfl).compr₂ (wide h)

variable [CycleAPI k]

lemma wide_id (hs : IsClosed s) (α : Op (incl s)) : wide (s := s) subset_rfl α = α :=
  α.post_id (proper hs).rep

lemma wide_wide (hs : IsClosed s) (ht : IsClosed t) (hu : IsClosed u)
    (h : s ⊆ t) (g : t ⊆ u) (α : Op (incl s)) :
    wide g (wide h α) = wide (h.trans g) α :=
  α.post_post (proper_sub hs h) (proper_sub ht g) (proper hu).rep _ _ rfl

lemma erase_wide (hs : IsClosed s) (ht : IsClosed t)
    (h : s ⊆ t) (α : Op (incl s)) :
    erase (wide h α) = erase α :=
  α.post_post (proper_sub hs h) (proper ht) (.id _) _ _ rfl

lemma pair_comm (hs : IsClosed s) (ht : IsClosed t) (h : u = s ∩ t)
    (α : Op (incl s)) (β : Op (incl t)) :
    pair h α β = pair (h.trans (Set.inter_comm ..)) β α :=
  Op.interchange β α (proper ht).rep (proper hs).rep (interPB h) _ _

omit [CycleAPI k] in
lemma cross_pair (e : v = s ∩ t) (h : s ∩ t ⊆ u) (α : Op (incl s)) (β : Op (incl t)) :
    cross h α β = wide (e ▸ h) (pair e α β) := by
  subst v
  rfl

lemma cross_comm (hs : IsClosed s) (ht : IsClosed t) (h : s ∩ t ⊆ u)
    (α : Op (incl s)) (β : Op (incl t)) :
    cross h α β = cross ((Set.inter_comm t s).symm ▸ h) β α := by
  rw [cross_pair rfl, pair_comm hs ht, cross_pair (Set.inter_comm s t)]

omit [CycleAPI k] in
lemma wide_pair (e : u = s ∩ t) (h : u ⊆ v)
    (α : Op (incl s)) (β : Op (incl t)) :
    wide h (pair e α β) = cross (e ▸ h) α β :=
  (cross_pair e _ _ _).symm

lemma wide_cross (hs : IsClosed s) (ht : IsClosed t) (hu : IsClosed u) (hv : IsClosed v)
    (h : s ∩ t ⊆ u) (g : u ⊆ v) (α : Op (incl s)) (β : Op (incl t)) :
    wide g (cross h α β) = cross (h.trans g) α β :=
  wide_wide (hs.inter ht) hu hv h g (pair rfl α β)

lemma cross_wide_left (hs : IsClosed s) (hs' : IsClosed s') (ht : IsClosed t) (hu : IsClosed u)
    (g : s ⊆ s') (h : s' ∩ t ⊆ u) (α : Op (incl s)) (β : Op (incl t)) :
    cross h (wide g α) β = cross ((Set.inter_subset_inter_left t g).trans h) α β := by
  let sq := interPB (s := s') (t := t) rfl
  have i : s ∩ t ⊆ s' ∩ t := Set.inter_subset_inter_left t g
  have sq' : IsPullback (sub i) (sub Set.inter_subset_left)
      (sub Set.inter_subset_left) (sub g) :=
    .of_right (interPB rfl) rfl sq
  have e := α.post_thenAs (β.base sq) (proper_sub hs g) (proper hs').rep
    ((proper ht).rep.base sq) sq' (sub_incl g) (sub_incl _) (sub_incl _) (sub_incl i)
  rw [Op.base_base] at e
  change pair rfl (wide g α) β = wide i (pair rfl α β) at e
  rw [cross_pair rfl, e, wide_wide (hs.inter ht) (hs'.inter ht) hu, wide_pair]

lemma cross_wide_right (hs : IsClosed s) (ht : IsClosed t) (ht' : IsClosed t') (hu : IsClosed u)
    (g : t ⊆ t') (h : s ∩ t' ⊆ u) (α : Op (incl s)) (β : Op (incl t)) :
    cross h α (wide g β) = cross ((Set.inter_subset_inter_right s g).trans h) α β := by
  rw [cross_comm hs ht', cross_wide_left ht ht' hs hu, cross_comm ht hs]

omit [CycleAPI k] in
/-- Action of cohomology. -/
abbrev act : A X →ₗ[ℚ] Op (incl s) →ₗ[ℚ] Op (incl s) :=
  Op.thenAsₗ (Category.comp_id _)

lemma act_erase (hs : IsClosed s) (ht : IsClosed t)
    (α : Op (incl s)) (β : Op (incl t)) :
    act (erase α) β = cross Set.inter_subset_right α β :=
  α.post_thenAs β (proper hs) (.id _) (proper ht).rep (interPB rfl)
    (Category.comp_id _) (Category.comp_id _) (sub_incl _) (sub_incl _)

lemma wide_act (hs : IsClosed s) (ht : IsClosed t)
    (h : s ⊆ t) (c : A X) (α : Op (incl s)) :
    wide h (act c α) = act c (wide h α) :=
  (Op.thenAs_post c α (.id _) (proper_sub hs h) (proper ht).rep _ _ _ _).symm

lemma cross_right (hs : IsClosed s) (ht : IsClosed t) (hu : IsClosed u)
    (g : t ⊆ u) (α : Op (incl s)) (β : Op (incl t)) :
    cross (Set.inter_subset_right.trans g) α β = act (erase α) (wide g β) := by
  rw [act_erase hs hu, cross_wide_right hs ht hu hu]

lemma cross_left (hs : IsClosed s) (ht : IsClosed t) (hu : IsClosed u)
    (g : s ⊆ u) (α : Op (incl s)) (β : Op (incl t)) :
    cross (Set.inter_subset_left.trans g) α β = act (erase β) (wide g α) := by
  rw [cross_comm hs ht, cross_right ht hs hu g]

lemma erase_act (hs : IsClosed s) (c : A X) (α : Op (incl s)) :
    erase (act c α) = erase α * c :=
  (Op.thenAs_post c α (.id _) (proper hs) (.id _) _ _ _ _).symm

lemma erase_pair (hs : IsClosed s) (ht : IsClosed t) (h : u = s ∩ t)
    (α : Op (incl s)) (β : Op (incl t)) :
    erase (pair h α β) = erase β * erase α := by
  subst u
  rw [← erase_act ht, act_erase hs ht, cross_pair rfl, erase_wide (hs.inter ht) ht]

lemma act_one (hs : IsClosed s) (α : Op (incl s)) : act 1 α = α :=
  Op.unit_thenAs α (proper hs).rep

omit [ChowBM k] [Biv (Space k)] [CycleAPI k] in
lemma pbEq (f : Y ⟶ X) {z : Set Y.Pt} (e : ptMap f ⁻¹' s = z) :
    IsPullback (locus.map f (show Set.MapsTo (ptMap f) z s from e.ge))
      (incl z) (incl s) f := by
  subst z
  exact (pb f s).flip

lemma base_pair (f : Y ⟶ X) (hs : IsClosed s) (ht : IsClosed t)
    {a b c : Set Y.Pt} (h : u = s ∩ t) (g : c = a ∩ b)
    (ea : ptMap f ⁻¹' s = a) (eb : ptMap f ⁻¹' t = b) (ec : ptMap f ⁻¹' u = c)
    (α : Op (incl s)) (β : Op (incl t)) :
    (pair h α β).base (pbEq f ec) =
      pair g (α.base (pbEq f ea)) (β.base (pbEq f eb)) := by
  have sq : IsPullback (locus.map f ec.ge) (sub (g ▸ Set.inter_subset_left))
      (sub (h ▸ Set.inter_subset_left)) (locus.map f ea.ge) :=
    .of_bot (by exact pbEq f ec) rfl (pbEq f ea)
  have e := α.thenAs_base (β.base (interPB h)) (e := sub_incl _) (proper hs).rep
    ((proper ht).rep.base (interPB h)) (pbEq f ea) sq (sub_incl _) (pbEq f ec)
  have d : (β.base (interPB h)).base sq = (β.base (pbEq f eb)).base (interPB g) := by
    rw [Op.base_base, Op.base_base]
    rfl
  erw [d] at e
  exact e

abbrev univLift (X : Space k) : X ⟶ locus (X := X) Set.univ := lift (𝟙 X) (fun _ ↦ trivial)

/-- Unit with full support. -/
def unit (X : Space k) : Op (incl (X := X) Set.univ) :=
  (Op.unit X).post (univLift X) rfl

omit [CycleAPI k] in
lemma proper_univLift (X : Space k) : BProper (univLift X) :=
  .of_comp_mono (g := incl _) (.id _)

lemma erase_unit (X : Space k) : erase (unit X) = 1 :=
  ((Op.unit X).post_post (proper_univLift X) (proper isClosed_univ) (.id _) _ _ rfl).trans
    ((Op.unit X).post_id (.id _))

lemma base_unit (f : Y ⟶ X) :
    (unit X).base (pbEq f rfl) = unit Y := by
  have sq : IsPullback f (univLift Y) (univLift X) (preMap f Set.univ) :=
    .of_bot (.id_vert f) rfl (pbEq f rfl)
  have e := (Op.unit X).post_base (e := rfl) (proper_univLift X) (proper isClosed_univ).rep
    (pbEq f rfl) sq rfl (IsPullback.id_vert f)
  erw [Op.unit_base] at e
  exact e

end OAI.NumberTheory.Langlands.AG.SupMul
