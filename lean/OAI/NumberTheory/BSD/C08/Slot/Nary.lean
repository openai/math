module

public import OAI.NumberTheory.BSD.C08.Slot.Joint

/-!
# N-ary slot calculus

Under `Slot.Core`:

* `joint_single`: each finite tensor product comes with a canonical
  joint family of slots;
* `ext_single`: to identify slots on a tensor product, identify
  components;
* `Slot.join`: the universal slot out of a finite tensor product
  realizing a given joint family;
* `joint_iff`: existence of such a slot characterizes jointness;
* `Slot.inject`: include a selection of indices.
* `Slot.Joint.sigma`: compose a joint family inside each slot in a
  joint family.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open BSD.Cat

variable {C : Stage} [C.Tensor]
variable {A B : C.Obj} {n : ℕ} {ι κ : Type*}

section Fold

theorem singleFold_zero (X : Fin (n+1) → C.Obj) :
    singleFold X 0 = left (X 0) (Obj.fold fun i => X i.succ) :=
  rfl

theorem singleFold_succ (X : Fin (n+1) → C.Obj) (i : Fin n) :
    singleFold X i.succ =
      (right (X 0) _).comp (singleFold (fun j => X j.succ) i) :=
  rfl

variable [Core C] {X Y : Fin n → C.Obj}

theorem joint_singleFold (X : Fin n → C.Obj) : Joint (singleFold X) := by
  induction n with
  | zero => exact joint_subsingleton _
  | succ n ih =>
    exact joint_fin_cons (ih _) (apart_left_right _ _) (singleFold_zero X) (singleFold_succ X)

set_option backward.isDefEq.respectTransparency false in
theorem ext_singleFold {p q : Slot (Obj.fold X) A}
    (h : ∀ i, p.comp (singleFold X i) = q.comp (singleFold X i)) : p = q := by
  induction n with
  | zero => exact ext_unit p q
  | succ n ih =>
    refine ext_lr (h 0) (ih ?_)
    intro i
    rw [comp_assoc, comp_assoc]
    exact h i.succ

theorem fold_comp_singleFold (p : ∀ i, Slot (X i) (Y i)) (i : Fin n) :
    (fold p).comp (singleFold X i) = (singleFold Y i).comp (p i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact tens_comp_left _ _
    | succ i =>
      change ((p 0).tens (fold (fun j => p j.succ))).comp
        ((right _ _).comp (singleFold (fun j => X j.succ) i)) =
        ((right _ _).comp (singleFold (fun j => Y j.succ) i)).comp (p i.succ)
      rw [tens_comp_right_assoc, ih, comp_assoc]

theorem iso_fold (e : ∀ i, X i ≅ₒ Y i) :
    iso (Obj.Iso.fold e) = fold (fun i => iso (e i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change iso ((e 0).tens (Obj.Iso.fold fun i => e i.succ)) = _
    rw [iso_tens, ih]
    rfl

theorem backed_fold {Z : Fin n → C.Obj} {p : ∀ i, Slot (X i) (Y i)}
    (h : ∀ i, (p i).Backed (Z i)) :
    (fold p).Backed (Obj.fold Z) := by
  induction n with
  | zero => exact backed_id C.unit
  | succ n ih => exact (h 0).tens (ih fun i => h i.succ)

theorem Joint.fold_slot {s : ∀ i, Slot (X i) A} (hs : Joint s) :
    ∃ r : Slot (Obj.fold X) A, Supported s Set.univ r ∧
      ∀ i, r.comp (singleFold X i) = s i := by
  induction n with
  | zero =>
    exact ⟨unit A, Supported.unit.mono (Set.empty_subset _), fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨t, ht, e⟩ := ih (hs.reindex Fin.succ (Fin.succ_injective _))
    have h₁ := supported_singleton s 0
    have h₂ := ht.image Fin.succ (Fin.succ_injective _)
    have d : Disjoint ({0} : Set (Fin (n+1))) (Fin.succ '' Set.univ) := by
      simp
    have a := hs h₁ h₂ d
    refine ⟨_, (h₁.pair h₂ d a).mono (Set.subset_univ _), ?_⟩
    intro i
    induction i using Fin.cases with
    | zero => exact pair_comp_left _ _ _
    | succ i => exact (pair_comp_right_assoc _ _ _ _).trans (e i)

end Fold

variable [Core C]

section Pack
variable {X Y : Fin n → C.Obj}

theorem joint_singlePack (X : Fin n → C.Obj) : Joint (singlePack X) :=
  (joint_singleFold X).post _

theorem ext_singlePack {p q : Slot (Obj.pack X) A}
    (h : ∀ i, p.comp (singlePack X i) = q.comp (singlePack X i)) : p = q := by
  apply comp_iso_injective (Obj.packFoldIso X)
  apply ext_singleFold
  intro i
  rw [comp_assoc, comp_assoc]
  exact h i

theorem pack_comp_singlePack (p : ∀ i, Slot (X i) (Y i)) (i : Fin n) :
    (pack p).comp (singlePack X i) = (singlePack Y i).comp (p i) := by
  simp [pack, singlePack, fold_comp_singleFold]

theorem iso_pack (e : ∀ i, X i ≅ₒ Y i) :
    iso (Obj.Iso.pack e) = pack (fun i => iso (e i)) := by
  change iso ((Obj.packFoldIso X).symm.trans ((Obj.Iso.fold e).trans _)) = _
  simp [iso_fold, pack]

theorem backed_pack {Z : Fin n → C.Obj} {p : ∀ i, Slot (X i) (Y i)}
    (h : ∀ i, (p i).Backed (Z i)) :
    (pack p).Backed (Obj.pack Z) :=
  (((backed_fold h).iso (Obj.packFoldIso Z)).comp_iso _).iso_comp _

theorem Joint.pack_slot {s : ∀ i, Slot (X i) A} (hs : Joint s) :
    ∃ r : Slot (Obj.pack X) A, Supported s Set.univ r ∧
      ∀ i, r.comp (singlePack X i) = s i := by
  obtain ⟨r, hr, e⟩ := hs.fold_slot
  exact ⟨_, hr.pre (iso (Obj.packFoldIso X).symm), by simp [singlePack, e]⟩

end Pack

section Tensor
variable [Finite ι] {X Y Z : ι → C.Obj}

/-- The family of slots of a finite tensor product is joint. -/
theorem joint_single (X : ι → C.Obj) : Joint (single X) := by
  apply Joint.of_reindex (enumFin ι) (enumFin ι).surjective
  simp only [single_enum]
  exact joint_singlePack _

/-- Equality of slots from equality on components. -/
theorem ext_single {p q : Slot (Obj.tensor X) A}
    (h : ∀ i, p.comp (single X i) = q.comp (single X i)) : p = q := by
  apply ext_singlePack
  intro i
  exact single_enum X i ▸ h (enumFin ι i)

@[simp] theorem tensor_comp_single (p : ∀ i, Slot (X i) (Y i)) (i : ι) :
    (tensor p).comp (single X i) = (single Y i).comp (p i) := by
  obtain ⟨i, rfl⟩ := (enumFin ι).surjective i
  rw [single_enum, single_enum]
  exact pack_comp_singlePack _ i

@[simp] theorem tensor_comp_single_assoc
    (p : ∀ i, Slot (X i) (Y i)) (i : ι) (r : Slot A (X i)) :
    (tensor p).comp ((single X i).comp r) = (single Y i).comp ((p i).comp r) := by
  rw [← comp_assoc, tensor_comp_single, comp_assoc]

@[simp] theorem iso_tensor (e : ∀ i, X i ≅ₒ Y i) :
    iso (Obj.Iso.tensor e) = tensor (fun i => iso (e i)) :=
  iso_pack (fun i => e (enumFin ι i))

theorem backed_tensor {p : ∀ i, Slot (X i) (Y i)} (h : ∀ i, (p i).Backed (Z i)) :
    (tensor p).Backed (Obj.tensor Z) :=
  backed_pack (fun i => h (enumFin ι i))

@[simp] theorem tensor_id (X : ι → C.Obj) :
    tensor (fun i => id (X i)) = id (Obj.tensor X) := by
  apply ext_single
  simp

theorem tensor_comp (p : ∀ i, Slot (Y i) (Z i)) (q : ∀ i, Slot (X i) (Y i)) :
    tensor (fun i => (p i).comp (q i)) = (tensor p).comp (tensor q) := by
  apply ext_single
  simp

variable {s : ∀ i, Slot (X i) A}

theorem Joint.tensor_slot (hs : Joint s) :
    ∃ r : Slot (Obj.tensor X) A, Supported s Set.univ r ∧
      ∀ i, r.comp (single X i) = s i := by
  obtain ⟨r, hr, e⟩ := (hs.reindex (enumFin ι) (enumFin ι).injective).pack_slot
  refine ⟨r, (hr.image (enumFin ι) (enumFin ι).injective).mono (Set.subset_univ _), ?_⟩
  intro i
  obtain ⟨i, rfl⟩ := (enumFin ι).surjective i
  rw [single_enum]
  exact e i

/-- Combine a finite joint family of slots. -/
def join (s : ∀ i, Slot (X i) A) (hs : Joint s) : Slot (Obj.tensor X) A :=
  hs.tensor_slot.choose

theorem Joint.supported_join (hs : Joint s) : Supported s Set.univ (join s hs) :=
  hs.tensor_slot.choose_spec.1

@[simp] theorem join_comp_single (s : ∀ i, Slot (X i) A) (hs : Joint s) (i : ι) :
    (join s hs).comp (single X i) = s i :=
  hs.tensor_slot.choose_spec.2 i

@[simp] theorem join_comp_single_assoc (s : ∀ i, Slot (X i) A) (hs : Joint s)
    (i : ι) (r : Slot B (X i)) :
    (join s hs).comp ((single X i).comp r) = (s i).comp r := by
  rw [← comp_assoc, join_comp_single]

/-- Characterization of finite joint families. -/
theorem joint_iff :
    Joint s ↔ ∃ r : Slot (Obj.tensor X) A, ∀ i, r.comp (single X i) = s i := by
  constructor
  · exact fun hs => ⟨join s hs, join_comp_single s hs⟩
  · rintro ⟨r, e⟩
    simpa only [e] using (joint_single X).post r

@[simp] theorem join_single (X : ι → C.Obj) :
    join (single X) (joint_single X) = id (Obj.tensor X) := by
  apply ext_single
  simp

theorem comp_join (f : Slot A B) (s : ∀ i, Slot (X i) A) (hs : Joint s) :
    f.comp (join s hs) = join (fun i => f.comp (s i)) (hs.post f) := by
  apply ext_single
  simp

theorem join_comp_tensor (s : ∀ i, Slot (X i) A) (hs : Joint s)
    (f : ∀ i, Slot (Y i) (X i)) :
    (join s hs).comp (tensor f) = join (fun i => (s i).comp (f i)) (hs.pre f) := by
  apply ext_single
  simp

theorem supported_join {Z : κ → C.Obj} {t : ∀ i, Slot (Z i) A}
    (d : ι → Set κ) (hd : Pairwise fun i j => Disjoint (d i) (d j))
    (h : ∀ i, Supported t (d i) (s i)) (hs : Joint s) :
    Supported t (⋃ i, d i) (join s hs) := by
  simpa using hs.supported_join.subst d hd (fun i _ => h i)

/-- Lift supported slots through the universal tensor slot. -/
theorem Supported.lift_join {U : Set ι} {p : Slot B A}
    (hp : Supported s U p) (hs : Joint s) :
    ∃ q, Supported (single X) U q ∧ (Slot.join s hs).comp q = p :=
  (joint_single X).lift _ (by simpa)

theorem Supported.subslot_join {U : Set ι} {p : Slot B A}
    (hp : Supported s U p) (hs : Joint s) :
    p.Subslot (Slot.join s hs) := by
  obtain ⟨q, _, h⟩ := hp.lift_join hs
  exact ⟨q, h⟩

end Tensor

section Selection
variable {X : ι → C.Obj} {s : ∀ i, Slot (X i) A} [Finite κ]

/-- Join a finite selection of a joint family. -/
def select (s : ∀ i, Slot (X i) A) (hs : Joint s) (e : κ ↪ ι) :
    Slot (Obj.tensor fun i => X (e i)) A :=
  join _ (hs.reindex e e.injective)

@[simp] theorem select_comp_single (s : ∀ i, Slot (X i) A) (hs : Joint s)
    (e : κ ↪ ι) (i : κ) :
    (select s hs e).comp (single _ i) = s (e i) :=
  join_comp_single _ _ _

@[simp] theorem select_comp_single_assoc (s : ∀ i, Slot (X i) A) (hs : Joint s)
    (e : κ ↪ ι) (i : κ) (r : Slot B (X (e i))) :
    (select s hs e).comp ((single _ i).comp r) = (s (e i)).comp r :=
  join_comp_single_assoc _ _ _ _

theorem Joint.supported_select (hs : Joint s) (e : κ ↪ ι) :
    Supported s (Set.range e) (select s hs e) := by
  simpa only [Set.image_univ, select] using
    (hs.reindex e e.injective).supported_join.image e e.injective

theorem supported_iff_subslot (hs : Joint s) (e : κ ↪ ι) (p : Slot B A) :
    Supported s (Set.range e) p ↔ p.Subslot (select s hs e) := by
  constructor
  · exact fun hp => (hp.reindex e .rfl).subslot_join (hs.reindex e e.injective)
  · rintro ⟨q, rfl⟩
    exact (hs.supported_select e).pre q

theorem supported_iff_subslot_restrict (hs : Joint s) (U : Set ι) [Finite U] (p : Slot B A) :
    Supported s U p ↔ p.Subslot (join _ (hs.restrict U)) := by
  let e : U ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have h : Set.range e = U := Subtype.range_coe
  simpa only [h] using! supported_iff_subslot hs e p

variable [Finite ι]

/-- Include a selection of indices as a slot. -/
def inject (X : ι → C.Obj) (e : κ ↪ ι) :
    Slot (Obj.tensor fun i => X (e i)) (Obj.tensor X) :=
  select (single X) (joint_single X) e

@[simp] theorem inject_comp_single (X : ι → C.Obj) (e : κ ↪ ι) (i : κ) :
    (inject X e).comp (single _ i) = single X (e i) :=
  select_comp_single _ _ _ _

@[simp] theorem inject_comp_single_assoc (X : ι → C.Obj) (e : κ ↪ ι) (i : κ)
    (r : Slot B (X (e i))) :
    (inject X e).comp ((single _ i).comp r) = (single X (e i)).comp r :=
  select_comp_single_assoc _ _ _ _ _

@[simp] theorem inject_refl (X : ι → C.Obj) :
    inject X (.refl _) = id (Obj.tensor X) := by
  apply ext_single
  intro i
  rw [inject_comp_single]
  exact (id_comp _).symm

theorem inject_trans {δ : Type*} [Finite δ] (X : ι → C.Obj) (e : δ ↪ κ) (f : κ ↪ ι) :
    inject X (e.trans f) = (inject X f).comp (inject (fun i => X (f i)) e) := by
  apply ext_single
  intro i
  rw [inject_comp_single]
  change single X (f (e i)) = ((inject X f).comp (inject (fun i => X (f i)) e)).comp
    (single (fun i => X (f (e i))) i)
  simp

theorem join_comp_inject (s : ∀ i, Slot (X i) A) (hs : Joint s) (e : κ ↪ ι) :
    (join s hs).comp (inject X e) = select s hs e := by
  apply ext_single
  simp

end Selection

section Sigma

private theorem joint_sigma_singleFold
    {X : Fin n → C.Obj}
    {K : Fin n → Type*} {Y : ∀ i, K i → C.Obj}
    {t : ∀ i j, Slot (Y i j) (X i)} (ht : ∀ i, Joint (t i)) :
    Joint (fun ij : Sigma K => (singleFold X ij.1).comp (t ij.1 ij.2)) := by
  induction n with
  | zero => exact joint_subsingleton _
  | succ n ih =>
    let f : K 0 ⊕ Sigma (fun i : Fin n => K i.succ) → Sigma K :=
      Sum.elim (fun j => ⟨0, j⟩) (fun ij => ⟨ij.1.succ, ij.2⟩)
    apply Joint.of_reindex f
    · rintro ⟨i, j⟩
      induction i using Fin.cases with
      | zero => exact ⟨.inl j, rfl⟩
      | succ i => exact ⟨.inr ⟨i,j⟩, rfl⟩
    have h := (ht 0).sum_tens (ih (fun i => ht i.succ))
    refine h.of_supported_singleton _ Function.injective_id ?_
    rintro (j | ⟨i,j⟩)
    · exact supported_singleton _ (Sum.inl j)
    · change Supported _ {_} (((right _ _).comp
        (singleFold (fun i => X i.succ) i)).comp (t i.succ j))
      rw [comp_assoc]
      exact supported_singleton _ (Sum.inr (⟨i,j⟩ : Sigma (fun i : Fin n => K i.succ)))

private theorem joint_sigma_fin
    {X : Fin n → C.Obj}
    {K : Fin n → Type*} {Y : ∀ i, K i → C.Obj}
    {s : ∀ i, Slot (X i) A} (hs : Joint s)
    {t : ∀ i j, Slot (Y i j) (X i)} (ht : ∀ i, Joint (t i)) :
    Joint (fun ij : Sigma K => (s ij.1).comp (t ij.1 ij.2)) := by
  obtain ⟨r, _, e⟩ := hs.fold_slot
  simpa only [← comp_assoc, e] using (joint_sigma_singleFold ht).post r

omit [Core C] in
/-- If a joint reindexing covers a subset, the restriction is joint. -/
theorem joint_restrict_of_reindex
    {X : ι → C.Obj} {s : ∀ i, Slot (X i) A}
    (f : κ → ι) (h : Joint (fun i => s (f i)))
    {U : Set ι} (hU : U ⊆ Set.range f) : Joint (fun i : U => s i) := by
  intro V W P Q p q hp hq hd
  have hf : ∀ T : Set U, Subtype.val '' T ⊆ Set.range f := by
    rintro _ _ ⟨i, _, rfl⟩
    exact hU i.property
  exact h ((hp.image _ Subtype.val_injective).reindex f (hf _))
    ((hq.image _ Subtype.val_injective).reindex f (hf _))
    ((Set.disjoint_image_of_injective Subtype.val_injective hd).preimage f)

/-- Compose joint families, substituting the second families inside
the slots of the first. -/
theorem Joint.sigma
    {X : ι → C.Obj} {K : ι → Type*} {Y : ∀ i, K i → C.Obj}
    {s : ∀ i, Slot (X i) A} (hs : Joint s)
    {t : ∀ i j, Slot (Y i j) (X i)} (ht : ∀ i, Joint (t i)) :
    Joint (fun ij : Sigma K => (s ij.1).comp (t ij.1 ij.2)) := by
  classical
  apply joint_of_finset
  intro I
  obtain ⟨n, f, hf, hcov⟩ :
      ∃ (n : ℕ) (f : Fin n → ι), Function.Injective f ∧ ∀ ij ∈ I, ij.1 ∈ Set.range f := by
    let J := I.image Sigma.fst
    refine ⟨_, Subtype.val ∘ enumFin J,
      Subtype.val_injective.comp (enumFin J).injective, fun ij hij => ?_⟩
    have hi : ij.1 ∈ J := Finset.mem_image_of_mem _ hij
    obtain ⟨k, hk⟩ := (enumFin J).surjective ⟨ij.1, hi⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  let g : Sigma (fun i => K (f i)) → Sigma K := fun ij => ⟨f ij.1, ij.2⟩
  have hj := joint_sigma_fin (hs.reindex f hf) (fun i => ht (f i))
  refine joint_restrict_of_reindex
    (s := fun ij : Sigma K => (s ij.1).comp (t ij.1 ij.2)) (U := I) g
    hj ?_
  rintro ⟨i,j⟩ hij
  have h : i ∈ Set.range f := hcov _ hij
  obtain ⟨k, rfl⟩ := h
  exact ⟨⟨k,j⟩, rfl⟩

theorem Joint.prod
    {X : ι → C.Obj} {Y : ι → κ → C.Obj}
    {s : ∀ i, Slot (X i) A} (hs : Joint s)
    {t : ∀ i j, Slot (Y i j) (X i)} (ht : ∀ i, Joint (t i)) :
    Joint (fun ij : ι × κ => (s ij.1).comp (t ij.1 ij.2)) := by
  let e := Equiv.sigmaEquivProd ι κ
  have h := (hs.sigma ht).reindex e.symm e.symm.injective
  exact h

end Sigma

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
