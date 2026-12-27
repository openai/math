module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic

@[expose] public noncomputable section

/-!
# Singular cochains with supports

`Co` is already modulo locally zero, hence has literal closed supports.
We express support conditions via filters:

* `KCo F M`: cochains whose germs vanish eventually in F.
* `CoIn S M`: cochains supported in S (use complement as filter).
* `CoCompact X M`: compactly supported cochains (use cocompact filter).

Thus `BettiIn S M`, `CompactBetti X M`.

Functoriality: kι, kCoeff, kIncl, kPull. kFull for compact spaces.
Always use `.H` for cohomology.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open Function Set Topology Filter

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {R R' : Type} [CommRing R] [CommRing R']
  {f : X → Y} {g : Y → Z}

/-! ## Closed supports -/

/-- Closed support of a cochain. -/
def supp (a : Co X M) : Set X := {x | ¬ zeroNear x a}

@[simp] theorem notMem_supp {a : Co X M} {x : X} :
    x ∉ supp a ↔ zeroNear x a := not_not

theorem isClosed_supp (a : Co X M) : IsClosed (supp a) :=
  (isOpen_zeroNear a).isClosed_compl

@[simp] theorem supp_eq_empty {a : Co X M} : supp a = ∅ ↔ a = 0 := by
  rw [eq_empty_iff_forall_notMem]
  simp [forall_zeroNear]

@[simp] theorem supp_zero : supp (0 : Co X M) = ∅ := supp_eq_empty.mpr rfl

theorem supp_subset_iff {a : Co X M} {s : Set X} :
    supp a ⊆ s ↔ ∀ x, x ∉ s → zeroNear x a := by
  rw [← compl_subset_compl]
  simp only [subset_def, mem_compl_iff, notMem_supp]

theorem supp_add (a b : Co X M) : supp (a+b) ⊆ supp a ∪ supp b := by
  simp only [supp_subset_iff, mem_union, not_or, notMem_supp]
  exact fun _ h => h.1.add h.2

@[simp] theorem supp_neg (a : Co X M) : supp (-a) = supp a := by
  ext x
  exact not_congr ⟨fun h => neg_neg a ▸ h.neg, zeroNear.neg⟩

theorem supp_sub (a b : Co X M) : supp (a-b) ⊆ supp a ∪ supp b := by
  simpa [sub_eq_add_neg] using supp_add a (-b)

theorem supp_d (a : Co X M) : supp ((Co X M).d a) ⊆ supp a :=
  fun _ h ha => h ha.d

theorem supp_part (a : Co X M) (i) : supp ((Co X M).part i a) ⊆ supp a :=
  fun _ h ha => h (ha.part i)

theorem supp_coeff (u : M →+ N) (a : Co X M) : supp (coeff X u a) ⊆ supp a :=
  fun _ h ha => h (ha.coeff u)

theorem supp_smul [Module R M] (r : R) (a : Co X M) : supp (r • a) ⊆ supp a :=
  fun _ h ha => h (ha.smul r)

theorem supp_pull (hf : Continuous f) (a : Co Y M) :
    supp (pull hf M a) ⊆ f ⁻¹' supp a :=
  fun _ h ha => h (ha.pull hf)

theorem supp_pull_eq (hf : IsOpenEmbedding f) (a : Co Y M) :
    supp (pull hf.continuous M a) = f ⁻¹' supp a :=
  Set.ext fun _ => not_congr (zeroNear_pull hf)

theorem pull_zero_of_support (hf : Continuous f) {a : Co Y M}
    (h : ∀ x, f x ∉ supp a) : pull hf M a = 0 :=
  forall_zeroNear.mp fun x => (notMem_supp.mp (h x)).pull hf

/-- Restricting to open f detects cochains supported in its range. -/
theorem pull_ext_supp (hf : IsOpenEmbedding f) {a b : Co Y M}
    (ha : supp a ⊆ range f) (hb : supp b ⊆ range f)
    (he : pull hf.continuous M a = pull hf.continuous M b) : a = b := by
  have hs : supp (a-b) ⊆ range f := (supp_sub ..).trans (union_subset ha hb)
  refine sub_eq_zero.mp (forall_zeroNear.mp (fun y => ?_))
  by_cases hy : y ∈ range f
  · obtain ⟨x,rfl⟩ := hy
    exact (pull_eq_zero hf).mp (by rw [map_sub, he, sub_self]) x
  · exact supp_subset_iff.mp hs _ hy

/-! ## Support conditions -/

/-- The filter outside s, for encoding supports inside s. -/
def outside (s : Set X) : Filter X := 𝓟 sᶜ

variable {s s' : Set X} {t : Set Y} {F F' : Filter X} {G : Filter Y}

section
omit [TopologicalSpace X] [TopologicalSpace Y]

theorem le_outside : F ≤ outside s ↔ sᶜ ∈ F := le_principal_iff

theorem outside_le_outside : outside s' ≤ outside s ↔ s ⊆ s' :=
  principal_mono.trans compl_subset_compl

theorem tendsto_outside : Tendsto f (outside s) (outside t) ↔ f ⁻¹' t ⊆ s :=
  tendsto_principal_principal.trans ((Iff.rfl : _ ↔ sᶜ ⊆ (f ⁻¹' t)ᶜ).trans compl_subset_compl)

theorem outside_inter : outside (s ∩ s') = outside s ⊔ outside s' := by
  rw [outside, compl_inter, ← sup_principal]; rfl

end

theorem compact_le_outside (h : IsCompact s) : cocompact X ≤ outside s :=
  le_outside.mpr h.compl_mem_cocompact

/-- Cochains with zero germs eventually in F. -/
def KSub (F : Filter X) (M : Type) [AddCommGroup M] : (Co X M).Sub where
  carrier := {a | ∀ᶠ x in F, zeroNear x a}
  zero_mem' := .of_forall fun _ => .zero
  add_mem' := fun ha hb => (Eventually.and ha hb).mono fun _ h => h.1.add h.2
  neg_mem' := fun ha => Eventually.mono ha fun _ h => h.neg
  d_mem' _ ha := Eventually.mono ha fun _ h => h.d
  part_mem' _ ha i := Eventually.mono ha fun _ h => h.part i

theorem mem_KSub {a : Co X M} : a ∈ KSub F M ↔ ∀ᶠ x in F, zeroNear x a := Iff.rfl

theorem mem_KSub_iff {a : Co X M} : a ∈ KSub F M ↔ F ≤ outside (supp a) := by
  rw [mem_KSub, le_outside]
  exact eventually_congr (.of_forall fun _ => notMem_supp.symm)

instance [Module R M] : (KSub F M).Linear R :=
  ⟨fun r _ ha => Eventually.mono ha fun _ h => h.smul r⟩

abbrev KCo (F : Filter X) (M : Type) [AddCommGroup M] := (KSub F M).dg

abbrev CoIn (s : Set X) (M : Type) [AddCommGroup M] := KCo (outside s) M
abbrev BettiIn (s : Set X) (M : Type) [AddCommGroup M] := (CoIn s M).H

variable (X M) in
abbrev CoCompact := KCo (cocompact X) M
variable (X M) in
abbrev CompactBetti := (CoCompact X M).H

theorem mem_KSub_in {a : Co X M} :
    a ∈ KSub (outside s) M ↔ supp a ⊆ s :=
  mem_KSub_iff.trans outside_le_outside

theorem mem_KSub_compact {a : Co X M} :
    a ∈ KSub (cocompact X) M ↔ IsCompact (supp a) := by
  rw [mem_KSub_iff]
  refine ⟨fun h => ?_, compact_le_outside⟩
  obtain ⟨t,ht,hsub⟩ := mem_cocompact.mp (le_outside.mp h)
  exact ht.of_isClosed_subset (isClosed_supp _) (compl_subset_compl.mp hsub)

theorem kEventually (a : KCo F M) : ∀ᶠ x in F, zeroNear x (a : Co X M) := a.property

theorem supp_in (a : CoIn s M) : supp (a : Co X M) ⊆ s := mem_KSub_in.mp a.property

theorem supp_compact (a : CoCompact X M) : IsCompact (supp (a : Co X M)) :=
  mem_KSub_compact.mp a.property

theorem KCo_GE (F : Filter X) (M : Type) [AddCommGroup M] :
    (KCo F M).GE 0 :=
  (KSub F M).ge (Co_GE ..)

variable (M) in
theorem KSub_mono (h : F' ≤ F) : KSub F M ≤ KSub F' M :=
  fun _ ha => h ha

theorem KSub_sup (F F' : Filter X) (M : Type) [AddCommGroup M] :
    KSub (F ⊔ F') M = KSub F M ⊓ KSub F' M :=
  DG.Sub.ext fun _ => eventually_sup

theorem KSub_bot (X M : Type) [TopologicalSpace X] [AddCommGroup M] :
    KSub (⊥ : Filter X) M = ⊤ :=
  top_unique fun _ _ => mem_KSub.mpr eventually_bot

theorem KSub_top (X M : Type) [TopologicalSpace X] [AddCommGroup M] :
    KSub (⊤ : Filter X) M = ⊥ :=
  DG.Sub.ext fun _ => eventually_top.trans forall_zeroNear

/-! ## Functoriality -/

abbrev kι (F : Filter X) (M : Type) [AddCommGroup M] := (KSub F M).ι

theorem kι_linear (F : Filter X) (M R : Type) [AddCommGroup M] [CommRing R]
    [Module R M] : (kι F M).Linear R :=
  DG.Sub.ι_linear _ R

/-- Weaken support condition. -/
def kIncl (h : F' ≤ F) (M : Type) [AddCommGroup M] :
    (KCo F M).Hom (KCo F' M) :=
  DG.Sub.inclusion (KSub_mono M h)

abbrev kSubset (h : s ⊆ s') (M : Type) [AddCommGroup M] :=
  kIncl (outside_le_outside.mpr h) M

abbrev kCompact (h : IsCompact s) (M : Type) [AddCommGroup M] :=
  kIncl (compact_le_outside h) M

@[simp] theorem coe_kIncl (h : F' ≤ F) (a : KCo F M) :
    (kIncl h M a : Co X M) = a := rfl

theorem kIncl_linear (h : F' ≤ F) (M R : Type) [AddCommGroup M] [CommRing R]
    [Module R M] : (kIncl h M).Linear R :=
  DG.Sub.inclusion_linear R _

theorem kIncl_injective (h : F' ≤ F) (M : Type) [AddCommGroup M] :
    Injective (kIncl h M) :=
  DG.Sub.injective_inclusion _

@[simp] theorem kIncl_refl (F : Filter X) (M : Type) [AddCommGroup M] :
    kIncl (le_refl F) M = (KCo F M).id := rfl

@[simp] theorem kIncl_kIncl_H {F'' : Filter X} (h : F'' ≤ F') (h' : F' ≤ F)
    (a : (KCo F M).H) :
    (kIncl h M).H ((kIncl h' M).H a) = (kIncl (h.trans h') M).H a := by
  induction a using DG.H_induction
  simp; rfl

@[simp] theorem kι_kIncl_H (h : F' ≤ F) (a : (KCo F M).H) :
    (kι F' M).H ((kIncl h M).H a) = (kι F M).H a := by
  induction a using DG.H_induction
  simp

theorem kIncl_QI (h : F' ≤ F) (h' : F ≤ F') (M : Type) [AddCommGroup M] :
    (kIncl h M).QI := by
  obtain rfl := le_antisymm h h'
  simp

/-- Coefficient change with supports. -/
def kCoeff (F : Filter X) (u : M →+ N) :
    (KCo F M).Hom (KCo F N) :=
  (coeff X u).restrict _ _ (fun _ ha =>
    mem_KSub.mpr ((mem_KSub.mp ha).mono fun _ h => h.coeff u))

@[simp] theorem coe_kCoeff (u : M →+ N) (a : KCo F M) :
    (kCoeff F u a : Co X N) = coeff X u a := rfl

theorem kCoeff_semilinear [Module R M] [Module R' N]
    (F : Filter X) (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (kCoeff F u).Semilinear σ :=
  (coeff_semilinear X u σ h).restrict _ _ _

theorem kCoeff_linear (F : Filter X) (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (kCoeff F u).Linear R :=
  kCoeff_semilinear F u _ h

@[simp] theorem kCoeff_id (F : Filter X) (M : Type) [AddCommGroup M] :
    kCoeff F (.id M) = (KCo F M).id := by ext; simp

@[simp] theorem kCoeff_zero (F : Filter X) :
    kCoeff F (0 : M →+ N) = 0 := by ext; simp

theorem kCoeff_add (F : Filter X) (u v : M →+ N) :
    kCoeff F (u+v) = kCoeff F u + kCoeff F v := by ext; simp [coeff_add]

theorem kCoeff_scale [Module R M] (r : R) (a : KCo F M) :
    kCoeff F (.smul r) a = r • a :=
  Subtype.ext (coeff_scale ..)

theorem kCoeff_scale_H [Module R M] (r : R) (a : (KCo F M).H) :
    (kCoeff F (.smul r)).H a = r • a := by
  induction a using DG.H_induction
  rw [DG.Hom.H_cl, ← DG.cl_smul]
  exact DG.cl_congr (kCoeff_scale ..)

theorem kCoeff_kCoeff (u : N →+ L) (v : M →+ N) (a : KCo F M) :
    kCoeff F u (kCoeff F v a) = kCoeff F (u.comp v) a :=
  Subtype.ext (coeff_coeff ..)

theorem kCoeff_kCoeff_H (u : N →+ L) (v : M →+ N) (a : (KCo F M).H) :
    (kCoeff F u).H ((kCoeff F v).H a) = (kCoeff F (u.comp v)).H a := by
  induction a using DG.H_induction
  simp [kCoeff_kCoeff]

theorem kι_kCoeff_H (u : M →+ N) (a : (KCo F M).H) :
    (kι F N).H ((kCoeff F u).H a) = bCoeff X u ((kι F M).H a) := by
  apply DG.Hom.H_comm; intro; rfl

theorem kIncl_kCoeff_H (h : F' ≤ F) (u : M →+ N) (a : (KCo F M).H) :
    (kIncl h N).H ((kCoeff F u).H a) = (kCoeff F' u).H ((kIncl h M).H a) := by
  apply DG.Hom.H_comm; intro; rfl

/-- Pullback with supports. -/
def kPull (hf : Continuous f) (ht : Tendsto f F G) (M : Type) [AddCommGroup M] :
    (KCo G M).Hom (KCo F M) :=
  (pull hf M).restrict _ _ (fun _ ha =>
    mem_KSub.mpr ((ht.eventually (mem_KSub.mp ha)).mono fun _ h => h.pull hf))

abbrev kPullIn (hf : Continuous f) (h : f ⁻¹' t ⊆ s) (M : Type) [AddCommGroup M] :=
  kPull hf (tendsto_outside.mpr h) M

@[simp] theorem coe_kPull (hf : Continuous f) (ht : Tendsto f F G) (a : KCo G M) :
    (kPull hf ht M a : Co X M) = pull hf M a := rfl

theorem kPull_linear (hf : Continuous f) (ht : Tendsto f F G) (M R : Type)
    [AddCommGroup M] [CommRing R] [Module R M] :
    (kPull hf ht M).Linear R :=
  (pull_linear hf M R).restrict _ _ _

theorem kPull_id_eq (h : F' ≤ F) (M : Type) [AddCommGroup M] :
    kPull continuous_id (tendsto_id'.mpr h) M = kIncl h M := by
  ext; simp

@[simp] theorem kPull_id (F : Filter X) (M : Type) [AddCommGroup M] :
    kPull continuous_id (tendsto_id (x := F)) M = (KCo F M).id :=
  kPull_id_eq le_rfl M

theorem kPull_kPull (hf : Continuous f) (hg : Continuous g)
    {H : Filter Z} (ht : Tendsto f F G) (hu : Tendsto g G H) (a : KCo H M) :
    kPull hf ht M (kPull hg hu M a) = kPull (hg.comp hf) (hu.comp ht) M a :=
  Subtype.ext (pull_pull hf hg _)

theorem kPull_kPull_H (hf : Continuous f) (hg : Continuous g)
    {H : Filter Z} (ht : Tendsto f F G) (hu : Tendsto g G H) (a : (KCo H M).H) :
    (kPull hf ht M).H ((kPull hg hu M).H a) = (kPull (hg.comp hf) (hu.comp ht) M).H a := by
  induction a using DG.H_induction
  simp [kPull_kPull]

theorem kPull_congr {f' : X → Y} (hf : Continuous f) (hf' : Continuous f')
    (ht : Tendsto f F G) (ht' : Tendsto f' F G) (M : Type) [AddCommGroup M]
    (e : ∀ x, f x = f' x) :
    kPull hf ht M = kPull hf' ht' M := by cases funext e; rfl

theorem kPull_kCoeff (hf : Continuous f) (ht : Tendsto f F G)
    (u : M →+ N) (a : KCo G M) :
    kPull hf ht N (kCoeff G u a) = kCoeff F u (kPull hf ht M a) :=
  Subtype.ext (pull_coeff hf u a.1)

theorem kPull_kCoeff_H (hf : Continuous f) (ht : Tendsto f F G)
    (u : M →+ N) (a : (KCo G M).H) :
    (kPull hf ht N).H ((kCoeff G u).H a) = (kCoeff F u).H ((kPull hf ht M).H a) := by
  apply DG.Hom.H_comm; exact kPull_kCoeff hf ht u

theorem kι_kPull_H (hf : Continuous f) (ht : Tendsto f F G) (a : (KCo G M).H) :
    (kι F M).H ((kPull hf ht M).H a) = bPull hf M ((kι G M).H a) := by
  apply DG.Hom.H_comm; intro; rfl

theorem kIncl_kPull_H (hf : Continuous f) (ht : Tendsto f F G)
    (h : F' ≤ F) (a : (KCo G M).H) :
    (kIncl h M).H ((kPull hf ht M).H a) =
      (kPull hf (ht.mono_left h) M).H a := by
  induction a using DG.H_induction
  simp; rfl

theorem kPull_kIncl_H {G' : Filter Y} (hf : Continuous f) (ht : Tendsto f F G')
    (h : G' ≤ G) (a : (KCo G M).H) :
    (kPull hf ht M).H ((kIncl h M).H a) =
      (kPull hf (ht.mono_right h) M).H a := by
  induction a using DG.H_induction
  simp; rfl

theorem kPull_leftInverse {j : Y → X} (hf : Continuous f) (hj : Continuous j)
    (ht : Tendsto f F G) (hu : Tendsto j G F) (h : LeftInverse j f)
    (M : Type) [AddCommGroup M] :
    LeftInverse (kPull hf ht M) (kPull hj hu M) := by
  intro a
  rw [kPull_kPull, kPull_congr (hj.comp hf) continuous_id (hu.comp ht) tendsto_id _ h]
  simp

theorem kPull_homeomorph (e : X ≃ₜ Y) (ht : Tendsto e F G)
    (hu : Tendsto e.symm G F) (M : Type) [AddCommGroup M] :
    Bijective (kPull e.continuous ht M) :=
  ⟨(kPull_leftInverse e.symm.continuous _ hu ht e.right_inv M).injective,
    (kPull_leftInverse _ e.symm.continuous ht hu e.left_inv M).surjective⟩

/-! ## Whole space -/

/-- Any cochain has unrestricted support. -/
def kFull (h : F = ⊥) (M : Type) [AddCommGroup M] :
    (Co X M).Hom (KCo F M) :=
  (Co X M).id.codRestrict _ (by rw [h, KSub_bot]; exact fun _ => DG.Sub.mem_top)

/-- On a compact space, all cochains are compactly supported. -/
abbrev compactFull (X : Type) [TopologicalSpace X] [CompactSpace X]
    (M : Type) [AddCommGroup M] :=
  kFull (cocompact_eq_bot (X := X)) M

@[simp] theorem coe_kFull (h : F = ⊥) (a : Co X M) :
    (kFull h M a : Co X M) = a := rfl

theorem kFull_linear (h : F = ⊥) (M R : Type) [AddCommGroup M]
    [CommRing R] [Module R M] : (kFull h M).Linear R :=
  fun _ _ => Subtype.ext rfl

theorem kι_bijective (h : F = ⊥) (M : Type) [AddCommGroup M] :
    Bijective (kι F M) :=
  ⟨DG.Sub.injective_ι _, fun a => ⟨kFull h M a, rfl⟩⟩

theorem kFull_bijective (h : F = ⊥) (M : Type) [AddCommGroup M] :
    Bijective (kFull h M) :=
  ⟨fun _ _ he => congrArg Subtype.val he, fun a => ⟨a.1,rfl⟩⟩

@[simp] theorem kι_kFull_H (h : F = ⊥) (a : Betti X M) :
    (kι F M).H ((kFull h M).H a) = a := by
  apply DG.Hom.H_leftInverse; intro; rfl

@[simp] theorem kFull_kι_H (h : F = ⊥) (a : (KCo F M).H) :
    (kFull h M).H ((kι F M).H a) = a := by
  apply DG.Hom.H_leftInverse; intro; rfl

theorem kFull_QI (h : F = ⊥) (M : Type) [AddCommGroup M] :
    (kFull h M).QI :=
  DG.Hom.qi_of_bijective _ (kFull_bijective h M)

theorem kι_QI (h : F = ⊥) (M : Type) [AddCommGroup M] :
    (kι F M).QI :=
  DG.Hom.qi_of_bijective _ (kι_bijective h M)

theorem kFull_bCoeff_H (h : F = ⊥) (u : M →+ N) (a : Betti X M) :
    (kFull h N).H (bCoeff X u a) = (kCoeff F u).H ((kFull h M).H a) := by
  apply DG.Hom.H_comm; intro; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
