module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped Pointwise

namespace BSD.Probe.Stone.Privacy
open RAb

universe u

variable {P : Probe.{u}} {B : P.Stone}
variable (S q : B.Privacy) (M : Type u) [AddCommGroup M]

theorem isGroup_box_univ : (S.box q (Set.univ : Set M)).IsGroup :=
  .of_eq (by rw [← box_add _ _ Set.univ_nonempty Set.univ_nonempty]; simp)
    (by rw [← box_neg]; simp)

/-- `S`-available classes modulo `q`. -/
def group : Subobject (q.W M) := (isGroup_box_univ S q M).subobject

theorem part_group : (S.group q M).part = S.box q Set.univ :=
  Part.IsGroup.part_subobject _

variable {S q M} {T : B.Privacy} {U : P.C}
variable {N N' : Type u} [AddCommGroup N] [AddCommGroup N']

theorem box_le_group (A : Set M) : S.box q A ≤ (S.group q M).part := by
  rw [part_group]; exact box_le_box_univ

theorem group_apply (z : q.W M U) :
    (S.group q M).part z ↔ Loc (fun a => ∃ x, S.read x ∧ q.cls x = (q.W M).res a z) := by
  rw [part_group, box_univ_apply]

theorem cls_group (q : B.Privacy) {S : B.Privacy} {x : B.L U M} (hx : S.read x) :
    (S.group q M).part (q.cls x) := by
  rw [part_group]; exact q.cls_box_univ hx

theorem cls_group_iff (h : q ≤ S) (x : B.L U M) :
    (S.group q M).part (q.cls x) ↔ S.read x := by
  rw [part_group, cls_box_univ_iff h]

theorem group_part_le {C : (q.W M).Part}
    (h : ∀ ⦃U⦄ (x : B.L U M), S.read x → C (q.cls x)) :
    (S.group q M).part ≤ C := by
  rw [part_group]
  exact box_univ_le h

theorem box_inf_group (h : q ≤ T) (A : Set M) :
    S.box q A ⊓ (T.group q M).part = (S ⊓ T).box q A := by
  rw [part_group, box_inf_univ h]

theorem box_eq_inf_group (h : q ≤ S) (A : Set M) :
    S.box q A = (⊤ : B.Privacy).box q A ⊓ (S.group q M).part := by
  rw [box_inf_group h, top_inf_eq]

theorem group_of_le (h : S ≤ q) : S.group q M = ⊥ := by
  apply Subobject.part_injective; rw [part_group, box_of_le h, Subobject.part_bot]

@[simp] theorem group_self : q.group q M = ⊥ := group_of_le le_rfl

@[simp] theorem group_top : (⊤ : B.Privacy).group q M = ⊤ := by
  apply Subobject.part_injective; simp [part_group]

theorem part_le_of_cls {C D : (q.W M).Part}
    (h : ∀ ⦃U⦄ (x : B.L U M), C (q.cls x) → D (q.cls x)) : C ≤ D := by
  intro U z hz
  apply D.of_loc
  apply (q.loc_cls z).mono
  rintro V a ⟨x,hx⟩
  rw [← hx]; exact h x (by rw [hx]; exact C.res a hz)

theorem subobject_ext {C D : Subobject (q.W M)}
    (h : ∀ ⦃U⦄ (x : B.L U M), C.part (q.cls x) ↔ D.part (q.cls x)) : C = D :=
  Subobject.part_injective (le_antisymm
    (part_le_of_cls (fun _ x => (h x).mp)) (part_le_of_cls (fun _ x => (h x).mpr)))

@[gcongr]
theorem group_mono (h : S ≤ T) : S.group q M ≤ T.group q M := by
  rw [← Subobject.part_le_iff, part_group, part_group]
  exact box_mono h .rfl

theorem group_le_group [Nontrivial M] (h : q ≤ T) :
    S.group q M ≤ T.group q M ↔ S ≤ T := by
  refine ⟨fun hst => le_iff.mpr ?_, group_mono⟩
  intro U x hx
  obtain ⟨m,n,hm⟩ := exists_pair_ne M
  let f : Bool → M := fun b => if b then m else n
  have hf : Function.Injective f := by rintro (_|_) (_|_) <;> simp [f,hm,Ne.symm hm]
  rw [← read_map_iff hf, ← cls_group_iff h]
  exact Subobject.part_mono hst (q.cls_group (hx.map _))

theorem group_inf (h : q ≤ T) : (S ⊓ T).group q M = S.group q M ⊓ T.group q M := by
  apply Subobject.part_injective
  simp only [Subobject.part_inf, part_group, box_inf h]

theorem group_iInf {ι : Sort*} (S : ι → B.Privacy) (h : ∀ i, q ≤ S i) :
    (⨅ i, S i).group q M = ⨅ i, (S i).group q M := by
  refine subobject_ext fun _ x => ?_
  simp_rw [Subobject.part_iInf, Part.iInf_apply, cls_group_iff (le_iInf h), read_iInf]
  exact forall_congr' fun i => (cls_group_iff (h i) _).symm

theorem group_push_modulo {T : B.Privacy} (h : q ≤ T) :
    (S.group q M).push (B.modulo h M) = S.group T M := by
  apply Subobject.part_injective; rw [Subobject.part_push, part_group, part_group, box_image_modulo]

theorem group_pull_modulo (h : q ≤ T) (k : T ≤ S) :
    (S.group T M).pull (B.modulo h M) = S.group q M := by
  refine subobject_ext fun _ x => ?_
  rw [Subobject.part_pull, Part.preimage_apply, modulo_cls, cls_group_iff k, cls_group_iff (h.trans k)]

theorem kernel_modulo (h : q ≤ S) :
    kernelSubobject (B.modulo h M) = S.group q M := by
  refine subobject_ext fun _ x => ?_
  rw [Subobject.part_kernel, Part.preimage_apply, modulo_cls, Part.bot_apply, cls_eq_zero, cls_group_iff h]

theorem group_le_pull (φ : M →+ N) :
    S.group q M ≤ (S.group q N).pull (q.push φ) := by
  rw [← Subobject.part_le_iff, Subobject.part_pull]
  refine group_part_le fun _ x hx => ?_
  rw [Part.preimage_apply, push_cls]
  exact q.cls_group (hx.map _)

theorem group_push {φ : M →+ N} (h : Function.Surjective φ) :
    (S.group q M).push (q.push φ) = S.group q N := by
  apply Subobject.part_injective
  rw [Subobject.part_push, part_group, part_group, box_image_push, Set.image_univ, h.range_eq]

theorem group_pull (h : q ≤ S) {φ : M →+ N} (hi : Function.Injective φ) :
    (S.group q N).pull (q.push φ) = S.group q M := by
  refine subobject_ext fun _ x => ?_
  rw [Subobject.part_pull, Part.preimage_apply, push_cls, cls_group_iff h, cls_group_iff h,
    read_map_iff hi]

variable (S q)

@[simp] theorem push_add (φ ψ : M →+ N) : q.push (φ+ψ) = q.push φ + q.push ψ :=
  q.W_ext fun _ _ => by rw [RAb.add_apply, push_cls, push_cls, push_cls, ← map_add]; rfl

@[simp] theorem push_zero : q.push (0 : M →+ N) = 0 :=
  q.W_ext fun _ _ => by rw [push_cls, RAb.zero_apply]; exact map_zero _

@[instance_reducible]
def coeff : AddCommGrpCat.{u} ⥤ P.RAb where
  obj M := q.W M
  map φ := q.push φ.hom
  map_id _ := q.push_id
  map_comp _ _ := q.push_comp _ _

instance : q.coeff.Additive where
  map_add := by intros; exact q.push_add _ _

def groupMap (φ : M →+ N) : (S.group q M : P.RAb) ⟶ (S.group q N : P.RAb) :=
  (S.group q N).factorThru ((S.group q M).arrow ≫ q.push φ)
    ((pullback_factors_iff ..).mp
      (Subobject.factors_of_le _ (group_le_pull φ) (S.group q M).factors_self))

@[reassoc (attr := simp)]
theorem groupMap_arrow (φ : M →+ N) :
    S.groupMap q φ ≫ (S.group q N).arrow = (S.group q M).arrow ≫ q.push φ :=
  Subobject.factorThru_arrow ..

@[simp]
theorem groupMap_id : S.groupMap q (.id M) = 𝟙 _ := by
  rw [← cancel_mono (S.group q M).arrow, groupMap_arrow, push_id]
  simp

theorem groupMap_comp (ψ : N →+ N') (φ : M →+ N) :
    S.groupMap q (ψ.comp φ) = S.groupMap q φ ≫ S.groupMap q ψ := by
  rw [← cancel_mono (S.group q N').arrow]
  simp [push_comp]

theorem groupMap_add (φ ψ : M →+ N) :
    S.groupMap q (φ+ψ) = S.groupMap q φ + S.groupMap q ψ := by
  rw [← cancel_mono (S.group q N).arrow]
  simp

@[instance_reducible]
def groupCoeff : AddCommGrpCat.{u} ⥤ P.RAb where
  obj M := S.group q M
  map φ := S.groupMap q φ.hom
  map_id _ := S.groupMap_id q
  map_comp _ _ := S.groupMap_comp q _ _

instance : (S.groupCoeff q).Additive where
  map_add := by intros; exact S.groupMap_add q _ _

theorem coeff_obj (M : AddCommGrpCat.{u}) :
    q.coeff.obj M = q.W M := rfl

theorem coeff_map {M N : AddCommGrpCat.{u}} (φ : M ⟶ N) :
    q.coeff.map φ = q.push φ.hom := rfl

theorem groupCoeff_obj (M : AddCommGrpCat.{u}) :
    (S.groupCoeff q).obj M = S.group q M := rfl

theorem groupCoeff_map {M N : AddCommGrpCat.{u}} (φ : M ⟶ N) :
    (S.groupCoeff q).map φ = S.groupMap q φ.hom := rfl

def groupIncl : S.groupCoeff q ⟶ q.coeff where
  app M := (S.group q M).arrow
  naturality _ _ _ := groupMap_arrow ..

theorem groupIncl_app (M : AddCommGrpCat.{u}) :
    (S.groupIncl q).app M = (S.group q M).arrow := rfl

instance (M : AddCommGrpCat.{u}) : IsIso (((⊤ : B.Privacy).groupIncl q).app M) := by
  change IsIso ((⊤ : B.Privacy).group q M).arrow
  rw [group_top]
  infer_instance

instance : IsIso ((⊤ : B.Privacy).groupIncl q) :=
  NatIso.isIso_of_isIso_app _

variable {S}

theorem groupMap_ofLE {S : B.Privacy} (h : S ≤ T) (φ : M →+ N) :
    S.groupMap q φ ≫ Subobject.ofLE _ _ (group_mono h) =
      Subobject.ofLE _ _ (group_mono h) ≫ T.groupMap q φ := by
  rw [← cancel_mono (T.group q N).arrow]; simp

def groupOfLE {S : B.Privacy} (h : S ≤ T) : S.groupCoeff q ⟶ T.groupCoeff q where
  app _ := Subobject.ofLE _ _ (group_mono h)
  naturality _ _ _ := groupMap_ofLE q h _

theorem groupOfLE_app {S : B.Privacy} (h : S ≤ T) (M : AddCommGrpCat.{u}) :
    (groupOfLE q h).app M = Subobject.ofLE _ _ (group_mono h) := rfl

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
