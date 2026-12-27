module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Relabel.Part
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy

/-!
# Transport of subobjects and quotients

`e.sub` transports subobjects. Frame lifts `e.ofMono`, `e.ofEpi`,
`e.restrict`, `e.quot` and action lifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped NNReal ENNReal

namespace BSD.Probe.Relabel
universe u v

open Limits BSD.SharedCat

namespace Iso
variable {P : Probe.{u}} {σ τ : P.Relabel} {X Y Z X' Y' : P.RAb}
  (e : σ.Iso X Y) (d : σ.Iso X' Y')

theorem part_group {A : X.Part} (h : A.IsGroup) : (e.part A).IsGroup :=
  .of_eq (by rw [← part_add, h.add_self]) (by rw [← part_neg, h.neg_eq])

def sub : Subobject X ≃o Subobject Y where
  toFun S := (e.part_group S.isGroup_part).subobject
  invFun T := (e.symm.part_group T.isGroup_part).subobject
  left_inv := by intro; apply Subobject.part_injective; simp
  right_inv := by intro; apply Subobject.part_injective; simp
  map_rel_iff' := by
    intros; rw [← Subobject.part_le_iff]; simp

@[simp] theorem sub_part (S : Subobject X) : (e.sub S).part = e.part S.part :=
  RAb.Part.IsGroup.part_subobject _

@[simp] theorem sub_cast (h : σ = τ) : (e.cast h).sub = e.sub := by subst h; rfl

@[simp] theorem sub_refl (S : Subobject X) : (refl X).sub S = S :=
  Subobject.part_injective (by simp)

@[simp] theorem sub_trans (d : τ.Iso Y Z) (S : Subobject X) :
    (e.trans d).sub S = d.sub (e.sub S) :=
  Subobject.part_injective (by simp)

@[simp] theorem sub_symm : e.symm.sub = e.sub.symm := by
  ext1; funext S; rfl

@[simp] theorem sub_span (A : X.Part) : e.sub A.span = (e.part A).span := by
  apply eq_of_forall_ge_iff
  intro S
  obtain ⟨S,rfl⟩ := e.sub.surjective S
  simp [RAb.Part.span_le]

theorem sub_pull (f : X ⟶ X') (S : Subobject X') :
    e.sub (S.pull f) = (d.sub S).pull (e.conj d f) :=
  Subobject.part_injective (by rw [sub_part, Subobject.part_pull, Subobject.part_pull,
    sub_part, part_preimage])

theorem sub_push (f : X ⟶ X') (S : Subobject X) :
    d.sub (S.push f) = (e.sub S).push (e.conj d f) :=
  Subobject.part_injective (by rw [sub_part, Subobject.part_push, Subobject.part_push,
    sub_part, part_image])

theorem sub_kernel (f : X ⟶ X') :
    e.sub (kernelSubobject f) = kernelSubobject (e.conj d f) :=
  Subobject.part_injective (by rw [sub_part, Subobject.part_kernel, Subobject.part_kernel,
    part_preimage e d, map_bot])

theorem sub_image (f : X ⟶ X') :
    d.sub (imageSubobject f) = imageSubobject (e.conj d f) :=
  Subobject.part_injective (by rw [sub_part, Subobject.part_image, Subobject.part_image,
    part_image e d, map_top])

include e in
theorem elen_eq : elen Y = σ.scale * elen X := e.entropy_eq

@[simp] theorem esize_sub (S : Subobject X) :
    esize (e.sub S) = σ.scale * esize S := by
  rw [esize_eq, esize_eq, sub_part, ← h_part e, part_zero]

@[simp] theorem erk_conj (f : X ⟶ X') :
    erk (e.conj d f) = σ.scale * erk f := by
  change esize (imageSubobject _) = _
  rw [← sub_image, esize_sub]
  rfl


theorem exists_of_mono (f : X' ⟶ X) (g : Y' ⟶ Y) [Mono f] [Mono g]
    (h : e.sub (imageSubobject f) = imageSubobject g) :
    ∃ d : σ.Iso X' Y', d.conj e f = g := by
  let t := taut σ Y'
  obtain ⟨g,rfl⟩ := (t.conj e).surjective g
  have : Mono g := (mono_conj_iff t e g).mp inferInstance
  rw [← sub_image, e.sub.injective.eq_iff, imageSubobject_mono, imageSubobject_mono] at h
  let i := Subobject.isoOfMkEqMk f g h
  refine ⟨t.pre i, ?_⟩
  rw [conj_eq_iff]
  change (i.hom ≫ t.iso.hom) ≫ _ = _
  have : i.hom ≫ g = f := by simp [i]
  rw [Category.assoc, conj_comm, ← Category.assoc, this]

private theorem desc_exists (f : X ⟶ Y) (g : X ⟶ Z) [Epi f]
    (h : kernelSubobject f = kernelSubobject g) : ∃ d, f ≫ d = g := by
  have : kernel.ι f ≫ g = 0 := by
    rw [← kernelSubobject_factors_iff, ← h, kernelSubobject_factors_iff, kernel.condition]
  exact ⟨_, (ShortComplex.exact_kernel f).g_desc g this⟩

theorem exists_of_epi (f : X ⟶ X') (g : Y ⟶ Y') [Epi f] [Epi g]
    (h : e.sub (kernelSubobject f) = kernelSubobject g) :
    ∃ d : σ.Iso X' Y', e.conj d f = g := by
  let t := taut σ Y'
  obtain ⟨g,rfl⟩ := (e.conj t).surjective g
  have : Epi g := (epi_conj_iff e t g).mp inferInstance
  rw [← sub_kernel, e.sub.injective.eq_iff] at h
  obtain ⟨j,hj⟩ := desc_exists f g h
  obtain ⟨k,hk⟩ := desc_exists g f h.symm
  let i : X' ≅ σ.pull.obj Y' := ⟨j,k,
    by rw [← cancel_epi f, ← Category.assoc, hj, hk, Category.comp_id],
    by rw [← cancel_epi g, ← Category.assoc, hk, hj, Category.comp_id]⟩
  refine ⟨t.pre i, ?_⟩
  rw [conj_eq_iff, conj_comm]
  change _ = f ≫ j ≫ _
  rw [← Category.assoc, hj]

def ofMono (f : X' ⟶ X) (g : Y' ⟶ Y) [Mono f] [Mono g]
    (h : e.sub (imageSubobject f) = imageSubobject g) : σ.Iso X' Y' :=
  (exists_of_mono e f g h).choose

@[simp] theorem ofMono_conj (f : X' ⟶ X) (g : Y' ⟶ Y) [Mono f] [Mono g] (h) :
    (e.ofMono f g h).conj e f = g :=
  (exists_of_mono e f g h).choose_spec

def ofEpi (f : X ⟶ X') (g : Y ⟶ Y') [Epi f] [Epi g]
    (h : e.sub (kernelSubobject f) = kernelSubobject g) : σ.Iso X' Y' :=
  (exists_of_epi e f g h).choose

@[simp] theorem ofEpi_conj (f : X ⟶ X') (g : Y ⟶ Y') [Epi f] [Epi g] (h) :
    e.conj (e.ofEpi f g h) f = g :=
  (exists_of_epi e f g h).choose_spec

variable {S : Subobject X} {T : Subobject Y}

def restrict (h : e.sub S = T) : σ.Iso S T :=
  e.ofMono S.arrow T.arrow (by simpa [imageSubobject_mono])

@[simp] theorem restrict_conj (h : e.sub S = T) :
    (e.restrict h).conj e S.arrow = T.arrow := ofMono_conj ..

def quot (h : e.sub S = T) : σ.Iso S.quot T.quot :=
  e.ofEpi S.proj T.proj (by
    have aux {Z : P.RAb} (A : Subobject Z) : kernelSubobject A.proj = A :=
      Subobject.part_injective (by rw [Subobject.part_kernel]; ext; simp)
    simpa [aux])

@[simp] theorem quot_conj (h : e.sub S = T) :
    e.conj (e.quot h) S.proj = T.proj := ofEpi_conj ..

end Iso

namespace Action
variable {P : Probe.{u}} {G : Type*} [Monoid G] {ρ : G →* P.Relabel}
  {X Y : P.RAb} (a : Action ρ X)

@[simp] theorem sub_one (S : Subobject X) :
    (a.act 1).sub S = S := by simp [act_one]

theorem sub_mul (g h : G) (S : Subobject X) :
    (a.act (g*h)).sub S = (a.act g).sub ((a.act h).sub S) := by simp [act_mul]

def mono (f : Y ⟶ X) [Mono f] (h : ∀ g, (a.act g).sub (imageSubobject f) = imageSubobject f) :
    Action ρ Y :=
  a.ofMono f (fun g => (a.act g).ofMono f f (h g)) (by simp)

@[simp] theorem mono_act (f : Y ⟶ X) [Mono f] (h) (g : G) :
    (a.mono f h).act g = (a.act g).ofMono f f (h g) := rfl

def epi (f : X ⟶ Y) [Epi f] (h : ∀ g, (a.act g).sub (kernelSubobject f) = kernelSubobject f) :
    Action ρ Y :=
  a.ofEpi f (fun g => (a.act g).ofEpi f f (h g)) (by simp)

@[simp] theorem epi_act (f : X ⟶ Y) [Epi f] (h) (g : G) :
    (a.epi f h).act g = (a.act g).ofEpi f f (h g) := rfl

variable {S : Subobject X}

def restrict (h : ∀ g, (a.act g).sub S = S) : Action ρ S :=
  a.ofMono S.arrow (fun g => (a.act g).restrict (h g)) (by simp)

@[simp] theorem restrict_act (h : ∀ g, (a.act g).sub S = S) (g : G) :
    (a.restrict h).act g = (a.act g).restrict (h g) := rfl

def quot (h : ∀ g, (a.act g).sub S = S) : Action ρ S.quot :=
  a.ofEpi S.proj (fun g => (a.act g).quot (h g)) (by simp)

@[simp] theorem quot_act (h : ∀ g, (a.act g).sub S = S) (g : G) :
    (a.quot h).act g = (a.act g).quot (h g) := rfl

end Action
end BSD.Probe.Relabel

end OAI.NumberTheory.BirchSwinnertonDyer
