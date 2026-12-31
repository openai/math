module

public import OAI.GroupTheory.Langlands.GC.Size
public import OAI.GroupTheory.Langlands.GC.Perfect
public import OAI.GroupTheory.Langlands.GC.Kills
public import Mathlib.Topology.Algebra.Group.Quotient
public import OAI.GroupTheory.Langlands.GC.DM
public import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Subobjects and quotients
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.GMod

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A stable additive subgroup. -/
structure Stable (A : GMod G) where
  W : AddSubgroup A
  act : ∀ g, ∀ ⦃x⦄, x ∈ W → A.ρ g x ∈ W

variable {A B : GMod G} {p : ℕ}

namespace Stable

variable (S : Stable A)

abbrev sub : GMod G where
  carrier := S.W
  ρ g := ((A.ρ g).comp S.W.subtype).codRestrict _ fun x ↦ S.act g x.2
  act_one x := Subtype.ext (A.act_one x)
  act_mul g h x := Subtype.ext (A.act_mul g h x)
  continuous_act :=
    (A.continuous_act_comp continuous_fst
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def incl : Hom S.sub A :=
  ⟨S.W.subtype,continuous_subtype_val,fun _ _ ↦ rfl⟩

abbrev quot : GMod G where
  carrier := A ⧸ S.W
  ρ g := QuotientAddGroup.map _ _ (A.ρ g) (S.act g)
  act_one x := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective S.W x
    exact congrArg (QuotientAddGroup.mk' S.W) (A.act_one x)
  act_mul g h x := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective S.W x
    exact congrArg (QuotientAddGroup.mk' S.W) (A.act_mul g h x)
  continuous_act :=
    (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.mp
      (QuotientAddGroup.continuous_mk.comp A.continuous_act)

def proj : Hom A S.quot :=
  ⟨QuotientAddGroup.mk' S.W,QuotientAddGroup.continuous_mk,fun _ _ ↦ rfl⟩

theorem ses : SES S.incl.f S.proj.f :=
  SES.quotient S.W

theorem proj_zero (x) : S.proj.f x = 0 ↔ x ∈ S.W :=
  QuotientAddGroup.eq_zero_iff x

theorem finiteP_sub (h : A.FiniteP p) : S.sub.FiniteP p :=
  letI := h.finite
  letI := h.discrete
  let ⟨n,k⟩ := h.killed
  ⟨inferInstance,inferInstance,n,Kills.inj k S.ses.inj⟩

theorem finiteP_quot (h : A.FiniteP p) : S.quot.FiniteP p :=
  letI := h.finite
  letI := h.discrete
  let ⟨n,k⟩ := h.killed
  ⟨inferInstance,QuotientAddGroup.discreteTopology_iff.mpr (isOpen_discrete _),n,Kills.surj k S.ses.surj⟩

end Stable

def Hom.codRestrict (f : Hom A B) (S : B.Stable) (h : ∀ x, f.f x ∈ S.W) :
    Hom A S.sub :=
  ⟨f.f.codRestrict _ h, f.cont.subtype_mk h, fun g x ↦ Subtype.ext (f.comm g x)⟩

abbrev Hom.range (f : Hom A B) : B.Stable :=
  ⟨f.f.range, by rintro g _ ⟨x,rfl⟩; exact ⟨_, f.comm g x⟩⟩

def Hom.rangeRestrict (f : Hom A B) : Hom A f.range.sub :=
  f.codRestrict _ fun _ ↦ ⟨_, rfl⟩

theorem Hom.range_surj (f : Hom A B) : Function.Surjective f.rangeRestrict.f :=
  f.f.rangeRestrict_surjective

theorem Hom.ses_range (f : Hom A B) (h : Function.Injective f.f) :
    SES f.f f.range.proj.f :=
  ⟨h,fun y ↦ f.range.proj_zero y,f.range.ses.surj⟩

abbrev Hom.ker (f : Hom A B) : A.Stable :=
  ⟨f.f.ker, fun g _ (hx : f.f _ = 0) ↦ show f.f _ = 0 by rw [f.comm,hx,map_zero]⟩

theorem Hom.ses_ker (f : Hom A B) (h : Function.Surjective f.f) :
    SES f.ker.incl.f f.f where
  inj := Subtype.val_injective
  exact y := ⟨fun hy ↦ ⟨⟨y,hy⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩
  surj := h

variable (A)

/-- Multiplication by n. -/
def times (n : ℕ) : Hom A A :=
  ⟨AddMonoidHom.mk' (fun x ↦ n • x) (smul_add n), continuous_id.nsmul n,
    fun g x ↦ (map_nsmul (A.ρ g) n x).symm⟩

theorem times_apply (n x) : (A.times n).f x = n • x := rfl

theorem times_H (n i x) : (A.times n).H i x = n • x := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  rw [Hom.H, (A.times n).map.h_cls hx, A.cx.cls_of_cycle hx, ← map_nsmul, ← Cx.cls_val]
  rfl

def ztimes (n : ℤ) : Hom A A :=
  ⟨AddMonoidHom.mk' (fun x ↦ n • x) (smul_add n), continuous_id.zsmul n,
    fun g x ↦ (map_zsmul (A.ρ g) n x).symm⟩

theorem ztimes_apply (n x) : (A.ztimes n).f x = n • x := rfl

variable (p)

/-- p-torsion submodule. -/
abbrev tor : GMod G := (A.times p).ker.sub

abbrev torIncl : Hom (A.tor p) A := (A.times p).ker.incl

theorem kills_tor : Kills p (A.tor p) :=
  fun x ↦ Subtype.ext x.2

theorem kills_mod : Kills p (A.times p).range.quot := by
  intro x
  obtain ⟨x,rfl⟩ := (A.times p).range.ses.surj x
  rw [← map_nsmul, Stable.proj_zero]
  exact ⟨_, rfl⟩

theorem kills_range {n} (k : Kills (p^(n+1)) A) :
    Kills (p^n) (A.times p).range.sub := by
  rintro ⟨_,x,rfl⟩
  apply Subtype.ext
  change p^n • p • x = 0
  rw [← mul_smul, ← pow_succ,k]

variable {A}

def Hom.tor (f : Hom A B) : Hom (A.tor p) (B.tor p) :=
  (f.comp (A.torIncl p)).codRestrict _ fun x ↦
    show p • f.f x.val = 0 from
      (map_nsmul _ _ _).symm.trans ((congrArg _ x.property).trans (map_zero f.f))

theorem Hom.tor_val (f : Hom A B) (x) :
    ((f.tor p).f x).val = f.f x.val := rfl

theorem Hom.bijective_tor (f : Hom A B) (h : Function.Bijective f.f) :
    Function.Bijective (f.tor p).f := by
  refine ⟨fun _ _ e ↦ Subtype.ext (h.injective (congrArg Subtype.val e)), ?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := h.surjective y
  exact ⟨⟨x, show p • x = 0 from h.injective (by rw [map_nsmul,map_zero]; exact hy)⟩,rfl⟩

end OAI.GroupTheory.Langlands.GC.GMod

namespace OAI.GroupTheory.Langlands.GC.Dualizing

open AddSubgroup

variable {G : Type} [Group G] [TopologicalSpace G] {D : GMod G} {p : ℕ}

theorem card_tor (d : Dualizing p D) : Nat.card (D.tor p) = p := by
  obtain ⟨x,hx,h⟩ := d.good (show p ∣ p ^ 1 by rw [pow_one])
  have he : (D.times p).ker.W = zmultiples x := by
    ext y
    refine ⟨h y, ?_⟩
    rintro ⟨k,rfl⟩
    change p • k • x = 0
    rw [smul_comm,← hx,addOrderOf_nsmul_eq_zero,smul_zero]
  change Nat.card (D.times p).ker.W = _
  rw [he,Nat.card_zmultiples,hx]

theorem finite_tor (d : Dualizing p D) [NeZero p] : Finite (D.tor p) :=
  (Nat.card_pos_iff.mp (d.card_tor.symm ▸ NeZero.pos p)).2

theorem finiteP_tor (d : Dualizing p D) [NeZero p] : (D.tor p).FiniteP p :=
  letI := d.discrete
  ⟨d.finite_tor,inferInstance, 1, by rw [pow_one]; exact D.kills_tor p⟩

end OAI.GroupTheory.Langlands.GC.Dualizing
