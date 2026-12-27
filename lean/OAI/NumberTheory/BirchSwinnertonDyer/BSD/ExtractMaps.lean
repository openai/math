module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ExtractCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Cofin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.IHom

/-! Exactness and graded functoriality of rational realization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Moon

open Common Plate
open scoped TensorProduct

variable (p : Nat.Primes)

section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem Cofin.tate_finite {p : Nat.Primes} (h : Cofin p A) :
    Module.Finite ℤ_[p] (Tate p A) :=
  have := h.finite
  inferInstance

theorem Cofin.vrat_finite {p : Nat.Primes} (h : Cofin p A) :
    Module.Finite ℚ_[p] (Vrat p A) :=
  have := h.tate_finite
  inferInstance

namespace Vrat

variable (f : A →+ B) (g : B →+ C)

theorem map_exact_of_injective (hf : Injective f) (e : Exact f g) :
    Exact (map p f) (map p g) := by
  intro y
  constructor
  · obtain ⟨r,t,hr,rfl⟩ := exists_incl p y
    rw [map_smul, map_incl, smul_eq_zero, map_eq_zero_iff _ (incl_injective p)]
    intro h
    obtain ⟨x,rfl⟩ := (Tate.map_exact f g hf e t).mp (h.resolve_left hr)
    exact ⟨r • incl p A x, by rw [map_smul, map_incl]⟩
  · rintro ⟨x,rfl⟩
    have : g.comp f = 0 := DFunLike.ext _ _ fun x => (e _).mpr ⟨x,rfl⟩
    rw [map_map, this, map_zero, LinearMap.zero_apply]

theorem map_surjective (hf : Surjective f) (hk : Cofin p f.ker) :
    Surjective (map p f) := by
  obtain ⟨n,s,hs⟩ := hk.scaled_section f hf
  have e : f.comp s = p.val ^ n • AddMonoidHom.id _ := DFunLike.ext _ _ hs
  have hne : (↑(p.val ^ n) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n p.prop.ne_zero
  intro y
  refine ⟨(↑(p.val ^ n) : ℚ_[p])⁻¹ • map p s y, ?_⟩
  rw [map_smul, inv_smul_eq_iff₀ hne, Nat.cast_smul_eq_nsmul, map_map, e, map_nsmul, map_id]
  rfl

/-- Exactness; no hypothesis on B,C (or image f). -/
theorem map_exact (hk : Cofin p f.ker) (e : Exact f g) :
    Exact (map p f) (map p g) := by
  let i := f.range.subtype
  have ei : Exact i g := fun y => (e y).trans
    ⟨fun h => ⟨⟨y,h⟩,rfl⟩, by rintro ⟨z,rfl⟩; exact z.prop⟩
  have hk' : Cofin p f.rangeRestrict.ker := by
    rwa [show f.rangeRestrict.ker = f.ker by ext; simp]
  have es := map_surjective p f.rangeRestrict f.rangeRestrict_surjective hk'
  intro y
  rw [map_exact_of_injective p i g Subtype.val_injective ei y]
  change _ ↔ y ∈ Set.range (map p (i.comp f.rangeRestrict))
  rw [map_comp, LinearMap.coe_comp, es.range_comp]

end Vrat

end

end BSD.Moon

namespace BSD.Plate.DG

variable (R : Type) [CommRing R]

theorem finite_active (A : DG) [Module R A] [A.Linear R] [IsArtinian R A] :
    {i | ¬ A.Vanishes i}.Finite := by
  let K := fun i => (A.sliceProjLinear R i).ker
  obtain ⟨s,hs⟩ := Finset.exists_inf_le K
  refine s.finite_toSet.subset (fun i hi => ?_)
  by_contra hins
  apply hi
  intro x dx
  have : x ∈ s.inf K := Submodule.mem_finsetInf.mpr (fun j hj =>
    LinearMap.mem_ker.mpr (Subtype.ext (show A.part j x = 0 by
      rw [← dx.eq,A.part_part,_root_.ite_eq_right]; rintro rfl; exact hins hj)))
  exact dx.eq.symm.trans (congrArg Subtype.val (LinearMap.mem_ker.mp (hs i this)))

end BSD.Plate.DG

namespace BSD.Moon

open Common Plate
open scoped TensorProduct

variable (p : Nat.Primes) {A B C : DG}

namespace Cofin

variable {p} (h : Cofin p A)
include h

theorem bounded : A.BddBelow ∧ A.BddAbove := by
  have := h.artinian
  obtain ⟨l,hl⟩ := (A.finite_active ℤ).bddBelow
  obtain ⟨u,hu⟩ := (A.finite_active ℤ).bddAbove
  exact ⟨⟨l, fun i hi => by_contra fun h => hi.not_ge (hl h)⟩,
    ⟨u, fun i hi => by_contra fun h => hi.not_ge (hu h)⟩⟩

theorem val_bijective : Bijective (Vdg.val p A) := Vdg.val_bijective p A h.bounded.1 h.bounded.2

theorem v_finite : Module.Finite ℚ_[p] (Vdg p A) :=
  have := h.vrat_finite
  Vdg.finite ..

theorem v_slice_finite (i) : Module.Finite ℚ_[p] ((Vdg p A).slice i) :=
  have := h.v_finite
  (inferInstance : Module.Finite ℚ_[p] ((Vdg p A).sliceSubmodule ℚ_[p] i))

end Cofin

namespace Vdg

theorem vrat_part {k : ℤ} {f : A.iHom B} (hf : (A.iHom B).Deg k f) (j) (x) :
    Vrat.map p (B.part j) (Vrat.map p f.val x)
      = Vrat.map p f.val (Vrat.map p (A.part (j-k)) x) := by
  rw [Vrat.map_map, Vrat.map_map,
    show (B.part j).comp f.val = f.val.comp (A.part (j-k)) from DFunLike.ext _ _ (hf.ofDeg.part j)]

private theorem map_mem (f : A.iHom B) (x) :
    Vrat.map p f.val (val p A x) ∈ (val p B).range := by
  induction f using DG.induction with
  | add f g hf hg =>
    rw [show (f+g).val = f.val + g.val from rfl, map_add, LinearMap.add_apply]
    exact add_mem hf hg
  | deg k f hf =>
    induction x using DG.induction with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | deg i x hx =>
      apply range_of_deg p B (i+k)
      rw [vrat_part p hf, add_sub_cancel_right, (deg_iff ..).mp hx]

theorem exists_val_map (f : A.iHom B) :
    ∃ g : Vdg p A →ₗ[ℚ_[p]] Vdg p B, ∀ x, val p B (g x) = Vrat.map p f.val (val p A x) := by
  choose g hg using map_mem p f
  refine ⟨⟨⟨g, fun x y => val_injective p B ?_⟩, fun r x => val_injective p B ?_⟩, hg⟩
  · simp [hg]
  · simp [hg]

/-- Mixed-degree mapping on rational Tate modules; via `Vrat.map`. -/
def map : (A.iHom B) →+ (Vdg p A →ₗ[ℚ_[p]] Vdg p B) :=
  AddMonoidHom.mk' (fun f => (exists_val_map p f).choose) (by
    intro f g
    apply DFunLike.ext; intro x
    apply val_injective p B
    rw [LinearMap.add_apply, map_add, (exists_val_map p _).choose_spec,
      (exists_val_map p _).choose_spec, (exists_val_map p _).choose_spec,
      show (f+g).val = f.val + g.val from rfl, map_add, LinearMap.add_apply])

@[simp] theorem val_map (f : A.iHom B) (x) :
    val p B (map p f x) = Vrat.map p f.val (val p A x) := (exists_val_map p f).choose_spec x

theorem deg_map {k : ℤ} {f : A.iHom B} (hf : (A.iHom B).Deg k f) :
    (Vdg p A).OfDeg (Vdg p B) k (map p f) := by
  intro i x hx
  rw [deg_iff, val_map, vrat_part p hf, add_sub_cancel_right, (deg_iff ..).mp hx]

@[simp] theorem map_id : map p (DG.iHom.id A) = LinearMap.id := by
  refine DFunLike.ext _ _ fun x => val_injective p A ?_
  rw [val_map, show (DG.iHom.id A).val = AddMonoidHom.id _ from rfl, Vrat.map_id]
  rfl

theorem map_comp (f : B.iHom C) (g : A.iHom B) :
    map p (DG.iHom.comp f g) = map p f ∘ₗ map p g := by
  refine DFunLike.ext _ _ fun x => val_injective p C ?_
  rw [LinearMap.comp_apply, val_map, val_map, val_map, Vrat.map_map]
  rfl

theorem map_exact {f : A.iHom B} {g : B.iHom C} (h : Cofin p A) (e : Exact f g) :
    Exact (map p f) (map p g) := by
  have h' := Vrat.map_exact p f.val g.val (h.subgroup _) e
  intro y
  rw [← map_eq_zero_iff _ (val_injective p C), val_map, h' _]
  refine ⟨?_, ?_⟩
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := h.val_bijective.2 x
    exact ⟨a,val_injective p B ((val_map p f a).trans hx)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(val_map p f x).symm⟩

/-- Same-degree graded functoriality. -/
def mh (f : A.Hom B) : Vdg p A →ₗ[ℚ_[p]] Vdg p B := map p (DG.iHom.ofHom f)

theorem mh_graded (f : A.Hom B) : (Vdg p A).Graded (Vdg p B) (mh p f) :=
  DG.ofDeg_zero.mp (deg_map p (DG.iHom.deg_ofHom f))

@[simp] theorem val_mh (f : A.Hom B) (x) :
    val p B (mh p f x) = Vrat.map p f.toAddMonoidHom (val p A x) :=
  val_map p (DG.iHom.ofHom f) x

@[simp] theorem mh_id : mh p A.id = LinearMap.id := map_id p

theorem mh_comp (f : B.Hom C) (g : A.Hom B) :
    mh p (f.comp g) = mh p f ∘ₗ mh p g := map_comp p (DG.iHom.ofHom f) (DG.iHom.ofHom g)

theorem mh_mh (f : B.Hom C) (g : A.Hom B) (x) :
    mh p f (mh p g x) = mh p (f.comp g) x := by rw [mh_comp]; rfl

theorem mh_bijective (f : A.Hom B) (hf : Bijective f) : Bijective (mh p f) := by
  have l : (f.inverse₀ hf).comp f = A.id := by ext; simp
  have r : f.comp (f.inverse₀ hf) = B.id := by ext; simp
  exact ⟨(show LeftInverse (mh p (f.inverse₀ hf)) (mh p f) by intro x; rw [mh_mh,l,mh_id]; rfl).injective,
    fun y => ⟨mh p (f.inverse₀ hf) y, by rw [mh_mh,r,mh_id]; rfl⟩⟩

end Vdg
end BSD.Moon

namespace BSD.Plate.DG.Graded

variable {R : Type} [CommRing R] {A B : DG} [Module R A] [Module R B] [A.Linear R] [B.Linear R]
variable {f : A →ₗ[R] B}

/-- Same degree slice of a graded linear map. -/
def slice (hf : A.Graded B f) (i : ℤ) : A.slice i →ₗ[R] B.slice i :=
  f.restrict (p := A.sliceSubmodule R i) (q := B.sliceSubmodule R i) (fun _ h => hf h)

@[simp] theorem coe_slice (hf : A.Graded B f) (i) (x) :
    (hf.slice i x : B) = f x := rfl

theorem slice_bijective (hf : A.Graded B f) (i) (h : Bijective f) : Bijective (hf.slice i) := by
  constructor
  · intro x y e; exact Subtype.ext (h.1 (congrArg (fun b : B.slice i => b.val) e))
  intro y
  obtain ⟨x,hx⟩ := h.2 y
  refine ⟨A.sliceProj i x,Subtype.ext ?_⟩
  rw [coe_slice, coe_sliceProj, ← hf.part, hx]
  exact y.property

theorem coe_slice_pow {f : Module.End R A} (hf : A.Graded A f) (i) (n : ℕ) (x) :
    (((hf.slice i : Module.End R (A.slice i)) ^ n) x : A) = (f ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,coe_slice,ih]; rfl

end BSD.Plate.DG.Graded

namespace BSD.Moon.Vdg

open Plate

variable (p : Nat.Primes) {A B : DG}

theorem slice_mh (f : A.Hom B) (i) (x) :
    slice p B i ((mh_graded p f).slice i x) = Vrat.map p (f.slice i) (slice p A i x) := by
  apply Vrat.map_injective p (B.slice i).subtype Subtype.val_injective
  rw [val_slice, DG.Graded.coe_slice, val_mh, ← val_slice, Vrat.map_map, Vrat.map_map]
  rfl

end BSD.Moon.Vdg

end OAI.NumberTheory.BirchSwinnertonDyer
