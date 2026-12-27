module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Graph


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

variable {P : Probe.{u}} {X Y : Lat P}

/-- Model of the archimedean image of a lattice arrow. -/
structure Image (f : X ⟶ Y) where
  arch : Ban ℝ P
  proj' : X.arch ⟶ arch
  incl' : arch ⟶ Y.arch
  fac' : proj' ≫ incl' = f.arch
  epi : Epi proj'.hom
  mono : Mono incl'.hom
  ball_eq (r : ℝ) : arch.ball r = (Y.arch.ball r).preimage incl'.hom

namespace Image

attribute [instance] epi mono

variable {f : X ⟶ Y} (I : Image f)

@[reassoc (attr := simp)]
theorem proj_incl_hom : I.proj'.hom ≫ I.incl'.hom = f.arch.hom := by
  rw [← Ban.comp_hom, I.fac']

/-- The underlying subgroup. -/
def disc : P.RAb := image (f.left ≫ X.incl ≫ I.proj'.hom)

variable [P.Saturated]

theorem isLatticeMap :
    IsLatticeMap (image.ι (f.left ≫ X.incl ≫ I.proj'.hom)) := by
  exact ImageImpl.isLatticeMap f I.proj' I.incl' I.fac'

/-- The lattice `fX ∩ Y` in the image. -/
@[instance_reducible] def lat : Lat P where
  arch := I.arch
  disc := I.disc
  incl := image.ι (f.left ≫ X.incl ≫ I.proj'.hom)
  isLatticeMap := I.isLatticeMap

def cover : f.Dom ⟶ I.lat.disc := factorThruImage (f.left ≫ X.incl ≫ I.proj'.hom)

instance : Epi I.cover :=
  inferInstanceAs (Epi (factorThruImage (f.left ≫ X.incl ≫ I.proj'.hom)))

@[reassoc (attr := simp)]
theorem cover_incl : I.cover ≫ I.lat.incl = f.left ≫ X.incl ≫ I.proj'.hom :=
  image.fac _

variable {U : P.C}

private theorem mem {x : X.arch.obj U} (hx : X.L x) (hy : Y.L (f.arch.hom x)) :
    I.lat.L (I.proj'.hom x) := by
  obtain ⟨x, rfl⟩ := (mem_L_iff _).mp hx
  obtain ⟨z, rfl⟩ := (f.exists_left_iff _).mpr hy
  exact (mem_L_iff _).mpr ⟨_, congr_apply I.cover_incl z⟩

theorem L_iff (z : I.lat.arch.obj U) :
    I.lat.L z ↔ Y.L (I.incl'.hom z) ∧ X.L.image I.proj'.hom z := by
  constructor
  · intro hz
    obtain ⟨z, rfl⟩ := (mem_L_iff _).mp hz
    have hh := (epi_iff I.cover).mp inferInstance z
    constructor
    · apply Y.L.of_loc
      apply hh.mono
      rintro V a ⟨v, hv⟩
      rw [PreAb.Hom.natural, PreAb.Hom.natural, ← hv,
        ← RAb.comp_apply, ← RAb.comp_apply, cover_incl_assoc]
      rw [I.proj_incl_hom, ← f.right_incl]
      exact incl_mem _
    · rw [Part.image_apply]
      apply hh.mono
      rintro V a ⟨v, hv⟩
      rw [PreAb.Hom.natural, ← hv]
      exact ⟨_, incl_mem _, (congr_apply I.cover_incl v).symm⟩
  · rintro ⟨hz, hx⟩
    apply I.lat.L.of_loc
    rw [Part.image_apply] at hx
    apply hx.mono
    rintro V a ⟨x, hx, h⟩
    erw [← h]
    apply I.mem hx
    rw [← I.proj_incl_hom, RAb.comp_apply, h, ← PreAb.Hom.natural]
    exact Y.L.res a hz

theorem proj_mem_iff {x : X.arch.obj U} (hx : X.L x) :
    I.lat.L (I.proj'.hom x) ↔ Y.L (f.arch.hom x) := by
  rw [I.L_iff, ← RAb.comp_apply, I.proj_incl_hom, and_iff_left (Part.mem_image _ hx)]

/-- Inclusion is integral. -/
theorem incl_le : I.lat.L ≤ Y.L.preimage I.incl'.hom :=
  fun _ _ hx ↦ ((I.L_iff _).mp hx).1

/-- Inclusion as a lattice morphism. -/
def incl : I.lat ⟶ Y := ⟨I.incl', rational_of_le I.incl_le⟩

@[simp] theorem incl_arch : I.incl.arch = I.incl' := rfl

@[simp] theorem integral_incl : I.incl.Integral :=
  I.incl.integral_iff_le.mpr I.incl_le

/-- Denominator cost of a map to the image lattice agreeing with
one to the target on lattice inputs. -/
private theorem D_le_of_mem {u : X.arch ⟶ I.arch} {v : X.arch ⟶ Y.arch}
    (h : ∀ {V : P.C} (x : X.arch.obj V), X.L x →
      Y.L (v.hom x) → I.lat.L (u.hom x)) :
    D X I.lat u ≤ D X Y v :=
  D_le fun _ hx ↦ le_trans (cost_mono fun g ↦ h _ (X.L.res g hx)) (cost_le_D _ hx)

/-- Rationality for projection. -/
theorem rational_proj : Rational X I.lat I.proj' where
  ne_top := ne_top_of_le_ne_top f.rational.ne_top (I.D_le_of_mem (fun _ ↦ I.mem))
  maps := by
    intro V x hx
    change I.lat.QL _
    rw [QL_iff]
    apply (QL_iff.mp (f.rational.maps hx)).mono
    rintro W a ⟨m, hm, h⟩
    refine ⟨m, hm, ?_⟩
    simpa using I.mem (L_nsmul m (X.L.res a hx)) (by simpa using h)

/-- Projection as a lattice morphism. -/
def proj : X ⟶ I.lat := ⟨I.proj', I.rational_proj⟩

@[simp] theorem proj_arch : I.proj.arch = I.proj' := rfl

@[reassoc (attr := simp)]
theorem fac : I.proj ≫ I.incl = f := hom_ext I.fac'

@[simp]
theorem denom_nsmul_proj (n : ℕ) : (n • I.proj).denom = (n • f).denom := by
  apply le_antisymm
  · apply I.D_le_of_mem
    intro V x hx h
    simpa using I.mem (L_nsmul n hx) (by simpa using h)
  · simpa using denom_comp_le_left (n • I.proj) I.integral_incl

@[simp]
theorem denom_proj : I.proj.denom = f.denom := by
  simpa using I.denom_nsmul_proj 1

@[simp]
theorem integral_proj : I.proj.Integral ↔ f.Integral := by
  rw [I.proj.integral_iff_denom, f.integral_iff_denom, I.denom_proj]

@[reassoc (attr := simp)]
theorem cover_incl_disc : I.cover ≫ I.incl.disc I.integral_incl = f.right := by
  rw [← cancel_mono Y.incl]
  simp

instance : Mono I.incl.arch.hom := I.mono

instance : Mono (I.incl.disc I.integral_incl) :=
  mono_of_mono_fac (Hom.disc_incl I.integral_incl)

instance (h : I.proj.Integral) : Epi (I.proj.disc h) := by
  have : f.left ≫ I.proj.disc h = I.cover := by
    rw [← cancel_mono I.lat.incl]
    simp
  exact epi_of_epi_fac this

instance : Epi I.proj.arch.hom := I.epi

end Image

theorem mono_of_mono_arch (f : X ⟶ Y) [Mono f.arch.hom] : Mono f where
  right_cancellation _ _ e :=
    hom_ext (Ban.hom_ext ((cancel_mono f.arch.hom).mp
      (congrArg (fun u ↦ u.arch.hom) e)))

theorem epi_of_epi_arch (f : X ⟶ Y) [Epi f.arch.hom] : Epi f where
  left_cancellation _ _ e :=
    hom_ext (Ban.hom_ext ((cancel_epi f.arch.hom).mp
      (congrArg (fun u ↦ u.arch.hom) e)))

namespace Image

variable [P.Saturated]

instance {f : X ⟶ Y} (I : Image f) : Mono I.incl := mono_of_mono_arch _
instance {f : X ⟶ Y} (I : Image f) : Epi I.proj := epi_of_epi_arch _

variable {f : X ⟶ X} (I : Image f) (hf : f ≫ f = f)
include hf

@[reassoc]
theorem incl_proj : I.incl ≫ I.proj = 𝟙 _ := by
  rw [← cancel_epi I.proj, ← cancel_mono I.incl]
  simpa only [Category.assoc, Category.id_comp, I.fac, I.fac_assoc] using hf

theorem L_iff_of_idempotent {U : P.C} (z : I.lat.arch.obj U) :
    I.lat.L z ↔ X.L (I.incl'.hom z) := by
  rw [I.L_iff, and_iff_left_iff_imp]
  intro hz
  have hh : I.incl'.hom ≫ I.proj'.hom = 𝟙 _ :=
    congrArg (fun g ↦ g.arch.hom) (I.incl_proj hf)
  simpa only [← RAb.comp_apply, hh, RAb.id_apply] using Part.mem_image I.proj'.hom hz

end Image
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
