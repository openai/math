module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Tensor and flatness

Exactness for tensor of homogeneous maps; cohomology of tensoring
a flat complex with zero differential.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function
open scoped TensorProduct

variable {R S : Type} [CommRing R] [CommRing S]
  {A B C D : DG} {i j k : ℤ} [Module R A] [Module R B]
  [A.Linear R] [B.Linear R] [Module R C] [Module R D] [C.Linear R] [D.Linear R]

namespace tensor

variable (D) {f : A.Hom B i} {g : B.Hom C j} (hf : f.Linear R) (hg : g.Linear R)

theorem swap_mapLeft (z) :
    swap R B D (mapLeft R D f hf z) = mapRight R D f hf (swap R A D z) := by
  induction z using degree_induction with
  | deg _ _ _ _ hx _ =>
    rw [mapLeft_tmul,swap_tmul_left _ _ _ (f.deg hx),swap_tmul_left _ _ _ hx,mapRight_tmul,
      add_comm,par_add]
  | add _ _ h h' => simp [h,h']

theorem swap_mapRight (z) :
    swap R D B (mapRight R D f hf z) = mapLeft R D f hf (swap R D A z) := by
  apply (bijective_swap R B D).1
  rw [swap_swap,swap_mapLeft,swap_swap]

theorem mapLeft_rTensor :
    ⇑(mapLeft R D f hf) = ⇑(hf.map.rTensor D) := by
  funext z
  induction z using induction with
  | tmul =>
    rw [mapLeft_tmul]
    exact (LinearMap.rTensor_tmul D hf.map ..).symm
  | add x y h h' =>
    rw [map_add,h,h']
    exact (map_add (hf.map.rTensor D) x y).symm

theorem mapRight_lTensor {f : A.Hom B} (hf : f.Linear R) :
    ⇑(mapRight R D f hf) = ⇑(hf.map.lTensor D) := by
  funext z
  induction z using induction with
  | tmul =>
    simp only [mapRight_tmul]
    exact (LinearMap.lTensor_tmul D hf.map ..).symm
  | add x y h h' =>
    rw [map_add,h,h']
    exact (map_add (hf.map.lTensor D) x y).symm

theorem surj_mapLeft (h : Surjective f) : Surjective (mapLeft R D f hf) :=
  map_surjective f D.id _ hf (id_linear D R) h surjective_id

theorem surj_mapRight (h : Surjective f) : Surjective (mapRight R D f hf) :=
  map_surjective D.id f _ (id_linear D R) hf surjective_id h

theorem inj_mapRight_of_left (h : Injective (mapLeft R D f hf)) :
    Injective (mapRight R D f hf) := by
  intro x y e
  apply (bijective_swap R D A).1
  apply h
  rw [← swap_mapRight,← swap_mapRight,e]

theorem exact_left_iff_right :
    Exact (mapLeft R D f hf) (mapLeft R D g hg) ↔
      Exact (mapRight R D f hf) (mapRight R D g hg) :=
  exact_equiv (swap R A D) (swap R B D) (swap R C D)
    (fun x => (swap_mapLeft D hf x).symm) (fun x => (swap_mapLeft D hg x).symm)
    (bijective_swap ..).2 (bijective_swap ..) (bijective_swap ..).1

theorem rexact_mapLeft (h : Exact f g) (s : Surjective g) :
    Exact (mapLeft R D f hf) (mapLeft R D g hg) := by
  rw [mapLeft_rTensor,mapLeft_rTensor]
  exact rTensor_exact D (f:=hf.map) (g:=hg.map) h s

theorem rexact_mapRight (h : Exact f g) (s : Surjective g) :
    Exact (mapRight R D f hf) (mapRight R D g hg) :=
  (exact_left_iff_right D hf hg).mp (rexact_mapLeft D hf hg h s)

theorem bij_mapLeft (h : Bijective f) : Bijective (mapLeft R D f hf) := by
  rw [mapLeft_rTensor]
  exact ((LinearEquiv.ofBijective hf.map h).rTensor D).bijective

theorem bij_mapRight (h : Bijective f) : Bijective (mapRight R D f hf) :=
  ⟨inj_mapRight_of_left D hf (bij_mapLeft D hf h).1,surj_mapRight D hf h.2⟩

variable {D} in
theorem bij_mapL {g : C.Hom D j} (hg : g.Linear R) (h : Bijective f) (k : Bijective g) :
    Bijective (mapL R f g hf hg) := by
  have e : ⇑(mapL R f g hf hg) = mapLeft R D f hf ∘ mapRight R A g hg :=
    funext (mapL_apply R f g hf hg)
  rw [e]
  exact (bij_mapLeft D hf h).comp (bij_mapRight A hg k)

omit [C.Linear R] in
include hg in
theorem inj_mapLeft_of_quot [Module.Flat R C]
    (h : Injective f) (e : Exact f g) (s : Surjective g) :
    Injective (mapLeft R D f hf) := by
  rw [mapLeft_rTensor,← LinearMap.lTensor_inj_iff_rTensor_inj]
  exact LinearMap.lTensor_injective_of_exact_of_flat hg.map s hf.map h e D

variable [Module.Flat R D]

theorem inj_mapLeft (h : Injective f) : Injective (mapLeft R D f hf) := by
  rw [mapLeft_rTensor]
  exact Module.Flat.rTensor_preserves_injective_linearMap hf.map h

theorem inj_mapRight (h : Injective f) : Injective (mapRight R D f hf) :=
  inj_mapRight_of_left D hf (inj_mapLeft D hf h)

theorem exact_mapLeft (h : Exact f g) :
    Exact (mapLeft R D f hf) (mapLeft R D g hg) := by
  rw [mapLeft_rTensor,mapLeft_rTensor]
  exact Module.Flat.rTensor_exact D (f:=hf.map) (g:=hg.map) h

theorem exact_mapRight (h : Exact f g) :
    Exact (mapRight R D f hf) (mapRight R D g hg) :=
  (exact_left_iff_right D hf hg).mp (exact_mapLeft D hf hg h)

end tensor

namespace SES

open tensor
variable (D) {f : A.Hom B} {g : B.Hom C}
  (s : SES f g) (hf : f.Linear R) (hg : g.Linear R)
include s

theorem tensorLeft [Module.Flat R D] : SES (mapLeft R D f hf) (mapLeft R D g hg) :=
  ⟨inj_mapLeft D hf s.injective,exact_mapLeft D hf hg s.exact,surj_mapLeft D hg s.surjective⟩

theorem tensorRight [Module.Flat R D] : SES (mapRight R D f hf) (mapRight R D g hg) :=
  ⟨inj_mapRight D hf s.injective,exact_mapRight D hf hg s.exact,surj_mapRight D hg s.surjective⟩

theorem tensorLeft_of_quot [Module.Flat R C] : SES (mapLeft R D f hf) (mapLeft R D g hg) :=
  ⟨inj_mapLeft_of_quot D hf hg s.injective s.exact s.surjective,
    rexact_mapLeft D hf hg s.exact s.surjective,surj_mapLeft D hg s.surjective⟩

theorem tensorRight_of_quot [Module.Flat R C] : SES (mapRight R D f hf) (mapRight R D g hg) :=
  ⟨inj_mapRight_of_left D hf (s.tensorLeft_of_quot D hf hg).injective,
    rexact_mapRight D hf hg s.exact s.surjective,surj_mapRight D hg s.surjective⟩

end SES

section Kappa

variable (R A B)

/-- Künneth map. -/
def kappa : (tensor R A.H B.H).Hom (tensor R A B).H :=
  (tmul R A B).H.liftTensor (tmul_bilinear R A B).H.balanced

@[simp] theorem kappa_tmul (x y) :
    kappa R A B (tmul R A.H B.H x y) = (tmul R A B).H x y := by simp [kappa]

theorem kappa_linear : (kappa R A B).Linear R :=
  (tmul_bilinear R A B).H.linear_liftTensor

/-- Variant with a zero-differential first factor. -/
def kappaLeft (a : ∀ x, A.Cycle x) : (tensor R A B.H).Hom (tensor R A B).H :=
  (kappa R A B).comp (tensor.mapLeft R B.H (A.classIso a) (A.classIso_linear R a))

theorem kappaLeft_tmul (a x y) :
    kappaLeft R A B a (tmul R A B.H x y) = (tmul R A B).H (A.cl x (a x)) y := by
  simp [kappaLeft]

theorem kappaLeft_linear (a) : (kappaLeft R A B a).Linear R :=
  fun r x => by
    unfold kappaLeft
    rw [Hom.comp_apply,Hom.comp_apply,(tensor.mapLeft_linear _ _ _ _).map_smul,(kappa_linear _ _ _).map_smul]
    rfl

theorem kappaLeft_bijective_iff (a) :
    Bijective (kappaLeft R A B a) ↔ Bijective (kappa R A B) :=
  (tensor.bij_mapLeft B.H (A.classIso_linear R a) (A.bijective_classIso a)).of_comp_iff _

variable {R A B}
open tensor

-- avoid reusing C D section vars with Module R when semilinear
theorem kappa_map {C' D' : DG} [Module S C'] [Module S D'] [C'.Linear S] [D'.Linear S]
    (f : A.Hom C' i) (g : B.Hom D' j) (σ : R →+* S) (hf : f.Semilinear σ) (hg : g.Semilinear σ) (z) :
    kappa S C' D' (tensor.map f.H g.H σ hf.H hg.H z) =
      (tensor.map f g σ hf hg).H (kappa R A B z) := by
  induction z using tensor.induction with
  | tmul x y =>
    induction x using H_induction
    induction y using H_induction
    simp
  | add _ _ h h' => simp [h,h']

theorem kappa_mapL (f : A.Hom C i) (g : B.Hom D j) (hf : f.Linear R) (hg : g.Linear R) (z) :
    kappa R C D (mapL R f.H g.H hf.H hg.H z) = (mapL R f g hf hg).H (kappa R A B z) :=
  kappa_map ..

variable (B) in
theorem kappa_mapLeft (f : A.Hom C i) (hf : f.Linear R) (z) :
    kappa R C B (mapLeft R B.H f.H hf.H z) = (mapLeft R B f hf).H (kappa R A B z) := by
  induction z using tensor.induction with
  | tmul x y =>
    induction x using H_induction
    induction y using H_induction
    simp
  | add _ _ h h' => simp [h,h']

variable (A) in
theorem kappa_mapRight (g : B.Hom C j) (hg : g.Linear R) (z) :
    kappa R A C (mapRight R A.H g.H hg.H z) = (mapRight R A g hg).H (kappa R A B z) := by
  induction z using tensor.induction with
  | tmul x y =>
    induction x using H_induction
    induction y using H_induction
    simp
  | add _ _ h h' => simp [h,h']

variable (R A B)

theorem kappa_swap (z) :
    kappa R B A (swap R A.H B.H z) = (swap R A B).H (kappa R A B z) := by
  induction z using tensor.degree_induction with
  | deg i j x y dx _ =>
    rw [swap_tmul_left _ _ _ dx]
    obtain ⟨x,hx,d,rfl⟩ := dx.exists_cl
    obtain ⟨y,hy,rfl⟩ := B.exists_cl y
    simp [Pair.flip_left _ d]
  | add _ _ h h' => simp [h,h']

theorem kappa_bijective_comm :
    Bijective (kappa R A B) ↔ Bijective (kappa R B A) := by
  have e : kappa R B A ∘ swap R A.H B.H = (swap R A B).H ∘ kappa R A B :=
    funext (kappa_swap R A B)
  rw [← (bijective_swap R A.H B.H).of_comp_iff (kappa R B A),e,
    ((swap R A B).qi_of_bijective (bijective_swap ..)).bijective.of_comp_iff']

end Kappa

namespace tensor

variable (R A B)

theorem d_of_left (a : ∀ x, A.Cycle x) (z) :
    (tensor R A B).d z = mapRight R A B.differential (B.differential_linear R) z := by
  induction z using induction with
  | tmul x y => simp [(a x).eq]
  | add _ _ h h' => simp [h,h']

theorem cycles_of_left [Module.Flat R A] (a : ∀ x, A.Cycle x) (z) :
    (tensor R A B).Cycle z ↔
      ∃ t, mapRight R A B.cycles.ι (B.cycles.ι_linear R) t = z := by
  rw [Cycle,d_of_left _ _ _ a]
  exact exact_mapRight A (B.cycles.ι_linear R) (B.differential_linear R)
    (exact_iff_range.mpr ((Sub.range_ι _).trans (Sub.ext fun _ => Iff.rfl))) z

theorem cycle (a : ∀ x, A.Cycle x) (b : ∀ x, B.Cycle x) (z) : (tensor R A B).Cycle z := by
  induction z using induction with
  | tmul => exact (tmul R A B).cycle (a _) (b _)
  | add _ _ h h' => exact h.add h'

end tensor

section FlatLeft

open tensor
variable (R A B)

theorem kappaLeft_classMap (a : ∀ x, A.Cycle x) (z) :
    kappaLeft R A B a (mapRight R A B.classMap (B.classMap_linear R) z) =
      (mapRight R A B.cycles.ι (B.cycles.ι_linear R)).H
        ((tensor R A B.cycles.dg).cl z (tensor.cycle R A _ a (fun _ => d_cycles _) z)) := by
  induction z using tensor.induction with
  | tmul => simp [kappaLeft_tmul,classMap_apply]
  | add x y h h' =>
    rw [map_add,map_add,h,h',← map_add,← cl_add]

theorem bijective_kappaLeft [Module.Flat R A] (a : ∀ x, A.Cycle x) :
    Bijective (kappaLeft R A B a) := by
  constructor
  · let d := B.differential.codRestrict B.cycles (cycle_d B)
    have dl : d.Linear R := (B.differential_linear R).codRestrict _ _
    have di (t) : mapRight R A B.cycles.ι (B.cycles.ι_linear R) (mapRight R A d dl t) =
        (tensor R A B).d t := by
      rw [d_of_left _ _ _ a]
      induction t using tensor.induction with
      | tmul => simp [d]
      | add _ _ h h' => simp [h,h']
    rw [injective_iff_map_eq_zero]
    intro z h
    obtain ⟨z,rfl⟩ := surj_mapRight A (B.classMap_linear R) B.surjective_classMap z
    rw [kappaLeft_classMap,Hom.H_cl,cl_eq_zero] at h
    obtain ⟨t,e⟩ := h
    obtain rfl : mapRight R A d dl t = z :=
      inj_mapRight A (B.cycles.ι_linear R) B.cycles.injective_ι ((di t).trans e)
    clear e
    induction t using tensor.induction with
    | tmul x y =>
      have hy : B.classMap (d y) = 0 := cl_d B y
      simp [hy]
    | add _ _ h h' => simp [h,h']
  · intro z
    obtain ⟨z,hz,rfl⟩ := (tensor R A B).exists_cl z
    obtain ⟨z,rfl⟩ := (cycles_of_left R A B a z).mp hz
    exact ⟨mapRight R A B.classMap (B.classMap_linear R) z,by rw [kappaLeft_classMap,Hom.H_cl]⟩

end FlatLeft

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
