module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ChangeOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Base change for complexes

A predicate on semilinear morphisms of complexes, and its quasi variant:
base change on cohomology. A flat base change is also a quasi base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T}
  {A B C D A' B' C' : DG} {i j k : ℤ}

namespace Hom

section Basic

variable [Module R A] [Module S B] {f : A.Hom B i}

theorem Semilinear.sl (hf : f.Semilinear σ) : IsSL σ f :=
  ⟨map_add f,hf⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsSL.semilinear (hf : IsSL σ f) : f.Semilinear σ :=
  hf.map_smul

/-- Base change on a homogeneous chain map. See `IsBC` for the general API. -/
abbrev BC (f : A.Hom B i) (σ : R →+* S) : Prop := IsBC σ f

namespace BC

theorem cast (hf : f.BC σ) (e : i = j) : (f.cast e).BC σ := hf

theorem neg (hf : f.BC σ) : (-f).BC σ :=
  hf.of_equiv (LinearEquiv.neg S) (fun _ => rfl)

theorem tw (hf : f.BC σ) (j) : (tw j f).BC σ := by
  unfold Plate.tw
  split
  · exact hf
  · exact hf.neg

theorem compose [Module T C] {g : B.Hom C j}
    (hg : g.BC τ) (hf : f.BC σ) : (g.compose f).BC (τ.comp σ) :=
  hg.comp hf

theorem comp₀ [Module T C] {g : B.Hom C} {f : A.Hom B}
    (hg : g.BC τ) (hf : f.BC σ) : (g.comp f).BC (τ.comp σ) :=
  hg.comp hf

end BC

variable [A.Linear R] [B.Linear S]

/-- Semilinear and inducing base change on cohomology. -/
structure QBC (f : A.Hom B i) (σ : R →+* S) : Prop where
  semilinear : f.Semilinear σ
  bc : f.H.BC σ

namespace QBC

theorem congr (hf : f.QBC σ) {g : A.Hom B j} (e : ∀ x, f x = g x) :
    g.QBC σ where
  semilinear := by intro r x; rw [← e, ← e, hf.semilinear]
  bc := hf.bc.congr (fun x => by
    obtain ⟨x,hx,rfl⟩ := A.exists_cl x
    simp [e])

theorem of_H (hf : f.H.BC σ) {g : A.Hom B j} (hg : g.Semilinear σ)
    (e : ∀ x, f.H x = g.H x) : g.QBC σ :=
  ⟨hg,hf.congr e⟩

theorem cast (hf : f.QBC σ) (e : i = j) : (f.cast e).QBC σ :=
  hf.congr (fun _ => rfl)

theorem neg (hf : f.QBC σ) : (-f).QBC σ :=
  ⟨hf.semilinear.neg,by rw [H_neg]; exact hf.bc.neg⟩

theorem tw (hf : f.QBC σ) (j) : (tw j f).QBC σ := by
  unfold Plate.tw
  split
  · exact hf
  · exact hf.neg

theorem qi (hf : f.QBC σ) (hσ : Bijective σ) : f.QI :=
  hf.bc.bijective hσ

theorem iff_qi (hf : f.Semilinear σ) (hσ : Bijective σ) :
    f.QBC σ ↔ f.QI :=
  ⟨fun h => h.qi hσ, fun h => ⟨hf,IsBC.of_bijective hσ.2 hf.H.sl h⟩⟩

theorem of_acyclic (hf : f.Semilinear σ) (a : A.Acyclic) (b : B.Acyclic) :
    f.QBC σ := by
  have := a.subsingleton
  have := b.subsingleton
  exact ⟨hf,IsBC.of_subsingleton _ _⟩

variable [Module T C] [C.Linear T] {g : B.Hom C j}

theorem compose (hg : g.QBC τ) (hf : f.QBC σ) :
    (g.compose f).QBC (τ.comp σ) :=
  ⟨hg.semilinear.compose hf.semilinear, by
    rw [H_compose]; exact hg.bc.compose hf.bc⟩

theorem of_compose (hf : f.QBC σ) (hg : g.Semilinear τ)
    (h : (g.compose f).QBC (τ.comp σ)) : g.QBC τ :=
  ⟨hg,hf.bc.of_comp hg.H.sl (by
    have := h.bc
    rw [H_compose] at this
    exact this)⟩

theorem of_compose_right (hg : g.QBC τ) (hτ : τ.FaithfullyFlat) (hf : f.Semilinear σ)
    (h : (g.compose f).QBC (τ.comp σ)) : f.QBC σ :=
  ⟨hf,hg.bc.of_comp_right hτ hf.H.sl (by
    have := h.bc
    rw [H_compose] at this
    exact this)⟩

theorem composeLeft {g : B.Hom C} (hg : g.QBC τ) (hf : f.QBC σ) :
    (g.composeLeft f).QBC (τ.comp σ) :=
  (hg.compose hf).congr (fun _ => rfl)

theorem composeRight {f : A.Hom B} (hg : g.QBC τ) (hf : f.QBC σ) :
    (g.composeRight f).QBC (τ.comp σ) :=
  (hg.compose hf).congr (fun _ => rfl)

theorem comp {g : B.Hom C} {f : A.Hom B} (hg : g.QBC τ) (hf : f.QBC σ) :
    (g.comp f).QBC (τ.comp σ) :=
  hg.composeRight hf

theorem comp_iff {g : B.Hom C} {f : A.Hom B} (hf : f.QBC σ) (hg : g.Semilinear τ) :
    (g.comp f).QBC (τ.comp σ) ↔ g.QBC τ :=
  ⟨fun h => hf.of_compose hg (h.congr (fun _ => rfl)), fun h => h.comp hf⟩

theorem comp_right_iff {g : B.Hom C} {f : A.Hom B} (hg : g.QBC τ)
    (hτ : τ.FaithfullyFlat) (hf : f.Semilinear σ) :
    (g.comp f).QBC (τ.comp σ) ↔ f.QBC σ :=
  ⟨fun h => hg.of_compose_right hτ hf (h.congr (fun _ => rfl)), hg.comp⟩

end QBC
end Basic

variable [Module R A] [Module R A'] [Module S B] [Module S B']
    [A.Linear R] [A'.Linear R] [B.Linear S] [B'.Linear S]

theorem QI.qbc {f : A.Hom A' i} (h : f.QI) (hf : f.Linear R) : f.QBC (.id R) :=
  (QBC.iff_qi hf bijective_id).mpr h

section

variable {l : ℤ} {f : A.Hom B i} {f' : A'.Hom B' j}
  {u : A.Hom A' k} {v : B.Hom B' l}

namespace QBC

theorem transport (hf : f.QBC σ) (hf' : f'.Semilinear σ)
    (hu : u.Linear R) (hv : v.Linear S) (qu : u.QI) (qv : v.QI)
    (e : ∀ x, v (f x) = f' (u x)) :
    f'.QBC σ :=
  ⟨hf',hf.bc.transport hu.H.sl hv.H.sl qu qv (H_comm e)⟩

theorem transport_back (hf' : f'.QBC σ) (hf : f.Semilinear σ)
    (hu : u.Linear R) (hv : v.Linear S) (qu : u.QI) (qv : v.QI)
    (e : ∀ x, v (f x) = f' (u x)) :
    f.QBC σ :=
  (qv.qbc hv).of_compose_right
    (RingHom.FaithfullyFlat.of_bijective bijective_id)
    hf ((hf'.compose (qu.qbc hu)).congr (fun x => (e x).symm))

theorem transport_iff (hf : f.Semilinear σ) (hf' : f'.Semilinear σ)
    (hu : u.Linear R) (hv : v.Linear S) (qu : u.QI) (qv : v.QI)
    (e : ∀ x, v (f x) = f' (u x)) :
    f.QBC σ ↔ f'.QBC σ :=
  ⟨fun h => h.transport hf' hu hv qu qv e, fun h => h.transport_back hf hu hv qu qv e⟩

theorem transfer_qi (hf : f.QBC σ) (hf' : f'.QBC σ)
    (hu : u.Linear R) (hv : v.Linear S) (e : ∀ x, v (f x) = f' (u x))
    (qu : u.QI) : v.QI :=
  hf.bc.transfer_bijective hf'.bc hu.H.map hv.H.map (H_comm e) qu

theorem qi_iff (hf : f.QBC σ) (hf' : f'.QBC σ)
    (hu : u.Linear R) (hv : v.Linear S) (e : ∀ x, v (f x) = f' (u x))
    (hσ : σ.FaithfullyFlat) : v.QI ↔ u.QI :=
  hf.bc.bijective_iff hf'.bc hu.H.map hv.H.map (H_comm e) hσ

theorem post_iff {f : A.Hom B} {v : B.Hom B'} (hf : f.QBC σ) (hv : v.Linear S) :
    (v.comp f).QBC σ ↔ v.QI :=
  (hf.comp_iff hv).trans (iff_qi hv bijective_id)

end QBC
end

section Flat

variable {f : A.Hom B i}

private theorem exact_cycles (A : DG) : Exact A.cycles.ι A.differential :=
  fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact cycle_coe x⟩

theorem BC.cycles (hf : f.BC σ) (hσ : σ.Flat) : f.cycles.BC σ :=
  IsBC.left_exact
    (A.cycles.ι_linear R).map (A.differential_linear R).map
    (B.cycles.ι_linear S).map (B.differential_linear S).map
    (exact_cycles A) (exact_cycles B)
    (fun _ => rfl) (by intro; simp)
    hσ A.cycles.injective_ι B.cycles.injective_ι hf (hf.tw i)

private def dCyclesLinear (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R] :
    A →ₗ[R] A.cycles.dg where
  toFun x := ⟨A.d x,cycle_d ..⟩
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' _ _ := Subtype.ext (d_smul ..)

variable (A R) in
private theorem exact_dCyclesLinear : Exact (dCyclesLinear A R) A.classMap := by
  intro x
  rw [classMap_eq_zero]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,rfl⟩

theorem BC.qbc_of_cycles (hf : f.BC σ) (hc : f.cycles.BC σ) :
    f.QBC σ := by
  refine ⟨hf.semilinear, IsBC.right_exact
    (dCyclesLinear A R) (A.classMap_linear R).map
    (dCyclesLinear B S) (B.classMap_linear S).map
    (exact_dCyclesLinear _ _) (exact_dCyclesLinear _ _)
    ?_ (fun x => (f.H_classMap x).symm)
    A.surjective_classMap B.surjective_classMap (hf.tw i) hc⟩
  intro x
  apply Subtype.ext
  change B.d (Plate.tw i f x) = f (A.d x)
  simp

theorem BC.qbc (hf : f.BC σ) (hσ : σ.Flat) : f.QBC σ :=
  hf.qbc_of_cycles (hf.cycles hσ)

theorem BC.H (hf : f.BC σ) (hσ : σ.Flat) : f.H.BC σ :=
  (hf.qbc hσ).bc

end Flat
end Hom

section Slice

open Filter

variable [Module R A] [Module S B] [A.Linear R] [B.Linear S] {f : A.Hom B i}

private def inclPiece (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R] (i : ℤ) :
    A.slice i →ₗ[R] A where
  __ := (A.slice i).subtype
  map_smul' _ _ := rfl

variable (A R) in
private theorem inclPiece_left (i) :
    LeftInverse (A.sliceProjLinear R i) (inclPiece A R i) :=
  fun x => Subtype.ext x.prop

theorem sum_part_eventually_equiv (e : ℤ ≃ ℤ) (x : A) :
    ∀ᶠ s : Finset ℤ in atTop, ∑ i ∈ s, A.part (e i) x = x := by
  apply (eventually_ge_atTop ((A.supp x).map e.symm.toEmbedding)).mono
  intro s hs
  have h : A.supp x ⊆ s.map e.toEmbedding := by
    intro i hi
    exact Finset.mem_map.mpr ⟨_,hs (Finset.mem_map.mpr ⟨i,hi,rfl⟩),e.apply_symm_apply i⟩
  simpa using sum_part_of_superset h

variable (A R) in
private theorem sum_piece_equiv (e : ℤ ≃ ℤ) (x : A) :
    ∀ᶠ s : Finset ℤ in atTop,
      ∑ i ∈ s, inclPiece A R (e i) (A.sliceProjLinear R (e i) x) = x :=
  sum_part_eventually_equiv e x

namespace Hom

theorem BC.sliceMap (hf : f.BC σ) (j k e) : IsBC σ (f.sliceMap j k e) := by
  subst k
  exact hf.of_retract (inclPiece A R j) (A.sliceProjLinear R j)
    (inclPiece B S (j+i)) (B.sliceProjLinear S (j+i))
    (inclPiece_left _ _ _) (inclPiece_left _ _ _)
    (fun _ => rfl) (fun x => Subtype.ext (f.map_part j x).symm)

variable (f) in
theorem bc_iff_sliceMap :
    f.BC σ ↔ ∀ j, IsBC σ (f.sliceMap j (j+i) rfl) :=
  ⟨fun h j => h.sliceMap j _ rfl, fun h =>
    IsBC.of_sum (A.sliceProjLinear R) (inclPiece A R)
      (fun j => B.sliceProjLinear S (j+i)) (fun j => inclPiece B S (j+i))
      (sum_piece_equiv R A (.refl _)) (sum_piece_equiv S B (.addRight i))
      h (fun j x => Subtype.ext (f.map_part j x).symm)
      (fun _ _ => rfl)⟩

theorem BC.slice {f : A.Hom B} (hf : f.BC σ) (j) : IsBC σ (f.slice j) :=
  hf.sliceMap j j (add_zero _)

theorem bc_iff_slice (f : A.Hom B) :
    f.BC σ ↔ ∀ j, IsBC σ (f.slice j) := by
  refine ⟨BC.slice, fun h => (bc_iff_sliceMap f).mpr (fun j => ?_)⟩
  suffices ∀ k (e : j + 0 = k), IsBC σ (f.sliceMap j k e) from this _ _
  intro k e
  obtain rfl : j = k := by simpa using e
  exact h j

theorem QBC.Hi {f : A.Hom B} (hf : f.QBC σ) (j) : IsBC σ (f.Hi j) :=
  hf.bc.slice j

theorem qbc_iff_Hi {f : A.Hom B} (hf : f.Semilinear σ) :
    f.QBC σ ↔ ∀ j, IsBC σ (f.Hi j) :=
  ⟨QBC.Hi, fun h => ⟨hf,(f.H.bc_iff_slice).mpr h⟩⟩

omit [A.Linear R] in
theorem BC.vanishes (hf : f.BC σ) (h : A.Vanishes j) :
    B.Vanishes (j+i) := by
  intro x hx
  rw [← hx.eq]
  clear hx
  induction x using hf.induction with
  | smul s x => rw [part_smul,← f.map_part, h (deg_part ..), map_zero, smul_zero]
  | add _ _ h k => rw [map_add,h,k,add_zero]

omit [A.Linear R] in
theorem BC.vanishes_iff (hf : f.BC σ) (hσ : σ.FaithfullyFlat) :
    B.Vanishes (j+i) ↔ A.Vanishes j :=
  ⟨fun h _ hx => hf.injective hσ ((h (f.deg hx)).trans (map_zero f).symm), hf.vanishes⟩

theorem QBC.acyclic (hf : f.QBC σ) (h : A.Acyclic) : B.Acyclic := by
  rw [acyclic_iff_vanishes] at h ⊢
  intro j
  simpa using hf.bc.vanishes (h (j-i))

theorem QBC.acyclic_iff (hf : f.QBC σ) (hσ : σ.FaithfullyFlat) :
    B.Acyclic ↔ A.Acyclic := by
  refine ⟨fun h => ?_, hf.acyclic⟩
  rw [acyclic_iff_vanishes] at h ⊢
  exact fun _ => (hf.bc.vanishes_iff hσ).mp (h _)

end Hom
end Slice

namespace Hom.BC

variable [Module R A] [Module S B] [Module T C] [B.Linear S] [C.Linear T]
  {f : A.Hom B} {g : A.Hom C i}
  (hf : f.BC σ) (τ : S →+* T) (hg : g.Semilinear (τ.comp σ))

/-- Extend a chain map through a base change. -/
def extendHom : B.Hom C i where
  __ := (hf.liftₛₗ τ hg.map).toAddMonoidHom
  map_deg j y hy := by
    let u := hf.liftₛₗ τ hg.map
    have h (z) : C.part (j+i) (u z) = u (B.part j z) := by
      induction z using hf.induction with
      | smul => simp [u,part_smul]
      | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    change C.part (j+i) (u y) = u y
    rw [h,hy.eq]
  d_map y := by
    let u := hf.liftₛₗ τ hg.map
    change C.d (u y) = Plate.tw i (u (B.d y))
    induction y using hf.induction with
    | smul => simp [u,d_smul,smul_tw]
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add,tw_add]

@[simp] theorem extendHom_apply (x) : hf.extendHom τ hg (f x) = g x :=
  hf.liftₛₗ_apply τ hg.map x

theorem extendHom_semilinear : (hf.extendHom τ hg).Semilinear τ :=
  (hf.liftₛₗ τ hg.map).map_smulₛₗ

end Hom.BC

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
