module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Extension

/-!
# Graded mixed Hodge structures

The DG language treats graded objects as single groups. Here
we translate between mixed Hodge structures on the total and
on the slices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG.MH
open Hodge

variable {A B C : DG} {i j k : ℤ}
variable [Module ℂ A] [A.Linear ℂ] [Module ℂ B] [B.Linear ℂ]
  [Module ℂ C] [C.Linear ℂ]
variable {M : A.MH} {N : B.MH} {O : C.MH}

/-! ## Bounded structure -/

abbrev Regular (M : A.MH) := M.hodge.Regular

abbrev Bounded (M : A.MH) := M.hodge.Bounded

theorem regular_iff :
    M.Regular ↔ Monotone M.W ∧ Antitone M.F ∧ Antitone M.G :=
  ⟨fun h => ⟨h.w_mono,h.f_anti,h.g_anti⟩,fun ⟨w,f,g⟩ => ⟨w,f,g⟩⟩

@[simp] theorem hodge_w_eq_bot :
    M.hodge.W i = ⊥ ↔ M.W i = ⊥ := by
  rw [eq_bot_iff,eq_bot_iff]
  rfl

@[simp] theorem hodge_w_eq_top :
    M.hodge.W i = ⊤ ↔ M.W i = ⊤ := by
  rw [eq_top_iff,eq_top_iff]
  rfl

@[simp] theorem hodge_f_eq_bot :
    M.hodge.F i = ⊥ ↔ M.F i = ⊥ := by
  rw [eq_bot_iff,eq_bot_iff]
  rfl

@[simp] theorem hodge_f_eq_top :
    M.hodge.F i = ⊤ ↔ M.F i = ⊤ := by
  rw [eq_top_iff,eq_top_iff]
  rfl

@[simp] theorem hodge_g_eq_bot :
    M.hodge.G i = ⊥ ↔ M.G i = ⊥ := by
  rw [eq_bot_iff,eq_bot_iff]
  rfl

@[simp] theorem hodge_g_eq_top :
    M.hodge.G i = ⊤ ↔ M.G i = ⊤ := by
  rw [eq_top_iff,eq_top_iff]
  rfl

theorem bounded_iff :
    M.Bounded ↔ M.Regular ∧
      (∃ i, M.W i = ⊥) ∧ (∃ i, M.W i = ⊤) ∧
      (∃ i, M.F i = ⊥) ∧ (∃ i, M.F i = ⊤) ∧
      (∃ i, M.G i = ⊥) ∧ (∃ i, M.G i = ⊤) := by
  simp only [← hodge_w_eq_bot, ← hodge_w_eq_top, ← hodge_f_eq_bot, ← hodge_f_eq_top,
    ← hodge_g_eq_bot, ← hodge_g_eq_top]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩, fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩

theorem IsMHC.bounded (h : M.IsMHC) : M.Bounded :=
  bounded_iff.mpr ⟨⟨h.w_mono,h.f_anti,h.g_anti⟩,h.w_bot,h.w_top,
    h.f_bot,h.f_top,h.g_bot,h.g_top⟩

theorem Bounded.sub (h : M.Bounded) (s : A.Sub) [s.Linear ℂ] : (M.sub s).Bounded :=
  (M.hodge.reflects_comap (s.ι_linear ℂ).map).bounded h s.injective_ι

variable {σ : ℂ →+* ℂ}

theorem Bounded.map (h : M.Bounded) [RingHomSurjective σ]
    (f : A.Hom B k) (hf : f.Semilinear σ) (surj : Surjective f) :
    (M.map f hf).Bounded :=
  Hodge.Bounded.map h hf.map surj

theorem Bounded.quot (h : M.Bounded) (s : A.Sub) [s.Linear ℂ] : (M.quot s).Bounded :=
  h.map _ _ s.surjective_mkQ

theorem Regular.coh (h : M.Regular) : M.coh.Regular where
  w_mono := decal_mono (W := M.W) h.w_mono
  f_anti _ _ e := Sub.hIm_mono (show M.F _ ≤ M.F _ from h.f_anti e)
  g_anti _ _ e := Sub.hIm_mono (show M.G _ ≤ M.G _ from h.g_anti e)

theorem Bounded.coh (h : M.Bounded) (l : A.H.BddBelow) (u : A.H.BddAbove) : M.coh.Bounded := by
  obtain ⟨r,⟨_,wb⟩,⟨_,wt⟩,fb,ft,gb,gt⟩ := bounded_iff.mp h
  refine bounded_iff.mpr ⟨r.coh,?_,?_,?_,?_,?_,?_⟩
  · exact l.elim fun _ h' => ⟨_, decal_bot (W := M.W) r.w_mono wb h'⟩
  · exact u.elim fun _ h' => ⟨_, decal_top (W := M.W) r.w_mono wt h'⟩
  · exact fb.imp fun i e => by simp [coh_f,e]
  · exact ft.imp fun i e => by simp [coh_f,e]
  · exact gb.imp fun i e => by simp [coh_g,e]
  · exact gt.imp fun i e => by simp [coh_g,e]

/-! ## Slices -/

theorem reflects_slice (M : A.MH) (i) :
    (M.slice i).Reflects M.hodge (A.slice i).subtype :=
  M.hodge.reflects_sub (A.sliceSubmodule ℂ i)

theorem into_sliceProj (M : A.MH) (i) :
    M.hodge.Into (M.slice i) (A.sliceProj i) :=
  (M.reflects_slice i).cancel (M.into_part i)

theorem Good.part_op (h : M.Good) (a i x) :
    A.part i (M.hodge.op a x) = M.hodge.op a (A.part i x) :=
  (Filtered.op (u := { A.part i with map_smul' := A.part_smul i }) (M.into_part i) h h a x).symm

theorem Good.deg_op (h : M.Good) (a) {x} (hx : A.Deg i x) :
    A.Deg i (M.hodge.op a x) :=
  (h.part_op ..).trans (congrArg _ hx.eq)

theorem Good.d_op (h : M.Good) (a x) :
    A.d (M.hodge.op a x) = M.hodge.op a (A.d x) :=
  (Filtered.op (u := { A.d with map_smul' := A.d_smul }) M.into_d h h a x).symm

theorem Good.swap_mh (h : M.Good) : M.swap.Good :=
  Hodge.Good.swap h

theorem Good.stable_slice (h : M.Good) (i) :
    M.hodge.Stable (A.sliceSubmodule ℂ i) :=
  ⟨fun a _ hx => h.deg_op a hx,fun a _ hx => h.swap_mh.deg_op a hx⟩

theorem Good.slice (h : M.Good) (i) : (M.slice i).Good :=
  Hodge.Good.sub h (h.stable_slice i)

theorem Good.slice_op (h : M.Good) (a i) (x : A.slice i) :
    ((M.slice i).op a x : A) = M.hodge.op a x :=
  (Filtered.op (u := (A.sliceSubmodule ℂ i).subtype) (M.reflects_slice i).into
    (h.slice i) h a x).symm

theorem Bounded.good (b : M.Bounded) (h : ∀ i, (M.slice i).Good) : M.Good where
  toBounded := b
  opp := by
    intro n p
    refine (M.W n).all_of_deg ?_ (fun _ _ => Submodule.add_mem _)
    intro i x hx dx
    obtain ⟨a,ha,z,hz,e⟩ := Submodule.mem_sup.mp
      ((h i).opp n p (x := ⟨x,dx⟩) hx)
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp ha
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨s,hs,t,ht,rfl⟩,z,hz,
      congrArg Subtype.val e⟩
  sep := by
    rw [b.toRegular.sep_iff]
    rintro n p x hx y hy hxy
    refine (M.W _).mem_iff_parts.mpr (fun i => ?_)
    have l := M.into_sliceProj i
    exact (h i).toRegular.sep_iff.mp (h i).sep n p _
      (l.wf n p hx) _ (l.g _ hy) (by rw [← map_sub]; exact l.w _ hxy)

theorem good_iff_slice (b : M.Bounded) :
    M.Good ↔ ∀ i, (M.slice i).Good :=
  ⟨Good.slice,b.good⟩

end BSD.Plate.DG.MH

end OAI.NumberTheory.BirchSwinnertonDyer
