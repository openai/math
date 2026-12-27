module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Trunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Cohomology of truncations

For canonical truncation we include `tauProj`, natural homogeneous
projection to the i'th cohomology (viewed in total cohomology).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

open Function
variable {A B C : DG} {i j k m n : ℤ} {s : A.Sub} {t : B.Sub} {x : A} {y : B}

section Generic

theorem Sub.cl_mem_ι_H (hx : x ∈ s) (cx : A.Cycle x) : A.cl x cx ∈ s.ι.H.range :=
  ⟨s.dg.cl ⟨x, hx⟩ (Sub.dg_cycle.mpr cx), s.ι.H_cl ..⟩

theorem Sub.ι_H_range_of_deg (h : ∀ x, A.Deg j x → A.Cycle x → x ∈ s)
    {a : A.H} (da : A.H.Deg j a) : a ∈ s.ι.H.range := by
  obtain ⟨x, cx, dx, rfl⟩ := da.exists_cl
  exact Sub.cl_mem_ι_H (h x dx cx) cx

theorem Sub.ι_H_ker_of_deg (h : ∀ y, A.Deg (j-1) y → A.d y ∈ s → y ∈ s)
    {a : s.dg.H} (da : s.dg.H.Deg j a) (e : s.ι.H a = 0) : a = 0 := by
  obtain ⟨x, cx, dx, rfl⟩ := da.exists_cl
  rw [Hom.H_cl, cl_eq_zero] at e
  obtain ⟨y, dy, ey⟩ := e.lift_deg (s.ι.deg₀ dx)
  have hy : A.d y ∈ s := ey.symm ▸ x.prop
  exact (cl_eq_zero cx).mpr ⟨⟨y, h y dy hy⟩, Sub.dg_ext ey⟩

end Generic

section Tail

theorem tail_ι_H_range (A : DG) (i : ℤ) : (A.tail i).ι.H.range = A.H.tail i := by
  apply le_antisymm
  · have : ((A.tail i).dg.H.tail i) = ⊤ := tail_eq_top.mpr (A.ge_tail i).H
    exact Hom.range_le.mpr fun _ => Hom.mem_tail₀ _ (by rw [this]; exact Sub.mem_top)
  refine Sub.le_of_grades fun j a da ha => ?_
  rcases lt_or_ge j i with h | h
  · rw [da.eq_zero_of_tail ha h]; exact Sub.zero_mem _
  · exact Sub.ι_H_range_of_deg (fun _ dx _ => dx.mem_tail h) da

theorem tail_ι_H_ker (A : DG) (i : ℤ) : (A.tail i).ι.H.ker.dg.Single i := by
  rw [single_iff]
  refine ⟨Sub.ge _ (A.ge_tail i).H, ?_⟩
  intro j hj x dx
  exact Sub.dg_ext (Sub.ι_H_ker_of_deg
    (fun _ dy _ => dy.mem_tail (by omega)) (Sub.dg_deg.mp dx) x.prop)

end Tail

section Tau

theorem tau_ι_H_range (A : DG) (i : ℤ) : (A.tau i).ι.H.range = A.H.tau i := by
  apply le_antisymm
  · have : ((A.tau i).dg.H.tau i) = ⊤ := tau_eq_top.mpr (A.le_tau_dg i).H
    exact Hom.range_le.mpr fun _ => Hom.mem_tau₀ _ (by rw [this]; exact Sub.mem_top)
  refine Sub.le_of_grades fun j a da ha => ?_
  rcases lt_or_ge i j with h | h
  · rw [da.eq_zero_of_tau ha h]; exact Sub.zero_mem _
  · exact Sub.ι_H_range_of_deg (fun _ dx => dx.mem_tau h) da

theorem injective_tau_ι_H (A : DG) (i : ℤ) : Injective (A.tau i).ι.H := by
  refine Hom.injective_of_deg _ fun j a da e => ?_
  rcases lt_or_ge i j with h | h
  · exact (A.le_tau_dg i).H h da
  · exact Sub.ι_H_ker_of_deg (fun _ dy _ => dy.mem_tau_lt (by omega)) da e

theorem qi_tau_ι : (A.tau i).ι.QI ↔ A.H.LE i := by
  rw [Hom.qi_iff, and_iff_right (A.injective_tau_ι_H i), ← Hom.range_eq_top,
    tau_ι_H_range, tau_eq_top]

theorem Hom.QI.tauMap {f : A.Hom B k} (hf : f.QI) (e : i+k = j) :
    (f.tauMap i j e.le).QI := by
  let g := f.tauMap i j e.le
  have sq (x) : f.H ((A.tau i).ι.H x) = (B.tau j).ι.H (g.H x) :=
    by apply Hom.H_comm; intro; rfl
  refine ⟨fun _ _ h => A.injective_tau_ι_H i (hf.injective ?_), ?_⟩
  · rw [sq, sq]; exact congrArg _ h
  intro b
  obtain ⟨a, ea⟩ := hf.surjective ((B.tau j).ι.H b)
  have : a ∈ (A.tau i).ι.H.range := by
    rw [tau_ι_H_range, ← f.H.mem_tau_iff e hf.injective, ea, ← tau_ι_H_range]
    exact ⟨b, rfl⟩
  obtain ⟨x, rfl⟩ := this
  exact ⟨x, B.injective_tau_ι_H j ((sq x).symm.trans ea)⟩

theorem Hom.QI.tau {f : A.Hom B} (hf : f.QI) (i : ℤ) : (f.tau i).QI :=
  hf.tauMap (add_zero i)

end Tau

section Project

variable (A i)

/-- Projection of the canonical truncation to its top cohomology,
viewed in the total cohomology of the original complex. -/
def tauProj : (A.tau i).dg.Hom A.H := Hom.mkZero
  { toFun := fun x => A.cl _ (cycle_part_of_tau x.prop)
    map_zero' := by rw [cl_eq_zero]; simp
    map_add' := fun x y => by
      rw [← cl_add]; exact cl_congr (by simp) }
  (Graded.of_part <| by
    intro j x
    change A.H.part j (A.cl (A.part i x) _) = A.cl (A.part i (A.part j x)) _
    rw [part_cl]
    exact cl_congr (if h : i = j then by rw [← h] else by simp [h, Ne.symm h]))
  (fun x => by
    change A.H.d _ = A.cl (A.part i (A.d x)) _
    rw [d_H, eq_comm, cl_eq_zero]; simp)

theorem tauProj_apply (x) :
    A.tauProj i x = A.cl _ (cycle_part_of_tau x.prop) := rfl

theorem tauProj_linear (R : Type) [CommRing R] [Module R A] [A.Linear R] :
    (A.tauProj i).Linear R := by
  intro r x
  rw [tauProj_apply, tauProj_apply, ← cl_smul]
  exact cl_congr (by simp)

theorem deg_tauProj (x) : A.H.Deg i (A.tauProj i x) :=
  (deg_part ..).cl _

theorem H_tauProj (a) :
    (A.tauProj i).H a =
      A.H.classIso (A.cycle_H) (A.H.part i ((A.tau i).ι.H a)) := by
  obtain ⟨x, cx, rfl⟩ := (A.tau i).dg.exists_cl a
  rw [Hom.H_cl, Hom.H_cl, classIso_apply]
  apply cl_congr
  rw [tauProj_apply, part_cl]; rfl

variable {A i}

theorem qi_tauProj : (A.tauProj i).QI ↔ A.H.Single i := by
  constructor
  · intro h a
    obtain ⟨x, hx⟩ := h.surjective (A.H.classIso A.cycle_H a)
    rw [H_tauProj] at hx
    rw [← (A.H.bijective_classIso A.cycle_H).1 hx]
    exact deg_part ..
  · intro h
    have e : (A.tauProj i).H = (A.H.classIso A.cycle_H).comp (A.tau i).ι.H :=
      Hom.ext fun a => by rw [H_tauProj, (h _).eq]; rfl
    rw [Hom.QI, e]
    exact (A.H.bijective_classIso _).comp (qi_tau_ι.mpr h.le).bijective

theorem Hom.tauProj_naturality (f : A.Hom B k) (e : i+k = j) (x) :
    f.H (A.tauProj i x) = B.tauProj j (f.tauMap i j e.le x) := by
  rw [tauProj_apply, H_cl, tauProj_apply]
  apply cl_congr
  rw [coe_tauMap, f.map_part, e]

theorem Hom.tauProj_naturality₀ (f : A.Hom B) (i x) :
    f.H (A.tauProj i x) = B.tauProj i (f.tau i x) :=
  f.tauProj_naturality (add_zero i) x

theorem Pair.part_of_le (p : A.Pair B C) (a : A.LE i) (b : B.LE j) (x y) :
    C.part (i+j) (p x y) = p (A.part i x) (B.part j y) := by
  induction x using DG.induction with
  | add _ _ h k => simp [h, k]
  | deg m x dx =>
    rw [p.part_left dx]
    rcases lt_trichotomy m i with h|rfl|h
    · rw [dx.eq_zero h.ne', (b (show j < i+j-m by omega)).part]; simp
    · rw [dx.eq]; simp
    · rw [a h dx]; simp

theorem Pair.part_of_ge (p : A.Pair B C) (a : A.GE i) (b : B.GE j) (x y) :
    C.part (i+j) (p x y) = p (A.part i x) (B.part j y) := by
  induction x using DG.induction with
  | add _ _ h k => simp [h, k]
  | deg m x dx =>
    rw [p.part_left dx]
    rcases lt_trichotomy i m with h|rfl|h
    · rw [dx.eq_zero h.ne, (b (show i+j-m < j by omega)).part]; simp
    · rw [dx.eq]; simp
    · rw [a h dx]; simp

theorem Pair.tauProj_naturality (p : A.Pair B C) (i j x y) :
    p.H (A.tauProj i x) (B.tauProj j y) = C.tauProj (i+j) (p.tau i j x y) := by
  rw [tauProj_apply, tauProj_apply, H_cl, tauProj_apply]
  apply cl_congr
  exact congrArg (C.tau (i+j)).ι
    ((p.tau i j).part_of_le (le_tau_dg ..) (le_tau_dg ..) x y).symm

end Project

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
