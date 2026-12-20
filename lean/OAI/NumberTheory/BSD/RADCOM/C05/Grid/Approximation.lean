module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.SectionsHom
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.TestOps
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Operations

/-!
# Approximating volume

The slow exhaustion consequence needed to extract good grids is formulated
as the `VolumeTheory` task. Also deduce tensor compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet Filter Topology

variable {k : Kinds}

/-- A sequence of tests always valid on `s`, such that for each width,
after some threshold (independent of grid) the test lengths bound volume above.
Lengths converge to volume and have a uniform polynomial bound in width.
-/
structure VolumeTests (s : Shape k) (F : Face) where
  test : ℕ → ResTest
  threshold : HMat ℕ → ℕ
  M : ℝ
  d : ℕ
  valid (n : ℕ) : (test n).Valid s.Node
  estimate {T : Tower} [T.Laws] {C : Sheet}
    [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB]
    {W : Grid T C} {rw m A} :
      W.IsGrid s rw m → s.Valid rw A →
      Tendsto (fun n => (test n).len W A) atTop (𝓝 (W.vol s F A)) ∧
      (∀ n ≥ threshold A, W.vol s F A ≤ (test n).len W A) ∧
      ∀ n, (test n).len W A ≤ m * (M * (1 + ‖A‖) ^ d)

class VolumeTheory : Prop where
  exists_tests {k : Kinds} {s : Shape k} {F : Face} :
    s.IsFace F → Nonempty (VolumeTests s F)

variable {s : Shape k} {F G : Face} {A : HMat ℕ} {rw : Bool} {m : ℝ}
  {T : Tower} {C : Sheet} {W Z : Grid T C}

section
variable [C.Tensor] {d : Face → Prop}

theorem AgreeNodes.tensorRight (a : W.AgreeNodes d Z) (X) :
    (W.tensorRight X).AgreeNodes d (Z.tensorRight X) where
  wall n := by
    simp only [Grid.tensorRight, make, arrow_wall]
    rw [a.X n, a.d_eq n]
  mark n := by
    funext H A t
    simp only [Grid.tensorRight, make, arrow_mark, a.mark n]
  res n := by
    funext H A
    simp only [Grid.tensorRight, make, arrow_res, a.res n]

end

variable [T.Laws] [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB]

namespace VolumeTests

variable (q : VolumeTests s F)

theorem tendsto (w : W.IsGrid s rw m) (ha : s.Valid rw A) :
    Tendsto (fun n => (q.test n).len W A) atTop (𝓝 (W.vol s F A)) :=
  (q.estimate w ha).1

theorem lower (w : W.IsGrid s rw m) (ha : s.Valid rw A)
    {n} (hn : q.threshold A ≤ n) : W.vol s F A ≤ (q.test n).len W A :=
  (q.estimate w ha).2.1 _ hn

theorem bound (w : W.IsGrid s rw m) (ha : s.Valid rw A) (n) :
    (q.test n).len W A ≤ m * (q.M * (1 + ‖A‖) ^ q.d) :=
  (q.estimate w ha).2.2 _

end VolumeTests

variable [VolumeTheory] [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength] [C.Compatible KB]

theorem IsGrid.vol_tensorLeft (w : W.IsGrid s rw m) (X : C.Ob)
    (hf : s.IsFace F) (ha : s.Valid rw A) :
    (W.tensorLeft X).vol s F A = X.rk * W.vol s F A := by
  obtain ⟨q⟩ := VolumeTheory.exists_tests hf
  refine tendsto_nhds_unique (q.tendsto (w.tensorLeft X) ha)
    (((q.tendsto w ha).const_mul _).congr fun n => ?_)
  exact ((q.valid n).len_tensorLeft w.typed ha X).symm

theorem IsGrid.vol_tensorRight (w : W.IsGrid s rw m) (X : C.Ob)
    (hf : s.IsFace F) (ha : s.Valid rw A) :
    (W.tensorRight X).vol s F A = W.vol s F A * X.rk := by
  obtain ⟨q⟩ := VolumeTheory.exists_tests hf
  refine tendsto_nhds_unique (q.tendsto (w.tensorRight X) ha)
    (((q.tendsto w ha).mul_const _).congr fun n => ?_)
  exact ((q.valid n).len_tensorRight w.typed ha X).symm

namespace Iso

variable [SectionsTheory] [HMat.RegionTheory] {n : ℝ} {X : C.Ob}
  {f : Face → HMat ℕ → C.Arr}
  (i : (W.tensorRight X).Iso (s.dom rw) Z f)
  (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
include i w z

/-- Tensor compatibility of sections. At nodes the components are the given
ones (`liftSections_node`). -/
theorem sections_tensorRight :
    ((W.sections s).tensorRight X).Iso (s.all rw) (Z.sections s)
      (((W.sections s).tensorRight X).liftSections s Z f) := by
  have h := i.toHom.agreeNodes_src ((W.agree_sections s).tensorRight X)
  have wt := w.sections_regular.toLaws.tensorRight (s.all_closed rw) X
  refine ⟨h.liftSections wt z, ?_⟩
  intro F A hf ha
  change s.IsFace F at hf
  obtain ⟨P, large⟩ := hf.exists_large ha
  obtain ⟨on, ev⟩ := h.liftSections_spec wt z hf ha
  have mo : (((W.sections s).tensorRight X).res F P A).Mono :=
    (w.res_mono large ha).mul (Ob.mono_id _)
  have prod := (i.iso large.point.node ha).mono.comp mo
    ((wt.res_on hf large.point.face large.refines ha).tgt.trans
      (h.on large.point.node ha).src.symm)
  rw [← ev ⟨large.point.node, large.refines⟩] at prod
  apply prod.of_comp.iso_of_le
  rw [on.src, on.tgt, tensorRight_X, Ob.rk_mul]
  change Z.vol s F A ≤ W.vol s F A * X.rk
  rw [← w.vol_tensorRight X hf ha, i.vol_eq (w.tensorRight X) z hf ha]

theorem map_im_res_tensorRight (hf : s.IsFace F) (hg : s.Node G) (r : G.Refines F)
    (ha : s.Valid rw A) :
    (f G A).map (((W.sections s).res F G A).im * X.full) =
      ((Z.sections s).res F G A).im := by
  have t := i.sections_tensorRight w z
  have eq := t.res hf hg.face r ha
  rw [liftSections_node _ _ _ hg] at eq
  have e : (((W.sections s).tensorRight X).res F G A).im =
      ((W.sections s).res F G A).im * X.full := by
    change ((W.sections s).res F G A * X.id).im = _
    rw [Arr.im_mul, Ob.im_id]
  rw [← e, ← Arr.im_comp, eq, (t.iso hf ha).epi.im_comp]
  exact (t.on hf ha).tgt.trans (z.sections_regular.res_on hf hg.face r ha).src.symm

end Iso
end OAI.NumberTheory.BSD.RADCOM.C05.Grid
