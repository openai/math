module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Extract
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.PositiveScore
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Deficit
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Selection
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Pencil
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.CloudCompare
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Restrict

/-!
# Extraction

The last ingredient is passage to an initial segment by freezing
the complementary standard point. The comparison on all pairs gives
comparison on fewer pairs, since the test lengths after freezing are
insensitive to shift entries outside the initial segment.

Then select using two pairs, subject to the good-grid and cost conditions
proved using the comparison on all pairs.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Filter MeasureTheory Gauss

variable {k : Kinds} {T : Tower} {C : Sheet}
variable [HMat.RegionTheory]


namespace ResTest.Valid

variable {s : Shape k} {F : Face} {τ : ResTest} {A B : HMat ℕ}
  [C.Length] [C.Linear KB] {W : Grid T C}

theorem eq_of_tangent (v : τ.Valid s.Node)
    (w : W.IsGrid s true 1) (hf : s.IsFace F)
    (sub : ∀ i, F ⊆ τ.src i)
    (ha : s.Valid true A) (hb : s.Valid true B) (e : F.cost.TEq A B) :
    τ.len W A = τ.len W B := by
  refine Shape.TBounded.congr (f := fun D => τ.len W D) ?_ ?_ hf ha hb e
  · let := Fintype.ofFinite τ.α
    intro D _
    refine ⟨∑ i, s.cap (τ.src i) D, fun E he tle => ?_⟩
    refine (τ.len_bound ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [w.rk (v.src i) he, one_mul]
    exact (v.src i).face.cap_mono_tle (tle.mono ((v.src i).face.subset_rowLE (sub i)))
  · exact fun _ _ a p => w.toRegular.midpoint (s.dom_closed true) v a p

end ResTest.Valid

def GridSample.freeze (P : Face) (S : GridSample T) : GridSample T :=
  { S with grid := S.grid.freeze P 0 }

namespace AllCompare

variable {i j : Finset ℕ} {A B : HMat ℕ} {τ : ResTest}
  (sub : j ⊆ i)


include sub

private theorem tangent (b : k.Valid i true B) :
    (k.coord (i \ j)).std.cost.TEq (B.pull (.diagId j)) B := by
  intro x hx
  rw [Shape.cost_std] at hx
  have e := congrArg HMat.mat (HMat.diagId_union (Finset.disjoint_sdiff (s := j) (t := i)))
  rw [Finset.union_sdiff_of_subset sub] at e
  change QMat.diagId i = QMat.diagId j + QMat.diagId (i \ j) at e
  change QMat.diagId (i \ j) * x = 0 at hx
  have z : B.quad x = B.quad (QMat.diagId i * x) := by
    rw [← HMat.pull_quad, b.on.pull_diagId]
  rw [HMat.pull_quad, z, e, QMat.add_mul, hx, add_zero]

private theorem test (v : τ.Valid (k.coord j).Node) :
    (τ.freeze (k.coord (i \ j)).std).Valid (k.coord i).Node := by
  classical
  rw [show k.coord i = (k.coord (i \ j)) + k.coord j from (GridSelection.coord_diff k sub).symm]
  exact v.freeze fun _ hg => (k.apart_coord Finset.sdiff_disjoint).node_right (k.coord (i \ j)).point_std hg

private theorem cut {S : GridSample T} (w : S.grid.IsGrid (k.coord i) true 1)
    (v : τ.Valid (k.coord j).Node) (a : (k.coord j).Valid true A) (b : k.Valid i true B) :
    τ.len (S.freeze (k.coord (i \ j)).std).grid (A + B.pull (.diagId j)) =
      (τ.freeze (k.coord (i \ j)).std).len S.grid (A+B) := by
  classical
  have pull : k.Valid i true (B.pull (.diagId j)) :=
    ⟨(HMat.on_pull_diagId ..).mono sub, HMat.Graded.pull b.width (.diagId _)⟩
  have va := a.mono (k.fits_coord sub)
  rw [GridSample.freeze, ResTest.len_freeze, zero_add]
  exact (test sub v).eq_of_tangent w
    ((k.coord (i \ j)).point_std.face.mono_fits (k.fits_coord Finset.sdiff_subset))
    (fun _ => Finset.subset_union_left)
    (va.add pull.coord) (va.add b.coord) ((HMat.TEq.refl ..).add (tangent sub b))

private theorem frozen {S : GridSample T} (w : S.grid.IsGrid (k.coord i) true 1) :
    (S.freeze (k.coord (i \ j)).std).grid.IsGrid (k.coord j) true 1 := by
  rw [← GridSelection.coord_diff k sub] at w
  have r := w.freeze (k.apart_coord Finset.sdiff_disjoint)
    (k.coord (i \ j)).point_std .zero
  rwa [Shape.cap_std, mul_one] at r

private theorem frozen_lane {S : GridSample T} (w : S.grid.IsAllGrid (k.coord i) true 1) :
    (S.freeze (k.coord (i \ j)).std).grid.IsAllGrid (k.coord j) true 1 := by
  rw [← GridSelection.coord_diff k sub] at w
  have r := w.freeze (k.apart_coord Finset.sdiff_disjoint)
    (k.coord (i \ j)).point_std.face .zero
  rwa [Shape.cap_std, mul_one] at r

variable [T.Laws] [Grid.SectionsTheory]
  {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → HMat ℕ} {h : Y → HMat ℕ}
  {L : X → GridSample T} {R : Y → GridSample T}

theorem restrict (z : AllCompare (k.coord i) μ ν g h L R)
    (vg : ∀ x, k.Valid i true (g x)) (vh : ∀ y, k.Valid i true (h y)) :
    GridCompare (k.coord j) μ ν
      (fun x => (g x).pull (.diagId j)) (fun y => (h y).pull (.diagId j))
      (fun x => (L x).freeze (k.coord (i \ j)).std)
      (fun y => (R y).freeze (k.coord (i \ j)).std) where
  left x := frozen sub (z.left x)
  right y := frozen sub (z.right y)
  full x _ := (frozen_lane sub (z.lane x)).full
  int_left v a := by
    simp only [cut sub (z.left _) v a (vg _)]
    exact z.int_left (test sub v) (a.mono (k.fits_coord sub))
  int_right v a := by
    simp only [cut sub (z.right _) v a (vh _)]
    exact z.int_right (test sub v) (a.mono (k.fits_coord sub))
  le v a := by
    simp only [cut sub (z.left _) v a (vg _), cut sub (z.right _) v a (vh _)]
    exact z.le (test sub v) (a.mono (k.fits_coord sub))

end AllCompare

public theorem gridExtraction [UPTheory] [PositiveScore]
    [Grid.VolumeTheory] [Grid.SectionsTheory]
    [GridLaw.CloudService] [GridLaw.DeficitService] :
    GridExtraction where
  extract {k p _} hp := by
    intro T _ C _ _ _ _ _ _ _ _ _ Y hy h
    obtain ⟨β, pos, M, levels⟩ := h
    obtain ⟨price, hp0, ε, ε0, tests, v, select⟩ := PositiveScore.exists_tests hp pos M
    apply GridSelection.extract hp hy v ε0
      (fun S => S.bound (k.coord (p.axes 2)) / price)
    intro n hn
    obtain ⟨l, R, S, runs⟩ := levels n hn
    let : FreeUl l := FreeUl.of_nat runs.free
    obtain ⟨cl⟩ := GridClouds.nonempty runs
    have base := cl.base runs
    obtain ⟨cost, integrable, avg_le, cost_ae⟩ :=
      base.pair_cost hp cl.law Finset.Subset.rfl (by omega)
    have good : ∀ᵐ y ∂cl.J.μ, ∀ a, a ⊆ p.pad →
        (cl.right a y).grid.Good (k.coord (p.axes n ∪ a)) (p.form n) 1 := by
      rw [ae_all_iff]
      intro a
      rw [ae_all_iff]
      intro ha
      exact (cl.compare runs ha).good_ae hp cl.law Finset.subset_union_left
    have c := base.restrict (p.axes_mono hn) cl.law.lane.valid cl.law.step.valid
    obtain ⟨test, mem, y, ⟨ok, nn, bound⟩, high⟩ :=
      select (cl.law.restrict hp hn) c integrable avg_le
        (cost_ae.mono fun _ hy => hy.1) (good.and cost_ae)

    have cheap : cost y ≤ test.bound (k.coord (p.axes 2)) / price := by
      rw [le_div_iff₀' hp0]
      exact (sub_nonneg.mp (ε0.le.trans high)).trans
        (le_trans (le_abs_self _) ((v _ mem).abs_eval_le (c.right y).rat))
    exact ⟨test, mem, cl.J.u y, S.draw cl.J, cl.h y, {
      free := cl.J.free_u y
      passes := fun ha => cl.passes_right runs ha y
      split := fun _ => runs.split ..
      good := fun ha => ok _ ha
      score := le_trans high (sub_le_self _ (mul_nonneg hp0.le nn))
      deficit := fun A va => (bound A va).trans cheap }⟩

end OAI.NumberTheory.BSD.RADCOM.C05
