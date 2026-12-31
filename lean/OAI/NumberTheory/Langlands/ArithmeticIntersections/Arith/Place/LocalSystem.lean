module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalRaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
public import OAI.NumberTheory.Langlands.LMS.CompletionAPI
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Local metric system at a place

`v.system`: complete lattices in probability units.
`x.pt` for points coming from actual lattices. If torsion lattices are
complete, these are exactly the scalar-bounded points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [LMS.CompletionTheory.{0}] (v : R.Place)

def completion : v.raw.Completion :=
  (LMS.CompletionTheory.exists_completion _).some

/-- Local metric system at v. -/
def system : LMS R.B := v.completion.space

def rawEmb : v.raw.Embedding v.system := v.completion.emb

theorem denseRange_rawEmb (A) : DenseRange (v.rawEmb.toFun (A := A)) :=
  v.completion.dense A

variable {v} {A B : Row R.B}

namespace Lat

/-- The point in the complete local system given by a lattice. -/
def pt (x : v.Lat A.bdl) : v.system A :=
  v.rawEmb x.inRaw

theorem isUniformEmbedding_pt : IsUniformEmbedding (pt (v := v) (A := A)) :=
  (v.rawEmb.isometry A).isUniformEmbedding.comp rawEquiv.isUniformEmbedding

theorem continuous_pt : Continuous (pt (v := v) (A := A)) :=
  isUniformEmbedding_pt.uniformContinuous.continuous

theorem pt_injective : Function.Injective (pt (v := v) (A := A)) :=
  isUniformEmbedding_pt.injective

@[simp] theorem pt_inj {x y : v.Lat A.bdl} : x.pt = y.pt ↔ x = y :=
  pt_injective.eq_iff

@[simp] theorem pt_le {x y : v.Lat A.bdl} : x.pt ≤ y.pt ↔ x ≤ y :=
  v.rawEmb.map_le_map.trans (inRaw_le ..)

@[simp] theorem pt_zero : (0 : v.Lat A.bdl).pt = 0 :=
  v.rawEmb.map_zero A

variable (x x' : v.Lat A.bdl) (y : v.Lat B.bdl)

theorem rank_pt : Ranked.rk x.pt = Ranked.rk x / A.dim :=
  (v.rawEmb.rk_map _).trans (rank_inRaw ..)

theorem gap_pt : gap x.pt x'.pt = gap x x' / A.dim :=
  (v.rawEmb.gap_map ..).trans (gap_inRaw ..)

theorem dist_pt : dist x.pt x'.pt = dist x x' / √A.dim :=
  (v.rawEmb.dist_map ..).trans (dist_inRaw ..)

theorem pt_sup : (x ⊔ x').pt = x.pt ⊔ x'.pt :=
  v.rawEmb.map_sup x.inRaw x'.inRaw
theorem pt_inf : (x ⊓ x').pt = x.pt ⊓ x'.pt :=
  v.rawEmb.map_inf x.inRaw x'.inRaw
theorem pt_shift (t : ℝ) : (BT.shift x t).pt = BT.shift x.pt t :=
  v.rawEmb.map_shift x.inRaw t

theorem pt_scalarLat (t : ℝ) : (v.scalarLat A.bdl t).pt = BT.shift 0 t := by
  rw [scalarLat_eq, pt_shift, pt_zero]

theorem act_pt (e : A.Iso B) :
    v.system.act e x.pt = pt (act (B := B.obj) e.toIsoA x) :=
  (v.rawEmb.map_act e x.inRaw).symm

theorem sum_pt (h : A.Same B) :
    v.system.sum h x.pt y.pt = pt (x.bip y) :=
  (v.rawEmb.map_sum h x.inRaw y.inRaw).symm

theorem mul_pt : v.system.mul x.pt y.pt = pt (x.tensor y) :=
  (v.rawEmb.map_mul x.inRaw y.inRaw).symm

theorem isScalarBound_pt : IsScalarBound 0 x.pt := by
  obtain ⟨a, ha⟩ := x.exists_scalar_le
  obtain ⟨b, hb⟩ := x.exists_le_scalar
  rw [← pt_le, pt_scalarLat] at ha hb
  exact IsScalarBound.of_le ha hb

end Lat

theorem denseRange_pt (v : R.Place) (A : Row R.B) :
    DenseRange (Lat.pt (v := v) (A := A)) :=
  (v.denseRange_rawEmb A).comp Lat.bijective_inRaw.2.denseRange (v.rawEmb.continuous A)

variable [Complete R]

theorem image_pt_Icc (a b : v.Lat A.bdl) :
    Lat.pt '' Set.Icc a b = Set.Icc a.pt b.pt := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨h, k⟩, rfl⟩
    exact ⟨Lat.pt_le.mpr h, Lat.pt_le.mpr k⟩
  rintro z ⟨h, k⟩
  have hab := Lat.pt_le.mp (h.trans k)
  let := BTMetric.topologicalLattice (v.system A)
  have hc : Continuous (fun y => a.pt ⊔ y ⊓ b.pt) :=
    continuous_const.sup (continuous_id.inf continuous_const)
  have hal : IsClosed (Lat.pt '' Set.Icc a b) :=
    (Lat.isUniformEmbedding_pt.isComplete_iff.mpr (BTMetric.isComplete_Icc a b)).isClosed
  suffices a.pt ⊔ z ⊓ b.pt ∈ Lat.pt '' Set.Icc a b by
    rwa [inf_eq_left.mpr k, sup_eq_right.mpr h] at this
  refine (v.denseRange_pt A).induction_on z (hal.preimage hc) ?_
  intro x
  exact ⟨a ⊔ x ⊓ b, ⟨le_sup_left, sup_le hab inf_le_right⟩, by rw [Lat.pt_sup, Lat.pt_inf]⟩

theorem exists_pt_iff (z : v.system A) :
    (∃ x : v.Lat A.bdl, x.pt = z) ↔ IsScalarBound 0 z := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact x.isScalarBound_pt
  · rintro ⟨t, h, k⟩
    rw [← Lat.pt_scalarLat] at h k
    obtain ⟨x, _, hx⟩ := (image_pt_Icc ..).ge ⟨h, k⟩
    exact ⟨x, hx⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
