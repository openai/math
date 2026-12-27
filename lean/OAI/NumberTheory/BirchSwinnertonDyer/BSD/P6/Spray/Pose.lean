module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Swan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Down
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Covariant.Param
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup

/-!
# Modular pose

A pose for a tower is a map at the base level, tending to zero.
It gives the requisite maps on base across the tower and for positive
weights on total space. These feed pushforward ("pour") to E.

Here we also construct the pose from Swan, via algebraization
and compactness modulo cusps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Plate Esis Esis.Garden
open CategoryTheory Filter _root_.Topology Topology
open scoped Common.Analytic
open Nat (Primes)

variable {p : Primes} {s : Stair p} {E : EC ℚ}
variable {D : ℕ} [Tall D]

structure PoseD (D : ℕ) [Tall D] (E : EC ℚ) where
  f : vine D 0 ⟶ E.qp
  tends : Tendsto (f.hom.app here) (cocompact _) (𝓝 (0 : E.pt here))

namespace PoseD

variable (φ : PoseD D E)

def high (t : ℕ) : vine D t ⟶ E.qp :=
  foot D t ≫ φ.f

lemma feeds (r : ℚ →+* ℂ) :
    ((vine D 0).scene r).Feeds (E.qp.scene r) 0 (0 : E.pt r) (φ.f.pt r) := by
  obtain rfl : r = here := Subsingleton.elim _ _
  exact ⟨(dim_vine _ _).cdim, E.qp_dim.cdim, Analytic.compactAV _ _, E.connected_pt _,
         φ.f.hom.continuous_app here, φ.tends⟩

lemma feedsHigh (t : ℕ) (r : ℚ →+* ℂ) :
    ((vine D t).scene r).Feeds (E.qp.scene r) t (0 : E.pt r)
      ((φ.high t).pt r) :=
  (φ.feeds r).pre _ t (dim_vine _ _).cdim (proper_foot _ t r)

end PoseD

namespace SwanD

variable (a : SwanD D E)

theorem exists_pose :
    ∃ φ : PoseD D E, ∀ M (z : ℂ), 0 < z.im →
      φ.f.hom.app here (rootPt here M z) = E.expB here (a.run M z) := by
  obtain ⟨f,hf⟩ := a.cov.algebraize E.qp_proj
  refine ⟨⟨f,?_⟩,hf⟩
  intro U hU
  obtain ⟨K,hK,hi⟩ := (book D 0 here).compact_hull
    (S := f.hom.app here ⁻¹' Uᶜ) (fun M => by
       filter_upwards [(a.cusp M).eventually hU,
           tendsto_comap.eventually (eventually_gt_atTop 0)] with z hz hz' v
       rw [book_ch, ch_root, Set.mem_preimage, hf _ _ hz']
       simpa)
  rw [mem_map]
  exact mem_of_superset hK.compl_mem_cocompact (by simpa using Set.compl_subset_compl.mpr hi)

def pose : PoseD D E := a.exists_pose.choose

lemma pose_rootPt (M) {z : ℂ} (hz : 0 < z.im) :
    a.pose.f.hom.app here (rootPt here M z) = E.expB here (a.run M z) :=
  a.exists_pose.choose_spec M z hz

lemma pose_high_ch (t M) {q : Plane t} (hq : 0 < q.1.im) :
    (a.pose.high t).hom.app here ((book D t here).ch M q) =
      E.expB here (a.run M q.1) := by
  rw [PoseD.high, QP.comp_hom, Sch.comp_app, book_ch, foot_ch _ _ hq,
      pose_rootPt a _ hq]

end SwanD

structure Pose (s : Stair p) (E : EC ℚ) extends PoseD (s.D 0) E

namespace Pose

variable (φ : Pose s E)

def low (j : ℕ) : vine (s.D j) 0 ⟶ E.qp :=
  down (s.base j) 0 ≫ φ.f

lemma low_zero : φ.low 0 = φ.f := by
  rw [low, down_self, Category.id_comp]

lemma low_down {i j : ℕ} (h : i ≤ j) :
    down (s.step h) 0 ≫ φ.low i = φ.low j := by
  rw [low, ← Category.assoc, Garden.down_comp, low]

lemma feedsLow (j : ℕ) (r : ℚ →+* ℂ) :
    ((vine (s.D j) 0).scene r).Feeds (E.qp.scene r) 0 (0 : E.pt r)
      ((φ.low j).pt r) :=
  (φ.feeds r).pre _ 0 (dim_vine _ _).cdim (proper_down (s.base j) r 0)

end Pose

namespace Swan

variable (a : Swan s E)

abbrev pose : Pose s E := ⟨a.toSwanD.pose⟩

lemma pose_low_ch (j M) {q : Plane 0} (hq : 0 < q.1.im) :
    (a.pose.low j).hom.app here ((book (s.D j) 0 here).ch M q) =
      E.expB here (a.run (redLabel (s.base j) M) q.1) := by
  rw [Pose.low, QP.comp_hom, Sch.comp_app, down_book _ _ _ hq, book_ch, ch_root]
  exact a.toSwanD.pose_rootPt _ hq

end Swan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
