module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Standard
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! A test instance for triangle incidence on an axis pair. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

structure Tri where
  i : ℕ
  j : ℕ
  ne : i ≠ j
  k : ℤ
  t : ℝ
  rat : RatReal t
  pos : 0 < t
  lt : t < 1

namespace Tri

variable (e : Tri)

def z : Finset ℕ := {e.i, e.j}

def A : HMat ℕ := (4 : ℝ) • HMat.diagId e.z

def p : Wall ℤ := ⟨QMat.unitRow e.i, e.k, e.t⟩

def q : Wall ℤ := ⟨QMat.unitRow e.j, -e.k, 1-e.t⟩

def r : Wall ℤ := ⟨QMat.unitRow e.i + QMat.unitRow e.j, 0, 1⟩

theorem left : e.i ∈ e.z := by simp [z]

theorem right : e.j ∈ e.z := by simp [z]

theorem width : WallRep.triWidth e.z e.i e.j = e.A := by
  unfold z A WallRep.triWidth
  rw [show (4 : ℝ) = 1 + 3 by norm_num, add_smul, one_smul]
  rfl

theorem single {P : ℕ → Prop} (hi : P e.i) (hj : P e.j) : ∀ l ∈ e.z, P l := by
  simpa [z] using And.intro hi hj

theorem valid : (WallDom.rat e.z).Valid e.A :=
  (WallDom.valid_diagId ..).smul (show RatReal 4 from ⟨4, by norm_num⟩)

theorem step_p : (WallDom.rat e.z).Step e.p :=
  ⟨WallDom.ray_unitRow _ e.left, e.rat, e.pos.le⟩

theorem step_q : (WallDom.rat e.z).Step e.q :=
  ⟨WallDom.ray_unitRow _ e.right, RatReal.one.sub e.rat, (sub_pos.mpr e.lt).le⟩

theorem step_r : (WallDom.rat e.z).Step e.r :=
  ⟨WallDom.ray_unitRow_add _ e.left e.right, RatReal.one, zero_le_one⟩

theorem pd : e.A.PosDefOn e.z :=
  (HMat.posDefOn_diagId _).smul (by norm_num)

theorem nonneg_p : 0 ≤ e.p.wt :=
  smul_nonneg e.pos.le (QMat.sq_nonneg _)

theorem nonneg_q : 0 ≤ e.q.wt :=
  smul_nonneg (sub_nonneg.mpr e.lt.le) (QMat.sq_nonneg _)

theorem residual : (e.A - e.p.wt - e.q.wt).PosDefOn e.z := by
  have hi := HMat.diagId_mono (Finset.singleton_subset_iff.mpr e.left)
  have hj := HMat.diagId_mono (Finset.singleton_subset_iff.mpr e.right)
  have low : e.A - e.t • HMat.diagId e.z - (1-e.t) • HMat.diagId e.z
      = (3:ℝ) • HMat.diagId e.z := by
    unfold A
    rw [← sub_smul, ← sub_smul]
    congr 1
    ring
  apply ((HMat.posDefOn_diagId _).smul (by norm_num : (0:ℝ)<3)).of_le
  simp only [← low, Wall.wt, p, q, QMat.sq_unitRow]
  exact sub_le_sub (sub_le_sub le_rfl (smul_le_smul_of_nonneg_left hi e.pos.le))
    (smul_le_smul_of_nonneg_left hj (sub_nonneg.mpr e.lt.le))

theorem pd_p : (e.A - e.p.wt).PosDefOn e.z :=
  e.residual.of_le (sub_le_self _ e.nonneg_q)

theorem pd_q : (e.A - e.q.wt).PosDefOn e.z :=
  e.residual.of_le (by rw [sub_right_comm]; exact sub_le_self _ e.nonneg_p)

variable {C : Sheet}

/-- Triangle inclusion for the test. -/
def Holds (W : WallRep C ℤ) : Prop :=
  W.im e.r e.A ≤ W.im e.p e.A ⊔ W.im e.q e.A

theorem holds {W : WallRep C ℤ}
    (h : W.TriangleAt e.i e.j (WallRep.triWidth e.z e.i e.j)) :
    e.Holds W := by
  rw [e.width] at h
  exact h e.k e.rat e.pos e.lt

/-- Establish pair triangles on a pool. -/
theorem build {pool : Set ℕ} {W : Finset ℕ → WallRep C ℤ}
    (h : ∀ e : Tri, (∀ i ∈ e.z, i ∈ pool) → e.Holds (W e.z)) {i j : ℕ}
    (hi : i ∈ pool) (hj : j ∈ pool) (hne : i ≠ j) :
    (W {i,j}).TriangleAt i j (WallRep.triWidth {i,j} i j) := by
  intro k t rat pos lt
  let e : Tri := ⟨i, j, hne, k, t, rat, pos, lt⟩
  rw [show WallRep.triWidth {i,j} i j = e.A from e.width]
  exact h e (e.single hi hj)

end Tri
end OAI.NumberTheory.BSD.RADCOM.C05

namespace OAI.NumberTheory.BSD.RADCOM.WallDom

variable {s : Finset ℕ} {c : Color}

theorem Valid.allowed {A : HMat ℕ} (h : (rat s).Valid A) (hc : ∀ i ∈ s, color i = c) :
    A.Allowed :=
  ⟨fun _ _ ne => (hc _ (h.1.rows ne)).trans (hc _ (h.1.cols ne)).symm,
    fun i j => qRat_le _ (h.2 i j)⟩

theorem Ray.coeff {v : QRow ℕ} (h : (rat s).Ray v) (hc : ∀ i ∈ s, color i = c) :
    v.Graded Color.coeff (fun _ => c) color :=
  ⟨fun _ _ ne => (hc _ (h.1 ne)).symm, fun i j => qRat_le _ (h.2.1 i j)⟩

end OAI.NumberTheory.BSD.RADCOM.WallDom
