module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cover
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.UltraStone
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Defs

/-! # Compactness and divisibility of the tangent -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

theorem TanShift.full_copy {E : Point} (T : TanShift E) {X : Type} [MulAction E.M X]
    [Nonempty X] (h : E.Stone X) : T.Full (fun _ => X) :=
  T.full (Eventually.of_forall fun _ => (Composite.stone_small h).trans (le_size E))

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)

theorem full (A : ProLattice E X) (T : TanShift E) : T.Full (fun _ => X) :=
  T.full_copy A.stone

theorem raw_compact {r : ℝ} (hr : 0 < r) : T.target.Compact (A.raw T r) :=
  (A.full T).compact (A.raw_stable₀ hr)

theorem tight_compact (r : ℝ) : T.target.Compact (A.tight T r) := by
  have h : A.tight T r = ⋂ t, ⋂ (_ : r < t), T.set (A.micro t) := by
    ext
    simp only [tight, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact (A.full T).stone.iInter fun _ => (A.full T).stone.iInter fun _ =>
    (A.full T).compact (Eventually.of_forall fun i => A.cv_stable _ (scale_square_one i) _)

theorem disk_compact (r : ℝ) : T.target.Compact (A.disk T r) :=
  (A.tight_compact T r).image (T.target.equivar_linearMap _)

theorem fiber_stone : T.target.Stone (A.Fiber T) :=
  (A.full T).stone.module_quotient (A := A.tiny T) (A.tight_compact T 0)

theorem fiber_unique_div {n : ℕ} (hn : 0 < n) :
    Function.Bijective (fun x : A.Fiber T => n • x) := by
  constructor
  · intro x y hx
    have h : x-y ∈ A.disk T 0 :=
      A.disk_div T hn (by
        rw [mul_zero,disk_eq_zero,smul_sub]
        exact sub_eq_zero.mpr hx)
    rw [disk_eq_zero] at h
    exact sub_eq_zero.mp h
  intro x
  exact (A.fiber_stone T).reflect ((A.fiber_stone T).range (fun _ _ => smul_comm ..))
    (A.cost_nsmul T hn) (mem_univ x)

/-- The Banach cloud on the tangent. -/
def cloud : ACloud T.target (A.Fiber T) where
  ball r := A.disk T r
  stone := A.fiber_stone T
  torsion hn := (A.fiber_unique_div T hn).injective
  compact r := A.disk_compact T r
  mono _ _ h := A.disk_mono T h
  right {x r} h :=
    A.disk_tight T (fun t ht => h ⟨t,r.2.trans ht.le⟩ ht)
  sep := A.disk_eq_zero T
  add hx hy := A.disk_add T hx hy
  neg hx := A.disk_neg T hx
  root {n r x} hn hx := by
    obtain ⟨y,rfl⟩ := (A.fiber_unique_div T hn).surjective x
    exact ⟨y,A.disk_div T hn (by simpa using hx),rfl⟩

theorem cloud_ball {r : ℝ} (hr : 0 ≤ r) :
    (A.cloud T).ball r.toNNReal = A.disk T r :=
  congrArg (A.disk T) (Real.coe_toNNReal _ hr)

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
