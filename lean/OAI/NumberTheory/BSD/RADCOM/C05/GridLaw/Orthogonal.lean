module

public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Poly
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic
import OAI.NumberTheory.BSD.RADCOM.Region.Tangent
import OAI.NumberTheory.BSD.RADCOM.QMat.Mask
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.API
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Mask
import OAI.NumberTheory.BSD.RADCOM.HMat.BlockBasic

/-!
# Moment cancellation on tangent widths
-/

noncomputable section
open Filter MeasureTheory OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology Set
open scoped ENNReal
open OAI.NumberTheory.BSD.RADCOM.HMat
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw

variable {k : Kinds} {p : Pairs} {n : ℕ} {M : ℕ → ℝ} {β : ℝ} {s : Finset ℕ} {C : HMat ℕ}
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X}
  {ν : Measure Y}
  {g : X → HMat ℕ} {h : Y → HMat ℕ}

variable {pool : Set ℕ}

structure Shot (k : Kinds) (C : HMat ℕ) where
  c : Bool
  col : QCol ℕ
  active : Active k c col
  tan : C.mat * col = 0

theorem Shot.orth (hp : p.Valid k pool) (ho : C.TEq (p.form n) 0)
    {x y : Shot k C} (hy : y.c = true) :
    x.col.adj * p.pairing n * y.col = 0 := by
  have he : C.mat * x.col.hcat y.col = 0 := by
    rw [QMat.mul_hcat,x.tan,y.tan]
    exact QMat.ext fun i j ↦ by cases j <;> rfl
  have h0 : (p.pairing n).adj * y.col = 0 := by
    refine QMat.ext fun i j ↦ ?_
    rw [QMat.mul_apply, QMat.zero_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
    rw [QMat.adj_apply]
    by_contra hh
    have h1 := hp.kind_of_pairing_ne (star_ne_zero.mp (left_ne_zero_of_mul hh))
    have h2 := y.active.color (right_ne_zero_of_mul hh)
    simp [h1.1,hy] at h2
  have e := congrArg (fun A ↦ A.mat.top.right) (ho.pull_eq he)
  rw [mat_pull, QMat.top_mul, QMat.top_mul, QMat.right_mul, QMat.right_hcat,
    QMat.adj_hcat, QMat.top_vcat, zero_pull, Pairs.mat_form, QMat.mul_add, QMat.add_mul,
    QMat.mul_assoc _ (p.pairing n).adj, h0, QMat.mul_zero, add_zero] at e
  exact e

structure Case (k : Kinds) (p : Pairs) (n : ℕ) (β : ℝ) (M : ℕ → ℝ)
    (μ : Measure X) (ν : Measure Y) (g : X → HMat ℕ) (h : Y → HMat ℕ)
    (C : HMat ℕ) (pool : Set ℕ) : Prop where
  law : Law k p n β M μ ν g h
  pairs : p.Valid k pool
  width : k.Width true C
  orth : C.TEq (p.form n) 0

namespace Case

variable (r : Case k p n β M μ ν g h C pool) {f w : HMat ℕ → ℝ}

def Test (_r : Case k p n β M μ ν g h C pool) (w : HMat ℕ → ℝ) :=
  ∀ (m : ℕ) (d : Fin m → Shot k C),
    avg ν (fun y ↦ w (h y) * ∏ j, (h y).quad (d j).col) =
    avg μ (fun x ↦ w (g x) * ∏ j, (g x).quad (d j).col)

/-- Multiplier algebra for orthogonal moments. -/
def alg : Subalgebra ℝ (HMat ℕ → ℝ) where
  carrier := {f | ∀ w, r.Test w → r.Test (f * w)}
  mul_mem' hf hg := by
    intro w hw
    rw [mul_assoc]
    exact hf _ (hg w hw)
  add_mem' hf hg := by
    intro w hw m d
    rw [add_mul]
    simp only [Pi.add_apply, add_mul, avg_add]
    rw [hf w hw m d, hg w hw m d]
  algebraMap_mem' c := by
    intro w hw m d
    simp only [Pi.mul_apply, Pi.algebraMap_apply, mul_assoc, avg_const_mul]
    rw [hw m d]

theorem const (c : ℝ) : (fun _ ↦ c) ∈ r.alg := r.alg.algebraMap_mem c

theorem avg_eq (hf : f ∈ r.alg) :
    avg ν (fun y ↦ f (h y)) = avg μ (fun x ↦ f (g x)) := by
  have h1 : r.Test 1 := by
    intro m d
    simp only [Pi.one_apply, one_mul]
    exact r.law.orth (fun j ↦ (d j).c) _
      ⟨fun j ↦ (d j).active, fun _ _ _ ↦ Shot.orth r.pairs r.orth⟩
  simpa using hf 1 h1 0 Fin.elim0

theorem congr (hf : f ∈ r.alg) (he : ∀ A, k.Width true A → f A = w A) :
    w ∈ r.alg := by
  intro u hu m d
  simpa only [Pi.mul_apply, fun y ↦ he _ (r.law.step.valid y).width,
    fun x ↦ he _ (r.law.lane.valid x).width] using hf u hu m d

theorem shot (s : Shot k C) : (fun A : HMat ℕ ↦ A.quad s.col) ∈ r.alg := by
  intro w hw m d
  simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.mul_apply, mul_assoc,
    mul_left_comm] using hw (m+1) (Fin.cons s d)

theorem quad {x : QCol ℕ} (he : x.EntriesIn qReal) (ht : C.mat * x = 0) :
    (fun A : HMat ℕ ↦ A.quad x) ∈ r.alg := by
  let d (c : Bool) : Shot k C := {
    c := c
    col := x.rowsOn (k ⁻¹' {c})
    active := ⟨fun _ _ h ↦ ((QMat.rowsOn_ne_zero_iff ..).mp h).1, he.rowsOn _⟩
    tan := by rw [← QMat.Graded.rowsOn_mul_eq r.width, ht, QMat.rowsOn_zero]
  }
  have eq : (d false).col + (d true).col = x := by
    dsimp [d]
    rw [show k ⁻¹' {true} = (k ⁻¹' {false})ᶜ from Set.ext fun i ↦ by simp]
    exact QMat.rowsOn_add_rowsOn_compl ..
  apply r.congr (r.alg.add_mem (r.shot (d false)) (r.shot (d true)))
  intro A ha
  have h0 : (d false).col.adj * (A.mat * (d true).col) = 0 := by
    refine QMat.ext fun i j ↦ by_contra fun hn ↦ ?_
    exact Bool.false_ne_true
      (((d false).active.adj.mul (QMat.Graded.mul ha (d true).active)).color hn)
  rw [Pi.add_apply, ← eq, quad_add, QMat.inner_eq_tr, h0]
  simp

variable {ι : Type} {U : QMat ℕ ι}

theorem entry (he : U.EntriesIn qReal) (ht : C.mat * U = 0)
    (B : HMat ℕ) (i j : ι) :
    (fun A : HMat ℕ ↦ ((B+A).pull U i j).re) ∈ r.alg := by
  have hq {x : QCol ι} (hx : x.EntriesIn qReal) :
      (fun A : HMat ℕ ↦ ((B+A).pull U).quad x) ∈ r.alg := by
    simp only [pull_quad, add_quad]
    exact r.alg.add_mem (r.const _) (r.quad (he.mul hx) (by
      rw [← QMat.mul_assoc,ht,QMat.zero_mul]))
  have ei := QMat.entriesIn_unitCol qReal i
  have ej := QMat.entriesIn_unitCol qReal j
  apply r.congr (r.alg.mul_mem (r.const (1/2))
    (r.alg.sub_mem (r.alg.sub_mem (hq (ei.add ej)) (hq ei)) (hq ej)))
  intro A _
  simp only [Pi.mul_apply, Pi.sub_apply, quad_add, QMat.inner_eq_tr]
  generalize (B+A).pull U = F
  simp [QMat.tr, finsum_eq_sum_of_fintype]
  ring

theorem polynomial [Fintype ι] [DecidableEq ι] (he : U.EntriesIn qReal)
    (ht : C.mat * U = 0) (I B : HMat ℕ) :
    (fun A : HMat ℕ ↦ poly I C U (B+A)) ∈ r.alg := by
  refine r.alg.mul_mem (r.const _) ?_
  have e : (fun A : HMat ℕ ↦ rd ((B+A).pull U)) =
      ∑ σ : Equiv.Perm ι, (fun _ ↦ ((σ.sign : ℤ) : ℝ)) *
        ∏ i, (fun A ↦ ((B+A).pull U (σ i) i).re) := by
    funext A
    simp only [rd, Matrix.det_apply', Matrix.of_apply, Finset.sum_apply,
      Pi.mul_apply, Finset.prod_apply]
  rw [e]
  exact r.alg.sum_mem fun _ _ ↦ r.alg.mul_mem (r.const _) (r.alg.prod_mem
    fun _ _ ↦ r.entry he ht _ _ _)

end Case

public theorem Law.delta_limit_orth [RegionTheory]
    (L : Law k p n β M μ ν g h) (hp : p.Valid k pool) (hs : p.axes n ⊆ s)
    (hv : k.Valid s true C) (hn : 0 ≤ C) (ho : C.TEq (p.form n) 0) :
    Tendsto (fun t : ℝ ↦ delta μ ν g h (diagId s) C (t • diagId s)) atTop (𝓝 0) := by
  have hc := valid_cost hv hn
  obtain ⟨U,hf,_,he⟩ := hc.exists_tframe_in
    (Kinds.Valid.diagId (k := k) (rw := true)).real_entries hv.real_entries
    (Nat.card_fin _)
  have r : Case k p n β M μ ν g h C pool := ⟨L,hp,hv.width,ho⟩
  refine L.delta_limit_of_poly hs hc hf he 0 (fun t ↦ sub_eq_zero.mpr ?_)
  exact r.avg_eq (r.polynomial he hf.tangent _ _)

end OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
