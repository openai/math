module

public import OAI.NumberTheory.Langlands.AG.VDivR.BoundedBy
public import OAI.NumberTheory.Langlands.AG.RowsAPI
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.VDivDenominator
import OAI.NumberTheory.Langlands.AG.RealCoeff.RealCoeffCone

/-!
# Criterion for tube bounds through rows
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] {X : Space k} {G : GD X} {t : Parameter G}
variable {s : Set X.Pt} {v w : VDivR t}

/-- Closure prerequisite. -/
def NormalForBounds (k : Type) [Field k] : Prop :=
  ∀ ⦃X Y : Space k⦄ ⦃f : X ⟶ Y⦄, NormalP Y → OpenImm f → NormalP X

namespace VDivR.BoundedBy

lemma add (hv : BoundedBy v s) (hw : BoundedBy w s) : BoundedBy (v+w) s := by
  intro R x f h
  obtain ⟨n,pos,b⟩ := hv x f h
  obtain ⟨m,pos',b'⟩ := hw x f h
  refine ⟨n+m,add_pos pos pos',fun A g y ne e hy => ?_⟩
  rw [map_add,add_mul]
  exact add_le_add (b _ _ _ ne e hy) (b' _ _ _ ne e hy)

lemma smul (hv : BoundedBy v s) {r : ℝ} (hr : 0 ≤ r) : BoundedBy (r • v) s := by
  intro R x f h
  obtain ⟨n,pos,b⟩ := hv x f h
  refine ⟨r*n+1,by positivity,fun A g y ne e hy => ?_⟩
  rw [map_smul,smul_eq_mul,add_mul,mul_assoc,one_mul]
  exact (mul_le_mul_of_nonneg_left (b _ _ _ ne e hy) hr).trans
    (le_add_of_nonneg_right (A.val_nonneg (mt A.ι_eq_zero.mp ne)))


lemma rows (r : (t.over (X.onSet sᶜ).ι).Rows)
    (h : ∀ i, 0 ≤ r.val i (pull (GD.fromDiscrete _ _) (t.over_away (X.onSet sᶜ).ι) v)) :
    BoundedBy (-v) s := by
  let j := (X.onSet sᶜ).ι
  let b := pull (GD.fromDiscrete _ _) (t.over_away j)
  intro R
  refine RealCoeff.generated_nn (fun i => (r.val i).comp b)
    (fun i _ hv => r.rational_val i (hv.map _))
    (fun x => BoundedBy (-x) s) ?_ ?_ ?_ h
  · rintro x hx ⟨n,pos,d,e⟩
    have eff : (VDiv.onSet sᶜ d).Effective := by
      refine r.detect _ fun i => ?_
      have hh := nsmul_nonneg (hx i) n
      rw [← map_nsmul,e,LinearMap.comp_apply] at hh
      rw [← Parameter.Touch.eval_of]
      change 0 ≤ (r.val i) (RealCoeff.of (VDiv.pull _ _ d))
      rw [← pull_of]
      exact hh
    rw [← inv_smul_smul₀ (show (n:ℝ) ≠ 0 by positivity) x, Nat.cast_smul_eq_nsmul, e, ← smul_neg]
    intro _
    exact smul (of_effective eff) (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  · intro _ _ a b; rw [neg_add]; exact a.add b
  · intro _ _ h a; rw [← smul_neg]; exact a.smul h


private lemma root_restrict {Y : Space k} {j : Y ⟶ X} (hj : OpenImm j)
    {y} (hy : (t.over j).RootPoint y) :
    t.RootPoint (ptMap j y) := by
  have eq : (t.over j).sec.zeroSet = _ := t.sec.zeroSet_pull j
  unfold Parameter.RootPoint at hy
  rw [eq] at hy
  refine ⟨hy.1, ?_⟩
  intro x hx le
  obtain ⟨x,rfl⟩ := (show x ⤳ ptMap j y from le).mem_open hj.isOpen ⟨_,rfl⟩
  exact hj.pt.isInducing.specializes_iff.mpr
    (hy.2 hx (hj.pt.isInducing.specializes_iff.mp le))

lemma criterion [ChartedAPI k] [RowsAPI k]
    (normal : NormalForBounds k) (hx : Charted X) (hn : NormalP X)
    (hd : Dense t.sec.zeroSetᶜ) (hs : IsClosed s)
    (h : ∀ a : t.Touch, a.center ∉ s → t.RootPoint a.center → a.eval v ≤ 0) :
    BoundedBy v s := by
  let j := (X.onSet sᶜ).ι
  have hj : OpenImm j := openImm_onSet hs.isOpen_compl
  obtain ⟨r,hr⟩ := (t.over j).rows_exact (hx.openImm hj) (normal hn hj) (by
    change Dense (t.sec.pull j).zeroSetᶜ
    rw [QC.Sec.zeroSet_pull]
    exact hd.preimage hj.isOpenMap)
  rw [← neg_neg v]
  apply rows r
  intro i
  let b := r.row i
  let a : t.Touch := ⟨b.A, j.app b.x, b.hx, b.norm⟩
  have ce : a.center = ptMap j b.center := (ptMap_point j b.x ⟨IsLocalRing.maximalIdeal _,_⟩).symm
  rw [map_neg,map_neg,neg_nonneg]
  change eval b.A b.x b.hx _ ≤ 0
  rw [eval_pull]
  apply h a
  · rw [ce]; exact (range_ptMap_onSet sᶜ).le ⟨_,rfl⟩
  · rw [ce]; exact root_restrict hj ((hr _).mpr ⟨i,rfl⟩)

lemma touch (hv : BoundedBy v s) (hs : IsClosed s)
    (a : t.Touch) (ha : a.center ∉ s) : a.eval v ≤ 0 := by
  obtain ⟨n,_,h⟩ := hv a.x 1 (fun p hp => (ha
    (((IsLocalRing.specializes_closedPoint p).map (continuous_point a.x)).mem_closed hs hp)).elim)
  have e := h a.A (𝟙 _) a.x one_ne_zero (X.map_id _) a.hx
  change a.eval v ≤ n * a.A.val (a.A.ι 1) at e
  rwa [show a.A.ι 1 = 1 from a.A.ι.hom.map_one, a.A.val_one, mul_zero] at e

end VDivR.BoundedBy
end OAI.NumberTheory.Langlands.AG
