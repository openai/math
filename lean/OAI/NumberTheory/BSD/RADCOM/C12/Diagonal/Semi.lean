module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Cross

import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Slope
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! # Semistability by diagonal comparison -/

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Desk

open Eul
open scoped Quaternion RealInnerProductSpace

variable {T : Tower} {W : Coh} [T.Laws]
  [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB]
  [Pen.Laws] [Pen.FamilyService] [GramTheory]

variable {F G K : Pen T W.C} {u v : HMat ℕ} {s t : Finset ℕ} {P Q : QMat ℕ ℕ}
open QMat hiding mul_one one_mul

variable (y : Desk T W)

open Filter Topology

private lemma call_le (f : F.Based) (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    (nn : 0 ≤ v) (le : u ≤ v) :
    (W.slope (F.obj u)).call 0 ≤ F.delta v := by
  refine (f.toSeparated.call_mono f.bun 0 hu hv le).trans ?_
  have e := f.toSeparated.call_sub_le f.bun f.zero_mem hv nn
    ((f.r_one f.zero_mem).trans (f.r_one hv).symm) 0
  rwa [(SLaw.upper_iff _ _).mp f.neutral.upper, f.neutral.eq, f.d_delta hv, sub_zero, sub_zero] at e

/-- A cross-term with a real row-block in the Gram kernel has zero call at zero,
by domination by PSD widths of arbitrarily low cost. -/
private lemma call_zero (f : F.Based) (hu : u ∈ F.dom)
    (he : u = P.cross Q) (hp : P.sq.Width F.supp) (hq : Q.sq.Width F.supp)
    (re : Q.EntriesIn qReal) (ker : Q * (y.hg F).mat = 0) :
    (W.slope (F.obj u)).call 0 ≤ 0 := by
  have z : F.delta Q.sq = 0 := by
    rw [← f.d_delta (f.mem hq), y.d_inner f (f.mem hq) re.sq, HMat.inner_eq_tr,
      HMat.mat_sq, QMat.mul_assoc, ker, QMat.mul_zero, tr_zero]
  have small : Tendsto (fun t : ℚ => t • F.delta P.sq) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [Rat.smul_def] using ((Rat.continuous_coe_real.tendsto 0).smul_const (F.delta P.sq))
  apply ge_of_tendsto small
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have e := call_le f hu (f.mem ((hp.rat_smul t).add (hq.rat_smul t⁻¹)))
    (add_nonneg (smul_nonneg ht.le (QMat.sq_nonneg _))
      (smul_nonneg (inv_nonneg.mpr ht.le) (QMat.sq_nonneg _)))
    (he ▸ P.cross_le_rat Q ht)
  rwa [map_add, map_rat_smul, map_rat_smul, z, smul_zero, add_zero] at e

private lemma cross_id (A B : QMat ℕ ℕ) (u : HMat ℕ) :
    u.pull A + (-u).pull B =
      ((2⁻¹ : ℚ) • (u.mat * (A+B))).cross (A-B) := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, QMat.smul_cross]
  apply HMat.ext
  simp [QMat.mul_add, QMat.add_mul, QMat.sub_mul, QMat.mul_sub, QMat.mul_assoc]
  module

variable {y}

private lemma kernel (hf : y.Diagonal F) (p : Copy F.supp s P) (d : Disjoint F.supp s) :
    (diagId F.supp - P.adj) * (y.hg (F.prod (F.pull s P 0))).mat = 0 := by
  let G := F.pull s P 0
  let K := F.prod G
  have f := hf.based
  have m : y.Transform F G P := y.transform_copy f p
  have hg := m.diagonal hf
  have g := hg.based
  have hk : y.Diagonal K := hf.prod hg d
  have k := hk.based
  have clip : P.adj * diagId G.supp = P.adj := p.rows.adj.mul_diagId
  calc
    _ = diagId F.supp * y.M K K - P.adj * (diagId G.supp * y.M K K) := by
      rw [hk.eqn, ← QMat.mul_assoc, clip]; exact QMat.sub_mul ..
    _ = y.M F K - P.adj * y.M G K := by
      rw [(y.transform_left f g d).M_left k, (y.transform_right f g d).M_left k]
    _ = 0 := by
      rw [m.M_left k, ← QMat.mul_assoc, p.ortho, (y.M_rows f k).diagId_mul, sub_self]

private lemma call_pair (hf : y.Diagonal F) (hu : u ∈ F.dom) :
    (W.slope (F.obj u * F.obj (-u))).call 0 ≤ 0 := by
  -- Pair with a second copy at width representing -u.
  have f := hf.based
  have h := f.width hu
  obtain ⟨s,P,p,d⟩ := copy_fresh F.supp F.supp
  let G := F.pull s P 0
  let v := (-u).pull P.adj
  have g : G.Based := (y.transform_copy f p).right
  have hv : v ∈ G.dom :=
    g.mem ⟨h.neg.allowed.pull p.allowed.adj, (-u).on_pull p.rows.adj⟩
  have e : G.obj v = F.obj (-u) := by
    change F.obj (((-u).pull P.adj).pull P + 0) = _
    rw [add_zero, ← HMat.pull_mul, p.ortho, h.neg.on.pull_diagId]
  have j := f.family.product g.family d
  rw [← e, ← j.obj hu hv]
  -- The signed pair is pure cross-term; one row in kernel.
  let A := diagId F.supp
  let B := P.adj
  have ae : u.pull A = u := h.on.pull_diagId
  have eq := cross_id A B u
  rw [ae] at eq
  have a : A.Allowed := .diagId _
  have b : B.Allowed := p.allowed.adj
  have x : A.Cols (F.prod G).supp := (cols_diagId _).mono Finset.subset_union_left
  have z : B.Cols (F.prod G).supp := p.rows.adj.mono Finset.subset_union_right
  apply y.call_zero (f.prod g d) (j.mem hu hv) eq _ _
    ((entriesIn_diagId _ _).sub p.real.adj) (kernel hf p d)
  · have u_ok : u.mat.Allowed := h.allowed
    refine ⟨((u_ok.mul (a.add b)).rat_smul _).sq, ?_⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact (((x.add z).mul _).smul _).sq
  · exact ⟨(a.sub b).sq, (x.sub z).sq⟩

lemma Diagonal.semi (hf : y.Diagonal F) (hu : u ∈ F.dom) :
    W.Semi (F.obj u) (W.d (F.obj u)) := by
  have f := hf.based
  have hv := f.mem (f.width hu).neg
  refine ⟨f.bun hu, by rw [f.r_one hu, mul_one], ?_⟩
  have h : (W.slope (F.obj u)).Upper (W.d (F.obj u)) := by
    rw [SLaw.upper_iff]
    apply le_antisymm _ (SLaw.call_nonneg ..)
    have n := call_pair hf hu
    rw [W.slope_mul (f.bun hu) (f.bun hv)] at n
    apply le_trans _ n
    have r := (f.bun hv).slope_mass.trans (f.r_one hv)
    simpa only [r, mul_one, add_neg_cancel] using
      (W.slope (F.obj u)).le_call_mul (W.slope (F.obj (-u))) (W.d (F.obj u))
        (t := -W.d (F.obj u)) (by rw [r, one_mul, (f.bun hv).slope_moment,
          f.d_delta hu, f.d_delta hv, map_neg])
  intro _ hx
  exact (f.bun hu).upper_iff.mp h hx

lemma Diagonal.semi_E (hf : y.Diagonal F) (c : ∀ i ∈ F.supp, color i = .E)
    (hu : u ∈ F.dom) : W.Semi (F.obj u) ⟪u, y.hg F⟫ := by
  refine y.d_inner hf.based hu ?_ ▸ hf.semi hu
  have h := hf.width hu
  intro i j
  by_cases hi : i ∈ F.supp
  · simpa [c i hi] using h.allowed.tint.mem i j
  · rw [h.on.rows.eq_zero hi]; exact zero_mem _

end OAI.NumberTheory.BSD.RADCOM.C12.Desk
