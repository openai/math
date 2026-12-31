module

public import OAI.NumberTheory.Langlands.ArithPort
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.TensorPP.PPPull
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.RankHomLimit
import Mathlib.Topology.MetricSpace.Lipschitz
import OAI.NumberTheory.Langlands.TensorPP.OfCategory
import OAI.NumberTheory.Langlands.TensorPP.InsertPP
import OAI.NumberTheory.Langlands.CylAction.Action
import OAI.NumberTheory.Langlands.AFExact

/-!
# Bundle ports: the passive factor and cut action

Between positive-rank neutral bundles, the passive factor is neutral
and has positive rank (determined). Positive-rank bundles indeed admit
a normalized action on their generic cuts by ports.
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {A B C D : R.Bundle}

/-- The passive factor in a neutral amplification is neutral. -/
theorem ArithmeticIntersections.Arith.Bundle.Neutral.of_tensor (hA : A.Neutral)
    (hr : 0 < A.rank) (h : (A.tensor D).Neutral) : D.Neutral := by
  have ha : 0 < R.rk A.obj := lt_of_lt_of_eq hr (R.rank_iso A.iso).symm
  have ht {X : R.C} : R.deg (A.obj ⊗ₒ X) = R.rk A.obj * R.deg X := by
    rw [R.deg_tensor, hA.obj.deg, zero_mul, add_zero]
  apply Bundle.neutral_iff.mpr
  constructor
  · exact (mul_eq_zero.mp (ht.symm.trans h.deg)).resolve_left ha.ne'
  · intro U
    have hu : R.deg (A.obj ⊗ₒ U.obj) ≤ 0 :=
      le_trans (R.deg_range_of_monic
        ((R.exact_left A.obj).map_monic U.incl_monic)).ge (h.obj.nonpos _)
    exact nonpos_of_mul_nonpos_right (ht ▸ hu) ha

namespace Port

open CategoryTheory.Langlands

theorem passive_neutral (hA : A.Neutral) (ha : 0 < A.rank) (hB : B.Neutral)
    (e : IsoA (A.tensor D).obj B.obj) : D.Neutral :=
  hA.of_tensor ha (hB.of_iso e)

theorem passive_rank_mul (e : IsoA (A.tensor D).obj B.obj) :
    A.rank * D.rank = B.rank :=
  (R.rank_tensor ..).symm.trans (R.rank_iso ((A.tensor D).mapIso B e))

theorem passive_pos (ha : 0 < A.rank) (hb : 0 < B.rank)
    (e : IsoA (A.tensor D).obj B.obj) : 0 < D.rank :=
  pos_of_mul_pos_right ((passive_rank_mul e).symm ▸ hb) ha.le

theorem passive_rank (ha : 0 < A.rank) (e : IsoA (A.tensor D).obj B.obj) :
    D.rank = B.rank / A.rank :=
  (eq_div_iff_mul_eq ha.ne').mpr ((mul_comm ..).trans (passive_rank_mul e))

theorem exists_bmk (p : BPort A B) :
    ∃ (D : R.Bundle) (e : IsoA (A.tensor D).obj B.obj), p = .bmk D e := by
  obtain ⟨D, e, h⟩ := p.exists_mk
  exact ⟨_, R.obj.iso e, h⟩

/-- Generic cylinders. -/
private noncomputable def action (R : Arith) :
    CylAction (fun X => Sb (R.gen X)) where
  map i := (R.gen.iso i).hom.push
  cyl Y := (tRight (R.gen Y)).sub

private theorem valid : (action R).Valid := by
  have h : action R =
      ((TensorPP.ofCategory R.G).pull R.genT).action := by
    unfold action TensorPP.action
    congr
    funext Y X a
    rw [TensorPP.pull_cyl]
    exact (Mor.aid_push _).symm
  rw [h]
  apply TensorPP.valid

theorem cut_bmk (e : IsoA (A.tensor D).obj B.obj) (X : A.Cut) :
    (bmk D e).cut X =
      ((A.tensor D).mapIso B e).hom.push ((tRight D.gen).sub X) :=
  valid.port_mk (X := A.inB) (Y := B.inB) D.inB (Arith.isoObj e) X

theorem cut_ofIso (e : IsoA A.inB B.inB) (X : A.Cut) :
    (ofIso e).cut X = (R.gen.iso e).hom.push X :=
  valid.port_ofIso e X

theorem cut_binl (D : R.Bundle) (X : A.Cut) :
    (binl A D).cut X = (tRight D.gen).sub X :=
  valid.port_inl (X := A.inB) X D.inB

@[simp] theorem cut_refl (X : A.Cut) : (refl A.inB).cut X = X :=
  valid.port_refl (X := A.inB) X

theorem cut_trans (p : BPort A B) (q : BPort B C) (X : A.Cut) :
    (p.trans q).cut X = q.cut (p.cut X) :=
  valid.port_trans p q X

variable (p : BPort A B)

@[simp] theorem cut_bot : p.cut ⊥ = ⊥ := by
  obtain ⟨D, e, rfl⟩ := p.exists_bmk
  rw [cut_bmk, AF.sub_bot, Mor.push_bot]

@[simp] theorem cut_top : p.cut ⊤ = ⊤ := by
  obtain ⟨D, e, rfl⟩ := p.exists_bmk
  rw [cut_bmk, AF.sub_top]
  exact (Mor.push_top _).trans ((A.tensor D).mapIso B e).hom_epic.range

theorem cut_sup (X Y : A.Cut) : p.cut (X ⊔ Y) = p.cut X ⊔ p.cut Y := by
  obtain ⟨D, e, rfl⟩ := p.exists_bmk
  rw [cut_bmk, cut_bmk, cut_bmk, (tRight_exact _).sub_sup]
  exact Mor.push_sup ..

theorem cut_inf (X Y : A.Cut) : p.cut (X ⊓ Y) = p.cut X ⊓ p.cut Y := by
  obtain ⟨D, e, rfl⟩ := p.exists_bmk
  rw [cut_bmk, cut_bmk, cut_bmk, (tRight_exact _).sub_inf]
  exact ((A.tensor D).mapIso B e).hom_monic.push_inf ..

theorem cut_mono : Monotone p.cut :=
  fun _ _ h => le_sup_left.trans (by rw [← p.cut_sup, sup_eq_right.mpr h])

theorem rank_cut_bmk (e : IsoA (A.tensor D).obj B.obj) (X : A.Cut) :
    R.rank ((bmk D e).cut X).obj = D.rank * R.rank X.obj := by
  rw [cut_bmk]
  exact ((len R.G).sb_push_monic ((A.tensor D).mapIso B e).hom_monic _).trans
    ((tRight_scales _).sb_mul _)

theorem rank_cut (ha : 0 < A.rank) (X : A.Cut) :
    R.rank (p.cut X).obj = (B.rank / A.rank) * R.rank X.obj := by
  obtain ⟨D, e, rfl⟩ := p.exists_bmk
  rw [rank_cut_bmk, passive_rank ha e]

theorem dist_cut_bmk (e : IsoA (A.tensor D).obj B.obj) (X Y : A.Cut) :
    dist ((bmk D e).cut X) ((bmk D e).cut Y) = D.rank * dist X Y := by
  have hdist {A : R.Bundle} (X Y : A.Cut) :
      dist X Y = R.rank (X ⊔ Y).obj - R.rank (X ⊓ Y).obj := by
    rw [dist_eq_rdist, rdist_eq]; rfl
  rw [hdist, hdist, ← cut_sup, ← cut_inf, rank_cut_bmk, rank_cut_bmk, mul_sub]

theorem dist_cut (ha : 0 < A.rank) (X Y : A.Cut) :
    dist (p.cut X) (p.cut Y) = (B.rank / A.rank) * dist X Y := by
  obtain ⟨D, e, rfl⟩ := p.exists_bmk
  rw [dist_cut_bmk, passive_rank ha e]

theorem cut_continuous : Continuous p.cut := by
  obtain ⟨D, e, rfl⟩ := p.exists_bmk
  exact (LipschitzWith.of_dist_le_mul (K := ⟨D.rank, R.rank_nonneg _⟩)
    fun _ _ => (dist_cut_bmk ..).le).continuous

open scoped RankMetric in
theorem cut_iSup [LengthComplete R.G] {ι : Sort*} (f : ι → A.Cut) :
    p.cut (⨆ i, f i) = ⨆ i, p.cut (f i) :=
  map_iSup_of_continuous p.cut_continuous p.cut_bot p.cut_sup f

open scoped RankMetric in
theorem cut_iInf [LengthComplete R.G] {ι : Sort*} (f : ι → A.Cut) :
    p.cut (⨅ i, f i) = ⨅ i, p.cut (f i) :=
  map_iSup_of_continuous (L := A.Cutᵒᵈ) (M := B.Cutᵒᵈ)
    p.cut_continuous p.cut_top p.cut_inf f

variable (hb : 0 < B.rank)
include p hb

theorem source_pos : 0 < A.rank := by
  obtain ⟨D, e, _⟩ := p.exists_bmk
  rw [← passive_rank_mul e] at hb
  exact pos_of_mul_pos_left hb (R.rank_nonneg _)

theorem cut_injective : Function.Injective p.cut := by
  intro X Y h
  have ha := p.source_pos hb
  rw [← dist_eq_zero, p.dist_cut ha, mul_eq_zero] at h
  exact dist_eq_zero.mp (h.resolve_left (div_pos hb ha).ne')

theorem cut_le_cut {X Y : A.Cut} : p.cut X ≤ p.cut Y ↔ X ≤ Y := by
  rw [← sup_eq_right, ← p.cut_sup, (cut_injective p hb).eq_iff, sup_eq_right]

end Port
end OAI.NumberTheory.Langlands
