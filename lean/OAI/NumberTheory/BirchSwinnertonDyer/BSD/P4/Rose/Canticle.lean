module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Potential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Ice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Whiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rotate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.PanelValue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Frame.Convey

/-!
# The circle quorum

Identify its key with the multiplicative Lie key, by the same
relative rotation as for the higher twists. Read off the archimedean
period, and the tangent frame at all finite places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log Common Hodge
open P6 SampleSeed SampleFrames Graph
open scoped _root_.Matrix

lemma panel_bp (p : Nat.Primes) : rose.bp 0 p () = u p := by
  have h := (frames.atSeed rose 0).bp_norm p
  rw [Matrix.det_unique (n := Unit)] at h
  change Periods.col p (rose.bp 0 p ()).val () * BDR.t p ^ 1 = -iotaD p at h
  rw [pow_one] at h
  refine D.ext (Periods.col_injective p Unit ?_)
  erw [col_u]
  exact funext (fun | ⟨⟩ => (eq_div_iff (BDR.t_ne_zero p)).mpr h)

lemma panel_bc :
    per () () • (rose.bc 0).col () = (fun _ => 1) := by
  have h := (frames.atSeed rose 0).bc_norm
  rw [Matrix.det_unique (n := Unit)] at h
  change (rose.bc 0).col () () * (-(2 * Real.pi * Complex.I)) ^ 1 = -Complex.I at h
  funext (_ : Unit)
  rw [Pi.smul_apply, per_apply, Complex.real_smul]
  apply mul_right_cancel₀ Complex.I_ne_zero
  push_cast
  linear_combination -h

open P3.Raw (Sheet)
open Proj.Hom

lemma wick_path {C : Context} (P : Pool C) :
    P.wickCol mark = (Sheet.flame C).hom.real ≫ P.cCol Y (fun _ => 1) ≫ (P.projJ Y).real := by
  have h : (P.mapJ mark.ι).real ≫ (P.mapJ pr).real = 𝟙 _ := by
    rw [← real_comp, ← P.mapJ_comp, ι_pr, P.mapJ_id, real_id]
  have hpath : pr.hom.matrix.castInt ℂ *ᵥ (fun i => (mark.lift i : ℂ)) = fun _ => 1 := by
    funext i
    refine ((Int.castRingHom ℂ).map_mulVec pr.hom.matrix mark.lift i).symm.trans ?_
    rw [pr_lift, map_one]
  conv_lhs =>
    rw [← Category.comp_id (P.wickCol mark), ← h, P.wickCol_mapJ_assoc]
  rw [← real_comp, P.projJ_mapJ, real_comp, ← Category.assoc (P.pathCol _ _),
    ← hpath, ← P.cCol_mapD]
  rfl

variable (B : Basin)

def projection : B.pool.D Y ≅ B.pool.J Y :=
  have := proj_iso B.pool Y Y_weights
  asIso (B.pool.projJ Y)

variable [HighOn]

/-- Square frame and markings, using the relative panel bases. -/
def quorum : Quorum B Y Unit where
  ms := ms
  basis := (panel B.pool rose 0).frame.convey (projection B)
  mild := (panel B.pool rose 0).mild.convey _

lemma quorum_ms : (quorum B).ms = ms := rfl

lemma quorum_key : (quorum B).basis.key = B.pool.stamp (GS.Gm ℚ) :=
  (Lambda.Frame.key_convey ..).trans ((rotate B.pool 0).trans (panel_tate _))

lemma quorum_arch :
    (quorum B).basis.arch.col () =
      B.pool.cCol Y ((rose.bc 0).col ()) ≫ (B.pool.projJ Y).real := rfl

lemma quorum_fin (p) :
    ((quorum B).basis.fin p).col () =
      (B.pool.jetD Y p).col (rose.bp 0 p ()) ≫ (B.pool.projJ Y).finite p := rfl

lemma quorum_tuned : (quorum B).Tuned tanBasis := by
  rintro p ⟨⟩
  rw [quorum_fin, panel_bp, B.pool.jetD_projJ, coe_tanBasis]
  rfl

lemma wick_col :
    B.pool.wickCol mark = per () () • (quorum B).atReal.col () := by
  have h : (fun _ : Y.obj.ι => (1 : ℂ)) = per () () • (rose.bc 0).col () := panel_bc.symm
  rw [wick_path, h, Pool.cCol_smul, Linear.smul_comp, ← quorum_arch,
    Linear.comp_smul]
  rfl

lemma quorum_readout : (quorum B).Readout per := by
  rintro ⟨⟩ ⟨⟩
  rw [quorum_ms, ms, wick_col, Linear.smul_comp, Fixture.col_row_self]

open Filter

/-- At finite places, whenever S guarded and the soundings high. -/
lemma carol :
    ∀ᶠ s in atTop, ∀ S : Finset Nat.Primes, Guarded S →
      ∃ h : (quorum B).Call s S, ∀ (k : h.Load) p,
        (k.whistle p).Heard ∧
        (k.whistle p).shift = -(index S p : ℝ) * Real.log p.val := by
  filter_upwards [(quorum B).eventually_call_all,
    Quorum.smoke rose_flow (quorum_tuned B)] with s call tell S hs
  let h := call S hs (entry (two_mem hs)) (fun _ => entry_mark (two_mem hs))
  refine ⟨h, fun k p => ?_⟩
  have smoke := tell S h k
  have heard := (smoke.played p).mpr ⟨rose_frost p, rose_linearIndependent p⟩
  refine ⟨heard,(smoke.wage p heard).trans ?_⟩
  rw [quorum_ms, rose_thaw p (two_mem hs)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
