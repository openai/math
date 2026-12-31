module

public import OAI.NumberTheory.Langlands.AG.WP.Chow
public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.AG.EulerOn
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection

import OAI.NumberTheory.Langlands.AG.Edge
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.Calibrate
import OAI.NumberTheory.Langlands.AG.TopDetect
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.SpaceNear
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.WP.Reindex

/-! # Chow of weighted projective bundles -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP
open Space

variable {k : Type} [Field k] {X : Space k} {I : Type} [Fintype I]
  (w : Weights I)

section

variable (X I)
private abbrev trivialE (_ : I) := QC.unit X

variable {I}
private def xcoord (i : I) : (line w (trivialE X I)).sheaf.Sec :=
  (Pivot.v i 1).sec w

private def ycoord (i : I) : (QC.unit (aff (trivialE X I))).Sec :=
  .ofHom (affV (trivialE X I) i)

variable {X}
open QC


private lemma trivialCoords :
    SupMul.Coords (affι w (trivialE X I) ≫ π w (trivialE X I)) (ycoord X)
      Finset.univ.toList where
  nodup := Finset.nodup_toList _
  ext {A} u v h e := by
    rw [← affMk_eta u, ← affMk_eta v]
    have f : u.val.2.v = v.val.2.v := by
      funext i
      exact LinearMap.ext_ring (e i (by simp))
    exact congr (congrArg _ h) f
  lift {A} y c := by
    refine ⟨affMk y (fun i => (c i) • LinearMap.id),rfl,fun i _ => ?_⟩
    exact mul_one _

private lemma trivialOpen :
    SupMul.zeros (xcoord X w) Finset.univ.toList ⊆ Set.range (ptMap (affι w _)) := by
  intro p hp
  induction p using inductionVec with | pt K x z hz =>
  have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)
  rcases Vec.regular_iff.mp hz with hu|⟨i,a,ha⟩
  · obtain ⟨p,h⟩ := (mem_affι w _).mp ((Pivot.u.chart_mem w z hz).mpr hu)
    exact ⟨point p ⊥, by rw [ptMap_point,h]⟩
  · have h1 := (SupMul.mem_zeros ..).mp hp i (by simp)
    exfalso
    apply (xcoord X w i).zeroSet_subset h1
    rw [xcoord,Sec.point_mem_nonvanishing_frame _ (z.frame hz),Pivot.frame_sec]
    have h : IsUnit (a * (z.v i 1)) := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul,mul_one]
      exact ha
    exact ((isUnit_of_mul_isUnit_right h).pow _).ne_zero

private lemma affineIso (E : I → QC X) :
    IsIso (((boundary w E).pull (affι w E)).hom) := by
  apply isIso_of_app_bijective
  intro A p
  have h := (mem_affι w _).mpr ⟨p,rfl⟩
  rw [Sec.away_mem_line] at h
  obtain ⟨e,h⟩ := h
  change Function.Bijective (fun a : A => a • (boundary w E).eval ((affι w E).app p))
  rw [← h]
  refine ⟨fun a b h => ?_,fun m => ⟨e.coeff m, e.coeff_smul_vec _⟩⟩
  simpa [Line.Frame.coeff_smul] using congrArg e.coeff h

end

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [WPFlatAPI k] [FlatCyclesAPI k] [FlatAPI k]
  [EulerAPI k] [EulerOnAPI k]

private lemma trivial_top :
    (flatOp (π w (trivialE X I))).integral
      (c1 (line w (trivialE X I)) ^ Fintype.card I) =
        ((∏ i, w.mult i : ℕ) : ℚ) • (1 : A X) := by
  have hu : ∀ i, (trivialE X I i).HasRank 1 := fun _ => (QC.Line.one X).isLine
  have := affineIso w (trivialE X I)
  have eq := SupMul.calibrate (bproper w (fun i => (hu i).isBundle))
    (bflat w hu) (openImm_affι w _) (line w _).isLine (xcoord X w) _
    (trivialOpen w) (trivialCoords w)
    (asIso (((boundary w _).pull (affι w _)).hom)) w.mult w.mult_pos ?_
  · rw [Finset.length_toList,Finset.card_univ,Finset.prod_map_toList] at eq
    exact eq
  · intro i
    ext A p
    rw [QC.Sec.eval_map, QC.Sec.eval_pow]
    exact edge_aff w (fun _ => QC.Line.one X) i p (1 : A)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [ChowModelAPI k] [ChernAPI k]
include p

variable {E : I → QC X}

private lemma top (hE : ∀ i, (E i).HasRank 1) :
    (flatOp (π w E)).integral (c1 (line w E) ^ Fintype.card I) =
      ((∏ i, w.mult i : ℕ) : ℚ) • (1 : A X) := by
  apply sub_eq_zero.mp
  have hf := bflat_line w hE
  refine A.zero_local p (Op.mem_graded.mp (Submodule.sub_mem _ (Op.mem_graded.mpr ?_)
    (Submodule.smul_mem _ _ (Op.mem_graded.mpr (Op.unit_degree X))))) ?_
  · simpa using hf.degree.integral ((c1_degree _).pow (Fintype.card I))
  intro T _ u t
  obtain ⟨A,x,hx,q,rfl⟩ := IsScheme.exists_chart t
  obtain ⟨s,hs,g,h⟩ := (((QC.Line.one T).isLine.local_free x q).and
    (Near.all (fun i => ((hE i).pull u).local_free x q))).exists_away
  let j := ofPoint (T.map (toAway s) x)
  refine ⟨_, j,hx.away s, ?_,?_⟩
  · obtain ⟨q',hq'⟩ := exists_primeMap_toAway hs
    rw [range_ptMap_ofPoint]
    exact ⟨q',by rw [point_map,hq']⟩
  let e (i : I) : (QC.pull (j ≫ u)).obj (E i) ≅ trivialE _ I i := (h i).some ≪≫ g.some.symm
  have pb := Arrow.reindex_pb w e
  rw [map_sub, sub_eq_zero, map_smul,map_one,Op.pull_integral _ (bproper w
    (fun i => (hE i).isBundle)) pb, flatOp_base hf pb, map_pow, ← c1_pull,
    c1_iso ((Arrow.reindex e).lineIso w), trivial_top]

variable [OpDetectAPI k]

private lemma normalizationProof (hE : ∀ i, (E i).HasRank 1)
    {h : ℝ} (_hh : 0 < h) : Normalization w E h := by
  have speed (i) : (w.speed h i)⁻¹ = h / w.D * w.mult i := by
    have hb : (w.b i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (w.pos i)).ne'
    have hm : (w.mult i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (w.mult_pos i)).ne'
    rw [Weights.speed, inv_div, ← w.mult_mul i, Nat.cast_mul]
    field_simp
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have hd := (bflat_line w hE).degree.integral ((c1_degree (line w E)).pow n)
    rw [xi, smul_pow, ← map_pow, map_smul, RA.integral_of,
      OpDetectAPI.neg hd (by simpa [neg_add_eq_zero] using hn), map_zero, smul_zero]
  · rw [xi, smul_pow, ← map_pow, map_smul, RA.integral_of, top w p hE,
      Nat.cast_smul_eq_nsmul, map_nsmul, map_one, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp_rw [speed]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Nat.cast_prod,
      Algebra.smul_def,mul_one]
  · let L (i) : QC.Line X := ⟨_,hE i⟩
    have e0 : (∏ i, c1 (edgeTwist w L i)) * c1 (line w E) = 0 :=
      SupMul.c1_cover (boundary w E) (edgeLine w L) Finset.univ fun z hz he => by
        rcases cover_edge w L z with h|⟨i,h⟩
        · exact (boundary w E).zeroSet_subset hz h
        · exact (edgeLine w L i).zeroSet_subset (he i (Finset.mem_univ i)) h
    have ci (M : QC.Line (space w E)) : c1 M.dual = - c1 M := by
      apply eq_neg_of_add_eq_zero_left
      rw [← c1_mul, c1_iso (M := QC.Line.one _) M.evalIso]
      exact SupMul.chern_unit _
    have cp (M : QC.Line (space w E)) (r : ℕ) (hr : 0 < r) :
        c1 (M.pow r) = r • c1 M := by
      obtain _|r := r
      · omega
      clear hr
      induction r with
      | zero => simp
      | succ r ih =>
        change c1 ((M.pow ((r+1:ℕ) : ℤ)).mul M) = _
        rw [c1_mul, ih, ← succ_nsmul]
    have ee (i) : xi w E h - RA.pull (π w E)
        ((w.speed h i)⁻¹ • RA.of (chern (E i) 1)) =
          (h / w.D) • RA.of (c1 (edgeTwist w L i)) := by
      rw [speed,map_smul,RA.pull_of,edgeTwist,c1_mul,cp _ _ (w.mult_pos i),
        ci,onSpace,c1_pull,map_add,map_nsmul,map_neg,xi,mul_smul,Nat.cast_smul_eq_nsmul,
        ← smul_sub,sub_eq_add_neg,smul_neg,add_comm]
      rfl
    simp_rw [ee]
    simp_rw [Algebra.smul_def]
    rw [Finset.prod_mul_distrib, ← map_prod RA.of, xi, mul_assoc,mul_smul_comm,
      ← map_mul, e0, map_zero,smul_zero,mul_zero]

public theorem chowProof : WPChowAPI k where
  normalization w := normalizationProof w p

end OAI.NumberTheory.Langlands.AG.WP
