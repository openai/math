module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Precip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Brume.Dew
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRFormula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Crystal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskDiagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.DRWeights.IntegralJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

/-!
# Leg matrix formulas
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common.Hodge Disk P3 _root_.MeasureTheory MeasureTheory Module
open scoped _root_.Matrix

variable {p : Nat.Primes} {a b c d : ℝ} {τ : ℕ}

private lemma eval_of_mat {r s : Type} (X : Matrix r s (Brume p)) (q i hi) :
    (X.map (of p a b τ)).map (eval q i hi) =
      ((X.map (Brume.eval q)).map (legPlus p i)).map (algebraMap _ _) :=
  Matrix.ext fun _ _ => eval_of ..

private lemma legPlus_map {r s : Type} (X : Matrix r s (AInf p)) (i : ℤ) :
    (X.map (legPlus p i)).map (incPlus p) =
      (X.map (Mer.of p)).map (Mer.eval p i) :=
  Matrix.ext fun _ _ => (Mer.eval_of ..).symm

private lemma ext_inc {r s : Type} {X Y : Matrix r s (BDRPlus p)}
    (h : X.map (incPlus p) = Y.map (incPlus p)) : X = Y :=
  Matrix.map_injective (f := incPlus p) (BDRPlus.inj p) h

variable (A : Primary)

lemma asc_col (hb : b ≤ c) (h : c ≤ d) (v : A.dR p) :
    (Brume.asc p A c d).map (of p a b τ) * col A a b τ c v = col A a b τ d v := by
  apply matrix_ext
  intro q i hi
  rw [Matrix.map_mul, eval_of_mat, eval_col, eval_col, ← Matrix.map_mul]
  congr 1
  exact Matrix.ext fun k _ => congrFun ((A.isFrame p _).jet_transition
    (lt_freq hb q i hi) (Brume.eval_asc A q h) v) k

lemma row_asc (hb : b ≤ c) (h : c ≤ d) (l : Dual ℚ_[p] (A.dR p)) :
    row A a b τ d l * (Brume.asc p A c d).map (of p a b τ) = row A a b τ c l := by
  apply matrix_ext
  intro q i hi
  rw [Matrix.map_mul, eval_of_mat, eval_row, eval_row, ← Matrix.map_mul]
  congr 1
  apply ext_inc
  rw [Matrix.map_mul, legPlus_map, Brume.eval_asc _ _ h, Matrix.map_mul,
    A.map_jetRow (lt_freq hb q i hi), A.map_jetRow (lt_freq (hb.trans h) q i hi),
    ← MIso.inv_map, ← MIso.val_map, Matrix.mul_assoc, MIso.val_inv_mul]

lemma row_beta (hb : b ≤ c) (l : Dual ℚ_[p] (A.dR p)) (k : A.obj.ι) :
    row A a b τ c l * (Brume.beta p A c k).map (of p a b τ) =
      ofG p a b τ (A.betaCoeff p τ l k) • (1 : Matrix Unit Unit _) := by
  apply matrix_ext
  intro q i hi
  have key : A.jetRow i (freq p c q) l *
      ((Brume.beta p A c k).map (Brume.eval q)).map (legPlus p i) =
        A.betaRow l * (A.obj.act p q.rep.g⁻¹).map (algebraMap _ (BDRPlus p)) *
          Coord.col (BDRPlus p) k := by
    have eq : ((A.obj.act p q.rep.g⁻¹).map (algebraMap _ (Mer p))).map (Mer.eval p i) =
        ((A.obj.act p q.rep.g⁻¹).map (algebraMap _ (BDRPlus p))).map (incPlus p) :=
      Matrix.ext fun _ _ => (Mer.eval_algebraMap ..).trans (IsScalarTower.algebraMap_apply ..)
    apply ext_inc
    rw [Matrix.map_mul, legPlus_map, Brume.eval_beta, A.map_jetRow (lt_freq hb q i hi),
      Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      ← MIso.inv_map, eq, Coord.map_col, Coord.map_col]
    simp only [Matrix.mul_assoc, MIso.val_inv_mul]
  rw [Matrix.map_mul, eval_of_mat, eval_row, ← Matrix.map_mul, key]
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.map_apply, Coord.mul_col_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, eval_ofG, Primary.betaCoeff_apply, Primary.betaPhase_map]
  rfl

private lemma map_weighted {R S H : Type} [CommRing R] [CommRing S]
    [FunLike H R S] [RingHomClass H R S]
    {m n κ : Type*} [Fintype κ] (f : H) (w : κ → R) (M : κ → Matrix m n R) :
    (∑ k, w k • M k).map f = ∑ k, f (w k) • (M k).map f := by
  ext; simp [Matrix.sum_apply]

lemma geo_col (B : Primary) (f : Coeff.GeoMap A.obj B.obj) (hb : b ≤ c)
    (x : A.dR p) {κ : Type*} [Fintype κ]
    (w : κ → AlgebraicClosure ℚ) (y : κ → B.dR p) (h : f.DRFormula x w y) :
    (Brume.geo p A B c f).map (of p a b τ) * col A a b τ c x =
      ∑ k, ofG p a b τ (GJet.embed p τ (w k)) • col B a b τ c (y k) := by
  apply matrix_ext
  intro q i hi
  let z : κ → PadicAlgCl p := fun k => (ratPlace p).prolong (q.rep.g⁻¹ (w k))
  have eq : (f.conj q.rep.g⁻¹).castInt (BDR p) * A.periodCol x =
      ∑ k, algebraMap _ (BDR p) (z k) • B.periodCol (y k) := by
    ext j t
    refine (congrFun (h q.rep.g⁻¹) j).trans ?_
    rw [Finset.sum_apply, Matrix.sum_apply]
    rfl
  have key : ((Brume.geo p A B c f).map (Brume.eval q)).map (legPlus p i) *
        A.jetCol i (freq p c q) x =
      ∑ k, algebraMap _ (BDRPlus p) (z k) • B.jetCol i (freq p c q) (y k) := by
    have cast : ((f.conj q.rep.g⁻¹).castInt (Mer p)).map (Mer.eval p i) =
        (f.conj q.rep.g⁻¹).castInt (BDR p) := by ext; simp
    apply ext_inc
    rw [Matrix.map_mul, legPlus_map, Brume.eval_geo, A.map_jetCol (lt_freq hb q i hi),
      Matrix.map_mul, Matrix.map_mul, ← MIso.inv_map, ← MIso.val_map, cast,
      Matrix.mul_assoc, MIso.val_inv_mul, Matrix.mul_assoc, eq, Matrix.mul_sum, map_weighted]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [B.map_jetCol (lt_freq hb q i hi), Matrix.mul_smul, incPlus,
      ← IsScalarTower.algebraMap_apply]
  rw [Matrix.map_mul, eval_of_mat, eval_col, ← Matrix.map_mul, key, map_weighted,
    map_weighted]
  exact Finset.sum_congr rfl fun k _ => by
    rw [eval_col, eval_ofG, GJet.embed_apply, ← IsScalarTower.algebraMap_apply]

lemma row_asc_zero_thick (hb : b ≤ c) (ha : d ≤ a) (hd : d ≤ c)
    (l : Dual ℚ_[p] (A.dR p)) (hl : ∀ v ∈ DR.fil (base p) (A.obj.localRep p).V (1-τ), l v = 0) :
    row A a b τ c l * (Brume.asc p A d c).map (of p a b τ) = 0 := by
  obtain ⟨e,w,hw⟩ := (A.betaDR p).exists_adapted
  rw [← e.dualBasis.sum_repr l, map_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, Matrix.smul_mul, e.dualBasis_repr]
  by_cases hj : 1 - (τ:ℤ) ≤ - w j
  · rw [hl _ (DR.fil_anti _ _ hj (hw.basis_mem_fil j)), zero_smul]
  apply smul_eq_zero_of_right
  rw [show e.dualBasis j = e.coord j by ext; apply e.dualBasis_apply]
  apply matrix_ext
  intro q i hi
  have hp := lt_freq hb q i hi
  rw [Matrix.map_mul, eval_of_mat, eval_row, ← Matrix.map_mul]
  ext u k
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.zero_apply, map_zero, Jet.eq_zero]
  simp only [Matrix.mul_apply, A.jetRow_basis hp]
  exact (pow_dvd_pow _ (show τ ≤ (w j).toNat by omega)).trans
    ((A.isFrame p _).dvd_jet_transition hp hw (A.isFrame p _)
      ((freq_mono q ha).trans (Finset.mem_Ico.mp hi).1) (Brume.eval_asc A q hd) j k)

lemma row_asc_zero (hb : b ≤ c) (ha : d ≤ a) (hd : d ≤ c)
    (l : Dual ℚ_[p] (A.dR p)) (hl : ∀ v ∈ A.fil p, l v = 0) :
    row A a b 1 c l * (Brume.asc p A d c).map (of p a b 1) = 0 := by
  exact row_asc_zero_thick A hb ha hd l hl

private lemma short_freq (hb : b ≤ c) (hs : c ≤ a + Phase.period p)
    (q : Phase p) (i) (hi : i ∈ freqs p a b q) :
    i = freq p a q ∧ freq p c q = i + 1 := by
  have : freq p a q ≤ i := (Finset.mem_Ico.mp hi).1
  have := lt_freq hb q i hi
  have h := freq_mono q hs
  rw [freq_add_period] at h
  omega

lemma eval_col_short (hb : b ≤ c) (hs : c ≤ a + Phase.period p)
    (v : A.dR p) (q i hi) :
    (col A a b τ c v).map (eval q i hi) =
      (A.jetCol 0 1 v).map (algebraMap _ _) := by
  rw [eval_col, ← A.jetCol_period zero_lt_one i,
    zero_add, (short_freq hb hs q i hi).2, add_comm]

lemma eval_row_short (hb : b ≤ c) (hs : c ≤ a + Phase.period p)
    (l : Dual ℚ_[p] (A.dR p)) (q i hi) :
    (row A a b τ c l).map (eval q i hi) =
      (A.jetRow 0 1 l).map (algebraMap _ _) := by
  rw [eval_row, ← A.jetRow_period zero_lt_one i,
    zero_add, (short_freq hb hs q i hi).2, add_comm]

@[expose] def spinMist (p : Nat.Primes) (a : ℝ) : AInf p →+* Mist p where
  toFun x := (freq p a).map fun i => (AInf.phi ^ i) x
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp

lemma spinMist_apply (x : AInf p) (q : Phase p) :
    spinMist p a x q = (AInf.phi ^ freq p a q) x := rfl

lemma eval_spinMist (hs : b ≤ a + Phase.period p)
    (x : AInf p) (q i hi) :
    eval q i hi (ofMist p a b τ (spinMist p a x)) = legJ p τ 0 x := by
  rw [eval_ofMist, spinMist_apply, ← (short_freq le_rfl hs q i hi).1,
    legJ_apply, legPlus_phi, sub_self, legJ_apply]

private lemma stored (x : A.dR p)
    (U : Matrix A.obj.ι Unit (AInf p))
    (hU : (A.jetCol 0 1 x).map (θCp p) = U.map (legCp p 0)) :
    A.Stored x := by
  -- After clearing the pole, returning from frame to raw
  -- coordinates is an integral matrix operation.
  let s := AInf.d p 1 ^ A.height
  have h := (A.isFrame p 1).upper (A.height_spec.localRep p)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Mer.val_dUnit, ← map_pow] at h
  obtain ⟨M,e⟩ := h
  let Y := M.map (legPlus p 0) * A.jetCol 0 1 x
  intro i
  refine ⟨Y i (), ?_, ?_⟩
  · have t : ((M.map (Mer.of p)).map (Mer.eval p 0)) =
        algebraMap _ (BDR p) s • (((A.obj.localRep p).frame 1).map (Mer.eval p 0)).val := by
      rw [e, MIso.val_map]
      ext
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Mer.eval_of,
        legPlus_zero, ← IsScalarTower.algebraMap_apply, s]
    have v : Y.map (incPlus p) = algebraMap _ (BDR p) s • A.periodCol x := by
      rw [Matrix.map_mul, A.map_jetCol zero_lt_one, legPlus_map, t, Matrix.smul_mul,
        MIso.val_inv_mul]
    exact congrArg (fun X => X i ()) v
  · have w : Y.map (θCp p) = (M * U).map (legCp p 0) := by
      rw [Matrix.map_mul, hU, Matrix.map_mul]
      rfl
    change ‖(Y.map (θCp p)) i ()‖ ≤ 1
    rw [w, Matrix.map_apply, legCp_apply]
    exact (AInf.leg 0 ((M * U) i ())).property

lemma exists_crystalBasis (h : (A.obj.localRep p).IsCris) :
    ∃ e : Basis A.obj.ι ℚ_[p] (A.dR p), A.CrystalBasis e := by
  have hw : (A.obj.localRep p).DRWeights 0 A.height := A.height_spec.localRep p
  obtain ⟨e,w,M,adapt,hm,thick⟩ := hw.integral_jet_thick h (A.isFrame p 1)
  refine ⟨e, ⟨w,adapt⟩, ⟨M,thick⟩, fun i => ?_⟩
  exact stored A _ (.of fun k _ => M.val k i)
    (Matrix.ext fun k _ => congrArg (fun X => X k i) hm.symm)

/-- Uniform integral columns and rows in a crystalline basis. -/
lemma integral_basis {e : Basis A.obj.ι ℚ_[p] (A.dR p)} (h : A.CrystalBasis e)
    (ht : τ ≤ (p : ℕ)) (hb : b ≤ c) (hs : c ≤ a + Phase.period p) :
    (∀ j k u, ∃ m, col A a b τ c (e j) k u = ofMist p a b τ m) ∧
    (∀ j u k, ∃ m, row A a b τ c (e.coord j) u k = ofMist p a b τ m) := by
  obtain ⟨M,hM⟩ := h.compare
  have eq : M.map (legJ p τ 0).toRingHom =
      (A.jetIso zero_lt_one e).map (algebraMap _ _) := by
    apply MIso.ext
    rw [MIso.val_map, MIso.val_map, Primary.jetIso, MatRep.IsFrame.val_jetIso]
    exact hM τ ht
  refine ⟨fun j k u => ?_, fun j u k => ?_⟩
  · refine ⟨spinMist p a (M.val k j), ext fun q i hi => ?_⟩
    rw [eval_spinMist (hb.trans hs)]
    change ((col A a b τ c (e j)).map (eval q i hi)) k u = _
    rw [eval_col_short A hb hs, Matrix.map_apply, A.jetCol_basis zero_lt_one]
    exact congrArg (fun N => N.val k j) eq.symm
  · refine ⟨spinMist p a (M.inv j k), ext fun q i hi => ?_⟩
    rw [eval_spinMist (hb.trans hs)]
    change ((row A a b τ c (e.coord j)).map (eval q i hi)) u k = _
    rw [eval_row_short A hb hs, Matrix.map_apply, A.jetRow_basis zero_lt_one]
    exact congrArg (fun N => N.inv j k) eq.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor
