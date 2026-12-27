module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Height

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormContinuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormCompat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RigidMorphism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.RatLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalOpenUnits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace LiftFile

open scoped Analytic
open CategoryTheory

variable {A : GS ℚ} [A.IsAV] {M : Biext A A} {p : Nat.Primes} {r : ℕ}

lemma Sheet.zero (U : Sheet M p) (x : U.frames.E) :
    M.logNorm (adic p) (U.send.app x) = 0 := by
  have hc : CompactSpace U.frames.E := U.L.space.compactSpace_pt (.id _)
  let f : (U.L.bc (frac p)).space ⟶ (M.bc (adic p)).space :=
    ⟨U.matchLine.app, U.matchLine.naturality⟩
  have cont : Continuous U.send.app :=
    (f.continuous_app (.id _)).comp
      (U.L.space.continuous_map (g := .id _) (frac p) rfl continuous_subtype_val)
  obtain ⟨b,hb⟩ := (isCompact_range ((M.continuous_logNorm (adic p)).comp cont)).bddAbove
  have all (y : U.frames.E) : M.logNorm (adic p) (U.send.app y) ≤ 0 := by
    by_contra! hy
    obtain ⟨n,hn⟩ := exists_lt_nsmul hy b
    refine hn.not_ge (hb ⟨U.frames.h.mul n y,?_⟩)
    rw [Function.comp_apply, U.send.app_h_mul,M.logNorm_h_mul,natCast_zsmul]
  exact (all x).antisymm (by simpa using all (U.frames.h.neg x))

lemma Sheet.of_zero (U : Sheet M p) (y : (M.obj (adic p)).E)
    (hy : M.logNorm (adic p) y = 0)
    (a b) (ha : (M.obj (adic p)).fst y = U.G.points a)
    (hb : (M.obj (adic p)).snd y = U.G.points b) :
    ∃ x, U.frames.fst x = a ∧ U.frames.snd x = b ∧ U.send.app x = y := by
  obtain ⟨x,h,k⟩ := U.L.exists_pair a b
  have e : (M.obj (adic p)).fst y = (M.obj (adic p)).fst (U.send.app x) :=
    ha.trans (by rw [U.send.fst_app]; exact congrArg _ h.symm)
  have d : (M.obj (adic p)).snd y = (M.obj (adic p)).snd (U.send.app x) :=
    hb.trans (by rw [U.send.snd_app]; exact congrArg _ k.symm)
  let c := (M.obj (adic p)).ratio y (U.send.app x)
  have hc : ‖(c : ℚ_[p])‖ = 1 := by
    rw [← Real.exp_log (norm_pos_iff.mpr c.ne_zero), M.logNorm_ratio _ e d, hy,U.zero,
      sub_self, Real.exp_zero]
  have hu : IsUnit (⟨c,hc.le⟩ : LocalInt ℚ_[p]) := LocalInt.isUnit_iff.mpr hc
  refine ⟨hu.unit • x, ?_, ?_, ?_⟩
  · simpa using h
  · simpa using k
  have : Units.map (frac p).toMonoidHom hu.unit = c := Units.ext rfl
  rw [U.send.app_smul,this]
  exact (M.obj (adic p)).ratio_smul e d

private def Balanced (x : (M.obj (.id ℚ)).E) : Prop :=
  ∀ p, M.logNorm (adic p) (M.map (adic p) rfl x) = 0

variable (C : LiftFile A r)

private lemma balanced (i j) : Balanced (C.marks.h i j) := fun p =>
  C.match_lift p i j ▸ (C.sheet p).zero _

lemma log_height (i j) :
    C.M.logNorm (algebraMap ℚ ℝ) (C.M.map (algebraMap ℚ ℝ) rfl (C.marks.h i j)) =
      -C.M.height (.id ℚ) (C.marks.y i) (C.marks.y j) := by
  rw [← C.marks.fst i j,← C.marks.snd i j]
  exact C.M.real_eq_of_zero (C.marks.h i j) (C.balanced i j)

lemma Covers.log_height {P : Biext A A} {y m} (h : C.Covers P y m) (i j) :
    C.M.logNorm (algebraMap ℚ ℝ) (C.M.map (algebraMap ℚ ℝ) rfl (C.marks.h i j)) =
      -(m : ℝ) * P.height (.id ℚ) (y i) (y j) := by
  have k := Biext.morphism_id_left_iff.mp h.2
  rw [C.log_height,h.1, neg_mul]
  change -(C.M.height _ ((𝟙 A : A ⟶ A).app _ (y i)) (y j)) = _
  rw [(P.heightFacts _).adjoint k]
  have : (m • 𝟙 A : A ⟶ A).app _ (y j) = m • y j := by simp
  rw [this, ← zsmul_eq_mul]
  exact congrArg Neg.neg (map_zsmul (P.heightHom _ (y i)) m (y j))

private lemma Balanced.swap {x} (h : Balanced (M := M) x)
    (F : M.Morphism M.flip (𝟙 A) (𝟙 A)) :
    Balanced (M := M) (F.app _ x) := by
  intro p
  rw [← M.logNorm_flip]
  change M.flip.logNorm _ (M.flip.map _ _ _) = 0
  rw [← F.naturality, ← F.adjoint.logNorm_eq (i := adic p) (x := M.map (adic p) rfl x) rfl]
  exact h p

variable (U : ∀ p, Sheet M p)

private lemma exists_balanced (a b) (ha : ∀ p,
    ∃ w : (U p).frames.E, (M.obj (adic p)).fst ((U p).send.app w) = A.map (adic p) rfl a ∧
      (M.obj (adic p)).snd ((U p).send.app w) = A.map (adic p) rfl b) :
    ∃ x : (M.obj (.id ℚ)).E,
      (M.obj _).fst x = a ∧ (M.obj _).snd x = b ∧ Balanced x := by
  obtain ⟨x,h,k⟩ := M.exists_pair a b
  have hc (p : Nat.Primes) : ∃ a : ℚ_[p]ˣ, Real.log ‖(a : ℚ_[p])‖ = M.adicLog x p := by
    obtain ⟨w,k1,k2⟩ := ha p
    refine ⟨(M.obj (adic p)).ratio (M.map (adic p) rfl x) ((U p).send.app w),?_⟩
    rw [M.logNorm_ratio _ (by rw [k1,M.fst_map,h]; rfl) (by rw [k2,M.snd_map,k]; rfl),
    (U p).zero, sub_zero]
    rfl
  obtain ⟨d,hd⟩ := M.adicLog_correction x hc
  refine ⟨d⁻¹ • x,by simp [h], by simp [k], fun p => ?_⟩
  rw [M.map_smul,M.logNorm_smul,map_inv,Units.val_inv_eq_inv_val,norm_inv,Real.log_inv,neg_add_eq_zero]
  exact hd p

/-- Choosing global and integral markings for given sheets which carry the marked points. -/
lemma assemble (F : M.Morphism M.flip (𝟙 A) (𝟙 A))
    (y : Fin r → A.pts ℚ)
    (hy : ∀ p i, ∃ a, (U p).G.points a = A.map (adic p) (g := adic p) rfl (y i))
    {P : Prop}
    (done : ∀ h hf hs sym S e,
      let _ : LiftFile A r := ⟨M,F,⟨y,h,hf,hs⟩,sym,U,S,e⟩
      P) :
    P := by
  choose a ha using hy
  have hw i j p : ∃ w, (M.obj (adic p)).fst ((U p).send.app w) =
      A.map (adic p) (g := adic p) rfl (y i) ∧
      (M.obj (adic p)).snd ((U p).send.app w) = A.map (adic p) (g := adic p) rfl (y j) := by
    obtain ⟨w,h,k⟩ := (U p).L.exists_pair (a p i) (a p j)
    refine ⟨w,?_,?_⟩
    · rw [(U p).send.fst_app]
      exact (congrArg _ h).trans (ha p i)
    · rw [(U p).send.snd_app]
      exact (congrArg _ k).trans (ha p j)
  choose x hf hs hb using fun i j => exists_balanced U (y i) (y j) (hw i j)
  let h i j := if i ≤ j then x i j else F.app _ (x j i)
  have h1 i j : (M.obj _).fst (h i j) = y i := by
    unfold h; split
    · exact hf ..
    · exact (F.snd_app ..).trans (hs j i)
  have h2 i j : (M.obj _).snd (h i j) = y j := by
    unfold h; split
    · exact hs ..
    · exact (F.fst_app ..).trans (hf j i)
  have h3 i j : Balanced (h i j) := by
    unfold h; split
    · exact hb i j
    · exact (hb j i).swap F
  have sym i j : F.app _ (h i j) = h j i := by
    rcases lt_trichotomy i j with w | rfl | w
    · unfold h; rw [_root_.ite_eq_left w.le, _root_.ite_eq_right w.not_ge]
    · exact F.diag _ ((h1 i i).trans (h2 i i).symm)
    · unfold h; rw [_root_.ite_eq_right w.not_ge,_root_.ite_eq_left w.le]
      exact (F.trans F.flip).unique (.refl M) rfl rfl _ _
  choose z hz1 hz2 hz using fun p i j =>
    (U p).of_zero _ (h3 i j p) (a p i) (a p j)
      (by rw [M.fst_map,h1,ha]; rfl) (by rw [M.snd_map,h2,ha]; rfl)
  exact done h h1 h2 sym (fun p => ⟨a p,z p,hz1 p,hz2 p⟩) hz

end LiftFile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
