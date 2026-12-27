module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl.FurlD
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro

/-! # Lattice bounds and determinant degree for letters -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Patch Common.Hodge Disk _root_.MeasureTheory MeasureTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.MeasureTheory.SimpleFunc (evalRingHom)
variable {p : Nat.Primes}

private lemma eval_cutoff_pow (q : Phase p) (c) (w : ℤ) :
    (cutoff p c ^ w).val q =
      Mer.toWLoc p 1 (Mer.dUnit p (freq p c q) ^ w).val := by
  let e := Units.map (evalRingHom q (A := WLoc p 1)).toMonoidHom
  let m := Units.map (Mer.toWLoc p 1).toMonoidHom
  change (e (cutoff p c ^ w)).val = (m (Mer.dUnit p (freq p c q) ^ w)).val
  rw [map_zpow, map_zpow]; rfl

private lemma entry_sound (c) (w : ℤ) (x : K p)
    (h : ∀ q, ∃ b : Mer p, x q = Mer.toWLoc p 1 b ∧
      (Mer.dUnit p (freq p c q) ^ w).val * b ∈ (Mer.of p).range) :
    Sound ((cutoff p c ^ w).val * x) := by
  intro q
  obtain ⟨b,e,u,hu⟩ := h q
  refine ⟨WInt.map p 1 u, ?_⟩
  rw [WLoc.ι_map, SimpleFunc.mul_apply, eval_cutoff_pow, e, ← map_mul, ← hu,
    Mer.toWLoc_of]

-- As Letter.atlas_upper and atlas_lower, using local weights directly:
lemma phase_sound (a : Letter) (p : Nat.Primes) (c) (m : Margins p) (i j) :
    Sound ((cutoff p c ^ m.upper a).val * (a.phaseEt p 1 c).val i j) := by
  apply entry_sound
  intro q
  obtain ⟨u,hu⟩ := show
      ((Mer.dUnit p (freq p c q) ^ m.upper a).val • (a.atlas q c).val).Descends (Mer.of p) by
    rw [Letter.atlas, MIso.val_mul, ← Matrix.mul_smul]
    exact (MatRep.act_mer_descends ..).val.mul ((a.isFrame_diskBasis ..).upper (m.weights a))
  exact ⟨(a.atlas q c).val i j,
    congrArg (fun m => m.val i j) (a.atlas_toWLoc q c 1).symm,
    u i j, congrArg (fun m => m i j) hu⟩

lemma phase_sound_inv (a : Letter) (p : Nat.Primes) (c) (m : Margins p) (i j) :
    Sound ((cutoff p c ^ (-m.lower a)).val * (a.phaseEt p 1 c).inv i j) := by
  apply entry_sound
  intro q
  obtain ⟨u,hu⟩ := show
      ((Mer.dUnit p (freq p c q) ^ (-m.lower a)).val • (a.atlas q c).inv).Descends (Mer.of p) by
    rw [Letter.atlas, MIso.inv_mul, ← Matrix.smul_mul]
    exact ((a.isFrame_diskBasis ..).lower (m.weights a)).mul (MatRep.act_mer_descends ..).inv
  exact ⟨(a.atlas q c).inv i j,
    congrArg (fun m => m.inv i j) (a.atlas_toWLoc q c 1).symm,
    u i j, congrArg (fun m => m i j) hu⟩

private lemma atlas_det (a : Letter) (q : Phase p) (c) :
    ∃ u : (AInf p)ˣ,
      (Mer.dUnit p (freq p c q) ^ (a.coeff.localRep p).totalWeight).val *
        (a.atlas q c).val.det = Mer.of p u.val := by
  obtain ⟨v,hv⟩ := (a.isFrame_diskBasis p (freq p c q)).det
  obtain ⟨A,hA⟩ := MatRep.act_mer_descends a.coeff p q.rep.g
  refine ⟨Units.map Matrix.detMonoidHom A.toUnit * v, ?_⟩
  rw [Letter.atlas, ← hA, MIso.val_mul, Matrix.det_mul, mul_left_comm, hv, Units.val_mul, map_mul]
  congr 1
  exact ((Mer.of p).map_det _).symm

private lemma det_phase (a : Letter) (p : Nat.Primes) (c) :
    degree p (a.phaseEt p 1 c).val.det =
      -((a.coeff.localRep p).totalWeight * Real.exp c) := by
  let w := (a.coeff.localRep p).totalWeight
  let d := Units.map Matrix.detMonoidHom (a.phaseEt p 1 c).toUnit
  have h : degree p (cutoff p c ^ w * d).val = 0 := by
    apply degree_zero_of_unit
    intro q
    obtain ⟨u,hu⟩ := atlas_det a q c
    have hd : d.val q = Mer.toWLoc p 1 (a.atlas q c).val.det :=
      ((evalRingHom q).map_det (a.phaseEt p 1 c).val).trans <|
        (congrArg (fun m => m.val.det) (a.atlas_toWLoc q c 1).symm).trans
          ((Mer.toWLoc p 1).map_det _).symm
    refine ⟨Units.map (WInt.map p 1).toMonoidHom u, ?_⟩
    rw [Units.val_mul, SimpleFunc.mul_apply, eval_cutoff_pow, hd, ← map_mul, hu, Mer.toWLoc_of]
    exact (WLoc.ι_map _).symm
  rw [degree_umult, degree_zpow, degree_cutoff] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma degree_det_plus (A : Primary) (p : Nat.Primes) (c) :
    degree p ((Letter.plus A).phaseEt p 1 c).val.det =
      -(Fintype.card A.obj.ι * (A.mean p * Real.exp c)) := by
  rw [det_phase, ← mul_assoc, A.card_mul_mean]
  rfl

lemma degree_phase (a : Letter) (p : Nat.Primes) (c) :
    degree p (a.phaseEt p 1 c).val.det =
      -(Fintype.card a.ι * (a.mean p * Real.exp c)) := by
  rcases a with ⟨A,_|_⟩
  · exact degree_det_plus ..
  · rw [show Letter.mk A true = (Letter.plus A).dual from rfl, Letter.phaseEt_dual,
      MIso.val_dual, Matrix.det_transpose, Letter.mean_dual, Letter.mean_plus, neg_mul,
      mul_neg, neg_neg]
    let d := Units.map Matrix.detMonoidHom ((Letter.plus A).phaseEt p 1 c).toUnit
    exact (degree_inv d).trans ((congrArg Neg.neg (degree_det_plus ..)).trans (neg_neg _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl
