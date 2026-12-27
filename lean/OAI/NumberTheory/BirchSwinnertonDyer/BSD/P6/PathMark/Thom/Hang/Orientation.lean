module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Diagram

/-!
# Canonical orientations on a VI cell
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

open Character
open Dia Function
open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (x : R →+* Qbar)
variable (v : VI R)

abbrev onQ (i : ℕ) := shine a ha x (projQ k v.rank).line i

lemma onQ_pull {v w : VI R} (g : v ⟶ w) (i : ℕ) :
    back x ((Q k a ha).map g) (onQ k a ha x w i) = onQ k a ha x v i :=
  shine_pull a ha x _ _ _ (aboveQ k a ha g).along.shows.iso i

section

abbrev intoQ := beam a ha x (E0 k v.rank)
abbrev intoH := beam a ha x (V0 k v.rank)
abbrev exitQ := back x ((hyp0 k v.rank).bc a)
abbrev relative := fiber x (space k a ha (of v))
abbrev forget := side x (pair k a ha (of v)).ι

lemma les : DG.LES (exitQ k a x v)
    (side x (pair k a ha (of v)).π)
    (forget k a ha x v) :=
  (pair k a ha (of v)).les ((Sing ℚ).pre (QP.ptFunctor (arch x)))

lemma intoQ_full : Full (intoQ k a ha x v) (v.rank+1) :=
  beam_bank a ha x _ (VB.ps_rank _)

lemma intoQ_inj : Injective (intoQ k a ha x v v.rank) :=
  (intoQ_full k a ha x v).inj (Fin.last _)

lemma exitQ_intoQ (i : ℕ) (z) :
    exitQ k a x v (intoQ k a ha x v i z) = intoH k a ha x v i z := by
  have e : (hyp0 k v.rank).bc a ≫ ((E0 k v.rank).proj.π.bc a) = (bH0 k v.rank).bc a :=
    congrArg (QP.Hom.bc · a) (hyp0_bQ0 k v.rank)
  rw [exitQ,intoQ,intoH,beam_eq,beam_eq,back_cup, ← back_comp,
    shine_bc a ha x (projH k v.rank).line _ _ (isoHyp0 k v.rank).symm i,
    e]

lemma exitQ_exact :
    Exact (intoQ k a ha x v v.rank) (exitQ k a x v) ∧ Surjective (exitQ k a x v) :=
  lose _ (intoH k a ha x v) (intoQ_full k a ha x v)
    (beam_bijective a ha x _ (trivialRank_ok _ _)) (exitQ k a x v).overQ
    (exitQ_intoQ k a ha x v) fun z => by
      rw [intoH,beam_eq,shine_free a ha x _ _ le_rfl,map_zero]
      rfl

lemma forget_inj : Injective (forget k a ha x v) := by
  rw [injective_iff_map_eq_zero]
  intro y e
  obtain ⟨z,rfl⟩ := ((les k a ha x v).right _).mp e
  obtain ⟨w,rfl⟩ := (exitQ_exact k a ha x v).2 z
  exact (les k a ha x v).middle.apply_apply_eq_zero w

/-- The top column before lifting. -/
def crestQ : (localH x (B k a)).Hom (localH x ((Q0 k v.rank).bc a)) (2*v.rank) :=
  ⟨(intoQ k a ha x v v.rank).toAddMonoidHom, beam_deg a ha x _ _, fun _ => by
    rw [DG.d_H,DG.d_H,map_zero,tw_zero]⟩

/-- Identify the relative group with a shifted copy of the base. -/
def crest : (localH x (B k a)).Hom (relative k a ha x v) (2*v.rank) :=
  (forget k a ha x v).lift (crestQ k a ha x v) (forget_inj k a ha x v) fun z =>
    ((les k a ha x v).left _).mp ((exitQ_exact k a ha x v).1.apply_apply_eq_zero z)

lemma forget_crest (z) : forget k a ha x v (crest k a ha x v z) = intoQ k a ha x v v.rank z := by
  rw [crest,DG.Hom.apply_lift]; rfl

lemma crest_bij : Bijective (crest k a ha x v) := by
  constructor
  · intro s t e
    exact intoQ_inj k a ha x v (by rw [← forget_crest, ← forget_crest,e])
  · intro y
    obtain ⟨z,e⟩ := ((exitQ_exact k a ha x v).1 _).mp ((les k a ha x v).left.apply_apply_eq_zero y)
    exact ⟨z,forget_inj k a ha x v ((forget_crest k a ha x v z).trans e)⟩

end

/-- Orientation lifting $h^i$ for indices at least the rank. Zero outside the basis window. -/
def ori (i : ℕ) : relative k a ha x v :=
  if v.rank ≤ i then crest k a ha x v (fire a ha x (k+1) (i-v.rank)) else 0

lemma forget_ori {i : ℕ} (h : v.rank ≤ i) :
    forget k a ha x v (ori k a ha x v i) = onQ k a ha x v i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ori,_root_.ite_eq_left h,Nat.add_sub_cancel_left,forget_crest]
  exact (shine_bank a ha x (VB.ps_rank _) v.rank j).symm

lemma deg_ori (i : ℕ) :
    (relative k a ha x v).Deg (2*i) (ori k a ha x v i) := by
  by_cases h : v.rank ≤ i
  · apply (forget k a ha x v).deg_of₀ (forget_inj k a ha x v)
    rw [forget_ori k a ha x v h]
    exact deg_shine ..
  · rw [ori,_root_.ite_eq_right h]; exact DG.deg_zero ..

lemma ori_ne {i : ℕ} (h : v.rank ≤ i) (g : i ≤ v.rank+k) :
    ori k a ha x v i ≠ 0 := by
  rw [ori,_root_.ite_eq_left h,← map_zero (crest k a ha x v)]
  exact (crest_bij k a ha x v).1.ne (fire_ne a ha x (by omega))

lemma ori_high {i : ℕ} (h : v.rank+k < i) : ori k a ha x v i = 0 := by
  rw [ori,_root_.ite_eq_left (by omega),fire_high a ha x (by omega),map_zero]

lemma ori_sparse {n : ℤ} {z : relative k a ha x v}
    (d : (relative k a ha x v).Deg n z) (nz : z ≠ 0) :
    ∃ i, v.rank ≤ i ∧ i ≤ v.rank+k ∧ n = 2*(i:ℤ) ∧
      ∃ c : ℚ, z = c • ori k a ha x v i := by
  obtain ⟨y,rfl⟩ := (crest_bij k a ha x v).2 z
  obtain ⟨w,rfl⟩ := (seam_bij a x (of (B0 k))).2 y
  have dw := (seam a x (of (B0 k))).deg_of₀ (seam_bij a x _).1
    ((crest k a ha x v).deg_of (crest_bij k a ha x v).1 d)
  have nw : w ≠ 0 := by rintro rfl; rw [map_zero,map_zero] at nz; contradiction
  obtain ⟨j,jk,e⟩ := Space.sparse dw nw
  obtain ⟨c,rfl⟩ := Space.thin (Space.pure_slice _ j).eval_deg (Space.eval_slice_ne jk)
    (dw.cast e)
  refine ⟨v.rank+j,by omega,by omega,by omega,c,?_⟩
  rw [map_rat_smul,map_rat_smul,ori,_root_.ite_eq_left (by omega),Nat.add_sub_cancel_left,fire_eq]

lemma ge_relative : (relative k a ha x v).GE (2*v.rank) := by
  intro n h z d
  by_contra nz
  obtain ⟨i,_,_,e,_⟩ := ori_sparse k a ha x v d nz
  omega

lemma ori_span {i : ℕ} {z : relative k a ha x v}
    (d : (relative k a ha x v).Deg (2*i) z) :
    ∃ c : ℚ, z = c • ori k a ha x v i := by
  by_cases e : z = 0
  · exact ⟨0,e.trans (zero_smul ..).symm⟩
  obtain ⟨j,_,_,g,w⟩ := ori_sparse k a ha x v d e
  obtain rfl : i = j := by omega
  exact w

lemma ori_seam {i : ℕ} (h : v.rank ≤ i) :
    forget k a ha x v (ori k a ha x v i) =
      seam a x (of (Q0 k v.rank)) ((q0 k v.rank).BQ (Space.slice _ i).eval) := by
  rw [forget_ori k a ha x v h, ← signal_ps,
    pull_signal (projQ k v.rank).line _ _ (isoQ0 k v.rank).symm i,
    onQ,shine,ferry_eq_seam]
  rfl

abbrev nook : of (B k a) ⟶ᵈ space k a ha (of v) :=
  ofHom ((sec k a ha).app v) ≫ᵈ (pair k a ha (of v)).ι

lemma nook_ori {i : ℕ} (h : v.rank ≤ i) :
    side x (nook k a ha v) (ori k a ha x v i) =
      seam a x (of (B0 k)) (Space.slice _ i).eval := by
  rw [nook,side_post,← fire_eq a ha x]
  change back x ((sec0 k v.rank).bc a) (forget k a ha x v _) = _
  rw [forget_ori k a ha x v h]
  exact shine_bc a ha x _ _ _ (isoSec0 k v.rank).symm i

lemma nook_bij : Bijective (side x (nook k a ha ⟨0⟩)) := by
  rw [← (crest_bij k a ha x ⟨0⟩).of_comp_iff]
  refine Eq.mpr (congrArg Bijective ?_) bijective_id
  funext z
  obtain ⟨c,rfl⟩ := (fire_basis a ha x (k+1)).2 z
  dsimp only [Function.comp_apply, id_eq]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := nook_ori k a ha x ⟨0⟩ (i := i.val) (Nat.zero_le _)
  rw [ori,_root_.ite_eq_left (Nat.zero_le _),Nat.sub_zero, ← fire_eq a ha x] at e
  rw [map_rat_smul,map_rat_smul,e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang
