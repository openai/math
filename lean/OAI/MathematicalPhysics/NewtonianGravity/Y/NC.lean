module

public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
public import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.NBodyNC
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Y.Split

/-!
# Computability of site formulas

Closure rules for `NCAt`, including mass dependence. Patterned on the elementary
smoothness lemmas in `Sites.Split`. We state these pointwise (for CLMs use `NCAt.clm`).
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Y

open NC
open scoped FastNormed FastBox FastCoord

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P] {x : P}
variable {κ : Type} [Fintype κ] {d e : ℕ}

local notation:50 "C " f:51 => NCAt f x

section

variable {y : P → Y κ d}

@[nc 1100] lemma nc_delta (i j : κ) {q : P → Config κ d} (hq : C q) :
    C (fun t => delta i j (q t)) :=
  (hq.apply i).sub (hq.apply j)

@[nc 1100] lemma nc_gap (i : Option κ) (hy : C y) :
    C (fun t => gap i (y t)) := by
  cases i with
  | none => exact NCAt.zero
  | some i => exact NCAt.toLp_pi (NCAt.pi fun a => (hy.apply a).fst.ofLp_pi.apply i)

@[nc 1100] lemma nc_leafMom (i : κ) (hy : C y) :
    C (fun t => leafMom i (y t)) :=
  NCAt.toLp_pi (NCAt.pi fun a => (hy.apply a).snd.ofLp_pi.apply i)

@[nc 1100] lemma nc_mom (i : Option κ) (hy : C y) :
    C (fun t => mom i (y t)) := by
  cases i with
  | some i => exact nc_leafMom i hy
  | none =>
    simp only [mom_none]
    exact NCAt.neg (NCAt.sum fun i _ => nc_leafMom i hy)

@[nc 1100] lemma nc_relPos (i : Option κ) (hy : C y) :
    C (fun t => relPos i (y t)) :=
  NCAt.pi fun j => (nc_gap (other i j) hy).sub (nc_gap i hy)

@[nc 1100] lemma nc_insertZero (i : Option κ) {q : P → Config κ d} (hq : C q) :
    C (fun t => insertZero i (q t)) := by
  refine NCAt.pi fun j => ?_
  simp only [insertZero, ContinuousLinearMap.pi_apply]
  cases (swap i).symm j
  · exact NCAt.zero
  · exact hq.apply _

@[nc 1100] lemma nc_offset (i : Option κ) {q : P → Config (Option (Option κ)) d}
    (hq : C q) : C (fun t => offset i (q t)) :=
  nc_delta _ _ hq

@[nc 1100] lemma nc_offsetPos (i : Option κ) {z : P → Y (Option κ) d} (hz : C z) :
    C (fun t => offsetPos i (z t)) :=
  (nc_gap traveler hz).sub (nc_gap (station i) hz)

lemma nc_rows
    (hg : ∀ i, C (fun t => gap (some i) (y t)))
    (hp : ∀ i, C (fun t => mom (some i) (y t))) :
    C y :=
  NCAt.pi fun a =>
    (NCAt.toLp_pi (NCAt.pi fun i => (hg i).ofLp_pi.apply a)).pair
      (NCAt.toLp_pi (NCAt.pi fun i => (hp i).ofLp_pi.apply a))

variable {m : P → Mass (Option κ)}

@[nc 1100] lemma nc_act {R : P → V d →L[ℝ] V e} (hR : C R) (hy : C y) :
    C (fun t => act (R t) (y t)) :=
  nc_rows
    (fun i => hR.clm_apply (nc_gap (some i) hy))
    (fun i => hR.clm_apply (nc_mom (some i) hy))

@[nc 1100] lemma nc_row_scale {a b : P → ℝ} {r : P → SiteRow κ}
    (ha : C a) (hb : C b) (hr : C r) :
    C (fun t => SiteRow.scale (a t) (b t) (r t)) :=
  (NCAt.smul ha hr.fst).pair (NCAt.smul hb hr.snd)

@[nc 1100] lemma nc_scale {a b : P → ℝ}
    (ha : C a) (hb : C b) (hy : C y) :
    C (fun t => scale (a t) (b t) (y t)) :=
  NCAt.pi fun j => nc_row_scale ha hb (NCAt.apply hy j)

private lemma nc_central {q : P → Config (Option κ) d} (hm : C m) (hq : C q)
    (hp : (m x).Pos) : C (fun t => (m t).central (q t)) :=
  (hm.mass_central hp.total_pos.ne').clm_apply hq

@[nc 1100] lemma nc_pos (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => pos (m t) (y t)) :=
  nc_central (q := fun t i => gap i (y t)) hm (NCAt.pi fun i => nc_gap i hy) hp

@[nc 1100] lemma nc_vel (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => vel (m t) (y t)) :=
  NCAt.pi fun i => NCAt.smul ((NCAt.apply hm i).inv (hp i).ne') (nc_mom i hy)

@[nc 1100] lemma nc_phase (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => phase (m t) (y t)) :=
  (nc_pos hm hy hp).pair (nc_vel hm hy hp)

@[nc 1100] lemma nc_ofPhase {z : P → Phase (Option κ) d} (hm : C m) (hz : C z) (hp : (m x).Pos) :
    C (fun t => ofPhase (m t) (z t)) :=
  nc_rows
    (fun i => nc_delta (some i) none hz.fst)
    (fun i => NCAt.smul (NCAt.apply hm (some i)) (NCAt.apply (nc_central hm hz.snd hp) (some i)))

@[nc 1100] lemma nc_relVel (i : Option κ) (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => relVel (m t) i (y t)) :=
  NCAt.pi fun j => nc_delta (other i j) i (nc_vel hm hy hp)

@[nc 1100] lemma nc_rel (i : Option κ) (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => rel (m t) i (y t)) :=
  (nc_relPos i hy).pair (nc_relVel i hm hy hp)

@[nc 1100] lemma nc_ofRel (i : Option κ) {z : P → Phase κ d} (hm : C m) (hz : C z) (hp : (m x).Pos) :
    C (fun t => ofRel (m t) i (z t)) :=
  nc_ofPhase hm ((nc_insertZero i hz.fst).pair (nc_insertZero i hz.snd)) hp

@[nc 1100] lemma nc_drift (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => drift (m t) (y t)) :=
  nc_rows
    (fun i => nc_delta (some i) none (nc_vel hm hy hp))
    (fun _ => by simp only [mom_drift]; exact NCAt.zero)

@[nc 1100] lemma nc_free {a : P → ℝ} (hm : C m) (ha : C a) (hy : C y) (hp : (m x).Pos) :
    C (fun t => free (m t) (a t) (y t)) :=
  hy.add (NCAt.smul ha (nc_drift hm hy hp))

@[nc 1100] lemma nc_kinetic (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => kinetic (m t) (y t)) :=
  hm.mass_K (nc_vel hm hy hp)

@[nc 1100] lemma nc_potential (hm : C m) (hy : C y) (hd : y x ∈ dom κ d) :
    C (fun t => potential (m t) (y t)) :=
  hm.mass_U (NCAt.pi fun i => nc_gap i hy) hd

@[nc 1100] lemma nc_kick (hm : C m) (hy : C y) (hp : (m x).Pos) (hd : y x ∈ dom κ d) :
    C (fun t => kick (m t) (y t)) :=
  nc_ofPhase hm (NCAt.zero.pair (hm.mass_accel (nc_pos hm hy hp) ((pos_mem _).mpr hd))) hp

variable {ε : P → ℝ}

@[nc 1100] lemma nc_H (hm : C m) (he : C ε) (hy : C y) (hp : (m x).Pos) (hd : y x ∈ dom κ d) :
    C (fun t => H (m t) (ε t) (y t)) :=
  (nc_kinetic hm hy hp).sub (he.mul (nc_potential hm hy hd))

@[nc 1100] lemma nc_vec (hm : C m) (he : C ε) (hy : C y) (hp : (m x).Pos) (hd : y x ∈ dom κ d) :
    C (fun t => (vf (m t) (ε t)).vec (y t)) := by
  refine ((nc_drift hm hy hp).add
    (NCAt.smul he (nc_kick hm hy hp hd))).congr ?_
  exact ((hm.continuousAt.eventually (Mass.isOpen_pos.eventually_mem hp)).and
    (hy.continuousAt.eventually (isOpen_dom.eventually_mem hd))).mono
      (fun _ h => (vec_apply h.1 _ h.2).symm)

end

section
variable {m : P → Mass (Option (Option κ))} (i : Option κ)

@[nc 1100] lemma nc_joined (hm : C m) :
    C (fun t => joined (m t) i) := by
  refine NCAt.pi fun j => ?_
  by_cases h : j = i
  · simp only [h, joined_same]
    exact (NCAt.apply hm _).add (NCAt.apply hm _)
  · simp only [joined_other _ i h]
    exact NCAt.apply hm _

@[nc 1100] lemma nc_fraction (hm : C m) (hp : (m x).Pos) :
    C (fun t => fraction (m t) i) :=
  (NCAt.apply hm traveler).div ((NCAt.apply hm (station i)).add (NCAt.apply hm traveler))
    (add_pos (hp _) (hp _)).ne'

@[nc 1100] lemma nc_red (hm : C m) (hp : (m x).Pos) :
    C (fun t => red (m t) i) := by
  simp only [← mul_fraction]
  exact (NCAt.apply hm _).mul (nc_fraction i hm hp)

@[nc 1100] lemma nc_joinCfg {q : P → Config (Option (Option κ)) d}
    (hm : C m) (hq : C q) (hp : (m x).Pos) :
    C (fun t => joinCfg (m t) i (q t)) := by
  refine NCAt.pi fun j => ?_
  by_cases h : j = i
  · simp only [h, joinCfg_same]
    exact (NCAt.apply hq _).add (NCAt.smul (nc_fraction i hm hp) (nc_offset i hq))
  · simp only [joinCfg_other _ i _ h]
    exact NCAt.apply hq _

@[nc 1100] lemma nc_splitCfg {q : P → Config (Option κ) d × V d}
    (hm : C m) (hq : C q) (hp : (m x).Pos) :
    C (fun t => splitCfg (m t) i (q t)) := by
  refine NCAt.pi fun j => ?_
  induction j using cases_split with
  | ht =>
    simp only [splitCfg_traveler]
    exact (NCAt.apply hq.fst _).add (NCAt.smul (NCAt.one.sub (nc_fraction i hm hp)) hq.snd)
  | hs j =>
    by_cases h : j = i
    · simp only [h, splitCfg_same]
      exact (NCAt.apply hq.fst _).sub (NCAt.smul (nc_fraction i hm hp) hq.snd)
    · simp only [splitCfg_other _ i _ h]
      exact NCAt.apply hq.fst _

variable {z : P → Y (Option κ) d}

@[nc 1100] lemma nc_join (hm : C m) (hz : C z) (hp : (m x).Pos) :
    C (fun t => join (m t) i (z t)) := by
  simp only [join_apply]
  exact nc_ofPhase (nc_joined i hm)
    ((nc_joinCfg i hm (nc_pos hm hz hp) hp).pair (nc_joinCfg i hm (nc_vel hm hz hp) hp))
    (joined_pos hp i)

@[nc 1100] lemma nc_offsetVel (hm : C m) (hz : C z) (hp : (m x).Pos) :
    C (fun t => offsetVel (m t) i (z t)) :=
  nc_offset i (nc_vel hm hz hp)

@[nc 1100] lemma nc_unsplit (hm : C m) (hz : C z) (hp : (m x).Pos) :
    C (fun t => unsplit (m t) i (z t)) :=
  (nc_join i hm hz hp).pair ((nc_offsetPos i hz).pair (nc_offsetVel i hm hz hp))

@[nc 1100] lemma nc_split {y : P → Y κ d} {r v : P → V d}
    (hm : C m) (hy : C y) (hr : C r) (hv : C v) (hp : (m x).Pos) :
    C (fun t => split (m t) i (y t) (r t) (v t)) := by
  simp only [split_eq]
  have h := nc_joined i hm
  have hp' := joined_pos hp i
  exact nc_ofPhase hm
    ((nc_splitCfg i hm ((nc_pos h hy hp').pair hr) hp).pair
      (nc_splitCfg i hm ((nc_vel h hy hp').pair hv) hp)) hp

@[nc 1100] lemma nc_splitL {y : P → Y κ d × V d × V d} (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun t => splitL (m t) i (y t)) := by
  simp only [splitL_apply]
  exact nc_split i hm hy.fst hy.snd.fst hy.snd.snd hp

end

variable {y z : P → Y κ d} {r s : P → SiteRow κ}

@[nc 1100] lemma nc_rev (hy : C y) : C (fun t => rev (y t)) :=
  nc_scale NCAt.one NCAt.one.neg hy

@[nc 1100] lemma nc_row_rev (hr : C r) : C (fun t => SiteRow.rev (r t)) :=
  nc_row_scale NCAt.one NCAt.one.neg hr

@[nc 1100] lemma nc_row_omega (hr : C r) (hs : C s) :
    C (fun t => SiteRow.omega κ (r t) (s t)) := by
  simp only [SiteRow.omega_apply]
  exact (hr.fst.inner hs.snd).sub (hs.fst.inner hr.snd)

@[nc 1100] lemma nc_omega (hy : C y) (hz : C z) :
    C (fun t => omega κ d (y t) (z t)) := by
  simp only [omega_apply]
  exact NCAt.sum fun i _ => nc_row_omega (hy.apply i) (hz.apply i)

@[nc] lemma nc_angular (hy : C y) : C (fun t => angular (y t)) := by
  apply NCAt.toLp_pi (f := fun t => (angular (y t)).ofLp)
  refine NCAt.pi fun i => ?_
  simp only [angular_apply]
  exact nc_row_omega (hy.apply _) (hy.apply _)

end OAI.MathematicalPhysics.NewtonianGravity.Y
