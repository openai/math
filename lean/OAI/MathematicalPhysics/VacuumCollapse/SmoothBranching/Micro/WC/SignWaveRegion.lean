module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignPolarity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Region regularity of wave symbols
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.WC

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Function

variable {n : ℕ} {I : Type} {ι : Type*} {l : Filter ι} {k : ℕ∞ω}
variable {w : ℝ → WC n I} {u : ι → ℝ → WC n I} {t : ℝ} {z : PS n}

lemma tends_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ground E} {g : ι → Ground E} {x : V 3}
    (h : TendsCAt k l (fun i => (g i).uncurry) f.uncurry (tx t x)) :
    TendsCAt k l (fun i => uncurry (g i)) (uncurry f) (t,x) := by
  simpa only [txCLE_apply, Ground.uncurry_tx] using!
    ((txCLE 3).contDiff.contDiffAt (x := (t,x))).tendsCAt.andThen h

private lemma over
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → ℝ × V n → E} {g : ℝ × V n → E}
    (h : TendsCAt k l f g (t,z.1)) :
    TendsCAt k l (fun i y => f i (y.1,y.2.1)) (fun y => g (y.1,y.2.1)) (t,z) :=
  ((tendsCAt_fst (p := (t,z))).prodMk tendsCAt_snd.fst).andThen h

private def entry (i j : Fin n) : Mat n n →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

section Principal

variable (h : TendsCAt k l (fun i y => (u i y.1).a y.2) (fun y => (w y.1).a y.2) (t,z.1))
include h

lemma tendsCAt_D :
    TendsCAt k l (fun i y => (u i y.1).D y.2) (fun y => (w y.1).D y.2) (t,z) :=
  TendsCAt.sum (s := Finset.univ) fun i _ =>
    ((over h).clm (entry 0 i.succ)).mul (tendsCAt_snd.snd.apply i)

lemma tendsCAt_Hsq :
    TendsCAt k l (fun i y => (u i y.1).Hsq y.2) (fun y => (w y.1).Hsq y.2) (t,z) :=
  ((tendsCAt_D h).pow 2).add (TendsCAt.sum (s := Finset.univ) fun i _ =>
    (tendsCAt_snd.snd.apply i).mul (TendsCAt.sum (s := Finset.univ) fun j _ =>
      ((over h).clm (entry i.succ j.succ)).mul (tendsCAt_snd.snd.apply j)))

lemma tendsCAt_H (hz : 0 < (w t).H z) :
    TendsCAt k l (fun i y => (u i y.1).H y.2) (fun y => (w y.1).H y.2) (t,z) :=
  (tendsCAt_Hsq h).post (Real.contDiffAt_sqrt (Real.sqrt_pos.mp hz).ne')

lemma tendsCAt_p (hz : 0 < (w t).H z) (σ) :
    TendsCAt k l (fun i y => (u i y.1).p σ y.2) (fun y => (w y.1).p σ y.2) (t,z) :=
  (tendsCAt_D h).neg.sub ((tendsCAt_fixed (c := pol σ)).mul (tendsCAt_H h hz))

end Principal

section Rate

variable [Fintype I] [DecidableEq I]

lemma tendsCAt_correctedTime {x : V n}
    (h : TendsCAt (k+1) l (fun i => uncurry (u i)) (uncurry w) (t,x)) :
    TendsCAt k l (fun i y => (u i y.1).correctedTime y.2)
      (fun y => (w y.1).correctedTime y.2) (t,x) :=
  ((h.of_le le_self_add).snd.fst.apply 0).sub <|
    (TendsCAt.sum (s := Finset.univ) fun j _ =>
      ((h.fst.clm (entry 0 j.succ)).fderiv2 le_rfl).clm_apply
        (tendsCAt_fixed (c := Pi.single j 1))).smul (tendsCAt_fixed (c := 1))

lemma tendsCAt_correctedSpace {x : V n}
    (h : TendsCAt (k+1) l (fun i => uncurry (u i)) (uncurry w) (t,x)) (j : Fin n) :
    TendsCAt k l
      (fun i y => (u i y.1).correctedSpace (timeJet (u i) y.1 1) y.2 j)
      (fun y => (w y.1).correctedSpace (timeJet w y.1 1) y.2 j) (t,x) := by
  have d := ((h.fderiv1 le_rfl).clm_apply (tendsCAt_fixed (c := 1))).fst.clm (entry 0 j.succ)
  exact ((h.of_le le_self_add).snd.fst.apply j.succ).sub <|
    (d.add (TendsCAt.sum (s := Finset.univ) fun i _ =>
      ((h.fst.clm (entry i.succ j.succ)).fderiv2 le_rfl).clm_apply
        (tendsCAt_fixed (c := Pi.single i 1)))).smul (tendsCAt_fixed (c := 1))

lemma tendsCAt_rayRate
    (h : TendsCAt (k+1) l (fun i => uncurry (u i)) (uncurry w) (t,z.1))
    (hz : 0 < (w t).H z) (σ) :
    TendsCAt k l
      (fun i y => (u i y.1).rayRate (timeJet (u i) y.1 1) σ y.2)
      (fun y => (w y.1).rayRate (timeJet w y.1 1) σ y.2) (t,z) := by
  have p := (tendsCAt_p h.fst hz σ).of_le le_self_add
  have H := (tendsCAt_H h.fst hz).of_le le_self_add
  exact (((tendsCAt_fixed (c := 2)).mul ((tendsCAt_fixed (c := pol σ)).mul H)).inv
      (mul_ne_zero two_ne_zero (mul_ne_zero (pol_ne σ) hz.ne'))).smul <|
    (TendsCAt.sum (s := Finset.univ) fun j _ =>
      (tendsCAt_snd.snd.apply j).smul (over (tendsCAt_correctedSpace h j))).sub
        (p.smul (over (tendsCAt_correctedTime h)))

lemma tendsCAt_radialRate {P : ι → ℝ → PS n → ℝ} {p : ℝ → PS n → ℝ}
    (h : TendsCAt (k+1) l (fun i => uncurry (P i)) (uncurry p) (t,z)) (hz : z.2 ≠ 0) :
    TendsCAt k l (fun i y => radialRate (P i y.1) y.2)
      (fun y => radialRate (p y.1) y.2) (t,z) := by
  have v := (tendsCAt_snd (l := l) (n := k) (p := (t,z))).snd
  exact (TendsCAt.sum (s := Finset.univ) fun j _ =>
    ((v.post (contDiffAt_dir hz)).apply j).mul
      ((h.fderiv2 le_rfl).clm_apply (tendsCAt_fixed (c := (Pi.single j 1,0)))).neg).div
        (v.post (contDiffAt_rad hz)) (rad_pos_iff.mpr hz).ne'

lemma tendsCAt_rate
    (h : TendsCAt (k+1) l (fun i => uncurry (u i)) (uncurry w) (t,z.1))
    (hH : 0 < (w t).H z) (hz : z.2 ≠ 0) (s σ) :
    TendsCAt k l
      (fun i y => (u i y.1).rate (timeJet (u i) y.1 1) s σ y.2)
      (fun y => (w y.1).rate (timeJet w y.1 1) s σ y.2) (t,z) := by
  simp only [rate, sobShift_eq]
  have hr := tendsCAt_radialRate (P := fun i t => (u i t).p σ)
    (p := fun t => (w t).p σ) (tendsCAt_p h.fst hH σ) hz
  exact (tendsCAt_rayRate h hH σ).add ((tendsCAt_fixed.mul hr).smul tendsCAt_fixed)

end Rate

/-! ## Spatial periodicity -/

lemma per_timeJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → V n → E} (h : ∀ᶠ s in 𝓝 t, TPer (f s)) (j : ℕ) : TPer (timeJet f t j) := by
  induction j generalizing t with
  | zero => exact h.self_of_nhds
  | succ j ih =>
    intro x q
    rw [timeJet_succ, timeJet_succ]
    exact EventuallyEq.deriv_eq (h.eventually_nhds.mono fun _ hs => ih hs x q)

section Deck

variable {v v' : WC n I} (hv : TPer v) (hv' : TPer v')
include hv

lemma D_deck (q : Λ n) (z) : v.D (deckPhase q z) = v.D z := by
  simp only [D, dotProduct, deckPhase, d, a, hv _ _]

lemma H_deck (q : Λ n) (z) : v.H (deckPhase q z) = v.H z := by
  simp only [H, Hsq, D_deck hv]
  simp only [deckPhase, c, a, hv _ _]

lemma p_deck (σ) (q : Λ n) (z) : v.p σ (deckPhase q z) = v.p σ z := by
  rw [p, p, H_deck hv, D_deck hv]

variable [DecidableEq I]

lemma per_correctedTime : TPer v.correctedTime := by
  intro x q
  simp only [correctedTime, L0, b, pd, ← fderiv_comp_add_right, d, a, hv _ _]

include hv'

lemma per_correctedSpace : TPer (v.correctedSpace v') := by
  intro x q
  funext i
  simp only [correctedSpace, L, b, pd, ← fderiv_comp_add_right, c, d, a, hv _ _, hv' _ _]

lemma rayRate_deck (σ) (q : Λ n) (z) :
    v.rayRate v' σ (deckPhase q z) = v.rayRate v' σ z := by
  simp only [rayRate, H_deck hv, p_deck hv]
  simp only [deckPhase, per_correctedSpace hv hv' _ _, per_correctedTime hv _ _]

end Deck

/-! ## Region -/

namespace Region

variable [Fintype I]
variable {T : Set ℝ} {k : ℕ} {w : ℝ → WC 3 I} {z : PS 3}

lemma cd_uncurry (h : Region T k w) (ht : t ∈ T) (x : V 3) :
    ContDiffAt ℝ k (uncurry w) (t,x) :=
  (tends_uncurry (l := pure ()) (h.cd ht x).tendsCAt).contDiffAt

lemma H_pos (h : Region T k w) (ht : t ∈ T) (hz : z.2 ≠ 0) : 0 < (w t).H z :=
  (h.hyp ht).choose_spec.H_pos hz

lemma per_jet (h : Region T k w) (ht : t ∈ T) (j) : TPer (timeJet w t j) :=
  per_timeJet (eventually_of_mem (h.isOpen.mem_nhds ht) fun _ hs => h.per hs) j

lemma path_D (h : Region T k w) : HPath T k 1 (fun t => (w t).D) where
  cd ht _ _ :=
    (tendsCAt_D (u := fun _ : Unit => w) (l := pure ())
      (h.cd_uncurry ht _).fst.tendsCAt).contDiffAt
  dil _ _ _ _ _ := by rw [Real.rpow_one, D_dil, smul_eq_mul]
  deck ht _ _ _ := D_deck (h.per ht) ..

lemma path_H (h : Region T k w) : HPath T k 1 (fun t => (w t).H) where
  cd ht _ hz :=
    (tendsCAt_H (u := fun _ : Unit => w) (l := pure ())
      (h.cd_uncurry ht _).fst.tendsCAt (h.H_pos ht hz)).contDiffAt
  dil _ _ _ _ hr := by rw [Real.rpow_one, H_dil, abs_of_pos hr, smul_eq_mul]
  deck ht _ _ _ := H_deck (h.per ht) ..

lemma path_p (h : Region T k w) (σ) : HPath T k 1 (fun t => (w t).p σ) where
  cd ht _ hz :=
    (tendsCAt_p (u := fun _ : Unit => w) (l := pure ())
      (h.cd_uncurry ht _).fst.tendsCAt (h.H_pos ht hz) σ).contDiffAt
  dil _ _ _ _ hr := by rw [Real.rpow_one, p_dil _ hr.le, smul_eq_mul]
  deck ht _ _ _ := p_deck (h.per ht) ..

lemma hamilton (h : Region T (k+1) w) (hk : 1 ≤ k) (σ) :
    Hamilton T k (fun t => (w t).p σ) :=
  ⟨h.isOpen, h.conn, hk, h.path_p σ⟩

variable [DecidableEq I]

lemma path_rayRate (h : Region T (k+1) w) (σ) :
    HPath T k 0 (fun t => (w t).rayRate (timeJet w t 1) σ) where
  cd ht _ hz := (tendsCAt_rayRate (l := pure ())
    ((h.cd_uncurry ht _).of_le (by simp)).tendsCAt (h.H_pos ht hz) σ).contDiffAt
  dil _ _ _ _ hr := by rw [rayRate_dil _ _ hr, Real.rpow_zero, one_smul]
  deck ht _ _ _ := rayRate_deck (h.per ht) (h.per_jet ht _) ..

lemma path_rate (h : Region T (k+1) w) (s σ) :
    HPath T k 0 (fun t => (w t).rate (timeJet w t 1) s σ) :=
  (h.path_p σ).sobShift (h.path_rayRate σ) _

end Region

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.WC
