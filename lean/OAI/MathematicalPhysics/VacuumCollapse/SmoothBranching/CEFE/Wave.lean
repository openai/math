module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.Polarization
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
Proofs of FeedbackAPI and InteractionAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
section
open scoped Extensions.Matrix PolyFamily VRing
open Polaris FormCalc

sb_fix_matrix
attribute [local instance] provideMaxwell provideDiv provideLift provideKinetic

/-!
# Feedback for the kinetic block

First we describe adaptation of the coframe and the linear left
slots. Then we give the temporal feedback and the constraint addition,
and show the spectral splitting and damping of the subsidiary.
-/

namespace GaugeCalc

variable {m : Mat 4 4}

section
variable (hm : Adapt m)
include hm

lemma tail_inv : tail (m⁻¹ 0) = 0 := by
  have e : pull₁ m⁻¹ (m 0) = flatLegs 0 := by
    have z : pull₁ m (flatLegs 0) = m 0 := by vring
    rw [← z, in_out hm.det]
  have h := hm.hor
  generalize m⁻¹ = M, m 0 = v at *
  have q : v 0 • M 0 = flatLegs 0 := by rw [← e]; vring_mod [h]
  have hv : v 0 ≠ 0 := by
    have q₀ : v 0 * M 0 0 = 1 := congrFun q 0
    exact left_ne_zero_of_mul_eq_one q₀
  have d := congrArg tail q
  change v 0 • tail (M 0) = tail (flatLegs 0) at d
  rw [show tail (flatLegs 0) = 0 by vring] at d
  exact (smul_eq_zero.mp d).resolve_left hv

lemma ray_time (t : ℝ) (n : V 3) : ray m t n 0 = -(m⁻¹ 0 0 * t) := by
  have hi := tail_inv hm
  rw [ray]; generalize m⁻¹ = M at *
  change _ = _
  vring_mod [hi]

end

/-- Frame change on spatial slots -/
def sp (m : Mat 4 4) (x : MaxA) := tail (pull₁ m (join 0 x))

/-- Another frequency with same spatial part -/
def alt (m : Mat 4 4) (t : ℝ) (n : V 3) := pull₁ m (t • join 0 n)

lemma sp_tail (h : tail (m 0) = 0) (a : Frm LorAlg) :
    sp m (tail a) = tail (pull₁ m a) := by vring_mod [h]

section
variable (hm : Adapt m)
include hm

lemma tail_alt (t : ℝ) (n : V 3) :
    tail (alt m t n) = tail (freq m t n) := by vring_mod [hm.hor]

lemma tail_freq_neg (t : ℝ) (n : V 3) :
    tail (freq m (-t) (-n)) = tail (freq m t n) := by vring_mod [hm.hor]

lemma sp_in (x : MaxA) : sp m⁻¹ (sp m x) = x := by
  nth_rw 2 [sp]
  rw [sp_tail (tail_inv hm), in_out hm.det, tailJoin]

lemma sp_out (x : MaxA) : sp m (sp m⁻¹ x) = x := by
  nth_rw 2 [sp]
  rw [sp_tail hm.hor, out_in hm.det, tailJoin]

lemma solveA_eq (w : MaxA) : solveA (m⁻¹ 0) w = (m⁻¹ 0 0)⁻¹ • w := by
  have e := maxSymb_solveA hm.dt w
  have hi := tail_inv hm
  have h0 := hm.dt.1.ne'
  generalize solveA (m⁻¹ 0) w = a at *
  generalize m⁻¹ 0 = k at *
  rw [← e, show maxSymb k (join 0 a) = k 0 • a by vring_mod [hi], inv_smul_smul₀ h0]

end

lemma left_eq (m : Mat 4 4) (t : ℝ) (n : V 3) (x : MaxA) :
    left m t n x = t⁻¹ • select n (sp m⁻¹ x) := rfl

section
variable (hm : Adapt m)
include hm

lemma left_tail (t : ℝ) (n : V 3) (a : Frm LorAlg) :
    left m t n (tail a) = readWave m t n a := by
  rw [left_eq, sp_tail (tail_inv hm)]; rfl

public lemma left_EA (t : ℝ) (n : V 3) (h : Tri HP) :
    left m t n (EA m h) = (m⁻¹ 0 0 * t)⁻¹ • obstruction m n h := by
  have e : EA m h = sp m (solveA (m⁻¹ 0) (readAt m h)) := rfl
  rw [left_eq, e, sp_in hm, solveA_eq hm, (select_lin n).map_smul, mul_inv_rev, mul_smul]
  rfl

lemma left_other (t : ℝ) {n} (hn : dot n n = 1) (v : Pol) :
    left m t n (tail (waveA m (-t) (-n) v)) = 0 := by
  rw [left_tail hm, readWave, in_frame hm.det, tailJoin, (select_lin n).map_smul,
    select_other hn, smul_zero, smul_zero]

lemma left_kin (t : ℝ) {n} (hn : dot n n = 1) (a : Frm LorAlg) :
    left m t n (EA m (kin m (freq m t n) a)) = 0 := by
  rw [left_EA hm, obstruction_kin hm.det hn, smul_zero]

end

/-! ## Temporal feedback -/

lemma Tfb_eq (t : ℝ) (n : V 3) (s : ℝ) (x : MaxA) :
    Tfb m t n s x = pull₁ m (join 0 (sp m⁻¹ x)) 0 +
      (s - alt m t n 0) • t⁻¹ • contract3 n (sp m⁻¹ x) := rfl

lemma alt_scale (c t : ℝ) (n : V 3) :
    alt m (c*t) n = c • alt m t n := by vring

lemma alt_flip (t : ℝ) (n : V 3) : alt m (-t) (-n) = alt m t n := by vring

lemma Tfb_flip (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (x : MaxA) :
    Tfb m (-t) (-n) s x = Tfb m t n s x := by
  rw [Tfb_eq, Tfb_eq, alt_flip, inv_neg,
    (plin% (fun v => contract3 v (sp m⁻¹ x))).map_neg, neg_smul_neg]

lemma Tfb_scale (m : Mat 4 4) {c : ℝ} (hc : c ≠ 0) (t : ℝ) (n : V 3) (s : ℝ) (x : MaxA) :
    Tfb m (c*t) n (c*s) x = Tfb m t n s x := by
  rw [Tfb_eq, Tfb_eq, alt_scale, Pi.smul_apply, smul_eq_mul,
    ← mul_sub, mul_comm c (_-_), mul_inv, mul_smul, mul_smul, smul_inv_smul₀ hc]

lemma Tfb_affine (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (x : MaxA) :
    Tfb m t n s x = Tfb m t n 0 x + s • (Tfb m t n 1 x - Tfb m t n 0 x) := by
  simp only [Tfb_eq]; module

/-- Longitudinal with frame time zero. -/
lemma long_pull (t : ℝ) (n : V 3) (b : LorAlg) :
    pull₁ m (join 0 (t • long3 n b)) = long4 (alt m t n) b := by
  rw [alt, ← pull_long, show join 0 (t • long3 n b) = long4 (t • join 0 n) b by vring]

lemma long_sp (hm : Adapt m) (t : ℝ) (n : V 3) (b : LorAlg) :
    sp m (t • long3 n b) = long3 (tail (freq m t n)) b := by
  rw [sp, long_pull, ← tail_alt hm]
  rfl

lemma Tfb_long (hm : Adapt m) {t : ℝ} (ht : t ≠ 0)
    {n} (hn : dot n n = 1) (s : ℝ) (b : LorAlg) :
    Tfb m t n s (long3 (tail (freq m t n)) b) = s • b := by
  have h : contract3 n (long3 n b) = b := by vring_mod [hn]
  rw [← long_sp hm, Tfb_eq, sp_in hm, long_pull,
    (plin% (contract3 (E := LorAlg) n)).map_smul, h, inv_smul_smul₀ ht,
    long4, ← add_smul, add_sub_cancel]

lemma Tfb_transverse (hm : Adapt m) (t : ℝ) {n : V 3} (s : ℝ)
    {x : MaxA} (hx : contract3 n x = 0) :
    Tfb m t n s (sp m x) = pull₁ m (join 0 x) 0 := by
  rw [Tfb_eq, sp_in hm, hx, smul_zero, smul_zero, add_zero]

lemma Tfb_wave (hm : Adapt m)
    (t : ℝ) {n} (hn : dot n n = 1) (s : ℝ) (v : Pol) :
    Tfb m t n s (tail (waveA m t n v)) = waveA m t n v 0 := by
  rw [waveA_pull]
  apply Tfb_transverse hm
  rw [(plin% (contract3 (E := LorAlg) n)).map_smul, transverse_inject hn, smul_zero]

/-! ## Constraint feedback -/

lemma den {m : Mat 4 4} (hm : TimeFrame m) {t : ℝ} (ht : t ≠ 0) :
    m.det * m⁻¹ 0 0 * t ≠ 0 := mul_ne_zero (mul_ne_zero hm.det hm.dt.1.ne') ht

section
variable (hm : Adapt m)
include hm

lemma charge_pull (h : Tri HP) :
    pull₃ m h 0 = m.det • m⁻¹ 0 0 • h 0 := by
  rw [pull₃_inv_formula m hm.det, Pi.smul_apply]
  congr 1
  have hi := tail_inv hm
  generalize m⁻¹ = M at *
  change _ = _
  vring_mod [hi]

lemma KA_Cfb {t : ℝ} (ht : t ≠ 0) {n} (hn : dot n n = 1) (p : HP) :
    KA m (tail (freq m t n)) (tail (Cfb m t n p)) = p := by
  rw [← charge_kin, Cfb, freq, kin_pull, charge_pull hm, kin_smul,
    Pi.smul_apply, charge_kin, tailJoin, tailJoin, ← C, C_section hn,
    ← mul_smul, ← mul_smul]
  exact smul_inv_smul₀ (den hm.toTimeFrame ht) p

lemma Tfb_Cfb (t : ℝ) (n : V 3) (s : ℝ) (p : HP) :
    Tfb m t n s (tail (Cfb m t n p)) = Cfb m t n p 0 :=
  Tfb_transverse hm _ _ (transverse_section ..)

lemma left_Cfb (t : ℝ) {n} (hn : dot n n = 1) (p : HP) :
    left m t n (tail (Cfb m t n p)) = 0 := by
  rw [left_tail hm, Cfb, readWave, in_out hm.det, tailJoin, select_section hn, smul_zero]

lemma Afb_eq (t : ℝ) (n : V 3) (s : ℝ) (p : HP) :
    Afb m t n s p = EA m (kin m (join s (tail (freq m t n))) (Cfb m t n p)) := by
  rw [← tail_alt hm]; rfl

lemma left_Afb (t : ℝ) {n} (hn : dot n n = 1) (s : ℝ) (p : HP) :
    left m t n (Afb m t n s p) = 0 := by
  have L := plin% (left m t n)
  have h := left_kin hm t hn (Cfb m t n p)
  rw [EA_kin hm.toTimeFrame, L.map_add, L.map_smul, left_Cfb hm t hn, smul_zero, zero_add] at h
  rw [Afb_eq hm, EA_kin hm.toTimeFrame, tailJoin, L.map_add, L.map_smul, left_Cfb hm t hn,
    smul_zero, zero_add, h]

/-- Subsidiary on charge from the constraint addition.
Here `EAinv` recovers a full symbol, so divergence zero at
the chosen damped spacetime frequency. -/
lemma subsidiary {t : ℝ} (ht : t ≠ 0) {n} (hn : dot n n = 1) (s : ℝ) (p : HP) :
    -contract3 (tail (freq m t n)) (tail (EAinv m (Afb m t n s p) p)) = s • p := by
  let k := join s (tail (freq m t n))
  let h := kin m k (Cfb m t n p)
  have hc : h 0 = p := by unfold h k; rw [charge_kin, tailJoin, KA_Cfb hm ht hn]
  have i : EAinv m (Afb m t n s p) p = h := by
    rw [Afb_eq hm]
    exact (congrArg (EAinv m (EA m h)) hc.symm).trans (EA_left hm.toTimeFrame (kin_low ..))
  rw [i, ← hc, neg_eq_iff_add_eq_zero]
  have e (η : V 3) (z : Tri HP) :
      contract4 (join s η) z = contract3 η (tail z) + s • z 0 := by vring
  rw [← e]
  exact kin_div ..

end

lemma Cfb_scale (c t : ℝ) (n : V 3) (p : HP) :
    Cfb m (c*t) n p = c⁻¹ • Cfb m t n p := by
  have L := plin% (fun q => pull₁ m (join 0 (sectionC n q)))
  rw [Cfb, Cfb, ← mul_assoc, mul_comm (m.det * _) c, mul_assoc c, mul_inv,
    mul_smul, L.map_smul]

lemma Afb_scale (m : Mat 4 4) {c : ℝ} (hc : c ≠ 0) (t : ℝ) (n : V 3) (s : ℝ) (p : HP) :
    Afb m (c*t) n (c*s) p = Afb m t n s p := by
  have k (v : V 4) : join (c*s) (tail (c • v)) = c • join s (tail v) := by vring
  rw [Afb, Afb, ← alt, alt_scale, k, Cfb_scale, kin_smul, (plin% (kin _ _)).map_smul,
    smul_inv_smul₀ hc]
  rfl

lemma Afb_affine (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (p : HP) :
    Afb m t n s p = Afb m t n 0 p + s • (Afb m t n 1 p - Afb m t n 0 p) := by
  have L := plin% (fun k => EA m (kin m k (Cfb m t n p)))
  have e (η : V 3) : join s η = join 0 η + s • (join 1 η - join 0 η) := by vring
  rw [Afb, e, L.map_add, L.map_smul, L.map_sub]
  rfl

lemma Afb_flip (m : Mat 4 4) (t : ℝ) (n : V 3) (s : ℝ) (p : HP) :
    Afb m (-t) (-n) s p = Afb m t n s p := by
  have c (q) : sectionC (-n) (-q) = sectionC n q := by vring_mod [n]
  rw [Afb, ← alt, alt_flip, Cfb, mul_neg, inv_neg, neg_smul, c]
  rfl

/-! ## Spectral splitting -/

section
variable (hm : Adapt m) {t : ℝ} (ht : t ≠ 0)
include ht

lemma proj_eq (n : V 3) (x : MaxA) :
    proj m t n x = sp m (inject n (select n (sp m⁻¹ x))) := by
  rw [proj, left_eq, waveA_pull, (plin% (inject n)).map_smul, smul_inv_smul₀ ht]
  rfl

include hm

lemma split {n} (hn : dot n n = 1) (x : MaxA) :
    ∃ (b : LorAlg) (p : HP),
      x - proj m t n x - proj m (-t) (-n) x =
        long3 (tail (freq m t n)) b + tail (Cfb m t n p) := by
  let y := sp m⁻¹ x
  refine ⟨t⁻¹ • contract3 n y, (m.det * m⁻¹ 0 0 * t) • C n y, ?_⟩
  rw [proj_eq ht, proj_eq (neg_ne_zero.mpr ht), ← long_sp hm,
    (plin% (long3 (E := LorAlg) n)).map_smul, smul_inv_smul₀ ht, Cfb,
    inv_smul_smul₀ (den hm.toTimeFrame ht)]
  have L := plin% (sp m)
  dsimp only [y]
  rw [sub_sub, ← L.map_add, splitting hn, L.map_sub, L.map_sub, sp_out hm,
    sub_sub, sub_sub_cancel]
  rfl

end

section
variable (hm : Adapt m) (t : ℝ) (n : V 3) (s : ℝ)
include hm

/-- Detect eigenvectors through the evolution equation
EA H = Afb(H 0), evaluated at that frequency. -/
lemma eigen {a : Frm LorAlg} {k : V 4}
    (hk : tail k = tail (freq m t n))
    (fb : Tfb m t n s (tail a) = a 0)
    (eqn : EA m (kin m k a) = Afb m t n s (kin m k a 0)) :
    spatialGen m t n s (tail a) = k 0 • tail a := by
  dsimp only [spatialGen]
  rw [fb, joinTail, ← hk, ← charge_kin, ← eqn, EA_kin hm.toTimeFrame, add_sub_cancel_right]

lemma eigen_null {a : Frm LorAlg} {k : V 4}
    (hk : tail k = tail (freq m t n))
    (fb : Tfb m t n s (tail a) = a 0)
    (ha : kin m k a = 0) :
    spatialGen m t n s (tail a) = k 0 • tail a := by
  refine eigen hm t n s hk fb ?_
  rw [ha, (plin% (EA m)).map_zero]
  exact (plin% (Afb m t n s)).map_zero.symm

variable {t n} (ht : t ≠ 0) (hn : dot n n = 1)
include ht hn

lemma eigen_C (p : HP) :
    spatialGen m t n s (tail (Cfb m t n p)) = s • tail (Cfb m t n p) := by
  refine eigen hm t n s (tailJoin s _) (Tfb_Cfb hm ..) ?_
  rw [charge_kin, tailJoin, KA_Cfb hm ht hn, Afb_eq hm]

lemma eigen_long (b : LorAlg) :
    spatialGen m t n s (long3 (tail (freq m t n)) b) = s • long3 (tail (freq m t n)) b := by
  have h :
      tail (long4 (join s (tail (freq m t n))) b) = long3 (tail (freq m t n)) b := by
    exact congrArg (fun v => long3 v b) (tailJoin s _)
  rw [← h]
  refine eigen_null hm t n s (tailJoin s _) ?_ (kin_long ..)
  rw [h, Tfb_long hm ht hn]; rfl

end

lemma spatialGen_eq (hm : Adapt m)
    {t : ℝ} (ht : t ≠ 0) {n} (hn : dot n n = 1) (s : ℝ) (x : MaxA) :
    spatialGen m t n s x =
      freq m t n 0 • proj m t n x + freq m (-t) (-n) 0 • proj m (-t) (-n) x +
      s • (x - proj m t n x - proj m (-t) (-n) x) := by
  have p : spatialGen m t n s (proj m t n x) = freq m t n 0 • proj m t n x :=
    eigen_null hm t n s rfl (Tfb_wave hm t hn _ _) (wave_kin m t hn _)
  have q : spatialGen m t n s (proj m (-t) (-n) x) =
      freq m (-t) (-n) 0 • proj m (-t) (-n) x := by
    unfold proj
    refine eigen_null hm t n s (tail_freq_neg hm t n) ?_ (wave_kin m _ (unit_neg hn) _)
    rw [← Tfb_flip m t n, Tfb_wave hm _ (unit_neg hn)]
  obtain ⟨b,z,e⟩ := split hm ht hn x
  have L := plin% (spatialGen m t n s)
  rw [← p, ← q, e, smul_add, ← eigen_long hm s ht hn, ← eigen_C hm s ht hn,
    ← L.map_add, ← L.map_add, ← L.map_add, ← e, sub_sub, add_sub_cancel]

end GaugeCalc

open GaugeCalc in
public theorem provideFeedback : FeedbackAPI where
  tail_inv := tail_inv
  ray_time := ray_time
  tail_freq_neg := tail_freq_neg
  tt_left m t _ hn _ := KineticAPI.tt_readWave m t hn _
  left_wave hm t ht _ hn _ := by rw [left_tail hm, KineticAPI.readWave_wave hm.det ht hn]
  left_other hm t _ := left_other hm t
  left_long {m} hm t n hn b := by
    change left _ _ _ (tail (long4 (freq m t n) b)) = _
    rw [left_tail hm, KineticAPI.readWave_long hm.det t hn]
  left_kin := left_kin
  Tfb_long := Tfb_long
  Tfb_wave := Tfb_wave
  KA_Cfb := KA_Cfb
  left_Afb hm t _ := left_Afb hm t
  spatialGen_eq := spatialGen_eq
  subsidiary := subsidiary
  left_scale _ _ _ _ _ _ := by rw [left_eq, left_eq, mul_inv, mul_smul]
  Tfb_affine := Tfb_affine
  Tfb_scale := Tfb_scale
  Tfb_flip := Tfb_flip
  Afb_affine := Afb_affine
  Afb_scale := Afb_scale
  Afb_flip := Afb_flip
  linear_EA _ := by poly_fam
  linear_EAinv _ := by poly_fam
  linear_KA _ _ := by poly_fam
  linear_left _ _ _ := by poly_fam
  linear_Tfb _ _ _ _ := by poly_fam
  linear_Afb _ _ _ _ := by poly_fam
  linear_Cfb _ _ _ := by poly_fam
  cd_EA _ _ h := by poly_fam <;> first | exact h.det | exact h.den
  cd_EAinv _ _ h := by poly_fam <;> first | exact h.det | exact h.den | exact h.norm
  cd_KA _ := by poly_fam
  cd_left _ _ _ _ := by poly_fam <;> assumption
  cd_Tfb _ _ _ _ := by poly_fam <;> assumption
  cd_Afb _ _ h ht := by poly_fam <;> first | exact h.det | exact h.den | exact den h ht
  cd_Cfb _ _ h ht := by poly_fam <;> first | exact h.det | exact den h ht

/-!
# Angular order of the projected interaction

For this identity we use the adapted left test, reducing the interaction
to the identity frame. We show vanishing through first order for any
differentiable family of wave parameters with aligned directions at
the evaluation point.
-/

namespace Angular

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}

/-! ## Some first-order bookkeeping -/

section

variable {A B D : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def Through (z : X) (f : X → A) : Prop :=
  f z = 0 ∧ HasFDerivAt f (0 : X →L[ℝ] A) z

variable {f g : X → A}

lemma Through.congr (hf : Through z f) (e : g =ᶠ[𝓝 z] f) : Through z g :=
  ⟨e.self_of_nhds.trans hf.1, hf.2.congr_of_eventuallyEq e⟩

lemma Through.add (hf : Through z f) (hg : Through z g) :
    Through z (fun x => f x + g x) :=
  ⟨by simp [hf.1, hg.1], by simpa using! hf.2.add hg.2⟩

lemma Through.sub (hf : Through z f) (hg : Through z g) :
    Through z (fun x => f x - g x) :=
  ⟨by simp [hf.1, hg.1], by simpa only [neg_zero, sub_self] using! hf.2.sub hg.2⟩

lemma Through.neg (hf : Through z f) :
    Through z (fun x => -f x) :=
  ⟨by simp [hf.1], by simpa only [neg_zero, sub_self] using! hf.2.neg⟩

lemma Through.vary (hf : Through z f) {n : X → B} (hn : DifferentiableAt ℝ n z)
    (b : B × A → D) (hb : Differentiable ℝ b) (hb0 : ∀ y, b (y,0) = 0) :
    Through z (fun x => b (n x, f x)) := by
  let d := fderiv ℝ b (n z, f z)
  have h : HasFDerivAt b d (n z, f z) := (hb _).hasFDerivAt
  have r := h.comp z (hn.hasFDerivAt.prodMk hf.2)
  rw [hf.1] at h
  have s := h.comp z (hn.hasFDerivAt.prodMk (hasFDerivAt_const (0 : A) z))
  have e := s.unique ((hasFDerivAt_const (0 : D) z).congr_of_eventuallyEq
    (Eventually.of_forall fun x => hb0 (n x)))
  rw [e] at r
  exact ⟨by simp [hf.1, hb0], r⟩

lemma through_bil [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (b : A → B → D) (hb : IsBilinearMap ℝ b) {w : X → B}
    (df : DifferentiableAt ℝ f z) (dw : DifferentiableAt ℝ w z)
    (hf : f z = 0) (hw : w z = 0) : Through z (fun x => b (f x) (w x)) := by
  let L := (LinearMap.toContinuousLinearMap.toLinearMap.comp hb.toLinearMap).toContinuousLinearMap
  have h := L.hasFDerivAt_of_bilinear df.hasFDerivAt dw.hasFDerivAt
  simp only [hf, hw, map_zero, zero_apply, zero_add] at h
  exact ⟨by dsimp; rw [hw, (rgt hb _).map_zero], h⟩

variable [FiniteDimensional ℝ A]

lemma Through.smul (hf : Through z f) {t : X → ℝ} (dt : DifferentiableAt ℝ t z) :
    Through z (fun x => t x • f x) :=
  hf.vary dt (fun y => y.1 • y.2) (by poly_fam) (fun _ => smul_zero _)

lemma Through.smul_left {t : X → ℝ} (ht : Through z t) (df : DifferentiableAt ℝ f z) :
    Through z (fun x => t x • f x) :=
  ht.vary df (fun y => y.2 • y.1) (by poly_fam)
    (fun _ => zero_smul ..)

end

lemma Through.test {w : X → MaxA} (hw : Through z w)
    {n : X → V 3} (dn : DifferentiableAt ℝ n z) :
    Through z (fun x => select (n x) (w x)) :=
  hw.vary dn (fun y => select y.1 y.2) (by poly_fam) (fun b => (select_lin b).map_zero)

/-! ## Such a zero from testing Maxwell

For a frequency pointing the same way to order zero (spatially parallel)
and with longitudinal defect `ann` vanishing through order one, it
suffices for the potential being tested to have that defect vanishing
to order zero. -/

structure Aligned (n : X → V 3) (z : X) (k : X → V 4) : Prop where
  defect : Through z (fun x => ann (n x) (k x))
  tail_eq : tail (k z) = k z 0 • n z

lemma max_zero {n : X → V 3} {k : X → V 4} {a : X → Frm LorAlg}
    (dn : DifferentiableAt ℝ n z) (dk : DifferentiableAt ℝ k z) (da : DifferentiableAt ℝ a z)
    (hn : ∀ᶠ x in 𝓝 z, dot (n x) (n x) = 1)
    (hk : Aligned n z k) (ha : ann (n z) (a z) = 0) :
    Through z (fun x => select (n x) (maxSymb (k x) (a x))) := by
  have h : Through z (fun x => long3 (tail (k x) - k x 0 • n x) (ann (n x) (a x))) :=
    through_bil long3 (by poly_fam) (by poly_fam <;> assumption)
      (by poly_fam <;> assumption) (by rw [hk.tail_eq, sub_self]) ha
  have d : DifferentiableAt ℝ (fun x => select (n x) (tail (a x))) z := by
    poly_fam <;> assumption
  refine ((hk.defect.smul_left d).sub (h.test dn)).congr ?_
  filter_upwards [hn] with x hx
  have L := plin% (fun v => long3 v (ann (n x) (a x)))
  rw [select_max hx, L.map_sub, L.map_smul, (select_lin _).map_sub, (select_lin _).map_smul,
    select_long hx, smul_zero, sub_zero]

/-! ## Wave slots for these tests -/

def dir (u : Angle) := u.2.1

def k (u : Angle) := u.1 • join 1 (dir u)

def amp (u : Angle) := waveA 1 u.1 (dir u) u.2.2.1

def fmat (Ω : ℝ) (u : Angle) := legsMat (waveE 1 Ω u.1 (dir u) u.2.2.1 u.2.2.2)

lemma amp_eq (u : Angle) : amp u = join 0 (u.1 • inject (dir u) u.2.2.1) := by
  rw [amp, waveA_pull, pull₁_one]

lemma amp_zero (u : Angle) : amp u 0 = 0 := by rw [amp_eq]; rfl

lemma transverse {u} (hu : dot (dir u) (dir u) = 1) :
    contract3 (dir u) (tail (amp u)) = 0 := by
  rw [amp_eq, tailJoin, (plin% (contract3 (E := LorAlg) _)).map_smul, transverse_inject hu,
    smul_zero]

def pol (u : Angle) := tt (dir u) u.2.2.1

def ell (u : Angle) := u.2.2.2

lemma co_fmat (Ω : ℝ) (u : Angle) :
    colegs (fmat Ω u) =
      Ω • join 0 (fun i => (2:ℝ)⁻¹ • join 0 (pol u i)) + long4 (k u) (ell u) := by
  change waveE _ _ _ _ _ _ = _
  rw [waveE, polForm, freq, pull₁_one, pull₁_one]; rfl

/-- f* applied to any slot has zero `ann` defect at its direction. -/
lemma ann_fmat (Ω : ℝ) {u} (hu : dot (dir u) (dir u) = 1) (a : Frm LorAlg) :
    ann (dir u) (pull₁ (fmat Ω u) a) = 0 := by
  have q (m : Mat 4 4) (n : V 3) :
      ann n (pull₁ m a) = contract4 (ann n (colegs m)) a := by vring
  have off :
      ann (dir u) (colegs (fmat Ω u)) =
        ann (dir u) (k u) • ell u -
          (Ω/2) • join 0 (contract3 (dir u) (pol u)) := by
    rw [co_fmat]; generalize pol u = v, k u = K; vring
  have tr : contract3 (dir u) (pol u) = 0 := (projected hu _).transverse
  rw [q, off, tr, show ann (dir u) (k u) = 0 by vring_mod [hu]]
  change _ = _
  vring

def tilt (u v : Angle) : V 3 := fun i => dot (pol u i) (dir v - dir u)

/-- f* on the other input frequency. First term is aligned with u;
the remainder depends on a `tilt` that is both transverse to u and
zero when u and v align. -/
lemma pull_k (Ω : ℝ) {u} (hu : dot (dir u) (dir u) = 1) (v : Angle) :
    pull₁ (fmat Ω u) (k v) =
      contract4 (ell u) (k v) • k u + (Ω/2 * v.1) • join 0 (tilt u v) := by
  have t : tilt u v = fun i => dot (dir v) (pol u i) := by
    funext i
    have h : dot (dir u) (pol u i) = 0 := row_transverse (projected hu _) _
    change dot (pol u i) _ = _
    generalize pol u i = x at *
    vring_mod [h]
  rw [show fmat Ω u = legsMat (colegs (fmat Ω u)) from rfl, co_fmat, t]
  generalize k u = K, pol u = w; change _ = _; vring

lemma tilt_perp {u} (hu : dot (dir u) (dir u) = 1) (v : Angle) :
    dot (dir u) (tilt u v) = 0 := by
  have h : contract3 (dir u) (pol u) = 0 := (projected hu _).transverse
  calc
    _ = dot (contract3 (dir u) (pol u)) (dir v - dir u) := by
      unfold tilt; generalize pol u = w; vring
    _ = 0 := by rw [h]; vring

section

variable {n : X → V 3} {u v : X → Angle}
    (dn : DifferentiableAt ℝ n z) (du : DifferentiableAt ℝ u z)
    (hn : ∀ᶠ x in 𝓝 z, dot (n x) (n x) = 1)
    (hu : ∀ᶠ x in 𝓝 z, dot (dir (u x)) (dir (u x)) = 1)
    (un : dir (u z) = n z)
include dn du hn hu un

lemma aligned : Aligned n z (fun x => k (u x)) where
  defect := by
    let d x := n x - dir (u x)
    have dd : DifferentiableAt ℝ d z := by unfold d; poly_fam <;> assumption
    have dz : d z = 0 := sub_eq_zero.mpr un.symm
    have dt : DifferentiableAt ℝ (fun x => (u x).1 / 2) z := by poly_fam; exact du
    refine ((through_bil dot (by poly_fam) dd dd dz dz).smul dt).congr ?_
    filter_upwards [hn, hu] with x hx hy
    vring_mod [hx, hy]
  tail_eq := by
    dsimp only [k]; rw [un]; vring

variable (dv : DifferentiableAt ℝ v z) (vn : dir (v z) = n z)
include dv vn

lemma aligned_pull (Ω : ℝ) :
    Aligned n z (fun x => pull₁ (fmat Ω (u x)) (k (v x))) := by
  have a := aligned dn du hn hu un
  have tz : tilt (u z) (v z) = 0 := by
    funext i; rw [tilt, un, vn, sub_self]
    generalize pol _ i = w; vring
  constructor
  · have h : Through z (fun x => dot (n x - dir (u x)) (tilt (u x) (v x))) :=
      through_bil dot (by poly_fam) (by poly_fam <;> assumption)
        (by poly_fam <;> assumption) (sub_eq_zero.mpr un.symm) tz
    have d₁ : DifferentiableAt ℝ (fun x => contract4 (ell (u x)) (k (v x))) z := by
      poly_fam <;> assumption
    have d₂ : DifferentiableAt ℝ (fun x => Ω / 2 * (v x).1) z := by poly_fam; exact dv
    refine ((a.defect.smul d₁).sub (h.smul d₂)).congr ?_
    filter_upwards [hu] with x hx
    rw [pull_k Ω hx]
    have i := tilt_perp hx (v x)
    generalize contract4 (ell _) (k _) = c
    generalize k (u x) = K, tilt (u x) _ = w at *
    change _ = _
    vring_mod [i]
  · rw [pull_k Ω hu.self_of_nhds, tz, ← un]
    generalize contract4 (ell _) (k _) = c; vring

end

/-! ## The coframe term

When r = k∧a is an exact symbol solution, varying the
coframe from identity in direction F amounts to varying
the two inputs by −F* independently in turn. -/

lemma variation {p : V 4} {a : Frm LorAlg} (h : kin 1 p a = 0)
    (F : Mat 4 4) :
    kin F p a =
      -kin 1 (pull₁ F p) a - kin 1 p (pull₁ F a) := by
  let g (s t u : Mat 4 4) := kin s (pull₁ t p) (pull₁ u a)
  have diag (s) : g s s s = 0 := by
    unfold g
    rw [kin_pull, h, (plin% (pull₃ (E := HP) _)).map_zero]
  have l₁ (t u) : IsLinearMap ℝ (fun s => g s t u) := by unfold g; poly_fam
  have l₂ (s u) : IsLinearMap ℝ (fun t => g s t u) := by unfold g; poly_fam
  have l₃ (s t) : IsLinearMap ℝ (g s t) := by unfold g; poly_fam
  have plus := diag (1+F)
  have minus := diag (1-F)
  simp only [(l₁ _ _).map_add, (l₂ _ _).map_add, (l₃ _ _).map_add] at plus
  simp only [(l₁ _ _).map_sub, (l₂ _ _).map_sub, (l₃ _ _).map_sub] at minus
  have coeff : g F 1 1 = -g 1 F 1 - g 1 1 F := by
    linear_combination (norm := module) ((2:ℝ)⁻¹) • (plus - minus) - diag F
  simpa only [g, pull₁_one] using! coeff

lemma amp_kin {u} (hu : dot (dir u) (dir u) = 1) :
    kin 1 (k u) (amp u) = 0 := by
  have h := wave_kin 1 u.1 hu u.2.2.1
  rw [freq, pull₁_one] at h
  exact h

lemma amp_in {m : Mat 4 4} (hm : Adapt m) (u : Angle) :
    pull₁ m⁻¹ (waveA m u.1 u.2.1 u.2.2.1) = amp u := by
  rw [in_frame hm.det, amp_eq]; rfl

lemma f_in {m : Mat 4 4} (hm : Adapt m) (Ω : ℝ) (u : Angle) :
    pull₁ m⁻¹ (waveE m Ω u.1 u.2.1 u.2.2.1 u.2.2.2) = colegs (fmat Ω u) := by
  have L := plin% (pull₁ (E := V 4) m⁻¹)
  rw [waveE, L.map_add, L.map_smul, polForm, in_out hm.det, pull_long, int_freq hm.det, co_fmat]
  rfl

lemma read_kin (p : V 4) (a : Frm LorAlg) :
    readH (kin 1 p a) = maxSymb p a := (readH_hWedge _).trans (anti_wedgeK ..)

lemma coframe_eq {m : Mat 4 4} (hm : Adapt m) (Ω t : ℝ) (n : V 3)
    (u : Angle) {v} (hv : dot (dir v) (dir v) = 1) :
    coframeTerm m Ω t n u v =
      (m⁻¹ 0 0 * t)⁻¹ • (
        -select n (maxSymb (pull₁ (fmat Ω u) (k v)) (amp v))
        - select n (maxSymb (k v) (pull₁ (fmat Ω u) (amp v)))) := by
  dsimp only [coframeTerm]
  rw [GaugeCalc.left_EA hm, obstruction, readAt, ← hWedge_pull,
    f_in hm, pull₂_wedgeK_lor, amp_in hm, int_freq hm.det]
  change _ • select n (readH (kin (fmat Ω u) (k v) (amp v))) = _
  have L := plin% readH
  rw [variation (amp_kin hv), L.map_sub, L.map_neg, read_kin, read_kin,
    (select_lin n).map_sub, (select_lin n).map_neg]

/-! ## Bracket term

Both waves have spatial forms in frame. At alignment all their
brackets vanish. After one derivative the bracket two-form
must have no longitudinal slot, which suffices.
-/

lemma bracket_eq {m : Mat 4 4} (hm : Adapt m) (t : ℝ) (n : V 3) (u v : Angle) :
    bracketTerm m t n u v =
      (m⁻¹ 0 0 * t)⁻¹ • select n (anti (w11 LorAlg.br (amp u) (amp v))) := by
  dsimp only [bracketTerm]
  rw [GaugeCalc.left_EA hm, obstruction, readAt_hWedge hm.det, antiAt,
    ← w11_pull _ (by poly_fam), amp_in hm, amp_in hm]

def brackets (u v : Angle) : Sp3 (Sp3 LorAlg) :=
  fun i j => (tail (amp u) i).br (tail (amp v) j)

def slot (n : V 3) (r : Sp3 (Sp3 LorAlg)) : MaxA :=
  fun i => contract3 n (r i)

lemma br_align {u v} (hu : dot (dir u) (dir u) = 1) (hv : dir v = dir u) :
    brackets u v = 0 := by
  funext i j
  dsimp only [brackets, amp]
  rw [hv]
  exact LiftAPI.br_wave 1 _ _ hu _ _ _ _

lemma slot_eq {v} (hv : dot (dir v) (dir v) = 1) (n : V 3) (u : Angle) :
    slot (n - dir v) (brackets u v) =
      fun i => (tail (amp u) i).br (contract3 n (tail (amp v))) := by
  funext i
  calc
    _ = (tail (amp u) i).br (contract3 n (tail (amp v)) - contract3 (dir v) (tail (amp v))) := by
      unfold slot brackets
      generalize tail (amp u) i = y, tail (amp v) = b
      vring
    _ = _ := by rw [transverse hv, sub_zero]

lemma rot_br {u v} (hu : dot (dir u) (dir u) = 1) (hv : dot (dir v) (dir v) = 1)
    (n : V 3) :
    rotA n (anti (w11 LorAlg.br (amp u) (amp v))) =
      slot (n - dir v) (brackets u v) + slot (n - dir u) (brackets v u) := by
  rw [slot_eq hv, slot_eq hu]
  have tu := amp_zero u
  have tv := amp_zero v
  generalize amp u = a, amp v = b at *
  change _ = _
  vring_mod [tu,tv]

lemma slot_zero {n : X → V 3} {u v : X → Angle} (dn : DifferentiableAt ℝ n z)
    (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z)
    (hn : dot (n z) (n z) = 1)
    (hun : dir (u z) = n z) (hvn : dir (v z) = n z) :
    Through z (fun x => slot (n x - dir (v x)) (brackets (u x) (v x))) :=
  through_bil slot (by poly_fam) (by poly_fam <;> assumption)
    (by poly_fam <;> assumption) (sub_eq_zero.mpr hvn.symm)
    (br_align (by rw [hun]; exact hn) (hvn.trans hun.symm))

/-! ## Joint vanishing -/

lemma angular {m : Mat 4 4} (hm : Adapt m) (Ω : ℝ)
    {t : X → ℝ} {n : X → V 3} {u v : X → Angle}
    (dt : DifferentiableAt ℝ t z) (dn : DifferentiableAt ℝ n z)
    (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z)
    (ht : t z ≠ 0)
    (hn : ∀ᶠ x in 𝓝 z, dot (n x) (n x) = 1)
    (hu : ∀ᶠ x in 𝓝 z, dot (dir (u x)) (dir (u x)) = 1)
    (hv : ∀ᶠ x in 𝓝 z, dot (dir (v x)) (dir (v x)) = 1)
    (hun : dir (u z) = n z)
    (hvn : dir (v z) = n z) :
    Through z (fun x => coframeTerm m Ω (t x) (n x) (u x) (v x)) ∧
    Through z (fun x => bracketTerm m (t x) (n x) (u x) (v x)) := by
  have d : DifferentiableAt ℝ (fun x => (m⁻¹ 0 0 * t x)⁻¹) z := by
    poly_fam
    · exact dt
    · exact mul_ne_zero hm.dt.1.ne' ht
  constructor
  · have c₁ : ann (n z) (amp (v z)) = 0 := by
      rw [← hvn, ann, transverse hv.self_of_nhds, amp_zero, sub_zero]
    have c₂ : ann (n z) (pull₁ (fmat Ω (u z)) (amp (v z))) = 0 := by
      rw [← hun]; exact ann_fmat _ hu.self_of_nhds _
    have h₁ := max_zero (a := fun x => amp (v x)) dn (by poly_fam <;> assumption)
      (by poly_fam; exact dv) hn (aligned_pull dn du hn hu hun dv hvn Ω) c₁
    have h₂ := max_zero (a := fun x => pull₁ (fmat Ω (u x)) (amp (v x))) dn
      (by poly_fam; exact dv) (by poly_fam <;> assumption)
      hn (aligned dn dv hn hv hvn) c₂
    refine ((h₁.neg.sub h₂).smul d).congr ?_
    filter_upwards [hv] with x hx
    exact coframe_eq hm _ _ _ _ hx
  · have h := (slot_zero dn du dv hn.self_of_nhds hun hvn).add
      (slot_zero dn dv du hn.self_of_nhds hvn hun)
    refine ((h.test dn).smul d).congr ?_
    filter_upwards [hn, hu, hv] with x hx ux vx
    rw [bracket_eq hm, ← select_rot hx, rot_br ux vx]

end Angular

/-!
# Transport test

A derivation using divergence structure from [ADS] (as in DivAPI).
This gives the symmetric-part real WKB test needed from
screen transport.

Let J be the current of potential a, in a coframe with torsion-free
connection. We have identically

`δ J = −B(a,h),  h = hWedge e (δa)`.

On the wave polarization profile of the test,
J = (square/4) flux⊗K, where K is internal ray vector. Now
square has zero first derivative and K is parallel along the
ray by eikonal. Thus δ J = (square/4) div(flux) K.
On the other hand the internal time component of −B(a,h)
reads the TT test against left projection by the pairing identity.
-/

namespace Transport

/-! ## The divergence identity -/

variable {z : V 4}

def embed (e : Frm (V 4)) (γ a : Frm LorAlg) : Split :=
  (0, fun i => (0,e i,0,γ i), 0, a)

lemma leak {a : Frm LorAlg} (r : Res) (t : de r.F = 0) :
    currentLeak a (toDiv a r) = -w13 pairCurrent a r.H := by
  change -w13 _ _ (r.H - w12 packAct a (de r.F) + _ • w12 packAct a (de r.F)) = _
  rw [t, (plin% (w12 packAct a)).map_zero, smul_zero, add_zero, sub_zero]

section
variable (e : Frm (V 4)) (γ a : Frm LorAlg)

lemma fLow : de (embed e γ a).fLow = w11 LorAlg.act γ e := by
  change de (tSquare _ + map₂ (couple 0) (embed e γ a).m) = _
  generalize (embed e γ a).m = b
  vring

lemma h_embed (d : SplitD) :
    ((embed e γ a).res d 0).H = hWedge e (d.da + w11 LorAlg.br γ a) := by
  have r : (embed e γ a).rLow = w11 LorAlg.br γ a := by vring
  change hWedge e (d.da + (embed e γ a).rLow) - hTarget 0 0 = _
  rw [r, show hTarget 0 0 = 0 by vring, sub_zero]

lemma cons_embed (Y : Current) (dY : V 4) :
    consError 0 (embed e γ a).U Y 0 dY = dY + w13 LorAlg.act γ Y := by vring

end

lemma divergence {e : V 4 → Frm (V 4)} {a : V 4 → Frm LorAlg} {γ : Frm LorAlg}
    (he : DifferentiableAt ℝ e z) (ha : DifferentiableAt ℝ a z)
    (tor : d₁ (parts e z) + w11 LorAlg.act γ (e z) = 0) :
    let J := fun x => waveCurrent (e x) (a x)
    d₃ (parts J z) + w13 LorAlg.act γ (J z) =
      -w13 pairCurrent (a z) (hWedge (e z) (d₁ (parts a z) + w11 LorAlg.br γ (a z))) := by
  let u x := embed (e x) γ (a x)
  have hu : DifferentiableAt ℝ u z := by unfold u; poly_fam <;> assumption
  have dee : de (splitD u z).dU = d₁ (parts e z) :=
    ((HasD.linear hu alt₁ (plin% Split.U)).map1 (plin% TAlg.e)).val.symm
  have t : de ((u z).res (splitD u z) 0).F = 0 := by
    change de ((splitD u z).dU + (embed (e z) γ (a z)).fLow) = _
    rw [(plin% de).map_add, fLow, dee, tor]
  have h := DivAPI.d_current hu 0
  have b := plin% (fun x => w22 pairCurrent x (u z).ell)
  rw [show (u z).b = 0 from rfl, b.map_zero, add_zero, show (u z).I.Ω = 0 from rfl, zero_smul,
    add_zero, resDivAt, ← DivAPI.toDiv_res, leak _ t] at h
  change consError 0 (embed (e z) γ (a z)).U _ _ _ =
    -w13 _ _ (((embed (e z) γ (a z)).res _ _).H) at h
  rw [cons_embed, h_embed, splitD_da hu] at h
  exact h

/-! ## Geodesic identity -/

lemma orth_detect {m : Mat 4 4} (hm : m.det ≠ 0) {v : V 4}
    (h : (fun i => mdot v (colegs m i)) = 0) : v = 0 := by
  have i : pull₁ m (raiseSlot v) = 0 := by rw [← h]; vring
  have e := in_out hm (raiseSlot v)
  rw [i, (plin% (pull₁ (E := ℝ) _)).map_zero] at e
  change _ = _
  vring_mod [e]

lemma hessian {m : Mat 4 4} (hm : m.det ≠ 0)
    {ψ : Frm (V 4)} {k : V 4}
    (closed : w11 mdot ψ (colegs m) = 0)
    (null : (fun i => mdot (ψ i) k) = 0) :
    contract4 (push m⁻¹ k) ψ = 0 := by
  have sym (v : V 4) (i) : mdot (contract4 v ψ) (colegs m i) = mdot (ψ i) (push m v) := by
    have h (j) : mdot (ψ j) (colegs m i) = mdot (ψ i) (colegs m j) := by
      rw [← sub_eq_zero, ← get_w11, closed, (plin% (fun r : Two ℝ => Two.get r j i)).map_zero]
    calc
      _ = sum4 (fun j => v j * mdot (ψ j) (colegs m i)) := by vring
      _ = _ := by simp only [h]; vring
  apply orth_detect hm; funext i
  rw [sym, ← push_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm), push_one]
  exact congrFun null i

def DK (k : V 4) (dk : Frm (V 4)) (γ : Frm LorAlg) : Frm (V 4) :=
  dk + (fun i => (γ i).act k)

lemma parts_const (c : ℝ) : parts (fun _ => c) z = 0 := by
  funext i; simp [parts, pd]

lemma orthogonal {K : V 4 → V 4} (dK : DifferentiableAt ℝ K z)
    (hn : ∀ᶠ x in 𝓝 z, mdot (K x) (K x) = 0) (γ : Frm LorAlg) :
    (fun i => mdot (DK (K z) (parts K z) γ i) (K z)) = 0 := by
  have h := ((HasD.bilinear dK dK alt₀ (b := mdot) (by poly_fam)).congr
    (g := fun _ => 0) hn).val
  rw [alt₀_eq, alt₀_eq, alt₀_eq, parts_const] at h
  change _ = _
  vring_mod [h]

lemma geodesic {m : V 4 → Mat 4 4} {K : V 4 → V 4} {γ : Frm LorAlg}
    (dm : DifferentiableAt ℝ m z) (dK : DifferentiableAt ℝ K z)
    (hm : (m z).det ≠ 0) (hn : ∀ᶠ x in 𝓝 z, mdot (K x) (K x) = 0)
    (cl : d₁ (parts (fun x i => mdot (K x) (colegs (m x) i)) z) = 0)
    (tor : d₁ (parts (fun x => colegs (m x)) z) + w11 LorAlg.act γ (colegs (m z)) = 0) :
    contract4 (push (m z)⁻¹ (K z)) (DK (K z) (parts K z) γ) = 0 := by
  refine hessian hm ?_ (orthogonal dK hn γ)
  have he : HasD alt₁ (fun x => colegs (m x)) z (-w11 LorAlg.act γ (colegs (m z))) :=
    ⟨by poly_fam; exact dm, eq_neg_iff_add_eq_zero.mpr tor⟩
  have h := ((HasD.parts₀ dK).wedge01 he (b := mdot) (by poly_fam)).val
  rw [alt₁_eq, cl] at h
  rw [h]
  generalize parts K z = d, K z = v, colegs (m z) = e
  change _ = _
  vring

/-! ## Stationary square norm of TT projection -/

def square (n : V 3) (v : Pol) := dotPol (tt n v) (tt n v)

lemma square_eq {n} (hn : dot n n = 1) (v : Pol) :
    square n v = dotPol v v - dotPol (tt n v - v) (tt n v - v) := by
  have h : dotPol (tt n v) (tt n v) = dotPol v (tt n v) := by
    rw [LiftAPI.dotPol_tt, idem hn]
  rw [square]; generalize tt n v = w at *
  change _ = _
  vring_mod [h]

lemma stationary {n : V 4 → V 3} (dn : DifferentiableAt ℝ n z)
    (hn : ∀ᶠ x in 𝓝 z, dot (n x) (n x) = 1)
    {v : Pol} (hv : tt (n z) v = v) :
    HasD alt₀ (fun x => square (n x) v) z 0 := by
  let g (x) := tt (n x) v - v
  have dg : DifferentiableAt ℝ g z := by unfold g; poly_fam; exact dn
  have gz : g z = 0 := sub_eq_zero.mpr hv
  have hs := (show HasD alt₀ (fun _ => dotPol v v) z 0 from
    ⟨differentiableAt_const _, parts_const _⟩).sub
    (HasD.bilinear dg dg alt₀ (b := dotPol) (by poly_fam))
  refine (hs.val_eq (dg := 0) ?_).congr ?_
  · rw [gz, alt₀_eq, alt₀_eq]; generalize parts g z = b; vring
  · filter_upwards [hn] with x hx
    exact (square_eq hx v).symm

/-! ## Comparing the two formulas for divergence -/

lemma beam {s : V 4 → ℝ} {K flux : V 4 → V 4} {J : V 4 → Current} {γ : Frm LorAlg}
    (ds : HasD alt₀ s z 0) (dK : DifferentiableAt ℝ K z)
    (df : DifferentiableAt ℝ flux z)
    (beam_eq : J =ᶠ[𝓝 z] fun x => s x • long4 (flux x) (K x))
    (geo : contract4 (flux z) (DK (K z) (parts K z) γ) = 0) :
    d₃ (parts J z) + w13 LorAlg.act γ (J z) = s z • d₃ (parts flux z) • K z := by
  have hf : HasD alt₃ flux z (d₃ (parts flux z)) := ⟨df, rfl⟩
  have prod : HasD alt₃ (fun x => long4 (flux x) (K x)) z
      (contract4 (flux z) (parts K z) + d₃ (parts flux z) • K z) :=
    (HasD.parts₀ dK).wedge03 hf (b := fun y r => r • y) (by poly_fam)
  have h := ((ds.wedge03 prod (b := (· • ·)) (by poly_fam)).congr beam_eq.symm).val
  rw [← alt₃_eq, h, (plin% (fun r => w13 (· • ·) r (long4 (flux z) (K z)))).map_zero, zero_add,
    beam_eq.eq_of_nhds, (plin% (w13 LorAlg.act γ)).map_smul, ← smul_add]
  congr 1
  rw [add_right_comm]
  have g : contract4 (flux z) (parts K z) + w13 LorAlg.act γ (long4 (flux z) (K z)) = 0 := by
    rw [← geo]
    vring
  rw [g, zero_add]

lemma freq_leg (M : Mat 4 4) (t : ℝ) (n : V 3) :
    freq M t n = fun i => mdot (rayInt t n) (colegs M i) := by vring

lemma null_ray {n} (hn : dot n n = 1) (t : ℝ) :
    mdot (rayInt t n) (rayInt t n) = 0 := by vring_mod [hn]

lemma long_scale (c : ℝ) (v w : V 4) :
    c • long4 v w = long4 (c • v) w := by vring

lemma compare {c d t test size div : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (ht : t ≠ 0)
    (e : -(-(d*t/2) * test) = (4⁻¹ * size) * (div * (t * -1))) :
    (c*t)⁻¹ * test = size * (div / (2 * (d * -(c*t)))) := by
  field_simp
  apply mul_left_cancel₀ ht
  linear_combination 4*e

end Transport

open Transport in
public theorem provideInteraction : InteractionAPI where
  angular hm Ω _ _ _ _ _ _ _ _ dt dn du dv ht hn hu hv hun hvn :=
    Angular.angular hm Ω dt dn du dv ht hn hu hv hun hvn
  transport {m t n z} dm dt dn hm ht hn hk {γ} htor {v} hv := by
    intro a h flux
    let K (x) := rayInt (t x) (n x)
    let e (x) := colegs (m x)
    let J x := waveCurrent (e x) (a x)
    let s x := (4:ℝ)⁻¹ • square (n x) v
    have da : DifferentiableAt ℝ a z := by unfold a; poly_fam <;> assumption
    have de : DifferentiableAt ℝ e z := by unfold e; poly_fam; exact dm
    have dK : DifferentiableAt ℝ K z := by unfold K; poly_fam <;> assumption
    have df : DifferentiableAt ℝ flux z := by
      unfold flux; poly_fam <;> first | exact hm.det | assumption
    have ds : HasD alt₀ s z 0 :=
      ((stationary dn hn hv).smul _).val_eq (smul_zero _)
    have geo : contract4 (flux z) (DK (K z) (parts K z) γ) = 0 := by
      simp only [freq_leg] at hk
      change contract4 (_ • push (m z)⁻¹ (K z)) _ = 0
      have nll := hn.mono fun x hx => null_ray hx (t x)
      rw [(plin% (fun p => contract4 p (DK (K z) (parts K z) γ))).map_smul,
        geodesic dm dK hm.det nll hk htor, smul_zero]
    -- Evaluate the divergence in both ways and read the internal time slot.
    have be : J =ᶠ[𝓝 z] fun x => s x • long4 (flux x) (K x) := by
      have cont : ContinuousAt (fun x => (m x).det) z := by
        poly_fam; exact dm.continuousAt
      filter_upwards [hn, cont.eventually_ne hm.det] with x hx mx
      dsimp only [J,e,a]
      rw [LiftAPI.current_wave mx _ hx, long_scale, div_eq_inv_mul]
      rfl
    have sz : s z = (4:ℝ)⁻¹ * dotPol v v := by
      unfold s; rw [square, hv, smul_eq_mul]
    have eqn := congrFun ((divergence de da htor).symm.trans (beam ds dK df be geo)) 0
    change -(w13 pairCurrent (waveA _ _ _ v) h 0) = _ at eqn
    rw [KineticAPI.pair_wave hm.det _ hn.self_of_nhds, sz] at eqn
    have fz : flux z 0 = (m z).det * -((m z)⁻¹ 0 0 * t z) := by
      rw [← GaugeCalc.ray_time hm _ (n z)]
      rfl
    rw [GaugeCalc.left_EA hm, (plin% (dotPol v)).map_smul, fz]
    exact Transport.compare hm.dt.1.ne' hm.det ht eqn

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CEFE.Wave.provideFeedback SmoothBranching.CEFE.Wave.provideInteraction
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave
