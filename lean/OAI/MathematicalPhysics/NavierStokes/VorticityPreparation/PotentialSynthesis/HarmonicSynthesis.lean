module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Statement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Target
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Dispatch
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Divergence
import all OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Statement


open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.PotentialSynthesis

open Analysis.AsymptoticField Set
open scoped ContDiff

/-! ## Extraction of quantitative synthesis: inputs and scenes -/

open Metric
open scoped FastVector

namespace Extract

/-- Input parameters plus p (accuracy exponent) and K (loss budget,
to be chosen large enough depending on p). -/
structure Params where
  r : ℝ
  W : ℝ
  N : ℝ
  H : ℝ
  p : ℕ
  K : ℝ
  hr : 1 ≤ r
  rW : r ≤ W
  rN : r ≤ N
  WH : W ≤ H
  NH : N ≤ H
  hK : 2 ≤ K
  pK : p ≤ K
  cover : max K H ≤ K ^ p

namespace Params

variable (d : Params)

def Wins (C : ℕ) : Prop :=
  ∃ D : Device, D.Good C d.r d.W d.N d.H ∧ D.L = d.K ^ C ∧ D.ε = (d.K ^ d.p)⁻¹

theorem hN : 1 ≤ d.N := d.hr.trans d.rN
theorem hW : 1 ≤ d.W := d.hr.trans d.rW
theorem hH : 1 ≤ d.H := d.hW.trans d.WH
theorem hK' : 1 ≤ d.K := one_le_two.trans d.hK
theorem Kpos : 0 < d.K := one_pos.trans_le d.hK'

/-- Overall padded rate. -/
def P : ℝ := max d.K d.H

theorem KP : d.K ≤ d.P := le_max_left ..
theorem HP : d.H ≤ d.P := le_max_right ..
theorem P2 : 2 ≤ d.P := d.hK.trans d.KP
theorem P1 : 1 ≤ d.P := one_le_two.trans d.P2
theorem Ppos : 0 < d.P := d.Kpos.trans_le d.KP

/-- Exposure tolerance. -/
def δ : ℝ := (((d.P ^ 9) ^ 16) * d.P)⁻¹

theorem δ_pos : 0 < d.δ :=
  inv_pos.mpr (mul_pos (pow_pos (pow_pos d.Ppos _) _) d.Ppos)

open Classical in
/-- Feed the engine all possible inputs in parallel. -/
def target (F : Motion) : Motion := if Device.Input d.r d.N F then F else Motion.refl

theorem target_eq {F : Motion} (h : Device.Input d.r d.N F) : d.target F = F :=
  ite_eq_left h

theorem input (F : Motion) : Device.Input d.r d.N (d.target F) := by
  unfold target
  split
  · assumption
  · exact ⟨Motion.refl_isMove, Motion.supportedIn_refl, Motion.refl_bound.mono d.hN⟩

def near (n : ℕ) (j : Fin n → Motion) (a : Fin n → ℝ) (z : ℝ) : Prop :=
  ∀ t x, ‖∑ k, a k • (d.target (j k)).velocity t x‖ ≤ z

theorem nonneg {n j a z} (h : d.near n j a z) : 0 ≤ z :=
  (norm_nonneg _).trans (h 0 0)

end Params

/-- Inputs with diverging accuracy requests. -/
structure Series where
  d : RepresentativeSequence Params
  huge : ∀ n, Ev i, n ≤ (d i).p

namespace Series

variable (s : Series)

def levels : Levels where
  K := ⟨fun i => (s.d i).K, fun i => (s.d i).hK⟩
  N := ⟨fun i => max (s.d i).K (s.d i).N,
    fun i => le_max_of_le_left (s.d i).hK⟩
  M := ⟨fun i => max (s.d i).K (max (s.d i).N (s.d i).W),
    fun i => le_max_of_le_left (s.d i).hK⟩
  H := ⟨fun i => (s.d i).P, fun i => (s.d i).P2⟩
  p i := (s.d i).p
  huge := s.huge
  order i :=
    ⟨le_max_left .., max_le_max le_rfl (le_max_left ..),
      max_le_max le_rfl (max_le (s.d i).NH (s.d i).WH), (s.d i).cover⟩

def scene : Scene where
  l := s.levels
  J _ := Motion
  populated _ := ⟨Motion.refl⟩
  support i := closedBall 0 (6 * (s.d i).W)
  allowed i := BasicOn (ball 0 (s.d i).W)
  rel i := Scene.twistRel (s.d i).r (s.d i).W
  near i := (s.d i).near
  compact _ := isCompact_closedBall ..
  zero _ := zero_mem_BasicOn _
  smul _ a _ := smul_mem_BasicOn a
  refl _ x := ⟨rfl, fun _ _ => (twist_angle_zero x).symm⟩
  trans {i a b x y z} h g := ⟨g.1.trans h.1, fun lo hi => by
    rw [g.2 (lo.trans h.1.ge) (h.1.le.trans hi), h.2 lo hi, twist_twist, add_comm b a]⟩
  nonneg {i} := (s.d i).nonneg

theorem isBall : s.scene.Ball (fun i => (s.d i).r) (fun i => (s.d i).W) where
  bounds := holds_of_all fun i => ⟨(s.d i).hr, (s.d i).rW,
    le_max_of_le_right (s.d i).rN, le_max_of_le_right (le_max_right ..)⟩
  support := rfl
  allowed := rfl
  rel := rfl

def target : s.scene.Paths := fun i => (s.d i).target

def δ : RepresentativeSequence ℝ := fun i => (s.d i).δ

theorem tol : s.scene.Tolerance s.δ where
  pos := holds_of_all fun i => (s.d i).δ_pos
  cheap :=
    let P := s.scene.l.H
    (((P.cheap_pow 9).pow 16).mul P.cheap).congr (holds_of_all fun _ => inv_inv _)

def CanPlay : Prop :=
  s.scene.Play (fun i j => s.target i j 1) (s.scene.sync s.target s.δ)

theorem bound (i : ℕ) (j) : (s.target i j).Bound (s.scene.l.N i) :=
  ((s.d i).input j).bound.mono (le_max_right ..)

theorem light (F : s.scene.Paths)
    (h : ∀ i j, (F i j).Bound (s.scene.l.N i)) (t : RepresentativeSequence ℝ) :
    s.scene.Light (fun i j => F i j (t i)) := by
  have joint (j : s.scene.Keys) (x : RepresentativeSequence R3) :
      JGood s.scene.l.N (fun i => (F i (j i)).disp) (fun i => (t i, x i)) :=
    JGood.of_jb s.scene.l.N.cheap (holds_of_all s.scene.l.N.pos)
      (holds_of_all fun i k => (h i _).jetNorm k _)
  exact fun j x => ((joint j x).comp_reg
    ((JReg.const t).prodMk .id)).weaken s.scene.l.N_weight

theorem velocity_joint (t : RepresentativeSequence ℝ)
    (j : s.scene.Keys) (x : RepresentativeSequence R3) :
    JGood s.scene.l.N (fun i => Function.uncurry (s.target i (j i)).velocity)
      (fun i => (t i, x i)) :=
  JGood.of_jb ((Cheap.const (8 : ℝ)).mul (s.scene.l.N.cheap_pow 3))
    ((s.scene.l.N.pow_pos 3).mono fun _ h => mul_pos (by norm_num) h)
    (holds_of_all fun i k => (s.bound i _).velBound k _)

theorem target_ok
    (reach : ∀ t : RepresentativeSequence ℝ, s.scene.Reach
      (fun i j => (s.target i j).velocity (t i))) :
    s.scene.Target s.target where
  init := holds_of_all fun i j => ((s.d i).input j).move.start _ le_rfl
  base t := ⟨s.light _ s.bound t, _, s.light _ (fun i j => (s.bound i j).symm) t,
    holds_of_all fun _ _ => Motion.left_inv _ _⟩
  jet j t x := (s.velocity_joint t j x).weaken s.scene.l.N_weight
  reach := reach

end Series

/-- Combine the two threshold functions (generation via Fourier; splitting).
Apply generation to the reachability engine, so the target velocities at each time
are reachable; this allows us to play the final job. -/
theorem canPlay :
    ∃ B : ℕ → ℝ, ∀ s : Series, (Ev i, B (s.d i).p ≤ (s.d i).K) → s.CanPlay := by
  obtain ⟨B₁, h₁⟩ := ball_reached
  obtain ⟨B₂, h₂⟩ := Scene.threshold
  refine ⟨fun p => max (B₁ p) (B₂ p), fun s h => ?_⟩
  have late := h₂ s.scene (h.mono fun _ hi => (max_le_iff.mp hi).2)
  refine late.play (s.target_ok fun t =>
    h₁ (h.mono fun _ hi => (max_le_iff.mp hi).1) s.isBall late.engine _ ?_ ?_ ?_ ?_) s.tol
  · exact holds_of_all fun i j => (s.target i j).coordDivergence_velocity (t i)
  · exact holds_of_all fun i j _ hx =>
      ((s.d i).input j).supp.velocity _ (fun hx' => hx (ball_subset_closedBall hx'))
  · exact fun j x => (s.velocity_joint t j x).comp_reg ((JReg.const t).prodMk .id)
  · refine ⟨0, holds_of_all fun i _ _ _ _ hnear _ x => ?_⟩
    rw [pow_zero, one_mul]
    exact hnear (t i) x

/-! ## Convert a performance to a device -/

namespace Params

variable (d : Params)

theorem unpad {m M : ℕ} (hm : m ≤ M) {x : ℝ} (hx : 1 ≤ x) :
    max d.K x ^ m ≤ d.K ^ M * x ^ M := by
  have hk := d.hK'
  rw [← mul_pow]
  have h : max d.K x ≤ d.K * x :=
    max_le (le_mul_of_one_le_right d.Kpos.le hx)
      (le_mul_of_one_le_left (zero_le_one.trans hx) hk)
  exact (pow_le_pow_right₀ (le_max_of_le_right hx) hm).trans
    (pow_le_pow_left₀ (le_max_of_le_left d.Kpos.le) h _)

theorem prec_cost {c} (hc : c ≤ d.p) :
    d.P ^ c / d.P ^ (2 * d.p) ≤ (d.K ^ d.p)⁻¹ := by
  rw [← one_div,
    div_le_div_iff₀ (pow_pos d.Ppos _) (pow_pos d.Kpos _),
    two_mul, pow_add, one_mul]
  exact mul_le_mul (pow_le_pow_right₀ d.P1 hc)
    (pow_le_pow_left₀ d.Kpos.le d.KP _) (pow_nonneg d.Kpos.le _) (pow_nonneg d.Ppos.le _)

theorem δ_le : d.δ ≤ d.P⁻¹ :=
  inv_anti₀ d.Ppos
    (le_mul_of_one_le_left d.Ppos.le (one_le_pow₀ (one_le_pow₀ d.P1)))

theorem invP : d.P⁻¹ ≤ d.H⁻¹ :=
  inv_anti₀ (one_pos.trans_le d.hH) d.HP

variable {d} {k : ℝ} {g x y z : R3}

theorem radial (hy : dist y z ≤ d.δ) (h : Scene.twistRel d.r d.W k y g) :
    |‖g‖ - ‖z‖| ≤ d.H⁻¹ := by
  rw [h.1]
  exact (abs_norm_sub_norm_le ..).trans ((by rwa [← dist_eq_norm] : ‖y - z‖ ≤ d.δ).trans
    (d.δ_le.trans d.invP))

theorem twist_error (hk : |k| ≤ d.K ^ 9)
    (lo : 2 * d.r ≤ ‖x‖) (hi : ‖x‖ ≤ d.W) (hy : dist y x ≤ d.δ)
    (h : Scene.twistRel d.r d.W k y g) :
    dist g (twist k x) ≤ d.H⁻¹ := by
  have e : |‖y‖ - ‖x‖| ≤ 2⁻¹ := by
    rw [dist_eq_norm] at hy
    exact (abs_norm_sub_norm_le ..).trans (hy.trans (d.δ_le.trans
      (inv_anti₀ (by norm_num) d.P2)))
  have hi' : ‖y‖ ≤ 2 * d.W := by linarith only [(abs_le.mp e).2, d.hW, hi]
  rw [h.2 (by linarith only [(abs_le.mp e).1, d.hr, lo]) hi']
  have hP := d.Ppos
  have hh : 2 * d.P ≤ d.P ^ 9 := calc
    _ ≤ d.P ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right d.P2 hP.le
    _ ≤ d.P ^ 9 := pow_le_pow_right₀ d.P1 (by decide)
  have hh' : d.P ≤ d.P ^ 9 := by linarith only [hh, hP]
  have hW := d.WH.trans d.HP
  refine (dist_twist_le (d.P2.trans hh')
    (hk.trans (pow_le_pow_left₀ d.Kpos.le d.KP _))
    (by linarith only [hi', hh, hW]) (hi.trans (hW.trans hh'))).trans
    ((mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_)
  rw [δ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact d.invP

end Params

private theorem clip {F G : Motion} (f : F.IsMove) (g : G.IsMove) (t : ℝ) :
    ∃ u ∈ Icc (0 : ℝ) 1, F t = F u ∧ G t = G u := by
  rcases le_total 0 t with h | h
  · rcases le_total t 1 with h' | h'
    · exact ⟨t, ⟨h, h'⟩, rfl, rfl⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, f.stop _ h', g.stop _ h'⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (f.start _ h).trans (f.start _ le_rfl).symm,
      (g.start _ h).trans (g.start _ le_rfl).symm⟩

namespace Series

variable (s : Series) {i c : ℕ} {G : Motion → Motion}

def Performs (i c : ℕ) (G : Motion → Motion) : Prop :=
  s.scene.Performance i c (fun _ => id) (fun j => s.target i j 1)
    (s.scene.sync s.target s.δ i) G

theorem exposure (h : s.Performs i c G) (hc : c ≤ (s.d i).p)
    {F} (f : Device.Input (s.d i).r (s.d i).N F) (t : ℝ) :
    ∃ k : ℝ, |k| ≤ (s.d i).K ^ 9 ∧ ∀ x,
      ∃ y, dist y (F t x) ≤ (s.d i).δ ∧
        Scene.twistRel (s.d i).r (s.d i).W k y (G F t x) := by
  obtain ⟨u, hu, e, e'⟩ := clip f.move (h.move F) t
  obtain ⟨n, hn, k, hk, hkg⟩ := h.exposure F u hu
  have hn' := (Nat.cast_le (α := ℝ)).mpr (hn.trans hc)
  have etarget : s.target i F = F := (s.d i).target_eq f
  rw [e, e']
  rw [etarget] at hkg
  exact ⟨k, hk.trans (by
    rw [show 9 = 8 + 1 from rfl, pow_succ' _ 8]
    exact mul_le_mul_of_nonneg_right (hn'.trans (s.d i).pK)
      (pow_nonneg (s.d i).Kpos.le _)), hkg⟩

theorem spatial (h : s.Performs i c G) (F : Motion)
    {A X : ℝ} {S : Set R3} (hw : ∀ x ∈ S, s.scene.l.mass i x ≤ X) (hx : X ^ c ≤ A) :
    SpatialBound (G F) S A := by
  have hp x := one_pos.trans_le (s.scene.l.mass_one i x)
  have hle x h' := (pow_le_pow_left₀ (hp x).le (hw x h') _).trans hx
  exact ⟨fun t k x h' =>
    ((h.fine F).fwd t x).2.mono (pow_pos (hp x) _) (hle x h') k, fun t k x h' =>
    ((h.fine F).bwd t x).2.mono (pow_pos (hp x) _) (hle x h') k⟩

theorem wins (h : s.Performs i c G)
    (hc : c ≤ (s.d i).p) {C} (hC : c ≤ C) (hC' : 9 ≤ C) :
    (s.d i).Wins C := by
  let d := s.d i
  obtain ⟨w, hw⟩ := h.scored
  have cost := d.unpad hC d.hH
  have hsupp : s.scene.support i ⊆ ball 0 (8 * d.W) :=
    closedBall_subset_ball (show 6 * d.W < 8 * d.W by linarith [d.hW])
  refine ⟨⟨d.K ^ C, (d.K ^ d.p)⁻¹, G, w⟩,
    ⟨one_le_pow₀ d.hK', inv_nonneg.mpr (pow_nonneg d.Kpos.le _), ?_, ?_⟩, rfl, rfl⟩
  · intro F f
    refine ⟨h.move F, (h.support F).mono hsupp, (h.fine F).bound.mono cost,
      ((hw.score F).mono (pow_pos (s.scene.l.H.pos i) _) cost (d.prec_cost hc)).subset
        hsupp (fun _ x => x),
      funext fun x => (h.endpoint F x).trans (congrArg (fun F : Motion => F 1 x) (d.target_eq f)),
      ?_, ?_, ?_, ?_⟩
    · intro t x
      obtain ⟨_, _, hg⟩ := s.exposure h hc f t
      obtain ⟨y, hy, hy'⟩ := hg x
      exact Params.radial hy hy'
    · intro X hX
      refine s.spatial h F ?_ (d.unpad hC (d.hN.trans hX))
      intro x hx
      rw [mem_closedBall, dist_zero_right] at hx
      exact min_le_of_right_le (max_le (max_le_max_left _ hX) (le_max_of_le_right hx))
    · exact s.spatial h F (fun _ _ => min_le_left ..) (d.unpad hC (le_max_of_le_left d.hN))
    · intro t
      obtain ⟨k, hk, hg⟩ := s.exposure h hc f t
      refine ⟨k, hk.trans (pow_le_pow_right₀ d.hK' hC'), fun x lo hi => ?_⟩
      obtain ⟨y, hy, hy'⟩ := hg x
      have hx : x ∉ ball 0 d.r := by
        rw [mem_ball, dist_zero_right, not_lt]
        change 2 * d.r ≤ _ at lo
        linarith only [lo, d.hr]
      rw [f.supp t x hx] at hy
      exact Params.twist_error hk lo hi hy hy'
  · intro n j a f ha z hz t x
    have hnear : s.scene.near i n j a z := by
      change d.near ..
      unfold Params.near
      simpa only [d.target_eq (f _)] using hz
    exact (hw.lip hnear ha t x).trans (mul_le_mul_of_nonneg_right cost (s.scene.nonneg hnear))

end Series

/-- Ordinary, finite form. Universal cost exponent; p is then allowed
arbitrarily large (provided K is sufficiently late depending on p). -/
theorem finite_budget :
    ∃ C : ℕ, 0 < C ∧ ∃ B : ℕ → ℝ,
      ∀ d : Params, C ≤ d.p → B d.p ≤ d.K → d.Wins C := by
  obtain ⟨B, hb⟩ := canPlay
  by_contra! h
  have bad (i : ℕ) := h (i + 9) (by omega) B
  choose d hp hk hf using bad
  have huge (n : ℕ) : Ev i, n ≤ i := Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop _)
  let s : Series := ⟨d, fun n => (huge n).mono fun i hi =>
    hi.trans ((Nat.le_add_right _ 9).trans (hp i))⟩
  obtain ⟨c, hc⟩ := hb s (holds_of_all hk)
  apply of_holds_const
  filter_upwards [hc, s.huge c, huge c] with i ⟨G, hG⟩ hp' hi
  exact hf i (s.wins hG hp' (by omega) (by omega))

/-! ## Synthesis: rapid accuracy and subpower loss -/

variable [Scale] {C : ℕ} {r W N H : RepresentativeSequence ℝ}

theorem approx (hc : 0 < C) {B : ℕ → ℝ}
    (h : ∀ d : Params, C ≤ d.p → B d.p ≤ d.K → d.Wins C)
    (hb : Ev i, 1 ≤ r i ∧ r i ≤ W i ∧ r i ≤ N i ∧ W i ≤ H i ∧ N i ≤ H i)
    (hg : PolyGrowth H) (m : ℕ) :
    Ev i, ∃ D : Device,
      ‖D.L‖ ≤ scalePower (1 / (m + 1 : ℝ)) i ∧ ‖D.ε‖ ≤ scalePower (-m : ℝ) i ∧
        D.Good C (r i) (W i) (N i) (H i) := by
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp hg
  let b := (1 / (m + 1 : ℝ)) / C
  have bpos : 0 < b := by unfold b; positivity
  let q := max b (max (m : ℝ) a)
  obtain ⟨p, hp, hp'⟩ : ∃ p : ℕ, C ≤ p ∧ q ≤ b * p := by
    obtain ⟨p, hp⟩ := exists_nat_gt (max (C : ℝ) (q / b))
    exact ⟨p, Nat.cast_le.mp (max_le_iff.mp hp.le).1,
      (div_le_iff₀' bpos).mp (max_le_iff.mp hp.le).2⟩
  obtain ⟨hb', hm', ha'⟩ : b ≤ b * p ∧ (m : ℝ) ≤ b * p ∧ a ≤ b * p := by
    simpa only [q, max_le_iff] using hp'
  filter_upwards [hb, ha, holds_le_scalePower bpos 2,
    holds_le_scalePower bpos p, holds_le_scalePower bpos (B p)]
    with i ⟨hr, hrW, hrN, hWH, hNH⟩ hH hK hpK hBp
  have lift (n : ℕ) : scalePower b i ^ n = scalePower (b * n) i := by
    rw [scalePower_mul_natCast, Pi.pow_apply]
  have cover : max (scalePower b i) (H i) ≤ scalePower b i ^ p := by
    rw [lift]
    exact max_le (scalePower_mono hb' _) ((le_abs_self _).trans (hH.trans (scalePower_mono ha' _)))
  let d : Params := ⟨_, _, _, _, p, _, hr, hrW, hrN, hWH, hNH, hK, hpK, cover⟩
  obtain ⟨D, good, loss, err⟩ := h d hp hBp
  refine ⟨D, ?_, ?_, good⟩
  · rw [Real.norm_of_nonneg (zero_le_one.trans good.one_le), loss]
    have eq : b * C = 1 / (m + 1 : ℝ) := div_mul_cancel₀ _ (by positivity)
    exact ((lift C).trans (congrArg (fun z => scalePower z i) eq)).le
  · rw [Real.norm_of_nonneg good.nonneg, err, scalePower_neg, Pi.inv_apply]
    exact inv_anti₀ (scalePower_pos ..) ((scalePower_mono hm' _).trans (lift p).ge)

end Extract

/-- Quantitative harmonic synthesis. See `Statement.lean` for the specification. -/
public theorem synthesis : Synthesis synthExp := by
  apply Nat.sInf_mem (s := {n : ℕ | Synthesis (n + 1)})
  obtain ⟨C, hc, B, h⟩ := Extract.finite_budget
  use C - 1
  simp only [mem_ofPred_eq, Nat.sub_add_cancel hc]
  intro _ r W N H hb hg
  let p (m i : ℕ) (D : Device) :=
    ‖D.L‖ ≤ scalePower (1 / (m + 1 : ℝ)) i ∧ ‖D.ε‖ ≤ scalePower (-m : ℝ) i ∧
      D.Good C (r i) (W i) (N i) (H i)
  have hm : Antitone p := by
    intro m n hmn i D hd
    have hmn' := (Nat.cast_le (α := ℝ)).mpr hmn
    exact ⟨hd.1.trans (scalePower_mono (one_div_le_one_div_of_le (by positivity)
      (by gcongr)) _), hd.2.1.trans (scalePower_mono (neg_le_neg hmn') _), hd.2.2⟩
  have : Nonempty Device := ⟨⟨1, 0, id, 0⟩⟩
  obtain ⟨D, hd⟩ := saturation_decreasing p hm (Extract.approx hc h hb hg)
  refine ⟨D, ?_, rapid_iff_le_scalePower.mpr ?_, (hd 0).mono fun _ hi => hi.2.2⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [hd m] with i hi
    rw [Pi.one_apply, abs_one, mul_one]
    exact hi.1.trans (scalePower_mono hm.le _)
  · intro a
    obtain ⟨m, hm⟩ := exists_nat_gt (-a)
    exact (hd m).mono fun _ hi => hi.2.1.trans (scalePower_mono (by linarith) _)

end VorticityPreparation.PotentialSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
