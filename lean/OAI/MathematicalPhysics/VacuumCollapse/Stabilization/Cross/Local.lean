module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Regularity of scattering away from the pair poles

The continuity proofs for `binary` and `output` are variants of `Cc.Symbol`'s
pole-limit lemmas: here we don't approach a pole, but let the table and
characteristic symbol vary smoothly with the local field.
-/

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.SmoothAt SmoothBranching.Ultra.Grow
open Stabilization.Branching

open SmoothBranching.Cc SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced Stabilization.Branching.Stab.Laser Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "H" => Ten ℂ

theorem topTable_cd {u : G} (hu : Good u) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun u => topTable Reduced.form u n) u :=
  (taylor_cd _ (Cc.flat u) (form_smoothAt hu) n).comp (f := Cc.flat) u (by
    unfold Cc.flat; smooth_at)

section
open SmoothBranching.Extensions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {ζ η : E → X} {a b : E → H}

private theorem dot_cd (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => a y ⬝ᵥ b y) x :=
  ContDiffAt.sum fun i _ => (contDiffAt_pi.mp ha i).mul (contDiffAt_pi.mp hb i)

private theorem fourier_cd (hζ : ContDiffAt ℝ ∞ ζ x) (ha : ContDiffAt ℝ ∞ a x) (i) :
    ContDiffAt ℝ ∞ (fun y => fourier (ζ y) (a y) i) x := by
  refine ContDiffAt.mul ?_ (contDiffAt_pi.mp ha _)
  have hc (j) : ContDiffAt ℝ ∞ (fun y => (ζ y j : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.mp hζ j)
  cases i.1 with
  | val => exact contDiffAt_const
  | d j => exact contDiffAt_const.mul (hc j)
  | dd j k => exact (hc j).neg.mul (hc k)

variable {u : E → G} (hu : ContDiffAt ℝ ∞ u x) (hg : Good (u x))
include hu hg

private theorem table_tick_cd (n : ℕ) (i) (j) :
    ContDiffAt ℝ ∞ (fun y => tick (topTable Reduced.form (u y)) n i j) x := by
  simp only [tick]
  split
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x <|
      contDiffAt_pi.mp (contDiffAt_pi.mp ((topTable_cd hg n).comp x hu) i) j
  · exact contDiffAt_const

private theorem halfBin_cd (hζ : ContDiffAt ℝ ∞ ζ x) (hη : ContDiffAt ℝ ∞ η x)
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y =>
      halfBin (topTable Reduced.form (u y)) (ζ y) (η y) (a y) (b y)) x := by
  simp only [halfBin, LinearMap.mk₂_apply]
  refine contDiffAt_pi.mpr fun j => ContDiffAt.sum fun i _ => ?_
  exact (table_tick_cd hu hg 2 i j).mul ((fourier_cd hζ ha (i 0)).mul (fourier_cd hη hb (i 1)))

theorem Bsource_cd (hζ : ContDiffAt ℝ ∞ ζ x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => Bsource (u y) (ζ y) (a y) (b y)) x := by
  refine contDiffAt_pi.mpr fun j => dot_cd hb ?_
  have hj : ContDiffAt ℝ ∞ (fun _ => (Pi.single j 1 : H)) x := contDiffAt_const
  apply ContDiffAt.congr_of_eventuallyEq
    ((halfBin_cd hu hg hζ hζ.neg ha hj).add (halfBin_cd hu hg hζ.neg hζ hj ha))
  exact Eventually.of_forall fun _ => binary_def ..

theorem bil_psym_cd (hζ : ContDiffAt ℝ ∞ ζ x) (hη : ContDiffAt ℝ ∞ η x) :
    ContDiffAt ℝ ∞ (fun y => bil (psym (u y)) (ζ y) (η y)) x :=
  hζ.dotProduct ((psym_cd hu hg).matrix_mulVec hη)

theorem ttPair_cd (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => ttPair (u y) (a y) (b y)) x :=
  dot_cd ha (cmul_cd (tt_cd hu hg) hb)

open Finset
variable {ξ : E → Fin 4 → X} {S : Finset (Fin 4)}
  (hξ : ContDiffAt ℝ ∞ ξ x)
include hξ

omit hu hg in
theorem freq_cd : ContDiffAt ℝ ∞ (fun y => freq (ξ y) S) x :=
  ContDiffAt.sum fun i _ => contDiffAt_pi.mp hξ i

theorem charDen_cd :
    ContDiffAt ℝ ∞ (fun y => charDen (psym (u y)) (ξ y) S) x :=
  bil_psym_cd hu hg (freq_cd hξ) (freq_cd hξ)

private theorem src_cd {f : E → Finset (Fin 4) → H}
    (hf : ∀ U, U.Nonempty → U ⊂ S → ContDiffAt ℝ ∞ (fun y => f y U) x) :
    ContDiffAt ℝ ∞ (fun y =>
      Cc.src (topTable Reduced.form (u y)) (ξ y) (f y) S 1) x := by
  unfold Cc.src mix
  refine contDiffAt_pi.mpr fun j => ContDiffAt.sum fun n hn => ContDiffAt.sum fun p hp =>
    ContDiffAt.sum fun i _ => ?_
  refine (contDiffAt_const.mul (table_tick_cd hu hg n i j)).mul
    (contDiffAt_prod fun l _ => ?_)
  have hp' := mem_parts.mp hp
  exact fourier_cd (freq_cd hξ)
    (hf (p l) (hp'.nonempty _) (hp'.ssubset (mem_Icc.mp hn).1 l)) _

variable {A : E → Fin 4 → H} (hA : ContDiffAt ℝ ∞ A x)
include hA

theorem amp_cd (hs : S.Nonempty)
    (hd : ∀ U, 2 ≤ U.card → U.card ≤ S.card →
      charDen (psym (u x)) (ξ x) U ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => amp (topTable Reduced.form (u y))
      (ξ y) (charDen (psym (u y)) (ξ y)) (A y) S) x := by
  induction S, hs using slotInduction with
  | leaf i =>
    simp only [amp_singleton]
    exact contDiffAt_pi.mp hA i
  | step S hc ih =>
    simp only [amp_step _ _ _ _ hc]
    refine ((charDen_cd hu hg hξ).inv (hd S hc le_rfl)).smul ?_
    exact src_cd hu hg hξ fun U hU hs =>
      ih U hU hs fun V hV hc => hd V hV (hc.trans (card_lt_card hs).le)

theorem M_cd (hd : ∀ U, U.card = 2 → charDen (psym (u x)) (ξ x) U ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => M (u y) (ξ y) (A y)) x := by
  unfold M output
  refine contDiffAt_pi.mpr fun i => src_cd hu hg hξ fun U hU hs =>
    amp_cd hu hg hξ hA hU fun V hV hc => hd V ?_
  have : U.card < 3 := by simpa using card_lt_card hs
  omega

theorem m_cd (hd : ∀ U, U.card = 2 → charDen (psym (u x)) (ξ x) U ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => m (u y) (ξ y) (A y)) x :=
  ttPair_cd hu hg (contDiffAt_pi.mp hA 0)
    (contDiffAt_pi.mp (M_cd hu hg hξ hA hd) 0)

end

theorem Law.pair_den {u ξ} (h : Law u ξ) {S} (hc : S.card = 2) :
    charDen (psym u) ξ S ≠ 0 :=
  h.pair_nonchar (fun _ => true) hc

/-- Onto with a local bound: project amplitudes witnessing nonvanishing
at the reference point, then solve for the coefficient using multilinearity. -/
theorem Law.onto_locally {u ξ} (h : Law u ξ) :
    ∃ C : ℝ, ∀ᶠ x : G × (Fin 4 → X) in 𝓝 (u, ξ), Law x.1 x.2 →
      ∀ z : ℂ, ∃ A, OneWay x.1 x.2 A ∧ m x.1 x.2 A = z ∧
        ‖A‖ ≤ C * (1 + ‖z‖) := by
  obtain ⟨A, hA, hm⟩ := h.onto 1
  let P (x : G × (Fin 4 → X)) (i) := A i - cmul (proj2 x.1 (x.2 i)) (A i)
  have Peq : P (u, ξ) = A := by
    funext i
    exact (sub_eq_self.mpr ((lorOK_proj_iff h.good (h.ne i)).mp (hA i)))
  have hp : ContDiffAt ℝ ∞ P (u, ξ) :=
    contDiffAt_pi.mpr fun i => contDiffAt_const.sub (cmul_cd
      (proj2_cd contDiffAt_fst (contDiffAt_pi.mp contDiffAt_snd i) h.good (h.ne i))
      contDiffAt_const)
  let f := fun x => m x.1 x.2 (P x)
  have hf : ContinuousAt f (u, ξ) :=
    (m_cd contDiffAt_fst h.good contDiffAt_snd hp fun _ => h.pair_den).continuousAt
  have feq : f (u, ξ) = 1 := by unfold f; rw [Peq]; exact hm
  let D := ‖A‖ + 1
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D * 2, ?_⟩
  have bp : ‖P (u, ξ)‖ < D := by unfold D; rw [Peq]; exact lt_add_one _
  have bf : 1/2 < ‖f (u, ξ)‖ := by rw [feq, norm_one]; norm_num
  filter_upwards [hp.continuousAt.norm.eventually (gt_mem_nhds bp),
    hf.norm.eventually (lt_mem_nhds bf)] with x xp xf
  change ‖P x‖ < D at xp
  change 1/2 < ‖f x‖ at xf
  have pos : 0 < ‖f x‖ := (by norm_num : (0:ℝ) < 1/2).trans xf
  intro hx z
  let c (i : Fin 4) := if i = 0 then z / f x else 1
  refine ⟨fun i => c i • P x i, fun i => ?_, ?_, ?_⟩
  · exact (lorOK_project hx.good (hx.ne i) (A i)).smul _
  · rw [m_smul, show ∏ i, c i = z / f x by simp [c]]
    exact div_mul_cancel₀ z (norm_pos_iff.mp pos)
  · rw [mul_assoc, mul_comm D]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [norm_smul]
    refine mul_le_mul ?_ ((norm_le_pi_norm (P x) i).trans xp.le)
      (norm_nonneg _) (by positivity)
    unfold c
    split
    · rw [norm_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) xf.le).trans
        (by linarith)
    · rw [norm_one]
      linarith [norm_nonneg z]

/-!
## Stability near a reference crossing

At macroscopic scale (level 2), nondegeneracies and ability to realize a
prescribed coefficient persist quantitatively near a standard reference
with the scattering `Law`. We take another crossing with the same law, as
guaranteed by success of the stencil; closeness gives the estimates.
-/

open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom

theorem Law.q_ne {u ξ} (h : Law u ξ) (i) :
    rayVec (body u) (ξ i) 0 ≠ 0 :=
  rayVec_ne h.good.sliced (h.ne i) (h.null i)

theorem Law.vel_ne {u ξ} (h : Law u ξ) {i j} (hne : i ≠ j) :
    rayVel (body u) (ξ i) ≠ rayVel (body u) (ξ j) := by
  intro he
  have hh := congrArg (fun v => ξ i ⬝ᵥ v) he
  simp only [rayVel, dotProduct_smul, smul_eq_mul] at hh
  rw [show ξ i ⬝ᵥ rayVec (body u) (ξ i) = 0 from h.null i, mul_zero] at hh
  have hz := (mul_eq_zero.mp hh.symm).resolve_left (inv_ne_zero (h.q_ne j))
  apply h.pair hne
  rw [bil, psym, Matrix.smul_mulVec, dotProduct_smul]
  rw [show ξ i ⬝ᵥ invG u *ᵥ ξ j = 0 from hz, smul_zero]

local notation "Data" => (G × (Fin 4 → X))

private theorem twist_cd (ε) (x : Data) :
    ContDiffAt ℝ ∞ (fun y : Data => twist ε y.2) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  have h : ContDiffAt ℝ ∞ (fun y : Data => y.2 i) x :=
    contDiffAt_pi.mp contDiffAt_snd i
  unfold twist
  split
  · exact h
  · exact h.neg

variable {u u₀ : Hy G} {ξ ξ₀ : Hy (Fin 4 → X)}
  (hu : NearStd 2 u₀ u) (hξ : NearStd 2 ξ₀ ξ)
  (h₀ : Ev (Law u₀ ξ₀)) (h : Ev (Law u ξ))
include hu hξ h₀ h

theorem strongLaw [Zoom] [Early] (hbalance : Ev (∑ i, ξ i = 0)) :
    StrongLaw u ξ := by
  have test (f : Data → ℝ)
      (hf : ∀ x : Data, Law x.1 x.2 → ContinuousAt f x ∧ f x ≠ 0) :
      f (u, ξ) ≐[subp] 1 := by
    have htest : Ev (ContinuousAt f (u₀, ξ₀) ∧ f (u₀, ξ₀) ≠ 0) :=
      h₀.mono fun h0 => hf _ h0
    have e := ((hu.prod hξ).map (.const f) htest.left).order_one htest.right
    exact ⟨e.1.mono mac_subp, e.2.mono mac_subp⟩
  refine ⟨h, hbalance, ?_, ?_, ?_⟩
  · intro ε S hc
    exact test (fun x => charDen (psym x.1) (twist ε x.2) S) fun x hx =>
      ⟨(charDen_cd contDiffAt_fst hx.good (twist_cd ε x)).continuousAt,
        hx.pair_nonchar ε hc⟩
  · intro i j hne
    let v k (x : Data) := rayVel (body x.1) (x.2 k)
    refine test (fun x => ‖v i x - v j x‖) fun x hx => ?_
    have hv (k) : ContinuousAt (v k) x :=
      (rayVel_cd (n := ∞) (body_cd contDiffAt_fst)
        (contDiffAt_pi.mp contDiffAt_snd k) hx.good.det_ne (hx.q_ne k)).continuousAt
    exact ⟨((hv i).sub (hv j)).norm, norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.vel_ne hne))⟩
  · intro ε S hs he
    exact test (fun x => ‖freq (twist ε x.2) S‖) fun x hx =>
      ⟨(freq_cd (twist_cd ε x)).continuousAt.norm, norm_ne_zero_iff.mpr (hx.freq_ne ε hs he)⟩

theorem realize {z : Hy ℂ} (hz : ‖z‖ ≲[mac] 1) :
    ∃ A : Hy (Fin 4 → H), ‖A‖ ≲[mac] 1 ∧ Ev (OneWay u ξ A) ∧ Ev (m u ξ A = z) := by
  let p (C : ℝ) (x : Data) := Law x.1 x.2 →
    ∀ z : ℂ, ∃ A, OneWay x.1 x.2 A ∧ m x.1 x.2 A = z ∧ ‖A‖ ≤ C * (1 + ‖z‖)
  have hp : Ev (∃ C, ∀ᶠ x in 𝓝 (u₀, ξ₀), p C x) :=
    h₀.mono fun h0 => h0.onto_locally
  rw [Std.ev_exists (k := 2)] at hp
  swap
  · ustd [hu.std, hξ.std]
  obtain ⟨C, hC, hC'⟩ := hp
  have hp := (hu.prod hξ).ev (hC.map p) hC'
  have hex : Ev (∃ A, OneWay u ξ A ∧ m u ξ A = z ∧ ‖A‖ ≤ C * (1 + ‖z‖)) := by
    filter_upwards [hp, h] with _ hp h using hp h z
  obtain ⟨A, hA⟩ := ev_exists.mp hex
  refine ⟨A, ?_, hA.left, hA.right.left⟩
  ugrow [hA.right.right, hC.level_bound, hz]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross
