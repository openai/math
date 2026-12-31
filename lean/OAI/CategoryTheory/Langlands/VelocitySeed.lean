module

public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.CForm.Chip
import OAI.NumberTheory.Langlands.CForm.ChipRay
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.Score.ScoreAffine
public import OAI.NumberTheory.Langlands.CForm.Plateau
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Constructing the velocity action from a Tits recognition

It suffices to identify Tits via an isometry carrying the indicated
displacement law and satisfying the two threshold inequalities.
-/

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open scoped Ac Topology ENNReal
open Filter MeasureTheory EBT Geometry.Langlands.Finish CForm
universe u

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

public structure VelocitySeed (P : FG C) where
  iso (L : LForm P) : Score2 (Sb P) ≃ᵢ Tits L.Cell
  scale (L : LForm P) (x : L.Cell) (F : Score2 (Sb P)) (t : ℝ) :
    (iso L F).ray x t = (iso L (F.scale t)).ray x 1
  plateau (L : LForm P) (x : L.Cell) (F : Score2 (Sb P)) :
    Low F x.val ((iso L F).ray x 1).val ∧ High F x.val ((iso L F).ray x 1).val
  law (L : LForm P) (x : L.Cell) (F : Score2 (Sb P)) :
    displacement x ((iso L F).ray x 1) = F.law

namespace VelocitySeed

open Geometry.Langlands

variable {P : FG C} (s : VelocitySeed P)

def run (F : Score2 (Sb P)) (L : LForm P) : CForm P :=
  ((s.iso L F).ray 0 1).val

section
variable (F : Score2 (Sb P)) (L M : LForm P)

theorem low : Low F (Finish.mk L) (s.run F L) := (s.plateau L 0 F).1

theorem high : High F (Finish.mk L) (s.run F L) := (s.plateau L 0 F).2

theorem mono : Monotone (s.run F) :=
  fun _ _ h => (le_iff_low (s.low _ _) (s.high _ _)).mpr fun t =>
    (mono_restrict _ (eshift_mono ((mk_le ..).mpr h) le_rfl)).trans (s.low _ _ t)

theorem p :
    egap (s.run F L) (Finish.mk L) = ENNReal.ofReal (∫ t, max (t-0) 0 ∂F.law) := by
  rw [← s.law L 0,integral_max_displacement,shift_zero,← EBT.Cell.egap_val]
  rfl

theorem n :
    egap (Finish.mk L) (s.run F L) = ENNReal.ofReal (∫ t, max (0-t) 0 ∂F.law) := by
  rw [← s.law L 0,integral_max_sub_displacement,shift_zero,← EBT.Cell.egap_val]
  rfl

theorem move (h : L ≤ M) :
    egap (s.run F M) (s.run F L) = egap (Finish.mk M) (Finish.mk L) := by
  let v := s.run F M ⊔ Finish.mk M
  let u := s.run F L ⊓ Finish.mk L
  have chain {x y : CForm P} (a : u ≤ x) (e : x ≤ y) (d : y ≤ v) :
      egap v y + (egap y x + egap x u) = egap v u := by
    rw [← egap_chain a e,← egap_chain (a.trans e) d]
  have c := (chain inf_le_right ((mk_le ..).mpr h) le_sup_right).trans
    (chain inf_le_left (s.mono F h) le_sup_left).symm
  unfold u v at c
  rw [egap_sup,egap_inf,sup_comm,inf_comm,egap_sup,egap_inf,s.p,s.n,s.p,s.n] at c
  rw [add_comm (egap (Finish.mk M) _),← add_assoc,
      add_comm (egap (s.run F M) _),← add_assoc,
      add_comm (ENNReal.ofReal (∫ t, max (t-0) 0 ∂F.law))] at c
  exact (ENNReal.add_right_inj (by simp)).mp c.symm

theorem contraction : egap (s.run F L) (s.run F M) ≤ egap L M := by
  refine (egap_mono (s.mono F (le_sup_left (a := L) (b := M))) le_rfl).trans ?_
  rw [s.move _ _ _ le_sup_right, egap_mk, egap_sup]

def K (P : FG C) := (√(len (FG C) P)).toNNReal

theorem contiguous (G : Score2 (Sb P)) :
    edist (s.run F L) (s.run G L) ≤ K P * edist F G := by
  rw [run,run,EBT.Cell.edist_val, edist_dist, K, ← ENNReal.ofReal,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((BTMetric.rdist_le_dist ..).trans ?_)
  rw [LForm.mass_cell]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine (Tits.dist_ray_le _ _ _ zero_le_one).trans ?_
  rw [one_mul,(s.iso L).isometry.dist_eq]

end

theorem unif : UniformContinuous₂ s.run := by
  refine LipschitzWith.uniformContinuous (K := K P + 1) ?_
  rintro ⟨F,L⟩ ⟨G,M⟩
  simp only [Function.uncurry_apply_pair,Prod.edist_eq, ENNReal.coe_add,ENNReal.coe_one,
    add_mul, one_mul]
  refine (edist_triangle _ (s.run G L) _).trans (add_le_add
    ((s.contiguous ..).trans (mul_le_mul' le_rfl le_sup_left)) (le_trans ?_ le_sup_right))
  rw [edist_eq, edist_eq]
  exact add_le_add (s.contraction ..) (s.contraction ..)

def advance (x : CForm P) (F : Score2 (Sb P)) : CForm P :=
  extend₂ s.run (Finish.mk F) x

theorem cont : Continuous (Function.uncurry s.advance) :=
  (extend₂_uniform s.run).continuous.comp
    ((isometry_mk.continuous.comp continuous_snd).prodMk continuous_fst)

@[fun_prop] theorem cont_one (F : Score2 (Sb P)) : Continuous (fun x => s.advance x F) :=
  s.cont.comp (continuous_id.prodMk (continuous_const (y := F)))

theorem advance_mk (L : LForm P) (F : Score2 (Sb P)) :
    s.advance (Finish.mk L) F = s.run F L := extend₂_mk s.unif _ _

theorem low_advance (x : CForm P) (F : Score2 (Sb P)) : Low F x (s.advance x F) := by
  intro t
  refine ind x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro L
  rw [advance_mk]
  exact s.low _ _ _

theorem high_advance (x : CForm P) (F : Score2 (Sb P)) : High F x (s.advance x F) := by
  intro t
  refine ind x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro L
  rw [advance_mk]
  exact s.high _ _ _

/-- The seed extends to the velocity data, including all d₁ completion points. -/
public def data : VelocityData P where
  advance := s.advance
  cont := s.cont
  advance_le _ _ _ := le_iff_low (s.low_advance _ _) (s.high_advance _ _)
  le_advance _ _ _ := le_iff_high (s.low_advance _ _) (s.high_advance _ _)
  velocity := s.iso
  displacement_ray_one := s.law
  ray_val L x F t := by
    rw [s.scale]
    obtain ⟨a,b⟩ := s.plateau L x (F.scale t)
    exact le_antisymm ((le_iff_low a b).mpr (s.low_advance _ _))
      ((le_iff_high a b).mpr (s.high_advance _ _))

end VelocitySeed

variable {P : FG C}

private theorem ge_two (U : Sb P) {a b : ℝ} (h : a < b) (s : ℝ) :
    (((Score2.ind U).scale (b-a)).addConst a).ge s =
      if s ≤ a then ⊤ else if s ≤ b then U else ⊥ := by
  have h : 0 < b-a := by linarith
  simp [Score.ge_scale _ h, div_le_iff₀ h]

/-- Checking plateaus using indicators. -/
public theorem plateau_of_chip (x : CForm P) (y : Score2 (Sb P) → CForm P)
    (hc : Continuous y) (hm : Monotone y)
    (k : ∀ U : Sb P, ∀ d a, 0 < d →
      y (((Score2.ind U).scale d).addConst a) = eshift (chip x U d) a)
    (F : Score2 (Sb P)) : Low F x (y F) ∧ High F x (y F) := by
  have t := (hc.tendsto _).comp F.tendsto_clip_symm
  constructor
  · intro b
    let U := F.ge b
    apply ge_of_tendsto (((show Continuous (restrict U.incl_monic) by fun_prop).tendsto _).comp t)
    filter_upwards [eventually_gt_atTop b,eventually_gt_atTop (-b)] with n hn hn'
    change _ ≤ restrict _ (y (F.clip (-n) n))
    have h : -n < b := by linarith
    have j : ((Score2.ind U).scale (b - -n)).addConst (-n) ≤ F.clip (-n) n := by
      intro s
      rw [ge_two _ h,Score2.toScore_clip,Score.ge_clip]
      split
      · exact le_rfl
      split
      next hs => rw [ite_eq_left (hs.trans hn.le)]; exact F.ge_antitone hs
      exact bot_le
    refine le_trans ?_ (mono_restrict _ (hm j))
    have hd : 0 < b - -n := by linarith
    rw [k _ _ _ hd, restrict_eshift, restrict_eshift, restrict_chip _ _ hd.le,
      eshift_add, sub_add_cancel]
  · intro a
    let U := F.gt a
    apply le_of_tendsto (((show Continuous (project U.proj_epic) by fun_prop).tendsto _).comp t)
    filter_upwards [eventually_gt_atTop a,eventually_gt_atTop (-a)] with n hn hn'
    change project _ (y (F.clip (-n) n)) ≤ _
    have j : F.clip (-n) n ≤ ((Score2.ind U).scale (n-a)).addConst a := by
      intro s
      rw [ge_two _ hn,Score2.toScore_clip,Score.ge_clip]
      by_cases ha : s ≤ a
      · rw [ite_eq_left ha]; exact le_top
      rw [ite_eq_right ha, ite_eq_right (show ¬ s ≤ -n by linarith)]
      split
      · exact F.ge_le_gt (not_le.mp ha)
      · exact le_rfl
    refine (mono_project _ (hm j)).trans ?_
    rw [k _ _ _ (by linarith), project_eshift,project_chip,project_eshift]

end OAI.CategoryTheory.Langlands
