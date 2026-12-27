module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.State
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Passes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Heat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Fire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.D2
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.NodeFacts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiGL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.API

/-!
# Seed heat transport

Pass the F heat estimate into pair coordinates. The frame takes two
copies of an activation to one conjugated and one original copy; for
integral monodromy on the two sides use different (intertwined) actions.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dawn

open _root_.Filter Filter _root_.Matrix Matrix Boost RS RS.Modular World.Pad
open scoped UpperHalfPlane

section
variable {S : World}

private def field (P : Couple S .unit) := act transport⁻¹ ∘ sky P.1 P.2

private def rho (g : Modular.group) : Matrix Twin.P Twin.P ℝ :=
  blockSum (labelSL (incl g)).val (labelSL (incl g)).val

private lemma integral (g : Modular.group) : GridIso (rho g) 0 0 := by
  have q : GridIso (labelSL (incl g)).val 0 0 := by
    rw [show incl g = g.val from rfl, labelSL_intCast]
    exact GridIso.unimodular (labelSL g.val).val (by simp) 0
  exact GridIso.block q q

variable {P : Couple S .unit}

private lemma lip (h : Easy P) : ∃ L, LipschitzWith L (field P) :=
  let ⟨_,l⟩ := h.lip
  ⟨_, (isometry_act _).lipschitzWith.comp l⟩

private lemma valid (h : Easy P) : Valid arena rho (field P) := by
  obtain ⟨_,l⟩ := lip h
  refine Mon.valid ⟨integral, ?_⟩ l
  intro g z
  have d : (rho g).det ≠ 0 := by simp [rho]
  apply (isometry_act transport).injective
  simp only [field, Function.comp_apply, act_act_inv]
  rw [← act_mul transport_det d, rho, transport_mul,
    act_mul (Twin.lab_det (unit_rep _)) transport_det, act_act_inv]
  exact sky_smul h.fst h.snd (incl g) z

private lemma prox_field (h : Easy P) (n : ℕ) :
    prox n (field P) = field (roast n P) := by
  rw [field, h.cool.prox_comp (preserves_act _) (isometry_act _), Fire.prox_sky h]
  rfl

private lemma energy (P : Couple S .unit) :
    J arena (field P) = skyArea * H P := by
  rw [field, J_act, J_sky_eq]

private lemma displacement (P Q : Couple S .unit) :
    d2sq (field P) (field Q) = skyArea * apart P Q := by
  rw [← d2sq_sky]
  exact d2sq_congr (fun _ => dist_act ..)

variable {a m : S.Pad .unit (Fin 2)}

private lemma tether (node : a.Node) {d : ℝ} (h : √(apart P (a.bar,a)) ≤ d) :
    Ell.Tether a (field P) d := by
  intro g
  dsimp only
  rw [← dist_act transport, field, Function.comp_apply, act_act_inv,
    ← sky_transport node, dist_sky]
  rw [apart_ten, Real.sqrt_sq dist_nonneg] at h
  exact h

private lemma diagonal
    (marker : m.Node) (loc : m.Local) (bar : m.bar = m)
    (node : a.Node) {B : ℝ} (near : dist m a ≤ B * √S.r) :
    Easy (m,m) ∧
    J arena (field (m,m)) ≤ max (skyArea * 8) (2 * B) ∧
    Ell.Tether a (field (m,m)) (max (skyArea * 8) (2 * B) * √S.r) := by
  obtain ⟨h,k⟩ := Fire.diagonal marker (marker.speed loc)
  refine ⟨h, le_max_of_le_left ?_, tether node ?_⟩
  · rw [energy]
    exact mul_le_mul_of_nonneg_left (by linarith) skyArea_nonneg
  · rw [apart_ten, Real.sqrt_sq dist_nonneg]
    apply (dist_triangle _ (a.bar.ten m) _).trans
    have eq : dist m a.bar = dist m a := (congrArg (dist · a.bar) bar.symm).trans (dist_bar ..)
    rw [dist_ten_right, dist_ten_left, eq]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg S.r))
    simpa [two_mul, add_mul] using add_le_add near near

end

public section

variable {ι : Type} {e : Macro ι}

theorem activation (dy : e.Dy) {M A : e.Roll .unit (Fin 2)}
    (marker : M.Node) (bar : M.bar = M) (node : A.Node)
    (near : ∃ B, ∀ᶠ i in e.filter, dist (M.p i) (A.p i) ≤ B * √(e.s i).r)
    (passes : ∀ K : Set (Matrix (Fin 2) (Fin 2) ℝ), IsCompact K →
      (∀ g ∈ K, |g.det| = 1) → ∃ B, ∀ᶠ i in e.filter,
        (A.p i).Passes (ell UpperHalfPlane.I).toLinearEquiv.toLinearMap K (e.s i).r B) :
    ∃ C > 0, ∀ ε > 0, ∀ᶠ i in e.filter, StrongSeed (A.p i) ε C := by
  obtain ⟨C,c,heat⟩ := Ell.heat
  refine ⟨C/skyArea, div_pos c skyArea_pos, ?_⟩
  obtain ⟨B,b⟩ := near
  intro ε hε
  obtain ⟨K,Kc,Kd,H⟩ := heat (max (skyArea * 8) (2 * B)) _ (mul_pos hε skyArea_pos)
  obtain ⟨B',pass⟩ := passes K Kc (fun g m => by rw [Kd g m, abs_one])
  obtain ⟨k,hk⟩ := H B'
  filter_upwards [b, pass, dy, e.large.eventually (eventually_ge_atTop k)]
    with i near pass dy big
  obtain ⟨easy, small, bound⟩ := diagonal (marker i) (M.loc i)
    (congrArg (fun x => x.p i) bar) (node i) near
  intro P h n
  have out := hk _ big dy _ pass _ _ _ (tether (node i) le_rfl) bound
    _ _ (valid h) (lip h) (valid easy) small n
  rw [prox_field h, displacement, energy, Real.sq_sqrt (apart_nonneg ..)] at out
  apply le_of_mul_le_mul_left _ skyArea_pos
  rw [mul_add, mul_left_comm skyArea (n:ℝ)]
  refine out.trans_eq ?_
  rw [mul_add skyArea, ← mul_assoc skyArea (C / _), mul_div_cancel₀ _ skyArea_pos.ne']
  ring

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dawn
