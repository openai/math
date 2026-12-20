module
public import OAI.NumberTheory.BSD.C05.Var.Border.Stable
public import OAI.NumberTheory.BSD.C05.Var.Border.Cut
public import OAI.NumberTheory.BSD.C05.Var.Border.Paint
public import OAI.NumberTheory.BSD.C05.Var.Call.Canvas
import OAI.NumberTheory.BSD.C05.Var.Border.Calc
import OAI.NumberTheory.BSD.C05.Var.Call.Lanewise
import OAI.NumberTheory.BSD.C05.Energy.PaintNorm
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.C05.Var.Scope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Mass and degree on global PP cuts
-/

public noncomputable section
set_option autoImplicit false

open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05

open Paints Variation Term

variable {κ : Bool → Type} [∀ b, Fintype (κ b)]
local notation "Pal" => Paint.pair κ

namespace Resolvent
variable {ι : Type} [Fintype ι]

theorem pd_near {A : Herm ι ℝ} (h : A.PD) : ∀ᶠ X in 𝓝 A, X.PD := by
  let F := Paint.pair (fun _ => ι)
  let f : Herm ι ℝ → F.Swatch := fun X _ => X
  have h' : F.PD (f A) := fun _ => h
  have c : Continuous f := continuous_pi fun _ => continuous_id
  exact ((c.tendsto A).eventually h'.eventually).mono fun _ hx => hx false

open Classical in
private theorem split_num (X K D : Herm ι ℝ) (hD : D = 1 - (K + K)) :
    numerator D X = X.push (1 - X.mat * K.mat) + (1 - X.push K.mat).push X.mat := by
  apply Herm.mat_injective
  rw [hD]
  simp [numerator, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]
  abel

theorem near_zero (D : Herm ι ℝ) : ∀ᶠ X in 𝓝 0, 0 ≤ X → Ok D X := by
  let K := (1/2 : ℝ) • (1 - D)
  have hD : D = 1 - (K + K) := by rw [← add_smul]; norm_num
  have c : Tendsto (fun X : Herm ι ℝ => 1 - X.push K.mat) (𝓝 0) (𝓝 1) := by
    have h0 : (0 : Herm ι ℝ).push K.mat = 0 := Herm.mat_injective (by simp)
    have hc : Continuous (fun X : Herm ι ℝ => 1 - X.push K.mat) := by fun_prop
    simpa only [h0, sub_zero] using hc.tendsto 0
  have hp : (1 : Herm ι ℝ).PD := (Paint.pair (fun _ => ι)).pd_one false
  filter_upwards [c.eventually (pd_near hp),
    ((continuous_j D).tendsto 0).eventually_const_lt (by simp : 0 < j D 0)] with X hp hj hX
  refine ⟨hj, ?_⟩
  rw [split_num X K D hD]
  exact add_nonneg (push_nonneg hX _) (push_nonneg hp.nonneg _)

end Resolvent

namespace Plot
variable (P : Plot κ)

theorem good_near : ∀ᶠ z in 𝓝[Set.Ici 0] 0, P.Good z := by
  refine eventually_all.mpr fun b => ?_
  have c := (continuous_apply b (A := fun i => Herm (κ i) ℝ)).tendsto 0
  filter_upwards [self_mem_nhdsWithin,
    ((c.mono_left nhdsWithin_le_nhds).eventually (Resolvent.near_zero (P.B₀.D b)))]
    with z hz h
  exact h (hz b)

theorem tendsto_ray {z : DWidth κ} (hz : 0 ≤ z) :
    Tendsto (fun t : ℝ => t • z) (𝓝[Set.Ici 0] 0) (𝓝[Set.Ici 0] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have c : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
    simpa using c.continuousWithinAt (x := 0) (s := Set.Ici 0) |>.tendsto
  · exact Eventually.mono self_mem_nhdsWithin fun _ ht => (Pal).smul_nonneg ht hz

end Plot

theorem Border.jac_eq_factor {ι : Bool → Type} (B : Border ι κ) (z : DWidth κ) :
    B.jac z = factor (P := Pal) B.D z := rfl

private theorem duality (p : Paint) (L : p.Swatch →ₗ[ℝ] ℝ) :
    ∃ d : p.Swatch, ∀ z, z ⬝ₘ d = L z := by
  have inj : Function.Injective p.dotB.flip := fun _ _ h =>
    p.eq_of_dot_left fun z => LinearMap.congr_fun h z
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp inj
  obtain ⟨d, hd⟩ := surj L
  exact ⟨d, LinearMap.congr_fun hd⟩

namespace Border
variable {ι : Bool → Type} [∀ b, Fintype (ι b)] (B : Border ι κ)

omit [∀ b, Fintype (ι b)] in
private theorem d_exists (r : ℝ) (L : DWidth ι →L[ℝ] ℝ) :
    ∃ d : (Pal).Swatch, ∀ z : (Pal).Swatch,
      z ⬝ₘ d = r * (z ⬝ₘ B.D) + L (- B.C.push z) := by
  let push : (Pal).Swatch →ₗ[ℝ] DWidth ι :=
    ⟨⟨B.C.push, fun _ _ => funext fun _ => Herm.push_add ..⟩, fun _ _ => funext fun _ => Herm.push_smul ..⟩
  exact duality Pal (r • (Pal).dotB.flip B.D + L.toLinearMap.comp (-push))

private theorem straight {u : DWidth ι → ℝ} {L : DWidth ι →L[ℝ] ℝ}
    (hu : HasFDerivWithinAt u L (Set.Iic B.A) B.A) {z : DWidth κ} (hz : 0 ≤ z) :
    HasDerivWithinAt (fun t : ℝ => u (B.A - t • B.C.push z))
      (L (- B.C.push z)) (Set.Ici 0) 0 := by
  apply hu.comp_hasDerivWithinAt_of_eq
  · apply HasDerivAt.hasDerivWithinAt
    apply HasDerivAt.const_sub
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (B.C.push z)
  · exact fun _ ht => sub_le_self _ ((Paint.pair ι).smul_nonneg ht
      (fun i => Resolvent.push_nonneg (hz i) _))
  · simp

end Border

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}

namespace Plot.Lot
variable {X : Bundle W} {P : Plot κ} (s : P.Lot) (U : X.Cut)

/-- Matrix of linear response at the lot. -/
def hue : (Pal).Swatch :=
  (s.B.d_exists (s.center U)
    (fderivWithin ℝ (s.mass U) (Set.Iic s.B.A) s.B.A)).choose

theorem dot_hue (z : (Pal).Swatch) :
    z ⬝ₘ s.hue U = s.center U * (z ⬝ₘ s.B.D) +
      (fderivWithin ℝ (s.mass U) (Set.Iic s.B.A) s.B.A) (- s.B.C.push z) :=
  (s.B.d_exists ..).choose_spec z

variable {U}
variable (m : MassLaws W P)
include m

theorem straight (hu : PP s.scope U) (z : (Pal).Swatch) (hz : 0 ≤ z) :
    HasDerivWithinAt (fun t => s.mass U (s.B.A - t • s.B.C.push z))
      (z ⬝ₘ s.hue U - (z ⬝ₘ s.B.D) * s.center U) (Set.Ici 0) (0 : ℝ) := by
  rw [dot_hue, mul_comm, add_sub_cancel_left]
  exact s.B.straight (m.diff_mass hu _).hasFDerivWithinAt hz

theorem deriv_ink (hu : PP s.scope U) (z : (Pal).Swatch) (hz : 0 ≤ z) :
    HasDerivWithinAt (fun t => s.ink (t • z) U)
      (z ⬝ₘ s.hue U) (Set.Ici 0) (0 : ℝ) := by
  have hg := ((tendsto_ray hz).eventually P.good_near).mono fun _ h => s.good h
  have d := (factor_deriv (P := Pal) s.B.D z).hasDerivWithinAt.mul
    (s.B.deriv_comp_shade (m.diff_mass hu _).hasFDerivWithinAt hg)

  rw [dot_hue, mul_comm (s.center U)]
  simp only [zero_smul, Border.shade_zero, factor_zero, one_mul] at d
  simp only [ink_eq_mass, Border.jac_eq_factor]
  exact d

theorem intercept_eq (hu : PP s.scope U) (b q t) :
    s.intercept U b q t = t * s.center U + (s.hue U b).quad q := by
  have turn :
      s.B.C.push ((Pal).probe b q) = DWidth.single b (Herm.outer (s.cross b q)) := by
    funext i
    rw [DCols.push_apply]
    rcases eq_or_ne i b with rfl|hi
    · rw [Paint.probe_self, Herm.push_outer]; simp [cross]
    · rw [Paint.probe_of_ne _ _ _ hi, Herm.push_zero]; simp [hi]
  rw [← (Pal).probe_dot b q (s.hue U), dot_hue, Paint.probe_dot, turn,
    intercept, chi_eq _ _ _ (m.diff_mass hu _).hasFDerivWithinAt, tail,
    add_mul, add_assoc, mul_comm ((s.B.D b).quad q) (s.mass U s.B.A)]
  rfl

variable {s}

theorem hue_stable (ax : Axial W) {t : P.Lot} (le : s ≤ t) (hu : PP s.scope U) :
    t.hue U = s.hue U := by
  apply (Pal).eq_of_probe
  intro b q
  have ht : PP t.scope U := hu.mono le
  have h := ax.intercept m le hu b q 0
  rw [intercept_eq t m ht, intercept_eq s m hu] at h
  rw [Paint.probe_dot, Paint.probe_dot]
  simpa using h

theorem hue_eq (ax : Axial W) {t : P.Lot} (hs : PP s.scope U) (ht : PP t.scope U) :
    s.hue U = t.hue U :=
  (hue_stable m ax (le_sup_left (b := t)) hs).symm.trans
    (hue_stable m ax le_sup_right ht)

end Plot.Lot

namespace Setting

open Plot

variable (S : Setting W κ)

/-- Shifted mass. -/
def stain (z : (Pal).Swatch) (U : S.Cut) :=
  U.exists_here.choose.ink z U.val

/-- Presentation degree. -/
def tint (U : S.Cut) : (Pal).Swatch :=
  U.exists_here.choose.hue U.val

variable {S} {s : S.Lot} {U : S.Cut} {z : (Paint.pair κ).Swatch}
variable (ax : Axial W)
include ax

theorem stain_eq (hz : S.Good z) (hu : U.Here s) :
    S.stain z U = s.ink z U.val :=
  ax.ink_eq U.exists_here.choose_spec hu hz

theorem stain_zero (hu : U.Here s) : S.stain 0 U = s.center U.val := by
  rw [stain_eq ax S.good_zero hu, Lot.ink_zero]

theorem stain_bot (hz : S.Good z) : S.stain z ⊥ = 0 := by
  rw [stain_eq ax hz (Cut.bot_here ⊥), Lot.ink_eq_mass, Cut.val_bot, Lot.mass_bot, mul_zero]

theorem stain_mono (hz : S.Good z) : Monotone (S.stain z) := by
  intro U V le
  obtain ⟨s,hu,hv⟩ := U.exists_here_pair V
  rw [stain_eq ax hz hu, stain_eq ax hz hv, Lot.ink_eq_mass, Lot.ink_eq_mass]
  exact mul_le_mul_of_nonneg_left (s.mass_le (Cut.le_def.mp le) _) (s.good hz).jac_pos.le

theorem stain_split (hz : S.Good z) (U V : S.Cut) :
    S.stain z (U ⊓ V) + S.stain z (U ⊔ V) = S.stain z U + S.stain z V := by
  obtain ⟨s,hu,hv⟩ := U.exists_here_pair V
  rw [stain_eq ax hz (hu.inf hv), stain_eq ax hz (hu.sup hv),
      stain_eq ax hz hu, stain_eq ax hz hv]
  simp only [Lot.ink_eq_mass, Cut.val_inf, Cut.val_sup, ← mul_add, Lot.mass_val]

variable (m : MassLaws W S.toPlot)
include m

theorem tint_eq (hu : U.Here s) :
    S.tint U = s.hue U.val :=
  Lot.hue_eq m ax U.exists_here.choose_spec hu

theorem tint_intercept (hu : U.Here s) (b q t) :
    s.intercept U.val b q t = t * S.stain 0 U + (S.tint U b).quad q := by
  rw [stain_zero ax hu, tint_eq ax m hu, s.intercept_eq m hu]

theorem tint_straight (hu : U.Here s) (hz : 0 ≤ z) :
    HasDerivWithinAt (fun t => s.mass U.val (s.B.A - t • s.B.C.push z))
      (z ⬝ₘ S.tint U - (z ⬝ₘ s.B.D) * S.stain 0 U) (Set.Ici 0) (0 : ℝ) := by
  rw [stain_zero ax hu, tint_eq ax m hu]
  exact s.straight m hu z hz

omit ax in
theorem deriv_stain (hz : 0 ≤ z) (U : S.Cut) :
    HasDerivWithinAt (fun t => S.stain (t • z) U) (z ⬝ₘ S.tint U) (Set.Ici 0) (0 : ℝ) :=
  U.exists_here.choose.deriv_ink m U.exists_here.choose_spec z hz

end Setting
end OAI.NumberTheory.BSD.C05
