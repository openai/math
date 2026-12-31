module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Award
import OAI.NumberTheory.Langlands.LatticeModifications.Oath
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width
import Mathlib.Topology.Instances.Matrix

/-!
# Arc auxiliary lemmas: bounded coordinates and sash choice
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Wall Supply

namespace ArcRY

open Filter
open scoped _root_.Topology

section

variable {I C D : Type} [Fintype C] [Fintype D] [DecidableEq D]

/-- Basis vectors have bounded lifts near a surjective limit. -/
lemma uniform_lifts (f : Filter I)
    (T : (C → ℝ) →ₗ[ℝ] D → ℝ)
    (t : I → (C → ℝ) →ₗ[ℝ] D → ℝ)
    (hc : ∀ x, Tendsto (fun i => t i x) f (𝓝 (T x)))
    (hs : Function.Surjective T) :
    ∃ M : ℝ, ∀ᶠ i in f, ∀ d, ∃ x, t i x = Pi.single d 1 ∧ ∀ a, |x a| ≤ M := by
  choose y hy using (fun d => hs (Pi.single d 1))
  let A (i) : Matrix D D ℝ := Matrix.of fun a b => t i (y b) a
  have hA : Tendsto A f (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have h := tendsto_pi_nhds.mp (hc (y b)) a
    rw [hy,Pi.single_apply] at h
    simpa only [A,Matrix.of_apply,Matrix.one_apply] using h
  have hd := (continuous_id'.matrix_det.tendsto _).comp hA
  rw [Matrix.det_one] at hd
  have hI : Tendsto (fun i => (A i)⁻¹) f (𝓝 1) := by
    have c : ContinuousAt Ring.inverse (1 : Matrix D D ℝ).det := by
      rw [Matrix.det_one,Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    simpa only [Function.comp_def,inv_one] using
      (continuousAt_matrix_inv _ c).tendsto.comp hA
  let x (B : Matrix D D ℝ) (d) : C → ℝ :=
    ∑ b, B b d • y b
  have ht : Tendsto (fun i => x (A i)⁻¹) f (𝓝 (x 1)) :=
    tendsto_pi_nhds.mpr fun d => tendsto_finsetSum _ fun b _ =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hI b) d).smul tendsto_const_nhds
  refine ⟨‖x 1‖+1,?_⟩
  filter_upwards [ht.norm.eventually (gt_mem_nhds (lt_add_one _)),
    hd.eventually_ne one_ne_zero] with i hi e
  intro d
  refine ⟨x (A i)⁻¹ d,?_,fun a => (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ d).trans hi.le)⟩
  simp only [x,map_sum,map_smul]
  ext a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have m := (A i).mul_nonsing_inv (isUnit_iff_ne_zero.mpr e)
  replace m := congrArg (fun B : Matrix D D ℝ => B a d) m
  simp only [Matrix.mul_apply, Matrix.one_apply,A,Matrix.of_apply] at m
  simpa only [A,mul_comm (_ : ℝ),Pi.single_apply] using m

end

section

variable {I C Leg : Type} (c : ClockData Leg)

private lemma span_surj : Function.Surjective (c.span (R:=ℝ)) := by
  intro y
  let u (j : c.Jump) :=
    match j with
    | ⟨.inl i,_⟩ => y (.inl i) / 2
    | ⟨.inr i,k⟩ => if (k : Fin 2) = 0 then 0 else y (.inr i)
  refine ⟨u,?_⟩
  funext i
  cases i with
  | inl i =>
    rw [ClockData.span_inl]
    exact add_halves _
  | inr i =>
    rw [ClockData.span_inr]
    exact sub_zero _

lemma uniform_axes [Fintype Leg] [Fintype C] [DecidableEq c.Panel]
    {f : Filter I} {cols : C → c.Color} {Y : I → (C → c.Color)}
    (hs : Function.Surjective (c.polar cols))
    (h : Tendsto Y f (𝓝 cols)) :
    ∃ M : ℝ, ∀ᶠ i in f, ∀ j, ∃ x, c.span (c.polar (Y i) x) = Pi.single j 1 ∧
      ∀ a, |x a| ≤ M :=
  uniform_lifts f (c.span.comp (c.polar cols)) (fun i => c.span.comp (c.polar (Y i)))
    (fun x => (c.span (R:=ℝ)).continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (((c.continuous_polar continuous_id (continuous_const (y:=x))).tendsto cols).comp h))
    ((span_surj c).comp hs)

end

end ArcRY

variable {F : Type} [Field F] [NumberField F]
    (a : Census) (g : Config F) {p : Nat.Primes}
    (l : g.setup.Scope p) (floor : ℕ)

def _root_.OAI.NumberTheory.Langlands.LatticeModifications.Census.sash (hb : a.Basic) (h : l.moon a.min ≤ floor) :
    Sash g l floor :=
  (Sash.exists_accepted hb h).choose

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Census.sash_accepted (hb : a.Basic) (h : l.moon a.min ≤ floor) :
    (a.sash g l floor hb h).Accepted a :=
  (Sash.exists_accepted hb h).choose_spec

variable {g l floor}

lemma Sash.mixable [Bunker.EstateAPI l.ground] (r : Sash g l floor) (j) :
    (r.legend j).O.native.Mixable :=
  r.k.province_honest.mix


section

variable {S : FieldSetup F} {l : S.Scope p} {f : Face} {M : ℝ} {s : Schedule S.clock}

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.axes_basis
    (q : l.Quake) (h : q.SoundWave)
    (hb : ∀ j, ∃ x, S.clock.span (S.clock.polar (fun a : f => s.color a) x) = Pi.single j 1 ∧
      ∀ a, |x a| ≤ M) :
    (q.dial h f (s.paint f)).Basis M :=
  q.dial_basis h (by simpa only [Schedule.paint,ClockData.bleed_tint])

lemma Config.arc_axes (g : Config F) (l : g.setup.Scope p)
    {s : Schedule g.setup.clock} (hf : f.Nonempty)
    (hr : ∀ a ∈ f, g.clock.Strict ((g.slot l).order (s.side a)) (s.color a) ∧
      g.clock.Spread (Real.log p) (s.color a))
    (hb : ∀ j, ∃ x, g.setup.clock.span
      (g.setup.clock.polar (fun a : f => s.color a) x) = Pi.single j 1 ∧ ∀ a, |x a| ≤ M) :
    let d := g.arcDial l f (s.paint f)
    d.Valid ∧ d.Basis M := by
  let q := (g.arcRise l).solo (fun _ _ => Coil.beta p)
  have b := q.axes_basis ((g.arcRise l).solo_sound _) hb
  exact ⟨q.dial_valid _ (g.slot_ordinary l) hf (q.brackets_paint f s hr) b,b⟩

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas
