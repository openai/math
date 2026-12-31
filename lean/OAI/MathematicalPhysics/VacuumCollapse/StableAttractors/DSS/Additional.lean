module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Integrals -- for users
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Complex.OperatorNorm -- internal
import Mathlib.Data.Set.Finite.List -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobPeriodicPhys -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

-- internal

/-!
# Further estimates on dyadic fields

Operator interpolation, local convergence, sharper multiplier bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

open scoped Accelerate FastAdditive

open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false

public section
noncomputable section

variable {d : ℕ} {E : Type} {k : ℕ}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t r : ℝ} {φ : X d → ℝ} {f : X d → E}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {e : ℕ}

-- For a uniform finite-dimensional API throughout.

set_option linter.unusedSectionVars false

/-! ## Operator interpolation

Between two level bounds for the same operator, interpolate both domain
and target levels, losing a fixed factor independent of period length.

Proof strategy:
* Smooth scalar DSS (zero at origin) as real retract on fast inputs in
  a Hilbert scale of lists of torus data.
  Only need to test on smooth DSS inputs.
* Transfer operator with endpoint bounds to a real-linear operator
  between Hilbert scales, on fast inputs; apply complex interpolation.
* Vector-valued case: apply scalar case entrywise.
-/

/-- Bounded on inputs of regularity `h`, at levels `s → t`. -/
@[expose] def LevelBound (k : ℕ) (h s t : ℝ)
    (L : (X d → E) → X e → F) (C : ℝ) : Prop :=
  ∀ f, (raw d E k h).Has f → Bd k t (L f) (C * hnorm k s f)

-- begin internal

section interpolation
open HScale
variable {s₀ s₁ t₀ t₁ θ : ℝ}

/-- Three-lines estimate for a real-linear operator with real outputs.
Apply complex interpolation to `L - i L i` then take the real part. -/
private lemma real_interp
    {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {S : HScale A} [S.Solid] {U : HScale B} {M : ℝ} (hm : 0 ≤ M)
    (hθ : θ ∈ Icc 0 1)
    (L : A → B)
    (ha : ∀ ⦃x y⦄, S.Fast x → S.Fast y → L (x + y) = L x + L y)
    (hs : ∀ (a : ℝ) ⦃x⦄, S.Fast x → L ((a : ℂ) • x) = (a : ℂ) • L x)
    (hr : ∀ x, U.bar (L x) = L x)
    (h0 : ∀ ⦃x r⦄, S.Fast x → S.Bd s₀ x r → U.Bd t₀ (L x) (M * r))
    (h1 : ∀ ⦃x r⦄, S.Fast x → S.Bd s₁ x r → U.Bd t₁ (L x) (M * r))
    {x : A} (hx : S.Fast x) (hb : S.Bd (mix θ s₀ s₁) x r) :
    U.Bd (mix θ t₀ t₁) (L x) (2 * M * r) := by
  let T x := L x - Complex.I • L (Complex.I • x)
  have step {s t} (h : ∀ ⦃x r⦄, S.Fast x → S.Bd s x r → U.Bd t (L x) (M * r)) :
      S.CoreOp s U t S.fastModule T (2 * M) := by
    refine ⟨S.fast_basis, ?_, ?_, ?_⟩
    · intro x y hx hy; unfold T
      rw [smul_add, ha hx hy, ha (Fast.smul _ hx) (Fast.smul _ hy), smul_add]
      abel
    · intro z x hx
      change S.Fast x at hx
      have hi := hx.smul Complex.I
      have e (w : ℂ) : L (w • x) = (w.re : ℂ) • L x + (w.im : ℂ) • L (Complex.I • x) := by
        conv_lhs => rw [← Complex.re_add_im w]
        rw [add_smul, mul_smul, ha (hx.smul _) (hi.smul _), hs _ hx, hs _ hi]
      unfold T
      rw [smul_smul, e z, e (Complex.I * z), Complex.I_mul_re, Complex.I_mul_im]
      conv_rhs => rw [← Complex.re_add_im z]
      simp only [Complex.ofReal_neg, add_smul, mul_smul, smul_sub]
      rw [smul_smul Complex.I Complex.I, Complex.I_mul_I]
      module
    · intro x r hx hb
      have b : S.Bd s (Complex.I • x) r := by simpa using hb.smul Complex.I
      exact ((h hx hb).sub ((h (Fast.smul _ hx) b).smul Complex.I)).mono
        (by rw [Complex.norm_I, one_mul, mul_assoc, two_mul])
  have hi := ((step h0).interp_solid (step h1) hθ).bd hx hb
  rw [geom_self _ (by positivity)] at hi
  have he : U.re (T x) = L x := by
    rw [re]
    dsimp only [T]
    rw [bar_sub, bar_smul, hr, hr, Complex.conj_I]
    module
  exact he ▸ hi.re

-- Analysis and synthesis through a list of tori.

private abbrev patScale (d k : ℕ) := (Torus.tor d).pi (Fin k)

private def patRead (k : ℕ) (f : X d → ℝ) (i : Fin k) := Torus.fcr (loc χ i.val f)

private lemma pat_bd {u : X d → ℝ} (hu : Has k s u) :
    Bd k s u r ↔ (patScale d k).Bd s (patRead k u) r := by
  have h : (patScale d k).Has s (patRead k u) := pi_has_finite.mpr fun i => (hu.has i.val).fcr
  have e : hnorm k s u = (patScale d k).norm s (patRead k u) := by
    apply (sq_eq_sq₀ (hnorm_nonneg ..) (HScale.norm_nonneg ..)).mp
    rw [h.pi_norm_sq, tsum_fintype, hnorm, periodNorm_sq, ← Fin.sum_univ_eq_sum_range]
    simp only [(hu.has _).hnorm_real, patRead]
  exact ⟨fun b => h.bd.mono (e ▸ b.le), fun b => hu.bd.mono (e.trans_le b.norm_le)⟩

open scoped Fin.IntCast
private def patWrite [NeZero k] (u : Fin k → Torus.D d) :=
  glue χ (fun i => Torus.synr (u i))

private def high (d : ℕ) := d / 2 + (1 : ℝ)
private lemma high_gt (d : ℕ) : (d : ℝ) / 2 < high d := by unfold high; linarith

private lemma pat_left [NeZero k] {u : X d → ℝ} (hu : Has k (high d) u) (h0 : u 0 = 0) :
    patWrite (patRead k u) = u := by
  have e : (fun i : ℤ => Torus.synr (patRead k u i)) = fun i => loc χ i u := by
    funext i
    rw [patRead, (hu.has _).synr_fcr (high_gt _), Fin.val_intCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne k)),
      Int.emod_def]
    rw [mul_comm]; exact (hu.per.loc_periodic χ).sub_zsmul_eq _
  funext x; rw [patWrite, e]
  by_cases hx : x = 0
  · rw [hx, h0, window_χ.glue_zero]
  exact glue_loc u hx

private lemma pat_write_bd (d : ℕ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ [NeZero k] ⦃u r⦄,
      (patScale d k).Fast u → (patScale d k).Bd s u r → Bd k s (patWrite u) (C * r) := by
  obtain ⟨C, hC, H⟩ := (window_χ (d := d)).bd_glue ℝ s
  refine ⟨C, hC, ?_⟩
  intro k hk u r hu hb
  have b i : Torus.Bd s (Torus.synr (u i)) ((Torus.tor d).norm s (u i)) := by
    have hh := (hu (high d)).eval i
    have hi := (hh.bd.synr (high_gt _)).has
    apply HScale.Bd.torus_real _ hi.per hi.cont
    rw [Torus.fcr_synr (hh.tor_summable (high_gt _))]
    exact ((hu s).eval i).bd.re
  apply (H _ (fun i => (b (i : Fin k)).has)).mono
  · apply mul_le_mul_of_nonneg_left _ hC.le
    refine (periodNorm_mono k (fun _ => Torus.hnorm_nonneg ..)
      (fun i => (b (i : Fin k)).le)).trans ?_
    refine le_trans ?_ hb.norm_le
    apply (sq_le_sq₀ (periodNorm_nonneg ..) (HScale.norm_nonneg ..)).mp
    rw [periodNorm_sq, hb.has.pi_norm_sq, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => by
      rw [show ((i.val : ℤ) : Fin k) = i by ext; simp [← Int.natCast_emod, Nat.mod_eq_of_lt]]
  · intro i
    have e : ((i + k : ℤ) : Fin k) = (i : Fin k) := by ext; simp
    dsimp only; rw [e]

private lemma pat_write_has [NeZero k] {u} (hu : (patScale d k).Fast u) (s : ℝ) :
    (raw d ℝ k s).Has (patWrite u) :=
  let ⟨_, _, H⟩ := pat_write_bd d s
  ⟨window_χ.glue_zero _, (H hu (hu s).bd).has⟩

private lemma pat_write_add [NeZero k] {u v}
    (hu : (patScale d k).Fast u) (hv : (patScale d k).Fast v) :
    patWrite (u + v) = patWrite u + patWrite v := by
  unfold patWrite; rw [← window_χ.glue_add]
  congr 1; funext i
  exact Torus.synr_add_high ((hu _).eval _) ((hv _).eval _) (high_gt _)

private lemma pat_write_smul [NeZero k] (u : Fin k → Torus.D d) (a : ℝ) :
    patWrite ((a : ℂ) • u) = a • patWrite u := by
  unfold patWrite; rw [← window_χ.glue_smul]
  congr 1; funext i
  simpa using Torus.synr_smul_real a (u i)

-- Package the operator hypotheses; crude interpolation and
-- reduction to testing on smooth inputs.

private abbrev Ok (k : ℕ) (s : ℝ) (f : X d → E) := (raw d E k s).Has f

private structure Endpoints (k : ℕ) (h s₀ s₁ t₀ t₁ : ℝ)
    (L : (X d → E) → X e → F) (M : ℝ) : Prop where
  le0 : s₀ ≤ h
  le1 : s₁ ≤ h
  nn : 0 ≤ M
  add ⦃f g : X d → E⦄ : Ok k h f → Ok k h g → L (f + g) = L f + L g
  smul (a : ℝ) ⦃f : X d → E⦄ : Ok k h f → L (a • f) = a • L f
  b0 : LevelBound k h s₀ t₀ L M
  b1 : LevelBound k h s₁ t₁ L M

variable {h M : ℝ} {L : (X d → E) → X e → F}

private lemma Endpoints.le_mix (H : Endpoints k h s₀ s₁ t₀ t₁ L M)
    (hθ : θ ∈ Icc 0 1) : mix θ s₀ s₁ ≤ h :=
  convex_Iic h H.le0 H.le1 (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel ..)

private lemma Endpoints.crude (H : Endpoints k h s₀ s₁ t₀ t₁ L M)
    (hθ : θ ∈ Icc 0 1) (hf : Ok k h f) :
    Bd k (mix θ t₀ t₁) (L f) (M * hnorm k h f) := by
  have b0 := (H.b0 f hf).mono (mul_le_mul_of_nonneg_left (hf.2.bd.lower H.le0).le H.nn)
  have b1 := (H.b1 f hf).mono (mul_le_mul_of_nonneg_left (hf.2.bd.lower H.le1).le H.nn)
  exact (b0.interp b1 hθ.1 hθ.2).mono (geom_self θ b0.nonneg).le

private lemma Endpoints.extend (H : Endpoints k h s₀ s₁ t₀ t₁ L M)
    (hθ : θ ∈ Icc 0 1) {C : ℝ} (hC : 0 ≤ C)
    (b : ∀ f, (∀ s, Ok k s f) →
      Bd k (mix θ t₀ t₁) (L f) (C * hnorm k (mix θ s₀ s₁) f)) :
    LevelBound k h (mix θ s₀ s₁) (mix θ t₀ t₁) L C := by
  intro f hf
  refine ⟨(H.crude hθ hf).has, ?_⟩
  have le := H.le_mix hθ
  have b' (ε : ℝ) (he : 0 < ε) :
      hnorm k (mix θ t₀ t₁) (L f) ≤ C * (ε + hnorm k (mix θ s₀ s₁) f) + M * ε := by
    obtain ⟨g, g0, gp, gs, bg⟩ := hf.2.approx he
    have hg s : Ok k s g := ⟨g0, has_of_smooth gp gs _⟩
    have sub : Ok k h (g - f) := ⟨by rw [Pi.sub_apply, g0, hf.1, sub_self], bg.has⟩
    have e := H.add sub hf
    rw [sub_add_cancel] at e
    have bt := (b g hg).sub ((H.crude hθ sub).mono (mul_le_mul_of_nonneg_left bg.le H.nn))
    rw [e, add_sub_cancel_left] at bt
    apply bt.le.trans
    gcongr
    simpa using ((bg.lower le).add (hf.2.lower le).bd).le
  have hc : Continuous (fun ε => C * (ε + hnorm k (mix θ s₀ s₁) f) + M * ε) := by fun_prop
  simpa using ge_of_tendsto (hc.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0))
    (eventually_nhdsWithin_of_forall b')

set_option backward.isDefEq.respectTransparency.types false in
private lemma scalar_interp (d e : ℕ) (s₀ s₁ t₀ t₁ θ : ℝ) (hθ : θ ∈ Icc 0 1) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ [NeZero k] ⦃h⦄ ⦃L : (X d → ℝ) → X e → ℝ⦄ ⦃M⦄,
      Endpoints k h s₀ s₁ t₀ t₁ L M →
      LevelBound k h (mix θ s₀ s₁) (mix θ t₀ t₁) L (C * M) := by
  obtain ⟨C₀, hC₀, p0⟩ := pat_write_bd d s₀
  obtain ⟨C₁, hC₁, p1⟩ := pat_write_bd d s₁
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left ..)
  refine ⟨2 * C, by positivity, ?_⟩
  intro k hk h L M H
  refine H.extend hθ (mul_nonneg (by positivity) H.nn) ?_
  intro f hf
  let u := patRead k f
  have uf s : (patScale d k).Bd s u (hnorm k s f) := (pat_bd (hf s).2).mp (hf s).2.bd
  have uw : patWrite u = f := pat_left (hf _).2 (hf 0).1
  apply (pat_bd (H.crude hθ (hf _)).has).mpr
  rw [mul_assoc 2 C M, show patRead k (L f) = patRead k (L (patWrite u)) by rw [uw]]
  let R v := patRead k (L (patWrite (k := k) v))
  have cont {v} (hv : (patScale d k).Fast v) := (H.b0 _ (pat_write_has hv h)).has
  refine real_interp (mul_nonneg hC.le H.nn) hθ R ?_ ?_ ?_ ?_ ?_ (fun s => (uf s).has) (uf _)
  · intro v w hv hw
    funext i
    simp only [R, patRead, pat_write_add hv hw, H.add (pat_write_has hv h) (pat_write_has hw h),
      window_χ.loc_add, Pi.add_apply]
    exact Torus.fcr_add_cont ((cont hv).has i.val).cont ((cont hw).has i.val).cont
  · intro a v hv
    funext i
    simp only [R, patRead, pat_write_smul, H.smul a (pat_write_has hv h), window_χ.loc_smul,
      Torus.fcr_smul_real]
    simp [patRead]
  · intro v; funext i
    exact Torus.conjD_fcr _
  · intro v r hv br
    have b := H.b0 _ (pat_write_has hv h)
    apply (pat_bd b.has).mp
    rw [mul_comm C M, mul_assoc]
    exact b.mono (mul_le_mul_of_nonneg_left ((p0 hv br).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) br.nonneg)) H.nn)
  · intro v r hv br
    have b := H.b1 _ (pat_write_has hv h)
    apply (pat_bd b.has).mp
    rw [mul_comm C M, mul_assoc]
    exact b.mono (mul_le_mul_of_nonneg_left ((p1 hv br).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) br.nonneg)) H.nn)

-- Reducing to the scalar case

private lemma Ok.clm (hf : Ok k h f) (A : E →L[ℝ] F) : Ok k h (A ∘ f) :=
  ⟨by rw [Function.comp_apply, hf.1, map_zero], hf.2.clm A⟩

private lemma Bd.contract (hf : Bd k h f r) {A : E →L[ℝ] F} (hA : ‖A‖ ≤ 1) :
    Bd k h (A ∘ f) r :=
  (hf.clm A).mono (mul_le_of_le_one_left hf.nonneg hA)

private lemma Endpoints.entry (H : Endpoints k h s₀ s₁ t₀ t₁ L M)
    {A : ℝ →L[ℝ] E} {B : F →L[ℝ] ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    Endpoints k h s₀ s₁ t₀ t₁ (fun f => B ∘ L (A ∘ f)) M := by
  refine ⟨H.le0, H.le1, H.nn, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg
    rw [show A ∘ (f + g) = A ∘ f + A ∘ g by funext; simp, H.add (hf.clm A) (hg.clm A)]
    funext; simp
  · intro a f hf
    rw [show A ∘ (a • f) = a • (A ∘ f) by funext; exact A.map_smul a _, H.smul a (hf.clm A)]
    funext; simp
  · intro f hf
    exact ((H.b0 _ (Ok.clm hf A)).contract hB).mono
      (mul_le_mul_of_nonneg_left (((hf.2.lower H.le0).bd.contract hA).le) H.nn)
  · intro f hf
    exact ((H.b1 _ (Ok.clm hf A)).contract hB).mono
      (mul_le_mul_of_nonneg_left (((hf.2.lower H.le1).bd.contract hA).le) H.nn)

private lemma Endpoints.sum {ι : Type} (H : Endpoints k h s₀ s₁ t₀ t₁ L M)
    (s : Finset ι) (u : ι → X d → E) (hu : ∀ i, Ok k h (u i)) :
    L (∑ i ∈ s, u i) = ∑ i ∈ s, L (u i) := by
  refine (Finset.sum_hom_rel (r := fun x y => Ok k h x ∧ L x = y) ?_ ?_).2
  · exact ⟨(raw d E k h).zero, by simpa using H.smul 0 (raw d E k h).zero⟩
  · rintro i x _ ⟨hx, rfl⟩
    exact ⟨(raw d E k h).add (hu i) hx, H.add (hu i) hx⟩

private lemma bd_from_entries (hg : ∀ i, Bd k s (Auer.proj E i ∘ f) r) :
    Bd k s f (Module.finrank ℝ E * r) := by
  have b := bd_sum (S := Finset.univ) (fun i _ => (hg i).contract (Auer.incl_le E i))
  simpa [Function.comp_def, Auer.sum_fun] using b

end interpolation

-- end internal

open Module HScale in
variable (d E F e) in
/-- Linear operator interpolation. -/
lemma interp (s₀ s₁ t₀ t₁ θ : ℝ) (hθ : θ ∈ Icc 0 1) :
    ∃ C > (0 : ℝ), ∀ ⦃k h⦄ (L : (X d → E) → (X e → F)) ⦃M : ℝ⦄,
      0 < k → s₀ ≤ h → s₁ ≤ h → 0 ≤ M →
      (∀ f g, (raw d E k h).Has f → (raw d E k h).Has g → L (f + g) = L f + L g) →
      (∀ (a : ℝ) f, (raw d E k h).Has f → L (a • f) = a • L f) →
      LevelBound k h s₀ t₀ L M → LevelBound k h s₁ t₁ L M →
      LevelBound k h ((1 - θ) * s₀ + θ * s₁) ((1 - θ) * t₀ + θ * t₁) L (C * M) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := scalar_interp d e s₀ s₁ t₀ t₁ θ hθ
  refine ⟨finrank ℝ E * (finrank ℝ F * C) + 1, by positivity, ?_⟩
  intro k h L M hk h0 h1 hm ha hs b0 b1 f hf
  have : NeZero k := ⟨hk.ne'⟩
  have hl : Endpoints k h s₀ s₁ t₀ t₁ L M :=
    ⟨h0, h1, hm, fun f g => ha f g, fun a f => hs a f, b0, b1⟩
  let u i := Auer.proj E i ∘ f
  set r := hnorm k _ f
  have hr : 0 ≤ r := hnorm_nonneg ..
  have hb : Bd k (mix θ s₀ s₁) f r := (hf.2.lower (hl.le_mix hθ)).bd
  have hu i : Ok k h (u i) := Ok.clm hf _
  have e := hl.sum Finset.univ _ (fun i => (hu i).clm (Auer.incl E i))
  rw [show (∑ i, Auer.incl E i ∘ u i) = f by exact Auer.sum_fun f] at e
  rw [e]
  have bi i := bd_from_entries (fun j =>
    (H (hl.entry (Auer.incl_le E i) (Auer.proj_le F j)) _ (hu i)).mono
      (mul_le_mul_of_nonneg_left (hb.contract (Auer.proj_le E i)).le (by positivity)))
  refine (bd_sum (fun i _ => bi i)).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [mul_nonneg hm hr]

/-! ## Local convergence

The correspondence between convergence on the punctured space (local
in Cⁿ) and strip-by-strip Sobolev convergence (subject to embedding losses).
Also local compactness. No periodicity needed.
-/

lemma stripNorm_cv_of_cvJet {u : ℋ (X d → E)} {n : ℕ}
    (hc : ∀ (x : ℋ (X d)) y, y ≠ 0 → Cv x y → CvJet n u x f y)
    (hw : Window φ) (i : ℤ) (hs : s ≤ n) :
    Ev (Torus.Has s (loc φ i (u - f))) ∧ Cv (stripNorm φ i s (u - f)) 0 := /-impl-/ by
  let v : ℋ (X d → E) := fun x => φ x • patch i (u - f) x
  have vb (ε : ℝ) (he : 0 < ε) : Ev (CBd n v ε) := by
    -- It's enough to test at each hyperpoint; use compactness of the
    -- window support.
    have test : Ev (∀ x, CAt n v x ∧ ∀ w, w.length ≤ n → ‖pds w v x‖ ≤ ε) := by
      rw [Ev.forall_iff]
      intro x
      by_cases h : Ev (x ∈ tsupport φ)
      · obtain ⟨y, hy, hx⟩ := exists_cv_mem hw.compact h
        let S (z : X d) := (2 : ℝ) ^ i • z
        have hs' : CvJet n S x S y := CvJet.fixed (by unfold CAt S; fun_prop) hx
        have hy0 : S y ≠ 0 := smul_ne_zero (by positivity) (hw.supp hy).2
        have hu := hc _ _ hy0 hs'.val
        have hd : CvJet n (u - f) (S x) (fun _ => (0 : E)) (S y) := by
          simpa using! hu.sub (CvJet.fixed hu.reg hs'.val)
        have hφ : CAt n φ y :=
          (hw.smooth.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt
        have jet : CvJet n v x (fun _ => (0 : E)) y := by
          simpa using! (CvJet.fixed hφ hx).smul (hd.comp hs')
        refine Ev.and (jet.uc n le_rfl) ?_
        refine (eventually_all_finite (List.finite_length_le (Fin d) n)).mpr ?_
        intro w hw'
        have cv := jet.cv w (by exact_mod_cast show w.length ≤ n from hw')
        exact cv.norm (ge_mem_nhds (by simpa only [pds_zero, norm_zero]))
      · refine (Ev.not_iff.mpr h).mono ?_
        intro _ hx
        have eq : v =ᶠ[𝓝 x] fun _ => (0 : E) :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).mono (fun y hy => by simp [v, hy])
        refine ⟨contDiffAt_const.congr_of_eventuallyEq eq, fun w hw' => ?_⟩
        rw [pds_congr w eq, pds_zero, norm_zero]; exact he.le
    exact test.mono fun ht =>
      ⟨contDiff_iff_contDiffAt.mpr (fun x => (ht x).1), fun w hw x => (ht x).2 w hw⟩
  obtain ⟨C, hC, H⟩ := Torus.cBd_roll (E := E) d hw.compact.isBounded
  have b (ε : ℝ) (he : 0 < ε) : Ev (Torus.Bd s (loc φ i (u - f)) ε) := by
    apply (vb (ε / ((d : ℝ) + 1) ^ n / C) (by positivity)).mono
    intro _ h
    have hv := H (fun _ hx => subset_tsupport _ (left_ne_zero_of_smul hx)) h
    refine ((torus_cb (per_loc φ i _) hv).lower hs).mono ?_
    rw [mul_div_cancel₀ _ hC.ne', mul_div_cancel₀ _ (by positivity)]
  refine ⟨(b 1 one_pos).mono fun h => h.has, tendsto_order.2 ⟨fun _ ha => ?_, fun _ hb => ?_⟩⟩
  · exact Eventually.of_forall fun _ => ha.trans_le (stripNorm_nonneg ..)
  · exact (b _ (half_pos hb)).mono fun h => h.le.trans_lt (half_lt_self hb)

-- begin internal

private lemma cv_of_torus {n : ℕ} (hs : (d : ℝ) / 2 + n < s)
    {v : ℋ (X d → E)} (hv : Ev (Torus.Has s v)) (hf : Torus.Has s f)
    (hc : Cv (Torus.hnorm s (v - f)) 0) {x : ℋ (X d)} {y} (hx : Cv x y) :
    CvJet n v x f y := by
  suffices h : CvJet n (v - f) x (fun _ => (0 : E)) y by
    simpa using! h.add (CvJet.fixed ((hf.contDiff hs).contDiffAt) hx)
  refine ⟨?_, contDiffAt_const, fun w hw => ?_⟩
  · intro m hm
    exact hv.mono fun h => (((h.sub hf).contDiff hs).of_le (by exact_mod_cast hm)).contDiffAt
  · have hw' : w.length ≤ n := by exact_mod_cast hw
    rw [pds_zero]
    have h := hc.const_mul (Torus.embedCost d n s)
    rw [mul_zero] at h
    exact squeeze_zero_norm' (hv.mono fun h => ((h.sub hf).bd.embed hs).bound w hw' x) h

private lemma cv_glue {n : ℕ} {v : ℋ (ℤ → X d → E)} {w : ℤ → X d → E}
    (hc : ∀ i (x : ℋ (X d)) y, Cv x y → CvJet n (v i) x (w i) y)
    {x : ℋ (X d)} {y : X d} (hy : y ≠ 0) (hx : Cv x y) :
    CvJet n (glue χ v) x (glue χ w) y := by
  obtain ⟨S, hS⟩ := window_χ.glue_local (E := E) hy
  let term (w : ℤ → X d → E) i z := patch (-i) χ z • patch (-i) (w i) z
  have h (i : ℤ) : CvJet n (term v i) x (term w i) y := by
    let R (z : X d) := (2 : ℝ) ^ (-i) • z
    have hr : CvJet n R x R y := CvJet.fixed (by unfold CAt R; fun_prop) hx
    exact ((CvJet.fixed ((window_χ.smooth.of_le
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt) hr.val).comp hr).smul
      ((hc i _ _ hr.val).comp hr)
  apply (CvJet.sum S (f := term v) (f₀ := term w) (fun i _ => h i)).congr
  · exact (hx.ev hS.eventually_nhds).mono fun ha => ha.mono fun _ hz => hz v
  · exact hS.mono fun _ hz => hz w

private lemma ev_glue_loc {x : ℋ (X d)} {y : X d} (hy : y ≠ 0) (hx : Cv x y)
    (u : ℋ (X d → E)) :
    Ev (u =ᶠ[𝓝 x] glue χ (fun i => loc χ i u)) :=
  (hx.ev (eventually_ne_nhds hy)).mono fun hx' =>
    (eventually_ne_nhds hx').mono fun _ hz => (glue_loc u hz).symm

-- end internal

lemma cvJet_of_stripNorm {u : ℋ (X d → E)} {n : ℕ} (hs : (d : ℝ) / 2 + n < s)
    (hu : ∀ i, Ev (Torus.Has s (loc χ i u)))
    (hf : ∀ i, Torus.Has s (loc χ i f))
    (hc : ∀ i, Cv (stripNorm χ i s (u - f)) 0)
    (x : ℋ (X d)) (y : X d) (hy : y ≠ 0) (hx : Cv x y) :
    CvJet n u x f y := /-impl-/ by
  have h (i : ℤ) : Cv (Torus.hnorm s (loc χ i u - loc χ i f)) 0 := by
    simpa [stripNorm, window_χ.loc_sub] using hc i
  exact (cv_glue (fun i _ _ hx => cv_of_torus hs (hu i) (hf i) (h i) hx) hy hx).congr
    (ev_glue_loc hy hx _) ((eventually_ne_nhds hy).mono fun _ hz => (glue_loc f hz).symm)

/-- Family with stripwise bounds admits a Cⁿ-local limit. -/
lemma exists_cvJet {u : ℋ (X d → E)} {n : ℕ} (hs : (d : ℝ) / 2 + n < s)
    (hu : ∀ i, ∃ M, Ev (Torus.Bd s (loc χ i u) M)) :
    ∃ f : X d → E, f 0 = 0 ∧
      ∀ (x : ℋ (X d)) y, y ≠ 0 → Cv x y → CvJet n u x f y := /-impl-/ by
  have hs0 : (d : ℝ) / 2 < s := by linarith [show (0 : ℝ) ≤ n by positivity]
  obtain ⟨t, ht, hts⟩ := exists_between hs
  have h i : ∃ w : X d → E, ∀ (x : ℋ (X d)) y, Cv x y → CvJet n (loc χ i u) x w y := by
    obtain ⟨M, hM⟩ := hu i
    obtain ⟨w, hw, hc⟩ := exists_cv_mem (Torus.isCompact_bd hs0 M) hM
    exact ⟨w, fun _ _ hx => cv_of_torus ht (hM.mono fun h => (h.lower hts.le).has)
      ((Torus.Bd.lower hw hts.le).has) (Torus.tendsto_of_pointwise hs0 hts hM
        (tendsto_pi_nhds.mp hc)) hx⟩
  choose w hw using h
  exact ⟨_, window_χ.glue_zero w, fun _ _ hy hx =>
    (cv_glue (v := fun i => loc χ i u) hw hy hx).congr (ev_glue_loc hy hx u) EventuallyEq.rfl⟩

/-! ## Sharper multiplier estimate for orders up to one -/

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

-- begin internal

open Torus HScale in
set_option backward.isDefEq.respectTransparency.types false in
private lemma multiplier (d : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (hs : |s| ≤ 1) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃g : X d → ℝ⦄ ⦃p q r⦄, Torus.Bd s f r →
      Torus.Per g → CBd 0 g p → CBd 1 g q →
      Torus.Bd s (fun x => g x • f x) (C * geom |s| p q * r) := by
  obtain ⟨C, hC, H⟩ := op_mulD_cBd d 1
  obtain ⟨a, ha, e⟩ : ∃ a, |a| ≤ 1 ∧ mix |s| 0 a = s := by
    rcases le_total 0 s with h | h
    · exact ⟨1, by simp, by simp [mix, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by simp [mix, abs_of_nonpos h]⟩
  refine ⟨C ^ |s|, by positivity, fun f g p q r hf hp h0 h1 => ?_⟩
  have cb {n b} (hg : CBd n g b) : CBdD n (fcr g) b := by
    apply CBdD.of_fc (fun x i => by simp [hp x i])
    simpa [Complex.ofRealCLM_norm] using hg.clm Complex.ofRealCLM
  have op := (cb h0).op_zero.interp_solid (H (s := a) (cb h1) (by simpa)) ⟨abs_nonneg s, hs⟩
  rw [e, geom, Real.mul_rpow hC.le h1.nonneg, mul_left_comm] at op
  refine bd_of_proj (fun x i => by simp [hp x i, hf.has.per x i])
    (h0.continuous.smul hf.has.cont) (fun L hL => ?_)
  simp only [map_smul, smul_eq_mul, fcr, Complex.ofReal_mul]
  rw [fc_mul (memLp_μ (by have := h0.continuous; fun_prop) _)
    (memLp_μ (by have := hf.has.cont; fun_prop) _)]
  exact op.bd (hf.proj_unit hL)

-- Reduce vector-valued multiplier to scalar multipliers via Auerbach basis

open HScale in
variable (d) in
private lemma multiplier_bilin (s : ℝ) (hs : |s| ≤ 1) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C > (0 : ℝ), ∀ ⦃u : X d → E⦄ ⦃v r p q⦄, Torus.Bd s u r →
      Torus.Per v → CBd 0 v p → CBd 1 v q →
      Torus.Bd s (fun x => B (u x) (v x)) (C * geom |s| p q * r) := by
  obtain ⟨C, hC, H⟩ := multiplier d G s hs
  let A j := B.flip (Auer.basis F j)
  refine ⟨(∑ j, C * ‖A j‖) + 1, by positivity, ?_⟩
  intro u v r p q hu hp h0 h1
  let term j x := Auer.proj F j (v x) • A j (u x)
  have e : (fun x => B (u x) (v x)) = ∑ j, term j := by
    funext x
    conv_lhs => rw [← Auer.sum (v x)]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [Auer.incl_apply, map_smul]; rfl
  have b j : Torus.Bd s (term j) (C * ‖A j‖ * geom |s| p q * r) := by
    have proj {n a} (h : CBd n v a) : CBd n (fun x => Auer.proj F j (v x)) a :=
      (h.clm _).mono (mul_le_of_le_one_left h.nonneg (Auer.proj_le F j))
    rw [mul_right_comm C, mul_assoc _ ‖A j‖]
    exact H (hu.clm (A j))
      (fun x m => congrArg (Auer.proj F j) (hp x m)) (proj h0) (proj h1)
  rw [e]
  refine (Torus.bd_sum (fun j _ => b j)).mono ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (geom_nonneg _ h0.nonneg h1.nonneg)) hu.nonneg

-- end internal

variable (d) in
/-- Order-`s` multiplication against a C¹ field. Cost interpolates
between sup bound `p` and first-order bound `q`, in particular
is small for `|s| < 1`, bounded C¹ and small sup norm. -/
lemma bd_bilin_lip (s : ℝ) (hs : |s| ≤ 1) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃g r q p⦄,
      Bd k s f r → Per k g → JetBd 1 g q →
      0 ≤ p → (∀ x, x ≠ 0 → ‖g x‖ ≤ p) →
      Bd k s (fun x => B (f x) (g x)) (C * p ^ (1 - |s|) * q ^ |s| * r) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := multiplier_bilin d s hs B
  obtain ⟨D, hD, J⟩ := (window_χBig (d := d)).jet_to_loc F 1
  refine ⟨C * D ^ |s|, by positivity, fun k f g r q p hf hp hg hp0 hb => ?_⟩
  let L := C * HScale.geom |s| p (D * q)
  have hL : 0 ≤ L := mul_nonneg hC.le (HScale.geom_nonneg _ hp0 (mul_nonneg hD.le hg.nonneg))
  have b i : Torus.Bd s (loc χ i (fun x => B (f x) (g x))) (L * locEnv s f i) := by
    rw [loc_bilin]
    exact H (hf.has.base i) (per_loc χBig i g)
      (CBd.zero_iff.mpr ⟨(J hg i).continuous, window_χBig.loc_le χBig_mem hp0 hb i⟩) (J hg i)
  have hper : Per k (fun x => B (f x) (g x)) :=
    fun x => congrArg₂ (fun a b => B a b) (hf.has.per x) (hp x)
  refine (bd_of_loc hper b).mono ?_
  rw [periodNorm_mul' k hL]
  refine (mul_le_mul_of_nonneg_left hf.le hL).trans ?_
  unfold L HScale.geom
  rw [Real.mul_rpow hD.le hg.nonneg, mul_right_comm C (D ^ |s|)]
  simp only [mul_assoc, le_refl]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
