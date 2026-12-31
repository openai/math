module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.PrefixEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Quads.Sparse
import OAI.Analysis.AsymptoticField.Symbol.Comp
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-! # Sparse quadrature for markers

Two derivatives of the lifted tube coordinates enter the marker,
in normalized form. We collect them into `pack` and show these data
have the multiscale form used in sparse quadrature. Then we compute
the marker as an observation of this data and check the necessary
symbol bounds. We include the general form `MarkerGrid` and also
the reduction in the case of lens loops.

This is the center-observation part of Paper I lines 14014–14175;
e.g., line 14272 for diffusion in a given frame. We obtain the
usable symbol-neighborhood hypotheses of the quadrature theorem
here; clients can use the resulting grid as a black box for various
averaging problems. The common interface works for the inverse
normalized matrix and for its derivative too (useful e.g. for
quadratic response). We do not need explicit angles or integral
formulas for differentiated columns.

Guide:

* `pack w j z`: position after `j` turns (lifted coordinates),
  velocity, acceleration. The latter two are longitude derivatives
  of orders 1 and 2 after normalization, i.e. after dividing by
  `Z j` and `(Z j)^2`. Each level `k < j` contributes small-scale
  transverse corrections (`bit`) with the `X` and `Y` contraction
  factors. `Model.lamina` confirms the form.
* `read_eq`: a smooth `readout` near the data. For matrices we use
  adjugate pointwise, giving the true inverse upon substitution
  for actual loops by unit determinant along the data, but avoiding any
  neighborhood invertibility questions. Differentiate the whole
  adjugate formula.
* `Trial.readout_symbol`, `Trial.compose_symbol`: the readout
  of packed data is a symbol in a neighborhood of the trajectory,
  so tests on markers pull back to symbols there. Combining with
  `Lamina` we obtain a grid that works for all times/levels in
  prescribed budgets.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.Quadrature OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Lens

open scoped Topology FastVector
open VortexWinding Filter
open Symbol hiding Depth

/-! ## The grid -/

/-- Auxiliary choices at a given point during winding:
number of turns, inverse spatial scale of the tube, and a post-motion
(e.g. an in-progress next turn). -/
structure Feeder where
  j : ℕ
  τ : ℝ
  post : Motion
  t : ℝ

instance : Inhabited Feeder := ⟨⟨0, 1, Motion.refl, 0⟩⟩

namespace Feeder

variable (f : Feeder) (w : Single)

/-- Actual pose in input coordinates aligned with the winding.
`σ` is initial phase; `x` is in physical length units. -/
def showAt (σ : ℝ) (x : R3) : R3 :=
  f.post f.t (f.τ⁻¹ • w.chart f.j (f.τ • x + σ • unitVec 2))

def ninv (σ z : ℝ) : Mat 3 3 :=
  adjug (fderiv ℝ (f.showAt w σ) (z • unitVec 2) * wDiag w f.j)

/-- Inverse normalized frame and normalized longitudinal derivative,
on axis. -/
def mark (σ z : ℝ) : Mark :=
  (f.ninv w σ z, (w.Z f.j)⁻¹ • deriv (f.ninv w σ) z)

/-- Bounded auxiliary parameters at a given scale. -/
structure Fits (f : Feeder) (J : ℕ) (S : ℝ) : Prop where
  index : f.j ≤ J
  pos : 0 < f.τ
  tau : f.τ ≤ S
  inv : f.τ⁻¹ ≤ S
  post : f.post.Bound S

end Feeder

/-- After phase averaging on the `n`-point grid, any longitudinal
shift is invisible to all powers of the principal scale. Here we
test any function with suitable symbol control near the marker
values at the origin (for arbitrary phase). -/
structure MarkerGrid [Scale] (w : RepresentativeSequence Single)
    (J : RepresentativeSequence ℕ) (s : ℝ) (n : RepresentativeSequence ℕ) : Prop where
  pos : Ev i, 0 < n i
  small : Ev i, (n i : ℝ) ≤ scalePower (10 ^ 9 * s) i
  test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {S : RepresentativeSequence ℝ} {f : RepresentativeSequence Feeder}
        {H : RepresentativeSequence (Mark → E)} {b : ℝ}
      (hS : S ≼ scalePower s)
      (hf : Ev i, (f i).Fits (J i) (S i))
      (sym : ∀ (σ : RepresentativeSequence ℝ) (x : RepresentativeSequence Mark),
        (fun i => x i - (f i).mark (w i) (σ i) 0) ≺ scalePower (-(10 ^ 4 * s)) →
        SymbolAt (scalePower (-(10 ^ 4 * s))) H x (scalePower b))
      (z : RepresentativeSequence ℝ) :
    Rapid (fun i =>
      Trapezoidal.avg (n i) (fun σ => H i ((f i).mark (w i) σ (z i))) -
      Trapezoidal.avg (n i) (fun σ => H i ((f i).mark (w i) σ 0)))

/-! ## Feeding the grid

The actual frame can be represented by a common
`Feeder` observation, independent of the axes used. We also
do this in rescaled label coordinates, for the purifier.
-/

/-- Feeder observation of a normalized forward frame, in
rescaled input coordinates. -/
lemma Feeder.read {w : Single} (f : Feeder) {O : Axes} {σ : ℝ}
    {h : ℝ} (pos : 0 < h) {x : R3} {g : R3 → R3}
    (diff : DifferentiableAt ℝ g x)
    (pose : g =ᶠ[𝓝 x] fun y => f.showAt w σ (O.symm (h • y))) :
    fderiv ℝ g x * (h⁻¹ • (wDepth w f.j O).stretch) =
      fderiv ℝ (f.showAt w σ) (O.symm (h • x)) * wDiag w f.j := by
  let L := h⁻¹ • (O : Mat 3 3)
  let y := O.symm (h • x)
  have ly : L y = x := by
    change h⁻¹ • O (O.symm (h • x)) = x
    rw [O.apply_symm_apply, inv_smul_smul₀ pos.ne']
  have germ : f.showAt w σ =ᶠ[𝓝 y] g ∘ L := by
    have lim : Tendsto L (𝓝 y) (𝓝 x) := ly ▸ L.continuous.tendsto y
    filter_upwards [lim.eventually pose] with z hz
    rw [Function.comp_apply, hz, show L z = h⁻¹ • O z from rfl,
      smul_inv_smul₀ pos.ne', O.symm_apply_apply]
  have d : DifferentiableAt ℝ g (L y) := ly.symm ▸ diff
  rw [stretch_wDepth, germ.fderiv_eq, (d.hasFDerivAt.comp y L.hasFDerivAt).fderiv, ly]
  rfl

/-- Cartesian coordinates and the full marker on the axis. -/
lemma Feeder.axis {w : Single} (f : Feeder) (h : w.Base) {F : Motion} {t : ℝ}
    {O : Axes} (o : Proper O) {σ z : ℝ}
    (pose : F t =ᶠ[𝓝 (O (z • unitVec 2))] fun x => f.showAt w σ (O.symm x)) :
    (wDepth w f.j O).marker F t z = f.mark w σ z := by
  let atZ (s : ℝ) := O (s • unitVec 2)
  have lim : ContinuousAt atZ z := O.continuous.continuousAt.comp
    (continuousAt_id.smul continuousAt_const)
  have g : (fun s => (wDepth w f.j O).ninv F t (atZ s)) =ᶠ[𝓝 z] f.ninv w σ := by
    filter_upwards [lim.eventually (eventually_eventually_nhds.mpr pose)] with s hs
    have read := f.read (w := w) (σ := σ) (O := O) one_pos (F.diff t (atZ s)) (by simpa)
    simp only [inv_one, one_smul, atZ, O.symm_apply_apply] at read
    rw [(ordered_wDepth h _ _).ninv_eq_adjug o, Depth.njac_eq, Motion.D, read]
    rfl
  exact Prod.ext g.self_of_nhds (congrArg ((w.Z f.j)⁻¹ • ·) g.deriv_eq)

/-- Alignment during winding. -/
def Loop.Fed (L : Loop) (R S : ℝ) (J : ℕ) (w : Single) : Prop :=
  ∀ t ∈ Loop.middle, ∃ f : Feeder, f.Fits J S ∧
    ∀ O, Proper O → ∀ σ z, |z| ≤ R → L.mark O σ t z = f.mark w σ z

lemma MarkerGrid.marked [Scale] {w : RepresentativeSequence Single}
    {J : RepresentativeSequence ℕ} {s : ℝ} {n : RepresentativeSequence ℕ}
    {L : RepresentativeSequence Loop} {R S : RepresentativeSequence ℝ} (g : MarkerGrid w J s n)
    (hS : S ≼ scalePower s)
    (h : Ev i, (L i).Fed (R i) (S i) (J i) (w i)) : Marked L R s n := by
  refine ⟨g.pos, g.small, ?_⟩
  intro E _ _ _ t z O H b good sym
  have : Ev i, ∃ f : Feeder, f.Fits (J i) (S i) ∧ ∀ σ,
      (L i).mark (O i) σ (t i) 0 = f.mark (w i) σ 0 ∧
      (L i).mark (O i) σ (t i) (z i) = f.mark (w i) σ (z i) := by
    filter_upwards [h, good] with i hi gi
    obtain ⟨f, hf, eq⟩ := hi _ gi.2.1
    have zero : |(0 : ℝ)| ≤ R i := (abs_zero).trans_le ((abs_nonneg _).trans gi.2.2)
    exact ⟨f, hf, fun σ => ⟨eq _ gi.1 σ _ zero, eq _ gi.1 σ _ gi.2.2⟩⟩
  obtain ⟨f, hf⟩ := this.choice
  refine (g.test (H := H) (b := b) hS (hf.mono fun _ hf => hf.1) ?_ z).congr ?_
  · rintro σ x ⟨ε, hε, hx⟩
    refine sym σ x ⟨ε, hε, ?_⟩
    filter_upwards [hx, hf] with i hxi hfi
    rw [(hfi.2 _).1]
    exact hxi
  · filter_upwards [hf] with i hfi
    simp only [fun σ => (hfi.2 σ).1, fun σ => (hfi.2 σ).2]

end VorticityPreparation.LocalizedVorticity.Lens
end

noncomputable section
namespace VorticityPreparation.LocalizedVorticity.Lens.Marker

open VortexWinding Filter
open scoped ContDiff FastVector
open Symbol hiding Depth

/-! ## Packing the data -/

abbrev Pair := R3 × R3
abbrev Pack := Pair × R3

def per : Pack := ((unitVec 2, 0), 0)
def slide : Pack := ((0, unitVec 2), 0)

section
variable (w : Single) (j k : ℕ)

def pos (x : ℝ) : R3 :=
  (w.X (j - 1 - k) * w.c x 0) • unitVec 0 + (w.Y (j - 1 - k) * w.c x 1) • unitVec 1

def step (g : ℝ → R3) (x : ℝ) : R3 :=
  (w.Z k / w.Z j) • deriv g x

def vel := step w j k (pos w j k)
def acc := step w j k (vel w j k)

def bit (x : ℝ) : Pack :=
  ((pos w j k x, vel w j k x), acc w j k x)

def pack (z : ℝ) : Pack :=
  slide + (w.Z j * z) • per +
  ∑ k ∈ Finset.range j, bit w j k (w.Z k * z)

def lateral (a b : ℝ) : Mat 3 3 :=
  matDiag ![a, b, 0]

lemma turns (y : R3) :
    w.turns j y = lateral (w.X j) (w.Y j) y + (pack w j (y 2)).1.1 := by
  ext i
  fin_cases i <;>
    simp [w.turns_fst, w.turns_snd, w.turns_thd, lateral, pack, slide, per,
      Prod.fst_sum, bit, pos, WithLp.ofLp_sum, Finset.sum_apply, Single.Z]

lemma position (z : ℝ) :
    (pack w j z).1.1 = w.turns j (z • unitVec 2) := by
  rw [turns]
  simp [lateral, matDiag_unitVec]

lemma bit_periodic (h : w.Base) : Function.Periodic (bit w j k) 1 := by
  have step_periodic (g) (hg : Function.Periodic g 1) :
      Function.Periodic (step w j k g) 1 := by
    intro x
    rw [step, step, deriv, deriv, periodic_fderiv (h := hg) ℝ]
  have hp : Function.Periodic (pos w j k) 1 := fun x => by rw [pos, pos, h.periodic]
  have hv : Function.Periodic (vel w j k) 1 := step_periodic _ hp
  have ha : Function.Periodic (acc w j k) 1 := step_periodic _ hv
  intro x
  rw [bit, bit, hp, hv, ha]

variable {w} {J : ℕ} {P : ℝ}

lemma deriv_posvel (h : w.Law J P) (z : ℝ) :
    HasDerivAt (fun t => (pack w j t).1)
      (w.Z j • ((pack w j z).1.2, (pack w j z).2)) z := by
  have hc : ContDiff ℝ ∞ w.c :=
    contDiff_infty.mpr fun _ => contDiff_iff_contDiffAt.mpr fun _ => (h.c_jet _ _).smooth
  have hp (k) : ContDiff ℝ ∞ (pos w j k) := by unfold pos; fun_prop
  have hv (k) : ContDiff ℝ ∞ (vel w j k) := by
    unfold vel step
    apply contDiff_const.fun_smul
    exact ContDiff.deriv' (by simpa using hp k)
  have hn := (one_pos.trans_le (h.Z_one j)).ne'
  have lin (c : ℝ) : HasDerivAt (fun t => c * t) c z := by
    simpa using (hasDerivAt_id' z).const_mul c
  have hd (k) (g) (hg : ContDiff ℝ ∞ g) :
      HasDerivAt (fun t => g (w.Z k * t)) (w.Z j • step w j k g (w.Z k * z)) z := by
    rw [step, smul_smul, mul_div_cancel₀ _ hn]
    exact (hg.differentiable (by simp) _).hasDerivAt.scomp z (lin _)
  apply HasDerivAt.prodMk <;>
    simp [pack, Prod.fst_sum, Prod.snd_sum, bit, slide, per, smul_add, Finset.smul_sum]
  · exact ((lin _).smul_const _).add (HasDerivAt.fun_sum fun k _ => hd k _ (hp k))
  · exact HasDerivAt.fun_sum fun k _ => hd k _ (hv k)

lemma near_position (h : w.Base) {x : R3} {z : ℝ} (hx : ‖x - (pack w j z).1.1‖ ≤ 1 / 2) :
    x ∈ ctube 1 1 := by
  rw [position] at hx
  have hin : w.turns j (z • unitVec 2) ∈ tube (1 / 2) (1 / 2) := by
    cases j with
    | zero => simp [tube]
    | succ j => exact h.turns_half (Nat.succ_pos j) (by simp [ctube])
  let y := w.turns j (z • unitVec 2)
  have bound (i) (hi : |y i| < 1 / 2) : |x i| ≤ 1 := by
    calc
      _ ≤ |x i - y i| + |y i| := by simpa using abs_add_le (x i - y i) (y i)
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (((x - y).norm_apply_le i).trans hx) hi.le
      _ = _ := by norm_num
  exact ⟨bound 0 hin.1, bound 1 hin.2⟩

end

/-! ## The contraction envelope -/

def degree (w : Single) := w.d * w.e
@[simp] lemma degree_cast (w : Single) : (degree w : ℝ) = w.m := Nat.cast_mul ..

abbrev rate (w : Single) := Quads.shrink (1 / 9) (degree w)

lemma lateral_rate {w : Single} (h : w.Base) (aspect : w.d ≤ w.e ^ 8) (j k : ℕ) :
    |w.X (j - 1 - k)| ≤ rate w j k ∧ |w.Y (j - 1 - k)| ≤ rate w j k := by
  have asp : (w.d : ℝ) ≤ (w.e : ℝ) ^ 8 := by exact_mod_cast aspect
  have aux (c : ℝ) (hc : (w.e : ℝ) ≤ c) :
      ((w.b * c) ^ (j - 1 - k))⁻¹ ≤ rate w j k := by
    rw [rate, Quads.shrink, degree_cast, ← Real.rpow_natCast_mul h.m_pos.le, mul_comm _ (-_),
      Real.rpow_mul_natCast h.m_pos.le, ← inv_pow]
    unfold Single.m
    apply pow_le_pow_left₀ <;> pay [hc, asp, h.d_one, h.e_one, h.b_one]
  rw [abs_of_pos (h.X_pos _), abs_of_pos (h.Y_pos _)]
  exact ⟨aux _ h.e_le_d, aux _ le_rfl⟩

/-! ## Symbols -/

section
variable [Scale]

lemma from_budget {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : RepresentativeSequence (E → F)} {x : RepresentativeSequence E}
    {s : ℝ} {B : RepresentativeSequence ℝ} (hb : B ≼ scalePower s) (hp : Ev i, 1 ≤ B i)
    (h : Ev i, ∀ k, JetBoundAt k 2 (B i)⁻¹ (f i) (x i) (B i)) :
    SymbolAt (scalePower (-s)) f x (scalePower s) := by
  have h' : GJetAt .std 2 (scalePower (-s)) f x (scalePower s) := by
    refine .of_jetAt fun k _ ε hε => ?_
    filter_upwards [hb ε hε, hp, h] with i b p hi
    refine ((hi (k i)).shrink ?_).weaken ((le_abs_self _).trans b)
    rw [abs_scalePower, scalePower_neg, Pi.inv_apply]
    pay [b, p, scalePower_pos s i, scalePower_pos ε i]
  exact GJetAt.of_std le_rfl (fun _ => h'.smooth _) (fun _ => h'.iter_std)

structure Model (w : RepresentativeSequence Single)
    (J : RepresentativeSequence ℕ) (P : RepresentativeSequence ℝ) : Prop where
  law : Ev i, (w i).Law (J i) (P i)
  aspect : Ev i, (w i).d ≤ (w i).e ^ 8
  small : P ≼ 1

namespace Model

variable {w : RepresentativeSequence Single} {J : RepresentativeSequence ℕ}
  {P : RepresentativeSequence ℝ} (m : Model w J P)
include m

lemma base : Ev i, (w i).Base := m.law.mono fun _ h => h.toBase
lemma one : Ev i, 1 ≤ P i := m.law.mono fun _ h => h.one_le

lemma degree_ge : Ev i, 2 ≤ degree (w i) :=
  m.base.mono fun _ h => h.d_ge.trans (Nat.le_mul_of_pos_right _ h.e_pos)

lemma m_small : (fun i => (w i).m) ≼ 1 := by
  refine m.small.mono' ?_
  filter_upwards [m.law] with i hi
  rw [Real.norm_of_nonneg hi.m_pos.le]
  exact hi.m_le

lemma c_symbol (z : RepresentativeSequence ℝ) : SymbolAt 1 (fun i => (w i).c) z 1 := by
  simpa using from_budget (x := z) (f := fun i => (w i).c) (s := 0)
    (by simpa using m.small) m.one (m.law.mono fun _ h _ => h.c_jet ..)

omit m in
lemma volumeCoordinates_symbol {x : RepresentativeSequence R3} (hx : Ev i, x i ∈ ctube 1 1) :
    SymbolAt 1 (fun _ => volumeCoordinates) x 1 := by
  obtain ⟨B, b, jet⟩ :=
    ((eventually_ge_atTop 1).and
      (jetOn_volumeCoordinates 1 (one_lt_two.trans_le Real.two_le_pi))).exists
  simpa using from_budget (x := x) (f := fun _ => volumeCoordinates) (s := 0)
    (by simpa using Growth.const B) (holds_of_all fun _ => b)
    (hx.mono fun _ hx k => jet k _ hx)

lemma bit_symbol {j k : RepresentativeSequence ℕ}
    (hk : Ev i, k i < j i) (z : RepresentativeSequence ℝ) :
    SymbolAt 1 (fun i => bit (w i) (j i) (k i)) z (fun i => rate (w i) (j i) (k i)) := by
  let r : RepresentativeSequence ℝ := fun i => rate (w i) (j i) (k i)
  have hx : (fun i => (w i).X (j i - 1 - k i)) ≼ r := by
    apply Growth.of_le'
    filter_upwards [m.base, m.aspect] with i hi ha
    exact (lateral_rate hi ha _ _).1
  have hy : (fun i => (w i).Y (j i - 1 - k i)) ≼ r := by
    apply Growth.of_le'
    filter_upwards [m.base, m.aspect] with i hi ha
    exact (lateral_rate hi ha _ _).2
  have hp : SymbolAt 1 (fun i => pos (w i) (j i) (k i)) z r := by
    have c := m.c_symbol z
    unfold pos
    simpa only [mul_one] using
      (((GJetAt.const hx).mul (c.projLp 0)).smul (.const (Growth.const (unitVec 0 : R3)))).add
      (((GJetAt.const hy).mul (c.projLp 1)).smul (.const (Growth.const (unitVec 1 : R3))))
  have hz : (fun i => (w i).Z (k i) / (w i).Z (j i)) ≼ 1 := by
    apply Growth.of_le'
    filter_upwards [m.base, hk] with i hi hki
    have hzj := one_pos.trans_le (hi.Z_one (j i))
    have hzk := one_pos.trans_le (hi.Z_one (k i))
    rw [Real.norm_of_nonneg (div_pos hzk hzj).le]
    exact (div_le_one hzj).mpr (pow_le_pow_right₀ hi.m_one hki.le)
  have step' {g : RepresentativeSequence (ℝ → R3)} (hg : SymbolAt 1 g z r) :
      SymbolAt 1 (fun i => step (w i) (j i) (k i) (g i)) z r := by
    have hd := hg.fderiv_std (holds_of_all fun _ => one_ne_zero)
    unfold step deriv
    simpa only [div_one, mul_one, one_mul] using
      (GJetAt.const hz).smul (hd.clm_apply (.const (Growth.const (1 : ℝ))))
  exact (hp.prodMk (step' hp)).prodMk (step' (step' hp))

def lamina (j : RepresentativeSequence ℕ) :
    Quads.Lamina (fun i => degree (w i)) j (1 / 9) (fun _ => per)
      (fun i => pack (w i) (j i)) where
  small := Growth.const _
  v := fun _ => slide
  f := fun i => bit (w i) (j i)
  rep := holds_of_all fun _ _ => by simp [pack, Single.Z]
  per := m.base.mono fun _ h _ _ => bit_periodic _ _ _ h
  sym _ hk z := m.bit_symbol hk z

lemma centered {j : RepresentativeSequence ℕ} (hj : Ev i, j i ≤ J i) (z : RepresentativeSequence ℝ) :
    (fun i => pack (w i) (j i) (z i) - ((w i).Z (j i) * z i) • per) ≼ 1 := by
  have eq (x y : Pack) : slide + x + y - x = slide + y := by
    rw [add_right_comm, add_sub_cancel_right]
  simp only [pack, eq]
  refine (Growth.const slide).add ((Growth.sum_internal_const (A := 1) ?_).trans ?_)
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine (m.bit_symbol hk _).value.trans (Growth.of_le' ?_)
    filter_upwards [m.base] with i hi
    rw [Real.norm_eq_abs]
    exact Quads.shrink_le (by norm_num) (by simpa using hi.m_one) _ _
  · refine m.small.mono' ?_
    filter_upwards [m.law, hj] with i hi hji
    rw [Finset.card_range, Pi.one_apply, one_mul, Real.norm_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr hji).trans hi.J_le

lemma near {j : RepresentativeSequence ℕ} (hj : Ev i, j i ≤ J i)
    {z : RepresentativeSequence ℝ} {x : RepresentativeSequence Pack}
    (hx : (fun i => x i - pack (w i) (j i) (z i)) ≺ 1) :
    (Ev i, (x i).1.1 ∈ ctube 1 1) ∧ (fun i => (x i).1.2) ≼ 1 ∧ (fun i => (x i).2) ≼ 1 := by
  have hc : (fun i => x i - ((w i).Z (j i) * z i) • per) ≼ 1 :=
    (hx.growth.add (m.centered hj z)).congr (holds_of_all fun _ => sub_add_sub_cancel ..)
  refine ⟨?_, hc.mono ?_, hc.mono ?_⟩
  · have half : (1 : RepresentativeSequence ℝ) ≼ (fun _ => 1 / 2) :=
      BoundedBy.growth ⟨2, by norm_num, holds_of_all fun _ => by norm_num⟩
    filter_upwards [m.base, (hx.trans_growth half).lt] with i hi hxi
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hxi
    exact near_position (z := z i) (j i) hi
      ((norm_fst_le _).trans ((norm_fst_le _).trans hxi.le))
  · refine holds_of_all fun i => ?_
    apply le_trans _ (norm_fst_le _)
    apply le_trans _ (norm_snd_le _)
    simp [per]
  · refine holds_of_all fun i => ?_
    apply le_trans _ (norm_snd_le _)
    simp [per]

end Model
end

/-! ## Reading the marker from the data

`walk` finishes the path after turning. We observe the inverse normalized
frame (`sight`) using position and velocity; differentiating this observation
also gives the second component of the marker.
-/

section

def col : R3 →L[ℝ] Mat 3 3 :=
  ContinuousLinearMap.smulRightL ℝ R3 R3 (EuclideanSpace.proj 2)

lemma col_apply (v x : R3) : col v x = x 2 • v := rfl

variable (w : Single) (f : Feeder)

def walk (p : R3) : R3 :=
  f.post f.t ((f.τ⁻¹ * w.L ^ f.j) • volumeCoordinates p)

def basis (v : R3) : Mat 3 3 :=
  f.τ • (((w.b ^ f.j)⁻¹) • lateral 1 1 + col v)

def sight (q : Pair) : Mat 3 3 :=
  adjug (fderiv ℝ (walk w f) q.1 * basis w f q.2)

def readout (x : Pack) : Mark :=
  (sight w f x.1, f.τ • fderiv ℝ (sight w f) x.1 (x.1.2, x.2))

lemma sight_per : Function.Periodic (sight w f) per.1 := by
  have pc : Function.Periodic volumeCoordinates per.1.1 := by
    have h : per.1.1 = period 1 := by ext i; fin_cases i <;> simp [per, period]
    rw [h]
    exact fun p => volumeCoordinates_add_period p 1
  have pw : Function.Periodic (walk w f) per.1.1 := by
    intro p
    rw [walk, walk, pc]
  intro q
  rw [sight, sight, Prod.fst_add, Prod.snd_add, periodic_fderiv (h := pw) ℝ]
  simp [per]

lemma periodic : Function.Periodic (readout w f) per := by
  intro x
  rw [readout, readout, Prod.fst_add, sight_per, periodic_fderiv (h := (sight_per w f)) ℝ]
  simp [per]

def raw (j : ℕ) (v : R3) : Mat 3 3 :=
  lateral (w.X j) (w.Y j) + col (w.Z j • v)

variable {w} {J : ℕ} {P : ℝ}

lemma turns_deriv (h : w.Law J P) (j : ℕ) (y : R3) :
    HasFDerivAt (w.turns j) (raw w j (pack w j (y 2)).1.2) y := by
  rw [funext (turns w j)]
  have he := (deriv_posvel j h (y 2)).hasFDerivAt.fst
  let proj : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hu := HasFDerivAt.comp y (f := fun y : R3 => y 2) he proj.hasFDerivAt
  refine (lateral _ _).hasFDerivAt.add (hu.congr_fderiv ?_)
  apply ContinuousLinearMap.ext
  intro x
  rw [col_apply]
  rfl

lemma scale_raw (h : w.Base) (v : R3) :
    raw w f.j v * wDiag w f.j = (w.b ^ f.j)⁻¹ • lateral 1 1 + col v := by
  apply ContinuousLinearMap.ext
  intro x
  unfold raw
  rw [mul_apply_eq_comp, add_apply, add_apply, smul_apply, col_apply, col_apply]
  have hd := (one_pos.trans_le h.d_one).ne'
  have he := (one_pos.trans_le h.e_one).ne'
  congr 1
  · ext i
    fin_cases i <;>
      simp [lateral, wDiag, Single.X, Single.Y, mul_pow, -mul_inv_rev, mul_inv, mul_assoc, hd, he]
  · have hz := (one_pos.trans_le (h.Z_one f.j)).ne'
    simp [wDiag, smul_smul, mul_right_comm _ (x 2), hz]

lemma ninv_sight (h : w.Law J P)
    (dw : ∀ t, DifferentiableAt ℝ (walk w f) (pack w f.j t).1.1) (σ z : ℝ) :
    f.ninv w σ z = sight w f (pack w f.j (f.τ * z + σ)).1 := by
  let t := f.τ * z + σ
  let u : R3 → R3 := fun x => f.τ • x + σ • unitVec 2
  let x := z • (unitVec 2 : R3)
  have ux : u x = t • unitVec 2 := by simp [u, x, t, smul_smul, add_smul]
  have ux' : u x 2 = t := by simp [ux]
  have ht : (w.turns f.j ∘ u) x = (pack w f.j t).1.1 := by
    rw [Function.comp_apply, ux, position]
  have eq : f.showAt w σ = walk w f ∘ (w.turns f.j ∘ u) := by
    funext y
    rw [Feeder.showAt, Single.chart, smul_smul]
    rfl
  have hu : HasFDerivAt u (f.τ • (1 : Mat 3 3)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul f.τ).add_const (σ • unitVec 2)
  have hw : DifferentiableAt ℝ (walk w f) ((w.turns f.j ∘ u) x) := ht ▸ dw t
  have hd := hw.hasFDerivAt.comp x ((turns_deriv h _ _).comp x hu)
  rw [Feeder.ninv, eq, hd.fderiv, ht, ux', sight, basis, ← scale_raw f h.toBase]
  apply congrArg adjug
  apply ContinuousLinearMap.ext
  intro y
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  rfl

lemma read_eq (h : w.Law J P)
    (dw : ∀ t, DifferentiableAt ℝ (walk w f) (pack w f.j t).1.1)
    (ds : ∀ t, DifferentiableAt ℝ (sight w f) (pack w f.j t).1)
    (σ z : ℝ) :
    f.mark w σ z = readout w f (pack w f.j (f.τ * z + σ)) := by
  have hi : HasDerivAt (fun y => f.τ * y + σ) f.τ z := by
    simpa using ((hasDerivAt_id' z).const_mul f.τ).add_const σ
  have ho := (ds _).hasFDerivAt.comp_hasDerivAt z ((deriv_posvel f.j h _).scomp z hi)
  have he : f.ninv w σ =
      sight w f ∘ ((fun t => (pack w f.j t).1) ∘ (fun y => f.τ * y + σ)) :=
    funext (ninv_sight f h dw σ)
  rw [Feeder.mark, he, ho.deriv, map_smul, map_smul,
    smul_comm, inv_smul_smul₀ (one_pos.trans_le (h.Z_one _)).ne']
  rfl

end

/-! ## Observation symbols -/

variable [Scale]

structure Trial (w : RepresentativeSequence Single)
    (J : RepresentativeSequence ℕ) (P : RepresentativeSequence ℝ) (s : ℝ)
    (S : RepresentativeSequence ℝ) (f : RepresentativeSequence Feeder) :
    Prop extends Model w J P where
  pos : 0 < s
  budget : S ≼ scalePower s
  fit : Ev i, (f i).Fits (J i) (S i)

namespace Trial

variable {w : RepresentativeSequence Single} {J : RepresentativeSequence ℕ} {P :
  RepresentativeSequence ℝ} {s : ℝ} {S : RepresentativeSequence ℝ} {f : RepresentativeSequence Feeder}
variable (h : Trial w J P s S f)
include h

lemma depth : Ev i, (f i).j ≤ J i := h.fit.mono fun _ hi => hi.index

lemma tau : (fun i => (f i).τ) ≼ scalePower s := by
  refine h.budget.mono' ?_
  filter_upwards [h.fit] with i hi
  rw [Real.norm_of_nonneg hi.pos.le]
  exact hi.tau

/-- Common radius in the calculations. -/
lemma radius : scalePower (-2 * s) ≼ 1 := by
  rw [← scalePower_zero]
  exact growth_scalePower (by tiny_linarith only [h.pos])

lemma walk_symbol {x : RepresentativeSequence R3} (hx : Ev i, x i ∈ ctube 1 1) :
    SymbolAt (scalePower (-2 * s)) (fun i => walk (w i) (f i)) x (scalePower s) := by
  let u : RepresentativeSequence (R3 → R3) :=
    fun i p => ((f i).τ⁻¹ * (w i).L ^ (f i).j) • volumeCoordinates p
  have ht : (fun i => (f i).τ⁻¹) ≼ scalePower s := by
    refine h.budget.mono' ?_
    filter_upwards [h.fit] with i hi
    rw [Real.norm_of_nonneg (inv_pos.mpr hi.pos).le]
    exact hi.inv
  have hL : (fun i => (w i).L ^ (f i).j) ≼ 1 := by
    refine h.small.mono' ?_
    filter_upwards [h.law, h.depth] with i hi hji
    rw [Real.norm_of_nonneg (pow_pos hi.L_pos _).le]
    exact hi.L_pow_le hji
  have hu : SymbolAt 1 u x (scalePower s) := by
    simpa only [mul_one, Pi.mul_apply] using
      (GJetAt.const (ht.mul hL)).smul (Model.volumeCoordinates_symbol hx)
  have high := hu.rescale h.radius
  rw [mul_one, ← scalePower_add, show -2 * s + s = -s by tiny_linarith] at high
  have hd : SymbolAt (scalePower (-s)) (fun i => (f i).post.disp)
      (fun i => ((f i).t, u i (x i))) (scalePower s) := by
    refine from_budget h.budget (h.fit.mono fun _ hi => hi.post.one_le) ?_
    filter_upwards [h.fit] with i hi
    intro k
    rw [← one_div]
    exact hi.post.fwd k _
  refine ((hd.comp (f := fun i y => ((f i).t, u i y))
    ((HAt.const (fun i => (f i).t)).prodMk high)).add
    (hu.shrink h.radius)).congr ?_
  exact holds_of_all fun _ => Eventually.of_forall fun _ => (sub_add_cancel ..).symm

lemma sight_symbol {x : RepresentativeSequence Pair} (hx : Ev i, (x i).1 ∈ ctube 1 1)
    (hv : (fun i => (x i).2) ≼ 1) :
    SymbolAt (scalePower (-2 * s)) (fun i => sight (w i) (f i)) x (scalePower (8 * s)) := by
  have d := (h.walk_symbol hx).fderiv_std (holds_of_all fun _ => (scalePower_pos ..).ne')
  rw [← scalePower_sub] at d
  have dg := d.comp (f := fun _ => Prod.fst) HAt.id.fst
  have snd : SymbolAt (scalePower (-2 * s)) (fun _ => Prod.snd) x 1 :=
    ⟨HAt.id.snd.weaken h.radius, hv⟩
  have hb : (fun i => ((w i).b ^ (f i).j)⁻¹) ≼ 1 := by
    apply Growth.of_le'
    filter_upwards [h.law] with i hi
    rw [Real.norm_of_nonneg (inv_pos.mpr (pow_pos hi.b_pos _)).le]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hi.b_one)
  have hv0 := hb.smul (Growth.const (lateral 1 1))
  rw [one_mul] at hv0
  have bv : SymbolAt (scalePower (-2 * s)) (fun i q => basis (w i) (f i) q.2) x (scalePower s) := by
    unfold basis
    simpa only [mul_one] using (GJetAt.const h.tau).smul
      ((GJetAt.const hv0).add (snd.map_const col))
  have mat := dg.mul bv
  have adj := mat.bilin_const mat (adjug₃CLM ℝ)
  unfold sight
  simpa only [adjug₃CLM_self, ← scalePower_add,
    show s - -2 * s + s + (s - -2 * s + s) = 8 * s by tiny_linarith] using adj

lemma reads :
    Ev i, ∀ σ z, (f i).mark (w i) σ z =
      readout (w i) (f i) (pack (w i) (f i).j ((f i).τ * z + σ)) := by
  have hd : Ev i, ∀ t, DifferentiableAt ℝ (walk (w i) (f i)) (pack (w i) (f i).j t).1.1 ∧
      DifferentiableAt ℝ (sight (w i) (f i)) (pack (w i) (f i).j t).1 := by
    nonstandard
    intro t
    have hx : (fun i => pack (w i) (f i).j (t i) - pack (w i) (f i).j (t i)) ≺ 1 := by
      exact ⟨1, one_pos, holds_of_all fun _ => by simp [scalePower_pos]⟩
    obtain ⟨hp, hv, -⟩ := h.toModel.near h.depth hx
    exact ⟨(h.walk_symbol hp).differentiableAt (Depth.const_mem_std 1),
      (h.sight_symbol hp hv).differentiableAt (Depth.const_mem_std 1)⟩
  filter_upwards [hd, h.law] with i hdi hi
  exact read_eq _ hi (fun t => (hdi t).1) (fun t => (hdi t).2)

lemma readout_symbol {z : RepresentativeSequence ℝ} {x : RepresentativeSequence Pack}
    (hx : (fun i => x i - pack (w i) (f i).j (z i)) ≺ 1) :
    SymbolAt (scalePower (-2 * s)) (fun i => readout (w i) (f i)) x (scalePower (11 * s)) := by
  obtain ⟨hp, hv, ha⟩ := h.toModel.near h.depth hx
  have j := h.sight_symbol (x := fun i => (x i).1) hp hv
  have d := j.fderiv_std (holds_of_all fun _ => (scalePower_pos ..).ne')
  rw [← scalePower_sub] at d
  have vi : SymbolAt (scalePower (-2 * s)) (fun _ y => y.1.2) x 1 :=
    ⟨HAt.id.fst.snd.weaken h.radius, hv⟩
  have ai : SymbolAt (scalePower (-2 * s)) (fun _ => Prod.snd) x 1 :=
    ⟨HAt.id.snd.weaken h.radius, ha⟩
  refine ((j.comp (f := fun _ => Prod.fst) HAt.id.fst).weaken
    (growth_scalePower (by tiny_linarith only [h.pos]))).prodMk ?_
  have dj := (GJetAt.const h.tau).smul
    ((d.comp (f := fun _ => Prod.fst) HAt.id.fst).clm_apply (vi.prodMk ai))
  rw [mul_one, ← scalePower_add, show s + (8 * s - -2 * s) = 11 * s by tiny_linarith] at dj
  exact dj

lemma compose_symbol {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : RepresentativeSequence (Mark → E)} {b : ℝ}
      {z : RepresentativeSequence ℝ} {x : RepresentativeSequence Pack}
    (sym : ∀ y : RepresentativeSequence Mark,
      (fun i => y i - (f i).mark (w i) (z i) 0) ≺ scalePower (-(10 ^ 4 * s)) →
      SymbolAt (scalePower (-(10 ^ 4 * s))) H y (scalePower b))
    (hx : (fun i => x i - pack (w i) (f i).j (z i)) ≺ scalePower (-(20000 * s))) :
    SymbolAt (scalePower (-(20000 * s))) (fun i => H i ∘ readout (w i) (f i)) x (scalePower b) := by
  let p := fun i => pack (w i) (f i).j (z i)
  have hr : scalePower (-(20000 * s)) ≺ 1 := by
    rw [← scalePower_zero]
    exact smaller_scalePower (by tiny_linarith only [h.pos])
  have ha : (-(20000 * s) - -2 * s) + 11 * s < -(10 ^ 4 * s) := by
    norm_num
    tiny_linarith only [h.pos]
  have hd : (fun i => readout (w i) (f i) (x i) - (f i).mark (w i) (z i) 0)
      ≺ scalePower (-(10 ^ 4 * s)) := by
    refine Growth.trans_smaller ?_ (smaller_scalePower ha)
    have near (u : RepresentativeSequence Pack)
      (hu : Ev i, u i ∈ segment ℝ (p i) (x i)) : u - p ≺ 1 := by
      refine (hx.growth.mono ?_).trans_smaller hr
      filter_upwards [hu] with i hi
      rw [Pi.sub_apply, ← dist_eq_norm_sub, ← dist_eq_norm_sub, dist_comm (x i)]
      exact segment_subset_closedBall_left _ _ hi
    have hl := HAt.lipschitz_segment
      (fun u hu => (h.readout_symbol (near u hu)).toHAt)
      (Depth.const_mem_std 1) (holds_of_all fun _ => (scalePower_pos ..).ne')
    rw [← scalePower_sub] at hl
    rw [show (-(20000 * s) - -2 * s) + 11 * s = (11 * s - -2 * s) + -(20000 * s) by tiny_linarith,
      scalePower_add]
    refine (hl.trans ((Growth.refl _).mul hx.growth.mag)).congr ?_
    filter_upwards [h.reads] with i hi
    simp only [hi, mul_zero, zero_add, p]
  have gain : scalePower (-(20000 * s) - -2 * s) ≼ 1 := by
    rw [← scalePower_zero]
    exact growth_scalePower (by tiny_linarith only [h.pos])
  have high := (h.readout_symbol (hx.trans hr)).rescale gain
  rw [← scalePower_add, ← scalePower_add, sub_add_cancel] at high
  exact (sym _ hd).comp (high.weaken (growth_scalePower ha.le))

end Trial

/-! ## Applying quadrature -/

lemma transfer {w : RepresentativeSequence Single} {J : RepresentativeSequence ℕ}
    {P : RepresentativeSequence ℝ} {s : ℝ} {n : RepresentativeSequence ℕ}
    (m : Model w J P) (hs : 0 < s)
    (g : Quads.Grid (fun i => degree (w i)) J (20000 * s) (1 / 9) n) :
    MarkerGrid w J s n := by
  refine ⟨g.pos, ?_, ?_⟩
  · have lt : 2 * (20000 * s) / (1 / 9) + 2 * (20000 * s) < 10 ^ 9 * s := by
      norm_num
      tiny_linarith only [hs]
    filter_upwards [g.card.lt_scalePower lt] with i hi
    exact (le_abs_self _).trans hi.le
  intro E _ _ _ S f H b budget fit sym z
  have h : Trial w J P s S f := ⟨m, hs, budget, fit⟩
  have q := g.test h.depth (m.lamina _)
    (H := fun i => H i ∘ readout (w i) (f i))
    ⟨holds_of_all fun i x => congrArg (H i) (periodic _ _ x),
      fun y x => h.compose_symbol (sym y)⟩
  refine (q.shift (fun i => (f i).τ * z i) (fun i => (f i).τ * 0)).congr ?_
  filter_upwards [h.reads] with i hi
  simp only [hi, Function.comp_apply]

/-- Existence of a common grid for all feeders within the indicated budgets.
Crucially `n` can be small relative to the total winding degree.
A small fixed aspect bound (here log-ratio 8) yields the fixed contraction
exponent needed to apply sparse quadrature. -/
public theorem exists_grid
    {w : RepresentativeSequence Single} {J : RepresentativeSequence ℕ}
      {P : RepresentativeSequence ℝ} {s : ℝ}
    (hs : 0 < s) (hP : P ≼ 1)
    (poly : PolyGrowth fun i => (w i).m ^ J i)
    (hw : Ev i, (w i).Law (J i) (P i))
    (aspect : Ev i, (w i).d ≤ (w i).e ^ 8) :
    ∃ n, MarkerGrid w J s n := by
  have m : Model w J P := ⟨hw, aspect, hP⟩
  obtain ⟨n, g⟩ := Quads.sparse_grid (by positivity : 0 < 20000 * s)
    (by norm_num : (0 : ℝ) < 1 / 9) m.degree_ge
    (by simpa using m.m_small) (J := J) (by simpa using poly)
  exact ⟨n, transfer m hs g⟩

end VorticityPreparation.LocalizedVorticity.Lens.Marker

end

end OAI.MathematicalPhysics.NavierStokes
