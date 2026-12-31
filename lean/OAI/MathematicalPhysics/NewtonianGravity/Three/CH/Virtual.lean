module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Panel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Eval
import OAI.MathematicalPhysics.NewtonianGravity.Three.GaugeBasic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws

/-!
# Exact actions in virtual coordinates (§CH)

Proof of `virtualTheorem` at the end of the file.

This is the ODE part of the scheduled-gate argument:

* dilation covariance of pulse actions (including undilated/dilated
  base drift blocks), on any tests fitting on both sides;
* semantics of **ideal targets** — exact flows, not the compilation —
  for translations and cubic shears on a coordinate axis, and readings.

Three systems of units for canonical offsets x:

* original s;
* adjusted u = s·mult with a unit correction (bounded both ways);
* virtual u·rv, with rv of order X^(-μ), independent of position.

In any of these, the offset coordinates z are x divided by the unit.
Test inputs are in original units unless otherwise specified. The
Hamiltonian convention in adjusted units is u² times a polynomial in z;
in original units s² times a polynomial. Thus passage from adjusted to
original contributes mult^(2−degree), giving exactly the corrections in
`Panel.exactHam`.

**Covariance.** Even under unbounded dilation, which doesn't define a
self-map in our germ category, trajectories can be compared using
`GComplete.twin_path`. `cov_of_ham` feeds in matching Hamiltonians.
`zoom_flow` is for changes of units by a phase map, giving semiconjugacy
of flows.

**Translations and cubes.** Shape dynamics shifts the base using the
Hamiltonian unit². We use the adjusted-square flow and get the virtual
shift by time scaling (`Plan`). `Ready` tracks inputs and outputs by
accumulated lifts and bounds, including intermediate states in synthesizing
a central shift by a commutator of translations. The offsets can be
unbounded in virtual units.

In `match_step`, to match a virtual shape step with the target Hamiltonian's
action in stretched coordinates:

* absorb stretch into the input offset, encoding virtual z as
  stretch(rv·z) in adjusted units (small enough in spite of stretch);
* zoom to original units, getting the stretched test;
* pull the target flow through zoom, now having a shape Hamiltonian in
  adjusted units;
* recall the exact shape dynamics (`Mech.Nominal`). The amplitude
  in adjusted units (and stretched) is the original virtual step amplitude
  scaled by rv^(2−degree)/d^degree (`d` is the dilation), bounded even
  for cubes.
* Thus this flow step matches the desired virtual output encoded as above,
  by the exact action of rescaling and stretching on lifts (`Lift.Basic`).
  Zooming the result gives precisely the stretched final test.

**Sensors.** Start in original units (Hamiltonian `beam`, field small);
through stretch get `exactHam` action; through change to virtual units get
the displays (`sensor`). For the latter change we just conjugate the
maps, never constructing a virtual vector field. Exact shear formula:
canonical offset observables have zero second derivative along this flow,
and base evolution depends only on base and driving offset by
semiconjugacy to a projected field. In virtual offsets, in addition
to the shear there's a scalar change depending only on the same data,
from varying unit. We get laws uniformly for virtual offsets of size H
by first scaling input by H.

`Display.nominal` puts it together in the interface expected downstream,
and `Display.presents` takes care of reindexability.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Virtual

open Filter PolyHam AGerm Cal
open scoped FastNormed FastCore FastCLM

variable {D : Dim} {k : Knobs} {ι : Type} {l : Filter ι}

/-! ## Twinning by a symplectic family

Only the covariance applications to monomials and pure base are
needed, so we can ask for literal pointwise equality of Hamiltonians
(not just agreement of germs).
-/

section Cov
open Symp Mech

theorem push_pairs {d : ℕ} (L : Sp d ℝ) :
    Sharp.push (pairsTensor d) L.clm = pairsTensor d := by
  apply ContinuousLinearMap.ext
  intro a
  refine ((pairsForm_isSymp d).inverse_eq_iff.mpr ?_).symm
  apply ContinuousLinearMap.ext
  intro z
  rw [← L.apply_inv_apply z, Sharp.push_apply]
  exact (L.bracket_apply _ _).trans <|
    DFunLike.congr_fun ((pairsForm_isSymp d).apply_inverse (a.comp L.clm)) _

theorem cov_of_ham {B : Site D k l} (L : ι → Sp D.d ℝ)
    {A C : NHam D l} {a c}
    (ha : (evalPh B.s A).Rep a) (hc : (evalPh B.s C).Rep c)
    (he : ∀ i x, c i (x.1, L i x.2) = a i x) :
    Cov B (fun i => (L i).clm) A C := by
  intro h₁ h₂ x y hy
  let g (i : ι) := (ContinuousLinearMap.id ℝ D.NB).prodMap (L i).clm
  have e : ∀ᶠ z in (ADom.local l (D.phaseDom ×ˢ D.phaseDom)).filter,
      z.2.2 = g z.1 z.2.1 →
        (B.field C).rep z.1 z.2.2 = g z.1 ((B.field A).rep z.1 z.2.1) := by
    have hp := B.tensor.phase_rep D.d B.s
    have hs := (ph_tendsto D.d).eventually (B.s.val.analytic_rep.and B.s.val.rep_ok.unitOK)
    filter_upwards [ADom.tendsto_left.eventually (((hp.ham ha).rep_eq.and ha.analytic).and hs),
      ADom.tendsto_right.eventually ((hp.ham hc).rep_eq.and hc.analytic)]
      with ⟨i, u, v⟩ hu hv hy
    change v = g i u at hy
    subst v
    unfold Model.field
    rw [fieldPh_def, fieldPh_def, hu.1.1, hv.1]
    refine ham_cov hu.1.2.differentiableAt hv.2.differentiableAt (g i).hasFDerivAt rfl
      one_ne_zero ?_ (by rw [one_smul]; exact Eventually.of_forall (he i))
    refine phase_push hu.2.1 hu.2.2.1 hu.2.1 hu.2.2.1 (g i).hasFDerivAt rfl (.id ..) (L i).clm
      (by rw [one_smul, push_id]; rfl) (by rw [one_smul, push_pairs]) ?_
    exact Eventually.of_forall fun w => Prod.ext rfl (map_smul (L i).clm _ _)
  have ht := h₁.twin_path h₂ (fun i (_ : Unit) => g i) (fun _ _ => True)
    (e.mono fun _ he _ _ => he) h₁.path.rep_ok h₂.path.rep_ok 1
  have ry := hy.rep x.rep_ok
  refine Lin.of_rep ((h₁.path_one h₁.path.rep_ok).mul x.rep_ok)
    (((h₂.path_one h₂.path.rep_ok).mul ry).congr ?_)
  filter_upwards [(x.rep_ok.pair ry).tendsto.eventually ht] with z h
  exact h () trivial rfl 1 (abs_one ..).le

theorem eval_pulse {s : (NGerm D l ℝ)ˣ} (a : Axis D.d) (n : ℕ) (f : NGerm D l ℝ) :
    evalPh s (nmono s (Finsupp.single a n) f) =
      s.val.onPh D.d ^ 2 * f.onPh D.d * zpos a ^ n := by
  rw [evalPh_nmono, Finset.prod_eq_single a, Finsupp.single_eq_same]
  · intro b _ h
    rw [Finsupp.single_eq_of_ne h, pow_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem pulse_rep {s : (NGerm D l ℝ)ˣ} {f : NGerm D l ℝ} {u v}
    (hs : s.val.Rep u) (a : Axis D.d) (n : ℕ) (hf : f.Rep v) :
    (evalPh s (nmono s (Finsupp.single a n) f)).Rep
      (fun i x => u i x.1 ^ 2 * v i x.1 * (x.2 a) ^ n) := by
  rw [eval_pulse]
  exact (((hs.onPh D.d).pow _).mul (hf.onPh D.d)).mul ((zpos_rep _).pow _)

theorem covariance (B : Site D k l) : Covariance B where
  base L f := by
    have h := f.rep_ok.onPh D.d
    rw [← evalPh_C B.s] at h
    exact cov_of_ham L h h fun _ _ => rfl
  pulse a n u f := by
    refine cov_of_ham _ (pulse_rep B.s.val.rep_ok a n ((const_rep _).mul f.rep_ok))
      (pulse_rep B.s.val.rep_ok a n f.rep_ok) ?_
    intro i x
    dsimp only
    rw [dilate_apply, mul_pow, ← mul_assoc, mul_assoc _ (f.rep _ _), mul_comm (f.rep _ _)]

end Cov

/-! ## Helpers constructing tests -/

variable {p q : ℝ}

/-- Pair up a base and bounded offsets. -/
theorem test {b z} {x : LMap l D.phaseDom D.nbDom} (hx : x.Rep b)
    {w : LGerm l D.phaseDom D.Z} (hz : w.Rep z) (he : GEst 1 w) :
    ∃ y : Test D l, y.Rep (fun i u => (b i u, z i u)) := by
  let v := LMap.ofGEst _ he
  exact ⟨_, hx.pair (show v.Rep z from hz)⟩

theorem width {s : Scale l} {x : Test D l} {f} (hx : x.Rep f)
    {w : LGerm l D.phaseDom D.Z} (hz : w.Rep (fun i z => (f i z).2))
    (he : Est s p w) : Width s p x := by
  rw [Width, (Test.z_rep hx).eq' hz]
  exact he

def zoom (m : D.NB → ℝ) (x : D.NPhase) : D.NPhase :=
  (x.1, m x.1 • x.2)

theorem test_zoom {m} {u : NGerm D l ℝ}
    (hm : u.Rep m) (he : GEst 1 u) :
    ∃ x : Test D l, x.Rep (fun i => zoom (m i)) := by
  refine test LMap.fst_rep ((hm.pre LMap.fst_rep).smul LMap.snd_rep) ?_
  rw [← one_mul (1 : ι → ℝ)]
  exact (he.pre _).smul (LMap.snd.est)

/-! ## Changing units -/

open Mech UnitsChart

/-- Semiconjugate two flows by a zoom respecting the units. -/
theorem zoom_flow {B : Site D k l} {E : Test D l} {M : (NGerm D l ℝ)ˣ} {m}
    (hm : M.val.Rep m) (hE : E.Rep (fun i => zoom (m i)))
    {A C : NHam D l} {a c} (ha : (evalPh (B.s * M) A).Rep a)
    (hc : (evalPh B.s C).Rep c)
    (h₁ : GComplete (fieldPh B.tensor (B.s * M) A)) (h₂ : GComplete (B.field C))
    (he : ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      c z.1 (zoom (m z.1) z.2) = a z.1 z.2) :
    E * (flowExp (fieldPh B.tensor (B.s * M) A)).val = (B.exp C).val * E := by
  refine flow_semiconj h₁ h₂ E ?_
  have hp := B.tensor.tensor.rep_ok
  have hs := B.s.val.rep_ok
  have hu : (B.s * M).val.Rep _ := hs.mul hm
  refine (hE.dir ((hp.phase D.d hu).ham ha)).eq
    (((hp.phase D.d hs).ham hc).pre hE) ?_
  filter_upwards [ha.analytic, hE.analytic, hE.tendsto.eventually hc.analytic,
    (ph_tendsto D.d).eventually ((hu.analytic.and hu.unitOK).and
      ((hs.analytic.and hs.unitOK).and (ADom.thick _ hm.unitOK))),
    ADom.thick _ he] with z ha hE hc h he
  refine (ham_cov ha.differentiableAt hc.differentiableAt hE.differentiableAt.hasFDerivAt rfl
    one_ne_zero ?_ (by rw [one_smul]; exact he)).symm
  refine phase_push h.1.1 h.1.2.1 h.2.1.1 h.2.1.2.1 hE.differentiableAt.hasFDerivAt rfl
    (.id ..) (.id ..) (by rw [one_smul, push_id]; rfl) (by rw [one_smul, push_id]) ?_
  filter_upwards [(continuous_fst.tendsto _).eventually h.2.2] with x hx
  refine Prod.ext rfl ?_
  change m z.1 x.1 • (B.s.val.rep z.1 x.1 * m z.1 x.1)⁻¹ • x.2 = _
  rw [mul_inv_rev, mul_smul, smul_inv_smul₀ hx.1]
  rfl

/-! ## Central shift -/

section

variable {B : Site D k l} {P : Panel B}

abbrev adj (P : Panel B) := B.s * P.mult
abbrev square (P : Panel B) := (adj P).val ^ 2
abbrev center (P : Panel B) := B.tensor.ham (square P)

theorem pure_square (h : P.Good) : B.Pure 0 (square P) := by
  rw [square, adj, Units.val_mul, mul_pow, sq P.mult.val]
  exact (h.mult.mul h.mult).to_pure.mono (by est)

theorem center_small (h : P.Good) : Est B.scale (-0.99) (center P) :=
  (pure_square h).ham.mono (by est)

theorem center_complete (h : P.Good) : GComplete (center P) :=
  GSmall.complete ⟨_, B.tendsto_w_neg (show -0.99 < 0 by est), center_small h⟩

/-- Hypotheses on representatives of ratio and central path. -/
structure Plan (P : Panel B) (r : ι → D.NB → ℝ) (C : ι → ℝ × D.NB → D.NB) : Prop where
  good : P.Good
  ratio : P.ratio.Rep r
  path : (center_complete good).path.Rep C

variable {r : ι → D.NB → ℝ} {C : ι → ℝ × D.NB → D.NB}

def shift (B : Site D k l) (C : ι → ℝ × D.NB → D.NB) (i : ι) (t : ℝ) (x : D.NB) :=
  C i (B.rv i ^ 2 * t, x)

def mult (B : Site D k l) (r : ι → D.NB → ℝ) (i : ι) (x : D.NB) :=
  (B.rv i)⁻¹ * r i x

theorem ratio_eq (B : Site D k l) (r : ι → D.NB → ℝ) (i : ι) (x : D.NB) :
    r i x = B.rv i * mult B r i x :=
  (mul_inv_cancel_left₀ (B.rv_pos i).ne' _).symm

theorem budget₁₁ (B : Site D k l) :
    (fun i => (B.H i ^ 11)⁻¹) = B.w (-(σ k * 11)) := by
  have he := B.w_mul_nat (σ k) 11
  push_cast at he
  rw [B.w_neg, he, B.wσ]
  rfl

theorem speed_size (B : Site D k l) :
    O B.scale (-μ) (fun i => B.rv i ^ 2 * B.H i) :=
  ((B.rv_size.pow 2).mul B.H_size).mono (by push_cast; est [B.rates.rules])

theorem box (B : Site D k l) :
    ∀ᶠ i in l, ∀ t, |t| ≤ B.H i → |B.rv i ^ 2 * t| ≤ 1 := by
  have h := (speed_size B).eventually_le (show -μ < 0 by est [μ_eq])
  rw [B.w_zero] at h
  filter_upwards [h] with i hi t ht
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ((le_abs_self _).trans hi)

namespace Plan
open Set
variable (h : Plan P r C)
include h

theorem mult_rep : P.mult.val.Rep (mult B r) := by
  refine P.mult.val.rep_ok.congr ?_
  filter_upwards [h.ratio.eventually ((const_rep B.rv).mul P.mult.val.rep_ok)] with x he
  rw [mult, he, inv_mul_cancel_left₀ (B.rv_pos _).ne']

theorem reindex {κ : Type} {u : Filter κ} {ρ : κ → ι} (e : Tendsto ρ u l)
    {Q : Panel (B.reindex e)} (hq : Q.Good)
    (hm : Q.mult.val = P.mult.val.reidx e) :
    Plan Q (r ∘ ρ) (C ∘ ρ) where
  good := hq
  ratio := by
    have he : Q.ratio = P.ratio.reidx e := by
      rw [Panel.ratio, Panel.ratio, hm, AGerm.reidx_mul, AGerm.reidx_const]
      rfl
    rw [he]
    exact h.ratio.reidx e
  path := by
    have he : (center P).reidx e = center Q := by
      unfold center square adj
      rw [Tensor.reidx_ham, B.reidx_tensor, Units.val_mul, Units.val_mul, hm,
        AGerm.reidx_pow, AGerm.reidx_mul, B.reidx_s]
      rfl
    have hp := (center_complete h.good).isFlowPath.reidx e
    rw [he] at hp
    rw [← hp.eq_path]
    exact h.path.reidx e

theorem zero :
    ∀ᶠ z in (ADom.local l D.nbDom).filter, shift B C z.1 0 z.2 = z.2 := by
  simp only [shift, mul_zero]
  exact (center_complete h.good).path_zero h.path

theorem add :
    ∀ᶠ z in (ADom.local l D.nbDom).filter, ∀ t u : ℝ,
      |t| ≤ B.H z.1 → |u| ≤ B.H z.1 →
      shift B C z.1 t (shift B C z.1 u z.2) = shift B C z.1 (t + u) z.2 := by
  have hk : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  filter_upwards [ADom.eventually_time (hk.prod hk) ((center_complete h.good).path_add h.path),
    ADom.tendsto_local_fst.eventually (box B)] with z h hb t u ht hu
  unfold shift
  rw [mul_add]
  exact (h (_, _) ⟨abs_le.mp (hb t ht), abs_le.mp (hb u hu)⟩).symm

theorem twin :
    ∀ᶠ z in (ADom.local l (D.nbDom ×ˢ D.nbDom)).filter,
      ∀ g : D.Symmetry, g.Diag → z.2.2 = g.nb z.2.1 →
        ∀ t : ℝ, |t| ≤ B.H z.1 → shift B C z.1 t z.2.2 = g.nb (shift B C z.1 t z.2.1) := by
  have hp := (pure_square h.good).invariant.twin_path B.valid
    (center_complete h.good) h.path 1
  filter_upwards [hp, ADom.tendsto_local_fst.eventually (box B)] with z h hb g hg he t ht
  exact h g hg he _ (hb t ht)

theorem S_rep :
    (const (fun i => B.rv i ^ 2) * square P).Rep (fun i x => (B.sFun i x * r i x) ^ 2) := by
  refine ((const_rep _).mul ((B.s_rep.mul h.mult_rep).pow 2)).congr ?_
  exact Eventually.of_forall fun z => by
    rw [← mul_pow, mul_left_comm, ← ratio_eq]

theorem analytic :
    ∀ᶠ z in (ADom.local l D.nbDom).filter,
      AnalyticAt ℝ (fun x => (B.sFun z.1 x * r z.1 x) ^ 2) z.2 :=
  h.S_rep.analytic

theorem ode :
    ∀ᶠ z in (ADom.local l D.nbDom).filter, ∀ t : ℝ, |t| ≤ B.H z.1 →
      HasDerivAt (fun u => shift B C z.1 u z.2)
        (Symp.Sharp.ham (B.nb z.1).tensor (fun x => (B.sFun z.1 x * r z.1 x) ^ 2)
          (shift B C z.1 t z.2)) t := by
  have he := B.valid.tensor_rep.ham h.S_rep
  rw [Tensor.ham_const_mul] at he
  have he' := h.path.tendsto.eventually (he.eventually ((const_rep _).smul (center P).rep_ok))
  have hd := (center_complete h.good).path_deriv h.path (center P).rep_ok
  filter_upwards [ADom.eventually_time (isCompact_Icc (a := -1) (b := 1)) (hd.and he'),
    ADom.tendsto_local_fst.eventually (box B)] with z h hb t ht
  obtain ⟨hd, he⟩ := h _ (abs_le.mp (hb t ht))
  have hs := (hasDerivAt_id' t).const_mul (B.rv z.1 ^ 2)
  rw [mul_one] at hs
  unfold shift
  rw [he]
  exact hd.scomp (h := fun u => B.rv z.1 ^ 2 * u) t hs

omit h in
theorem flow_path_near_snd {X : NGerm D l D.NB} {ε}
    (g : GComplete X) (he : GEst ε X) :
    LMap.Near ε g.path LMap.snd := by
  have hp : IsFlowPath (0 : NGerm D l D.NB) LMap.snd :=
    IsFlowPath.of_ode zero_rep LMap.snd_rep (.of_forall fun _ => rfl)
      (.of_forall fun _ => hasDerivAt_const ..)
  rw [hp.eq_path]
  exact flow_path_near g hp.complete (by rwa [sub_zero])

theorem displacement {x} (hx : x ∈ D.nbDom) (t : ℝ) :
    AEst l (fun _ => (t, x)) 1
      (fun i y => shift B C i (B.H i * y.1) y.2 - y.2) (fun i => (B.H i ^ 11)⁻¹) := by
  rw [budget₁₁ B]
  have hb := (speed_size B).bdd (by est [μ_eq])
  have hp := (center_complete h.good).quicken _ hb h.path
  have he := ((Est.const (speed_size B)).smul (center_small h.good)).mono
    (show _ ≤ -(σ k * 11) by est [B.rates.rules])
  refine GEst.aest (flow_path_near_snd ((center_complete h.good).scale _ hb) he)
    ((hp.sub LMap.snd_rep).congr ?_) ⟨trivial, hx⟩
  exact Eventually.of_forall fun z => by rw [shift, ← mul_assoc (B.rv z.1 ^ 2), mul_comm _ z.2.1]

end Plan

end

/-! ## Testing sequences of elementary gates

To synthesize central shift, we'll need several translations in a row.
Track the current nominal transformation with a `Lift` (offset position
and cumulative shift time), with coarse bounds: offsets still at
scale H (or H² after final cubic), time at most order H³.
-/

variable {B : Site D k l} {P : Panel B} {r : ι → D.NB → ℝ} {C : ι → ℝ × D.NB → D.NB}
  {L : ι → Lift D.d ℝ} {x : Test D l} {t : ι → ℝ}

def pos (B : Site D k l) (L : ι → Lift D.d ℝ) (i : ι) (x : D.NPhase) : D.Z :=
  (L i).f (B.H i • x.2)

def elapsed (B : Site D k l) (L : ι → Lift D.d ℝ) (i : ι) (x : D.NPhase) :=
  (L i).k (B.H i • x.2)

def target (B : Site D k l) (C : ι → ℝ × D.NB → D.NB)
    (L : ι → Lift D.d ℝ) (i : ι) (x : D.NPhase) : D.NPhase :=
  (shift B C i (elapsed B L i x) x.1, pos B L i x)

structure Ready (B : Site D k l) (p : ℝ) (L : ι → Lift D.d ℝ) : Prop where
  pos : ∃ v : LGerm l D.phaseDom D.Z, v.Rep (pos B L) ∧ Est B.scale p v
  elapsed : ∃ v : LGerm l D.phaseDom ℝ, v.Rep (elapsed B L) ∧ Est B.scale (3 * σ k) v
  width : p ≤ 2 * σ k

abbrev shot (g : Shape D.d) (t : ι → ℝ) (i : ι) := g.lift (t i)

theorem Ready.one (B : Site D k l) : Ready B (σ k) 1 where
  pos := ⟨_, (const_rep B.H).smul LMap.snd_rep,
    ((Est.const B.H_size).smul (LMap.snd.est.est _)).mono (add_zero _).le⟩
  elapsed := ⟨_, AGerm.zero_rep, Est.zero⟩
  width := by est [σ_pos k]

theorem Ready.lin (h : Ready B (σ k) L) (a : Axis D.d) (ht : O B.scale 0 t) :
    Ready B (σ k) (shot (.lin a) t * L) := by
  obtain ⟨_, hr, hz⟩ := h.pos
  obtain ⟨_, hs, hk⟩ := h.elapsed
  refine ⟨⟨_, hr.add ((const_rep t).smul (const_rep fun _ => a.vec)), ?_⟩,
    ⟨_, hs.add ((const_rep t).mul ((hr.map (.proj a)).const_smul (1 / 2 : ℚ))), ?_⟩,
    h.width⟩
  · exact hz.add (((Est.const ht).smul (Est.const (O.const _))).mono (by est [σ_pos k]))
  · exact hk.add (((Est.const ht).mul ((hz.map _).const_smul _)).mono (by est [σ_pos k]))

theorem Ready.cubic (h : Ready B (σ k) L) (a : Axis D.d) (ht : O B.scale 0 t) :
    Ready B (2 * σ k) (shot (.cubic a) t * L) := by
  obtain ⟨_, hr, hz⟩ := h.pos
  obtain ⟨_, hs, hk⟩ := h.elapsed
  have hp := hr.map (.proj a)
  refine ⟨⟨_, hr.add ((const_rep t).smul ((hp.pow 2).smul (const_rep fun _ => a.vec))), ?_⟩,
    ⟨_, hs.add ((const_rep t).mul ((hp.pow 3).const_smul (-1 / 6 : ℚ))), ?_⟩, le_rfl⟩
  · exact (hz.mono h.width).add (((Est.const ht).smul
      (((hz.map _).pow 2).smul (Est.const (O.const _)))).mono (by push_cast; est))
  · exact hk.add (((Est.const ht).mul (((hz.map _).pow 3).const_smul _)).mono (by push_cast; est))

def clock (B : Site D k l) (L : ι → Lift D.d ℝ) (i : ι) (x : D.NPhase) :=
  B.rv i ^ 2 * elapsed B L i x

theorem Ready.bounded (h : Ready B p L) :
    ∃ v : LGerm l D.phaseDom ℝ, v.Rep (clock B L) ∧ GEst 1 v := by
  obtain ⟨_, hr, he⟩ := h.elapsed
  exact ⟨_, (const_rep _).mul hr,
    ((Est.const (B.rv_size.pow 2)).mul he).bdd (by push_cast; est [B.rates.rules])⟩

theorem Ready.base (h : Ready B p L) (hp : Plan P r C) :
    ∃ x : LMap l D.phaseDom D.nbDom, x.Rep (fun i z => (target B C L i z).1) := by
  obtain ⟨v, hr, he⟩ := h.bounded
  have hv : (LMap.ofGEst v he).Rep _ := hr
  exact ⟨_, hp.path.comp (hv.pair LMap.fst_rep)⟩

theorem Ready.visible (h : Ready B p L) (hp : Plan P r C) :
    ∃ x, B.Visible r (target B C L) x := by
  obtain ⟨_, hz, he⟩ := h.pos
  obtain ⟨b, hb⟩ := h.base hp
  have hr := (hp.ratio.pre hb).smul hz
  have he' := (hp.good.ratio.est.pre b).smul he
  obtain ⟨x, hx⟩ := test hb hr (he'.bdd (by est [h.width, B.rates.rules]))
  exact ⟨x, Virtual.width hx hr (he'.mono (by unfold Site.radius; est [h.width])), hx⟩

theorem visible_one (hp : Plan P r C) (hx : B.Visible r B.src x) :
    B.Visible r (target B C 1) x where
  width := hx.width
  rep := by
    refine hx.rep.congr ?_
    filter_upwards [ADom.tendsto_left.eventually hp.zero] with z hz
    unfold target
    change _ = (shift B C z.1 0 z.2.1, r z.1 (shift B C z.1 0 z.2.1) • _)
    rw [hz]
    rfl

theorem target_mul {M : ι → Lift D.d ℝ}
    (h : Ready B p L) (h' : Ready B q (M * L)) (hp : Plan P r C) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      target B C (M * L) z.1 z.2 =
        (M z.1).over (shift B C z.1) (target B C L z.1 z.2) := by
  obtain ⟨v, hr, he⟩ := h.bounded
  obtain ⟨w, hs, hf⟩ := h'.bounded
  have hv : (LMap.ofGEst _ ((hf.sub he).pair he)).Rep _ := (hs.sub hr).pair hr
  filter_upwards [(hv.pair LMap.fst_rep).tendsto.eventually
    ((center_complete hp.good).path_add hp.path)] with z hz
  change C z.1 (clock B (M * L) z.1 z.2 - clock B L z.1 z.2 + _, _) = C z.1 (_, _) at hz
  rw [sub_add_cancel] at hz
  have e : clock B (M * L) z.1 z.2 - clock B L z.1 z.2 =
      B.rv z.1 ^ 2 * (M z.1).k (pos B L z.1 z.2) := by
    unfold clock elapsed
    rw [Pi.mul_apply, Lift.k_mul, mul_add, add_sub_cancel_left]
    rfl
  rw [e] at hz
  exact Prod.ext hz rfl

/-! ## Matching a single elementary step

Use adjusted units. A virtual state z, sent through zoom from
adjusted units to original units, must be in stretched coordinates.
Thus encode it in adjusted units as stretch(rv • z). This choice
keeps even the cubic flow in the single-scale germ regime.
-/

open Lift

def encode (B : Site D k l) (a : Axis D.d) (i : ι) (x : D.NPhase) : D.NPhase :=
  (x.1, B.stretch a i (B.rv i • x.2))

theorem Ready.encode_test (h : Ready B p L) (hp : Plan P r C) (a : Axis D.d) :
    ∃ x : Test D l, x.Rep (fun i z => encode B a i (target B C L i z)) := by
  obtain ⟨_, hb⟩ := h.base hp
  obtain ⟨_, hz, he⟩ := h.pos
  refine test hb ((const_rep (B.stretch a)).app ((const_rep B.rv).smul hz)) ?_
  exact ((Est.const (B.stretch_size a)).app ((Est.const B.rv_size).smul he)).bdd
    (by est [h.width, B.rates.rules])

def rvUnit (B : Site D k l) (i : ι) : ℝˣ := Units.mk0 (B.rv i) (B.rv_pos i).ne'

theorem encode_over (g : Shape D.d) {a : Axis D.d}
    (hd : g.drivers = {a}) {i : ι} {u t : ℝ}
    (he : u * (B.d i) ^ g.degree = g.weight (rvUnit B i) * t)
    (C : ι → ℝ × D.NB → D.NB) (z : D.NPhase) :
    (g.lift u).over (fun s p => C i (s, p)) (encode B a i z) =
      encode B a i ((g.lift t).over (shift B C i) z) := by
  let A := SK.dilate a (B.dUnit i)
  have h (x) (hx : x ∈ g.drivers) (z) : A z x = B.d i * z x := by
    rw [hd, Finset.mem_singleton] at hx
    rw [hx]
    exact dilate_apply ..
  have e := g.lift_conj h u
  rw [he, ← g.rescale_lift, mul_assoc, inv_mul_eq_iff_eq_mul] at e
  have ek := congrArg (fun m => Lift.k m (rvUnit B i • z.2)) e
  have ef := congrArg (fun m => Lift.f m (rvUnit B i • z.2)) e
  rw [k_mul, k_mul, k_linear, k_linear, zero_add, add_zero, k_rescale_smul] at ek
  rw [f_mul, f_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, f_rescale_smul] at ef
  exact Prod.ext (congrArg (fun s => C i (s, z.1)) ek) ef

theorem zoom_lin {E : Test D l} (hE : E.Rep (fun i => zoom (mult B r i)))
    {a : Axis D.d} {Z} (hx : B.Visible r Z x)
    {y : Test D l} (hy : y.Rep (fun i z => encode B a i (Z i z))) :
    Lin (B.stretch a) x (E * y) := by
  refine Lin.of_rep hx.rep ((hE.mul hy).congr (.of_forall fun z => Prod.ext rfl ?_))
  unfold zoom encode
  dsimp only [Function.comp_apply]
  rw [← map_smul, ← mul_smul, mul_comm, ← ratio_eq]

open Asymptotics

theorem match_step (hp : Plan P r C) (g : Shape D.d) (m : Aim D)
    (h : Ready B p L) (h' : Ready B q (shot g t * L))
    (hx : B.Visible r (target B C L) x)
    (hd : g.drivers = {m.axis}) {u : ι → ℝ} (hu : u =O[l] (1 : ι → ℝ))
    (he : ∀ i, u i * (B.d i) ^ g.degree = g.weight (rvUnit B i) * t i)
    (ht : O B.scale 0 t) {c} (hc : (P.coeff m).Rep c)
    (hall : ∀ i b (z : D.Z) (s : ℝ), mult B r i b ≠ 0 →
      s ^ 2 * (B.multiplier m t i * c i b) * (mult B r i b * z m.axis) ^ m.degree =
        (s * mult B r i b) ^ 2 * u i * g.H z) :
    ∃ y, P.Act m t x y ∧ B.Visible r (target B C (shot g t * L)) y := by
  obtain ⟨y, hy⟩ := h'.visible hp
  refine ⟨y, ⟨hx.width, hy.width, ?_⟩, hy⟩
  intro x' hxx
  obtain ⟨E, hE⟩ := test_zoom hp.mult_rep (hp.good.mult.est.bdd le_rfl)
  obtain ⟨w, hw⟩ := h.encode_test hp m.axis
  have e := zoom_lin hE hx hw
  have hm := hp.mult_rep
  have ha : (adj P).val.Rep _ := B.s_rep.mul hm
  have hz : E * (flowExp (fieldPh B.tensor (adj P) (g.ham (adj P) (const u)))).val =
      (B.exp (P.exactHam m t)).val * E := by
    refine zoom_flow hm hE (g.evalPh_rep u ha) (pulse_rep B.s_rep m.axis m.degree
      ((const_rep _).mul hc)) (g.complete (center_complete hp.good) hu)
        ((hp.good.exactHam m ht).complete (by est [μ_eq])) ?_
    filter_upwards [(ph_tendsto D.d).eventually hm.unitOK] with z hz
    exact hall z.1 z.2.1 _ _ hz.1
  rw [hxx.unique e, ← mul_assoc, ← hz, mul_assoc]
  have hf := g.flowExp_rep (center_complete hp.good) hp.path hu
  refine zoom_lin hE hy ((hf.mul hw).congr ?_)
  filter_upwards [target_mul h h' hp] with z hz
  rw [hz]
  exact encode_over g hd (he z.1) C _

theorem Ready.match_lin (h : Ready B (σ k) L) (hp : Plan P r C)
    (hx : B.Visible r (target B C L) x) (a : Axis D.d) (ht : O B.scale 0 t) :
    ∃ y, P.Act (.translate a) t x y ∧
      B.Visible r (target B C (shot (.lin a) t * L)) y := by
  refine match_step hp _ _ h (h.lin a ht) hx rfl
    ((B.multiplier_size (.translate a) ht).bdd (by est [μ_eq])) ?_ ht hp.mult_rep ?_
  · intro i
    change (t i * (B.rv i * (B.d i)⁻¹)) * (B.d i) ^ 1 =
      B.rv i ^ 2 * (B.rv i)⁻¹ ^ 1 * t i
    vector [(B.rv_pos i).ne', (B.d_pos i).ne']
  · intro i b z s _
    simp only [Shape.H, Aim.axis, Aim.degree]
    vector

theorem Ready.match_cube (h : Ready B (σ k) L) (hp : Plan P r C)
    (hx : B.Visible r (target B C L) x) (a : Axis D.d) (ht : O B.scale 0 t) :
    ∃ y, P.Act (.cube a) t x y ∧
      B.Visible r (target B C (shot (.cubic a) t * L)) y := by
  have hi : P.mult⁻¹.val.Rep (fun i x => (mult B r i x)⁻¹) :=
    P.mult⁻¹.val.rep_ok.congr (hp.mult_rep.unitOK.mono fun _ h => h.2.symm)
  refine match_step hp _ _ h (h.cubic a ht) hx rfl
    (((O.const (3 : ℝ)).mul (B.multiplier_size (.cube a) ht)).bdd (by est [μ_eq])) ?_ ht hi ?_
  · intro i
    change (3 * ((t i * 3⁻¹) * ((B.rv i)⁻¹ * (B.d i)⁻¹ ^ 3))) * (B.d i) ^ 3 =
      B.rv i ^ 2 * (B.rv i)⁻¹ ^ 3 * t i
    vector [(B.rv_pos i).ne', (B.d_pos i).ne']
  · intro i b z s h
    simp only [Shape.H, Aim.axis, Aim.degree, Rat.smul_def]
    push_cast
    vector [h]

theorem central_shots (D : Dim) (t : ι → ℝ) :
    shot (D := D) (.lin (.inr 0)) (-1) *
      (shot (.lin (.inl 0)) t * (shot (.lin (.inr 0)) 1 *
        (shot (.lin (.inl 0)) (-t) * 1))) = shot .ct t := by
  rw [mul_one]
  funext i
  simp only [Pi.mul_apply, shot, Pi.neg_apply, Pi.one_apply]
  apply Lift.ext
  · intro z
    simp only [f_mul, Equiv.Perm.mul_apply, Shape.f_lift, Shape.step, Shape.X]
    vector
  · intro z
    simp [Shape.step, Shape.X, Shape.contact, Axis.vec_apply, Axis.sign, Rat.smul_def]
    vector

/-- Shows now follows provided the required sensor rule. -/
theorem Plan.shows (hp : Plan P r C) (o : D.Sensor → ι → D.NB → ℝ)
    (M : ι → D.Sensor → Bool → D.NPhase → D.NPhase)
    (hM : ∀ a (b : Bool) {x}, B.Visible r B.src x →
      ∃ y, P.Act (.sensor a) (if b then 1 else -1) x y ∧
        B.Visible r (fun i => M i a b ∘ B.src i) y) :
    P.Shows ⟨r, o, shift B C, M⟩ where
  zero := hp.zero
  sensor := hM
  translate a {t x} ht hx := by
    have h := (Ready.one B).match_lin hp (visible_one hp hx) a ht
    rw [mul_one] at h
    exact h
  cube a {t x} ht hx := by
    have h := (Ready.one B).match_cube hp (visible_one hp hx) a ht
    rw [mul_one] at h
    exact h
  central {t x} ht hx := by
    have ht' : O B.scale 0 (-t) := ht.big.neg_left
    have hu : O B.scale 0 (1 : ι → ℝ) := O.const _
    have hi : O B.scale 0 (-1 : ι → ℝ) := O.const (-1 : ℝ)
    have h₀ := Ready.one B
    have h₁ := h₀.lin (.inl 0) ht'
    have h₂ := h₁.lin (.inr 0) hu
    have h₃ := h₂.lin (.inl 0) ht
    obtain ⟨_, a, hz⟩ := h₀.match_lin hp (visible_one hp hx) (.inl 0) ht'
    obtain ⟨_, b, hz⟩ := h₁.match_lin hp hz (.inr 0) hu
    obtain ⟨_, c, hz⟩ := h₂.match_lin hp hz (.inl 0) ht
    obtain ⟨y, d, hy⟩ := h₃.match_lin hp hz (.inr 0) hi
    rw [central_shots] at hy
    exact ⟨y, ⟨_, _, _, a, b, c, d⟩, hy⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Virtual

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Virtual

open Filter PolyHam AGerm Cal
open scoped FastNormed FastCore FastCLM

variable {D : Dim} {k : Knobs} {ι : Type} {l : Filter ι}

variable {B : Site D k l} {P : Panel B}

/-! ## Undilated form of the sensor in original units -/

abbrev pin (D : Dim) : Axis D.d := .inr 0

def sign (b : Bool) : ℝ := if b then 1 else -1

def coef (P : Panel B) (a : D.Sensor) (b : Bool) : NGerm D l ℝ :=
  const (fun _ => sign b * 2⁻¹) * P.obs a

def beam (P : Panel B) (a : D.Sensor) (b : Bool) : NHam D l :=
  nmono B.s (Finsupp.single (pin D) 2) (coef P a b)

theorem weight (hp : P.Good) (a b) :
    B.Weight (-0.0009) (beam P a b) :=
  (((hp.obs a).scale (O.const _).big).mono (add_zero _).le).weight_nmono _

theorem complete (hp : P.Good) (a b) : GComplete (B.field (beam P a b)) :=
  (weight hp a b).complete (by est)

theorem gap (hp : P.Good) (a b) :
    Gap B.scale (-0.0009) (B.exp (beam P a b)).val 1 :=
  flow_near_one (complete hp a b) (weight hp a b).field

theorem beam_false (P : Panel B) (a) : beam P a false = -beam P a true := by
  rw [beam, beam, ← map_neg, coef, coef, ← neg_mul]
  have he : (fun _ : ι => sign false * 2⁻¹) = -(fun _ => sign true * 2⁻¹) :=
    funext fun _ => neg_mul (1 : ℝ) _
  rw [he, AGerm.const_neg]

theorem beam_act (hp : P.Good) (a b) {x} (hx : Width B.scale (Site.radius k) x) :
    P.Act (.sensor a) (if b then 1 else -1) x ((B.exp (beam P a b)).val * x) := by
  have he : (if b then 1 else -1 : ι → ℝ) = (fun _ => sign b) := by cases b <;> rfl
  rw [he]
  refine ⟨hx, hx.stable ((gap hp a b).mono (by unfold Site.radius; est [B.rates.rules])), ?_⟩
  let f := B.multiplier (.sensor a) (fun _ => sign b)
  have he : const (fun i => (B.dUnit i : ℝ) ^ 2) * (const f * P.obs a) = coef P a b := by
    rw [coef, ← mul_assoc, ← AGerm.const_mul]
    have he : (fun i => (B.dUnit i : ℝ) ^ 2) * f = (fun _ => sign b * 2⁻¹) := by
      funext i
      change B.d i ^ 2 * (sign b * 2⁻¹ * (B.d i)⁻¹ ^ 2) = _
      vector [(B.d_pos i).ne']
    rw [he]
  have hc := (covariance B).pulse (pin D) 2 B.dUnit (const f * P.obs a)
  rw [he] at hc
  intro x' h
  exact hc (complete hp a b) ((hp.exact_sensor a (O.const _)).complete (by est)) h

theorem eval_beam (P : Panel B) (a b) :
    evalPh B.s (beam P a b) =
      (coef P a b).onPh D.d * (xpos B.s (pin D) * xpos B.s (pin D)) := by
  rw [beam, eval_pulse, xpos]
  rw [← sq, mul_pow, ← mul_assoc]
  rw [mul_comm _ ((coef P a b).onPh _)]

/-- Sensor step on canonical coordinates by zero second derivative. -/
theorem beam_exp_x (hp : P.Good) (a) (j : Axis D.d) :
    (xpos B.s j).pre (B.exp (beam P a true)).val =
      xpos B.s j + (coef P a true).onPh D.d *
        (const (fun _ => (pin D).vec j + (pin D).vec j) * xpos B.s (pin D)) := by
  let π := B.tensor.phase D.d B.s
  let f := (coef P a true).onPh D.d
  let x := xpos B.s (pin D)
  have hpb : π.pb (xpos B.s j) f = 0 := by
    rw [Tensor.pb_skew, B.tensor.pb_onPh_xpos, neg_zero]
  have hc : π.pb f x = 0 := B.tensor.pb_onPh_xpos ..
  have hv : π.pb x f = 0 := by rw [Tensor.pb_skew, hc, neg_zero]
  refine (complete hp a true).exp_affine ?_ ?_
  · change π.pb _ (evalPh B.s _) = _
    rw [eval_beam, Tensor.pb_mul, Tensor.pb_mul, hpb, zero_mul, zero_add, B.tensor.pb_xpos]
    rw [mul_comm (xpos B.s _) (const _), ← add_mul, ← AGerm.const_add]
    rfl
  · change π.pb _ (evalPh B.s _) = _
    rw [eval_beam]
    rw [Tensor.mul_pb, Tensor.mul_pb, Tensor.const_pb]
    unfold f x at hc hv
    simp only [Tensor.pb_mul, Tensor.pb_self, hc, hv, mul_zero, zero_mul, add_zero]

theorem beam_shear (hp : P.Good) {a} {f o}
    (hf : (B.exp (beam P a true)).val.Rep f) (ho : (P.obs a).Rep o) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      B.sFun z.1 (f z.1 z.2).1 • (f z.1 z.2).2 =
        B.sFun z.1 z.2.1 • (z.2.2 +
          (o z.1 z.2.1 * z.2.2 (pin D)) • (pin D).vec) := by
  refine (eventually_all.mpr fun j => ?_).mono (fun _ h => funext h)
  have h := (B.s_rep.xpos j).pre hf
  rw [beam_exp_x hp] at h
  filter_upwards [h.eventually ((B.s_rep.xpos j).add
    ((((const_rep _).mul ho).onPh D.d).mul ((const_rep _).mul (B.s_rep.xpos _))))]
    with z e
  refine e.trans ?_
  rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply]
  rw [show sign true = 1 from rfl]
  vector

/-! ## Which input data determine the base shift in a sensor?

Read the subsystem given by the base and the offset in the driving
coordinate. In the field, the term differentiating the canonical
offset is a function of this subsystem, and that differentiating
the observation rescales normalized offsets; both terms close on it.
-/

def mask (D : Dim) : D.Z →L[ℝ] D.Z :=
  (ContinuousLinearMap.single ℝ _ (pin D)).comp (.proj (pin D))

def reset (D : Dim) : D.NPhase →L[ℝ] D.NPhase :=
  (ContinuousLinearMap.id ℝ D.NB).prodMap (mask D)

theorem pin_mask (z : D.Z) : mask D z (pin D) = z (pin D) :=
  show (Pi.single (pin D) (z (pin D)) : D.Z) _ = _ from Pi.single_eq_same _ _

theorem mask_mask (z : D.Z) : mask D (mask D z) = mask D z :=
  congrArg (fun x : ℝ => (Pi.single (pin D) x : D.Z)) (pin_mask z)

abbrev π (B : Site D k l) := B.tensor.phase D.d B.s

def Closed (B : Site D k l) (H : LGerm l D.phaseDom ℝ) : Prop :=
  (∃ f, H.Rep f ∧ ∀ i z, f i (reset D z) = f i z) ∧
  (∃ v, ((π B).ham H).Rep v ∧ ∀ i z, reset D (v i (reset D z)) = reset D (v i z))

theorem Closed.mul {H K} (h : Closed B H) (k : Closed B K) : Closed B (H * K) := by
  obtain ⟨⟨_, hf, ef⟩, _, hv, ev⟩ := h
  obtain ⟨⟨_, hg, eg⟩, _, hw, ew⟩ := k
  refine ⟨⟨_, hf.mul hg, fun i z => by rw [ef, eg]⟩, ?_⟩
  rw [Tensor.ham_mul]
  refine ⟨_, (hf.smul hw).add (hg.smul hv), fun i z => ?_⟩
  simp only [map_add, map_smul, ef, eg, ev, ew]

theorem closed_pin (B : Site D k l) : Closed B (xpos B.s (pin D)) := by
  refine ⟨⟨_, B.s_rep.xpos _, ?_⟩, ?_⟩
  · exact fun i z => congrArg (_ * ·) (pin_mask z.2)
  rw [π, Tensor.ham_xpos]
  exact ⟨_, zero_rep.pair ((B.s_inv_rep.onPh D.d).smul (const_rep _)), fun _ _ => rfl⟩

theorem closed_onPh (B : Site D k l) (a : NGerm D l ℝ) :
    Closed B (a.onPh D.d) := by
  refine ⟨⟨_, a.rep_ok.onPh _, fun _ _ => rfl⟩, ?_⟩
  rw [π, Tensor.ham_onPh]
  refine ⟨_, ((AGerm.rep_ok _).onPh _).pair (((AGerm.rep_ok _).onPh _).smul offsets_rep),
    fun i z => Prod.ext rfl ?_⟩
  change mask D ((_ : ℝ) • mask D z.2) = mask D ((_ : ℝ) • z.2)
  rw [map_smul, map_smul, mask_mask]
  rfl

theorem beam_base (hp : P.Good) {a} {f}
    (hf : (B.exp (beam P a true)).val.Rep f) :
    ∃ g : ι → D.NPhase → D.NB, ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      (f z.1 z.2).1 = g z.1 (reset D z.2) := by
  let X := B.field (beam P a true)
  let Y := X.map (reset D)
  have hc : GComplete Y := GSmall.complete ⟨_, B.tendsto_w_neg
    (show -0.0009 < 0 by est), (weight hp a true).field.map _⟩
  obtain ⟨R, hR⟩ : ∃ R : Test D l, R.Rep (fun _ => reset D) :=
    ⟨_, LMap.fixed_rep (S := D.phaseDom) (T := D.phaseDom) (reset D)
      (fun _ _ => (reset D).analyticAt _) (fun _ hz => ⟨hz.1, trivial⟩)⟩
  have h : Closed B (evalPh B.s (beam P a true)) := by
    rw [eval_beam]
    exact (closed_onPh B _).mul ((closed_pin B).mul (closed_pin B))
  obtain ⟨v, hv, ev⟩ := h.2
  have he : R.toG.dir X = Y.pre R := by
    refine (hR.dir hv).eq ((hv.map _).pre hR) (.of_forall fun z => ?_)
    rw [(reset D).hasFDerivAt.fderiv]
    exact (ev _ _).symm
  have hd := congrArg LMap.toG (flow_semiconj (complete hp a true) hc R he)
  have h := ((hR.comp hf).iff ((flowExp Y).val.rep_ok.comp hR)).mp hd
  refine ⟨fun i z => ((flowExp Y).val.rep i z).1, h.mono fun _ e => ?_⟩
  have h := congrArg Prod.fst e
  exact h

/-! ## Through the virtual lens -/

abbrev Rays (D : Dim) (ι : Type) := D.Sensor → Bool → ι → D.NPhase → D.NPhase

structure Display (P : Panel B) (r : ι → D.NB → ℝ) (C : ι → ℝ × D.NB → D.NB)
    (f : Rays D ι) : Prop extends Plan P r C where
  ray (a b) : (B.exp (beam P a b)).val.Rep (f a b)

def back (r : D.NB → ℝ) := zoom (fun x => (r x)⁻¹)

def sensor (r : ι → D.NB → ℝ) (f : Rays D ι) (i : ι) (a : D.Sensor) (b : Bool)
    (x : D.NPhase) : D.NPhase :=
  back (r i) (f a b i (zoom (r i) x))

def glass (B : Site D k l) (r : ι → D.NB → ℝ) (o : D.Sensor → ι → D.NB → ℝ)
    (C : ι → ℝ × D.NB → D.NB) (f : Rays D ι) : Glass D ι :=
  ⟨r, o, shift B C, sensor r f⟩

def input (B : Site D k l) (r : ι → D.NB → ℝ) (i : ι) (x : D.NPhase) :=
  zoom (r i) (B.src i x)

theorem zoom_back {r : D.NB → ℝ} {x : D.NPhase} (h : r x.1 ≠ 0) :
    zoom r (back r x) = x := Prod.ext rfl (smul_inv_smul₀ h _)

theorem back_zoom {r : D.NB → ℝ} {x : D.NPhase} (h : r x.1 ≠ 0) :
    back r (zoom r x) = x := Prod.ext rfl (inv_smul_smul₀ h _)

variable {r : ι → D.NB → ℝ} {o : D.Sensor → ι → D.NB → ℝ}
  {C : ι → ℝ × D.NB → D.NB} {f : Rays D ι}

namespace Display
variable (h : Display P r C f)
include h

theorem test_input : ∃ x : Test D l, x.Rep (input B r) :=
  test LMap.fst_rep
    ((h.ratio.pre LMap.fst_rep).smul ((const_rep B.H).smul LMap.snd_rep))
    (((h.good.ratio.est.pre _).smul
      ((Est.const B.H_size).smul (LMap.snd.est.est _))).bdd (by est [B.rates.rules]))

theorem unit_rep : P.unit.val.Rep r := h.ratio

theorem ne :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter, r z.1 z.2.1 ≠ 0 :=
  ADom.tendsto_left.eventually (h.unit_rep.unitOK.mono fun _ => And.left)

theorem shows : P.Shows (glass B r o C f) := by
  refine h.toPlan.shows _ _ ?_
  intro a b x hx
  have ha := beam_act h.good a b hx.width
  have hy := (h.ray a b).mul hx.rep
  exact ⟨_, ha, ha.widthY, hy.congr ((hy.tendsto.eventually h.ne).mono fun _ he =>
    (zoom_back he).symm)⟩

theorem displacement (a : D.Sensor) (p) (hp : p ∈ D.nbDom) (z : D.Z) :
    AEst l (fun _ => (p, z)) 1
      (fun i x => sensor r f i a true (B.src i x) - B.src i x)
      (fun i => (B.H i ^ 11)⁻¹) := by
  obtain ⟨x, hx⟩ := h.test_input
  have hi : P.unit⁻¹.val.Rep (fun i x => (r i x)⁻¹) :=
    P.unit⁻¹.val.rep_ok.congr (h.unit_rep.unitOK.mono fun _ h => h.2.symm)
  obtain ⟨b, hb, he⟩ : ∃ b : LGerm l D.phaseDom D.NPhase, b.Rep (fun i => back (r i)) ∧
      Est B.scale μ b :=
    ⟨_, AGerm.Rep.pair LMap.fst_rep ((hi.pre LMap.fst_rep).smul LMap.snd_rep),
      ((LMap.fst.est.est _).mono (by est [μ_eq])).pair
        (((h.good.inv_unit.est.pre _).smul (LMap.snd.est.est _)).mono (add_zero _).le)⟩
  have hg := (gap h.good a true).mul (.refl x)
  rw [one_mul] at hg
  have hd := hg.near.pre_sub he.gest
  rw [← B.w_add] at hd
  have hy := (h.ray a true).mul hx
  have he : (b.pre x).Rep B.src :=
    (hb.pre hx).congr (h.ne.mono fun _ he => back_zoom he)
  rw [budget₁₁ B]
  exact GEst.aest ((Est.mono hd (by est [B.rates.rules])).gest)
    ((hb.pre hy).sub he) ⟨hp, trivial⟩

end Display

open Set

theorem uniform {E : Type} [TopologicalSpace E] {S : Set E}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {R : ι → E → F → Prop}
    (h : ∀ᶠ z in (ADom.local l (S ×ˢ univ)).filter, R z.1 z.2.1 (B.H z.1 • z.2.2)) :
    ∀ᶠ z in (ADom.local l S).filter, ∀ w, ‖w‖ ≤ B.H z.1 → R z.1 z.2 w := by
  have ht : Tendsto (fun z => (z.1, z.2.swap)) (ADom.local l (univ ×ˢ S)).filter
      (ADom.local l (S ×ˢ (univ : Set F))).filter :=
    ADom.tendsto_local_map (ρ := id) (g := Prod.swap) tendsto_id
      (fun _ _ => continuous_swap.continuousAt) (fun _ h => ⟨h.2, h.1⟩)
  filter_upwards [ADom.eventually_time (isCompact_closedBall 0 1) (ht.eventually h)]
    with z h w hw
  have hp := B.H_pos z.1
  have he : (B.H z.1)⁻¹ • w ∈ Metric.closedBall (0 : F) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hp.le,
      inv_mul_le_iff₀ hp, mul_one]
    exact hw
  have h : R z.1 z.2 (B.H z.1 • (B.H z.1)⁻¹ • w) := h _ he
  rwa [smul_inv_smul₀ hp.ne'] at h

theorem shear_aux {z w : D.Z} {s s' r r' a : ℝ} (hs : s' ≠ 0)
    (he : s' • w = s • (r • z +
      (a * (r • z) (pin D)) • (pin D).vec)) :
    r'⁻¹ • w =
      (r'⁻¹ * s'⁻¹ * s * r) • (z + Pi.single (.inl 0) (a * z (pin D))) := by
  have hv (t : ℝ) : (Pi.single (.inl 0) t : D.Z) = t • (pin D).vec := by
    funext j
    simp [pin, Axis.vec_apply, Pi.single_apply, Axis.sign]
  rw [hv]
  rw [Pi.smul_apply] at he
  vector [hs, he]

namespace Display
variable (h : Display P r C f)
include h

theorem inverse (a : D.Sensor) :
    ∀ᶠ z in (ADom.local l D.nbDom).filter, ∀ w, ‖w‖ ≤ B.H z.1 →
      sensor r f z.1 a false (sensor r f z.1 a true (z.2, w)) = (z.2, w) := by
  obtain ⟨x, hx⟩ := h.test_input
  have hy := (h.ray a true).mul hx
  have he := (h.ray a false).mul hy
  rw [beam_false, Model.exp_neg (complete h.good a true), Units.inv_mul_cancel_left] at he
  refine uniform (B := B) (R := fun i b w => sensor r f i a false
    (sensor r f i a true (b, w)) = (b, w)) ?_
  filter_upwards [he.eventually hx, h.ne, hy.tendsto.eventually h.ne]
    with z e hn hn'
  unfold sensor
  dsimp only [Function.comp_apply, input, Site.src] at hn' e
  rw [zoom_back hn', e]
  exact back_zoom hn

theorem law (a : D.Sensor) {o} (ho : (P.obs a).Rep o) :
    ∀ᶠ z in (ADom.local l D.nbDom).filter, ∀ v : ℝ,
      ∃ (p' : D.NB) (s : ℝ), ∀ w : D.Z, ‖w‖ ≤ B.H z.1 → w (pin D) = v →
        sensor r f z.1 a true (z.2, w) =
          (p', s • (w + Pi.single (.inl 0) (o z.1 z.2 * v))) := by
  obtain ⟨x, hx⟩ := h.test_input
  have hy := (h.ray a true).mul hx
  obtain ⟨g, hg⟩ := beam_base h.good (h.ray a true)
  let out i p (v : ℝ) := g i (p, Pi.single (pin D) (r i p * v))
  let size i p q := (r i q)⁻¹ * (B.sFun i q)⁻¹ * B.sFun i p * r i p
  let R i p (w : D.Z) :=
    let v := w (pin D)
    let q := out i p v
    sensor r f i a true (p, w) =
      (q, size i p q • (w + Pi.single (.inl 0) (o i p * v)))
  refine (uniform (B := B) (R := R) ?_).mono fun z hr v =>
    ⟨_, _, fun w hw he => show _ = (out z.1 z.2 v, size z.1 z.2 (out z.1 z.2 v) • _) from
      he ▸ hr w hw⟩
  filter_upwards [hx.tendsto.eventually hg,
    hx.tendsto.eventually (beam_shear h.good (h.ray a true) ho),
    hy.tendsto.eventually (ADom.tendsto_left.eventually B.sFun_pos)]
    with z hg he hs
  have eg : out z.1 z.2.1 ((B.H z.1 • z.2.2) (pin D)) =
      (f a true z.1 (input B r z.1 z.2)).1 := hg.symm
  dsimp only [R]
  rw [eg]
  exact Prod.ext rfl (shear_aux hs.ne' he)

end Display

theorem invariant {p} {a : NGerm D l ℝ} {o} (hp : B.Unitless p a) (ho : a.Rep o) :
    ∀ᶠ z in (ADom.local l (D.nbDom ×ˢ D.nbDom)).filter,
      ∀ g : D.Symmetry, g.Diag → z.2.2 = g.nb z.2.1 → o z.1 z.2.2 = o z.1 z.2.1 := by
  filter_upwards [(NB.invariant_iff ho).mp hp.invariant] with z h g hg he
  rw [h g hg he, zpow_zero, one_smul]

theorem tendsto_aligned {A E : Type} [TopologicalSpace A] [TopologicalSpace E]
    {S : Set A} {T : Set E} :
    Tendsto (fun z => (z.1, (z.2.1.1, z.2.2), (z.2.1.2, z.2.2)))
      (ADom.local l ((S ×ˢ S) ×ˢ T)).filter
      (ADom.local l ((S ×ˢ T) ×ˢ (S ×ˢ T))).filter :=
  ADom.tendsto_local_map (ρ := id) (S := (S ×ˢ S) ×ˢ T) (T := (S ×ˢ T) ×ˢ (S ×ˢ T)) (l := l) (u := l)
    (g := fun z => ((z.1.1, z.2), (z.1.2, z.2))) tendsto_id
    (fun _ _ => ((continuous_fst.fst.prodMk continuous_snd).prodMk
      (continuous_fst.snd.prodMk continuous_snd)).continuousAt)
    (fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩)

namespace Display
variable (h : Display P r C f)
include h

theorem twin_sensor (a : D.Sensor) :
    ∀ᶠ z in (ADom.local l (D.nbDom ×ˢ D.nbDom)).filter, ∀ w, ‖w‖ ≤ B.H z.1 →
      ∀ g : D.Symmetry, g.Diag → z.2.2 = g.nb z.2.1 →
        (sensor r f z.1 a true (z.2.2, w)).2 = (sensor r f z.1 a true (z.2.1, w)).2 := by
  obtain ⟨x, hx⟩ := h.test_input
  have hy := (h.ray a true).mul hx
  have hf := (Model.Gauge.exp ((weight h.good a true).mono (by est))).equivariant (h.ray a true)
  have hi := invariant h.good.ratio h.ratio
  refine uniform (B := B) (S := D.nbDom ×ˢ D.nbDom)
    (R := fun i z w => ∀ g : D.Symmetry, g.Diag → z.2 = g.nb z.1 →
      (sensor r f i a true (z.2, w)).2 = (sensor r f i a true (z.1, w)).2) ?_
  filter_upwards [tendsto_aligned.eventually (hx.tendsto_pair.eventually hf),
    ADom.tendsto_left.eventually hi,
    tendsto_aligned.eventually (hy.tendsto_pair.eventually
      (Mech.tendsto_phase_pair.eventually hi))]
    with z hf hi ho g hg he
  have ev := hf g hg (Prod.ext he (congrArg (· • _) (hi g hg he)))
  have eo := ho g hg (congrArg Prod.fst ev)
  have e := congrArg₂ (fun r : ℝ => fun v : D.Z => r⁻¹ • v) eo (congrArg Prod.snd ev)
  exact e

theorem nominal (ho : ∀ a, (P.obs a).Rep (o a)) :
    ND.Nominal l B.nb ((glass B r o C f).S B) (glass B r o C f).model B.H D.sensorCount where
  laws := by
    filter_upwards [h.analytic, h.zero, h.add, h.ode,
      eventually_all.mpr (fun a => h.law a (ho a)), eventually_all.mpr h.inverse]
      with z ha hz he hd h₁ h₂
    exact ⟨ha, hz, fun ht hu _ => he _ _ ht hu, hd _,
      fun {_} _ => h₁ _, fun {_} _ => h₂ _⟩
  twin := by
    filter_upwards [h.twin,
      eventually_all.mpr (fun a => invariant (h.good.obs a) (ho a)),
      eventually_all.mpr h.twin_sensor] with z hc hi hs
    exact ⟨hc, fun g hg he i _ => hi _ g hg he,
      fun g hg he i _ w hw => hs _ w hw g hg he⟩
  obs := by
    intro i _ p hp
    have he := (h.good.obs (D.sensor i)).est.mono
      (show _ ≤ -σ k by est [B.rates.rules])
    rw [Est, B.w_neg, B.wσ] at he
    exact he.aest (ho _) hp
  C := fun _ hp => h.toPlan.displacement hp
  sensor := fun _ _ p hp => h.displacement _ p hp

theorem presents (ho : ∀ a, (P.obs a).Rep (o a)) :
    P.Presents (glass B r o C f) where
  nominal := h.nominal ho
  shows {κ u ρ} e Q hq hm he := by
    have hg : Display Q (r ∘ ρ) (C ∘ ρ) (fun a b => f a b ∘ ρ) := by
      refine ⟨h.toPlan.reindex e hq hm, fun a b => ?_⟩
      have eq : PolyHam.reidx e (beam P a b) = beam Q a b := by
        unfold beam
        change MvPolynomial.map (AGerm.reidxHom e).toRingHom _ = _
        rw [map_nmono]
        change nmono (Units.map (AlgHom.toMonoidHom' (AGerm.reidxHom e)) B.s) _
          ((coef P a b).reidx e) = _
        rw [B.map_s]
        unfold coef
        rw [AGerm.reidx_mul, AGerm.reidx_const, he]
        rfl
      have hv := (h.ray a b).reidx e
      rw [Model.reidx_exp (complete h.good a b), eq] at hv
      exact hv
    exact hg.shows (o := fun a => o a ∘ ρ)

end Display
end OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Virtual

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH
open Virtual

public theorem virtualTheorem : VirtualTheorem := by
  intro D k ι l B
  refine ⟨covariance B, ?_⟩
  intro P hp r o hr ho
  have h : Display P r _ _ :=
    ⟨⟨hp, hr, (center_complete hp).path.rep_ok⟩, fun a b => (B.exp (beam P a b)).val.rep_ok⟩
  exact ⟨_, _, h.presents ho⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH
