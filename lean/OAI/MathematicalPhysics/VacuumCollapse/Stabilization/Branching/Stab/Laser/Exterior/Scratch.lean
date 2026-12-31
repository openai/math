module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Radio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Tail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Preparing compact pages by nonstationary oscillatory primitives

A preparatory step of the Finale.

* Generic compact oscillator (`Scratch.Phase.primitive`).
  With fast parameter K and readout `read g(x)=g(x,Kφ(x))`, invert one longitudinal
  derivative by reading out an angular primitive times reciprocal longitudinal pitch;
  same phase, amplitude error down by 1/K. Iterate and saturate, retaining an exact
  oscillator representation for the now negligible error; this gives low cost also on
  derivatives. Repeat to invert any longitudinal power. Support allowed to shrink
  slice-wise (parameter fixed), to preserve exact silence on demand.
* Page preparation (`Board.Shelved.cast`). Prepare per-cell by transporting Radio
  to compact oscillator profiles. `drag_pitch` checks the longitudinal pitch of the
  pulled-back *phase*, needed as actual divisor here, against the limiting chart pitch.
  Prepare the initial page for all cells together. The resulting reading estimate
  `Board.Catches` lets us evaluate a little off the reference points and angles.
  `Radio.echoAmp` and `Radio.detune` are the Radios we'll actually feed this lemma.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Branching.Wedge SmoothBranching.Wedge SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Filter Set
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix

namespace Scratch

open Function (uncurry)
variable {P Y E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set P} {S : P → Set Y} {v : Y}

structure Good (U : Set P) (S : P → Set Y) (f : P × Y → ℝ → E) : Prop where
  center (p) (hp : p ∈ U) : CenteredProfile (S p) (fun y => f (p, y))
  cd (x) (hx : x.1 ∈ U) (t) : ContDiffAt ℝ ∞ (uncurry f) (x, t)

def D (v : Y) (f : P × Y → E) : P × Y → E := fun x => fderiv ℝ f x (0, v)

def diff (v : Y) (f : P × Y → ℝ → E) (x : P × Y) (t : ℝ) :=
  fderiv ℝ (uncurry f) (x, t) ((0, v), 0)

def read (K : ℝ) (φ : P × Y → ℝ) (f : P × Y → ℝ → E) (x : P × Y) :=
  f x (K * φ x)

namespace Good

variable {f g : P × Y → ℝ → E}
variable (h : Good U S f)
include h

lemma continuous (p) (hp : p ∈ U) (y : Y) : Continuous (f (p, y)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (h.cd (p, y) hp t).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)

lemma smooth (p) (hp : p ∈ U) :
    ContDiff ℝ ∞ (uncurry (fun y => f (p, y))) := by
  apply contDiff_iff_contDiffAt.mpr
  exact fun x => (h.cd (p, x.1) hp x.2).comp x
    ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)

lemma sub (hg : Good U S g) : Good U S (f - g) where
  cd x hx t := (h.cd x hx t).sub (hg.cd x hx t)
  center p hp := {
    periodic := fun y => ((h.center p hp).periodic y).sub ((hg.center p hp).periodic y)
    mean := fun y => (circleMean_sub (h.continuous p hp y) (hg.continuous p hp y)).trans
      (sub_eq_zero.mpr (((h.center p hp).mean y).trans ((hg.center p hp).mean y).symm))
    zero := fun y hy t => sub_eq_zero.mpr
      (((h.center p hp).zero y hy t).trans ((hg.center p hp).zero y hy t).symm)
  }

lemma const_smul (c : ℝ) : Good U S (c • f) where
  cd x hx t := contDiffAt_const.smul (h.cd x hx t)
  center p hp := (h.center p hp).smul (fun _ => c)

lemma prim [CompleteSpace E] : Good U S (fun x => circlePrim (f x)) where
  cd x hx t := contDiffAt_circlePrim t (by simp) (h.cd x hx)
  center p hp := (h.center p hp).prim (h.smooth p hp).continuous

lemma deriv (hs : ∀ p, IsClosed (S p)) (v : Y) : Good U S (diff v f) where
  cd x hx t := ((h.cd x hx t).fderiv_right le_rfl).clm_apply contDiffAt_const
  center p hp := by
    convert (h.center p hp).diff (hs p) ((h.smooth p hp).of_le (by simp)) v using 1
    funext y t
    rw [show uncurry (fun y => f (p, y)) = uncurry f ∘ (fun x => ((p, x.1), x.2)) from rfl,
      fderiv_comp]
    rotate_left
    · exact (h.cd _ hp t).differentiableAt (by simp)
    · fun_prop
    rw [(((hasFDerivAt_const _ _).prodMk (hasFDerivAt_fst)).prodMk hasFDerivAt_snd).fderiv]
    rfl

end Good

structure Pitch (v : Y) (U : Set P) (S : P → Set Y) (T : Set Y) (φ d : P × Y → ℝ) : Prop where
  isOpen : IsOpen U
  closed : IsClosed T
  slice (p) : IsClosed (S p)
  sub (p) : S p ⊆ T
  cd (x) (hp : x.1 ∈ U) (hy : x.2 ∈ T) :
    ContDiffAt ℝ ∞ φ x ∧ ContDiffAt ℝ ∞ d x ∧ D v φ x * d x = 1

-- Same chain rule as in CircleOp

theorem evalDiff {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ → E} {x : X} {φ : X → ℝ}
    (hf : DifferentiableAt ℝ (uncurry f) (x, φ x)) (hφ : DifferentiableAt ℝ φ x)
    {d : E} (hd : HasDerivAt (f x) d (φ x)) (v : X) :
    fderiv ℝ (fun y => f y (φ y)) x v =
      fderiv ℝ (uncurry f) (x, φ x) (v, 0) + (fderiv ℝ φ x v) • d := by
  have he : fderiv ℝ (uncurry f) (x, φ x) (0, 1) = d :=
    (hf.hasFDerivAt.comp (f := (x, ·)) (φ x)
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).hasDerivAt.unique hd
  calc
    _ = fderiv ℝ (uncurry f) (x, φ x) (v, fderiv ℝ φ x v) :=
      congrArg (· v) (hf.hasFDerivAt.comp (f := fun y => (y, φ y)) x
        ((hasFDerivAt_id _).prodMk hφ.hasFDerivAt)).fderiv
    _ = _ := by
      rw [← he, ← map_smul, ← map_add]
      congr 1
      simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
        Prod.mk_add_mk, add_zero, zero_add]

namespace Pitch

variable {T : Set Y} {φ d : P × Y → ℝ} (h : Pitch v U S T φ d)
variable {f : P × Y → ℝ → E} (hf : Good U S f)
include h hf

lemma off {x} (hp : x.1 ∈ U) (hy : x.2 ∉ T) : f =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuousAt_fst.eventually (h.isOpen.eventually_mem hp),
    continuousAt_snd.eventually (h.closed.isOpen_compl.eventually_mem hy)] with z hz hn
  funext t
  exact (hf.center _ hz).zero _ (fun g => hn (h.sub _ g)) _

lemma read_cd (K : ℝ) (x) (hp : x.1 ∈ U) : ContDiffAt ℝ ∞ (read K φ f) x := by
  by_cases hy : x.2 ∈ T
  · exact (hf.cd _ hp _).comp x
      (contDiffAt_id.prodMk (contDiffAt_const.mul (h.cd _ hp hy).1))
  exact contDiffAt_const.congr_of_eventuallyEq ((h.off hf hp hy).mono fun z hz => congrFun hz _)

lemma scale : Good U S (fun x t => d x • f x t) where
  center p hp := (hf.center p hp).smul _
  cd x hp t := by
    by_cases hy : x.2 ∈ T
    · exact ((h.cd _ hp hy).2.1.comp _ contDiffAt_fst).smul (hf.cd _ hp t)
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (h.off hf hp hy)] with z hz
    exact smul_eq_zero_of_right _ (congrFun hz _)

variable [CompleteSpace E]

lemma step (K : ℝ) :
    let u := fun x => circlePrim (fun s => d x • f x s)
    EqOn (D v (read K φ u)) (K • read K φ f + read K φ (diff v u)) (Prod.fst ⁻¹' U) := by
  let g := fun x s => d x • f x s
  intro u x hp
  have hg : Good U S g := h.scale hf
  have hu : Good U S u := hg.prim
  change x.1 ∈ U at hp
  change D v (fun y => u y (K * φ y)) x = K • f x _ + diff v u x _
  by_cases hy : x.2 ∈ T
  · have hφ := (h.cd x hp hy).1.differentiableAt (by simp)
    have hd : HasDerivAt (u x) (d x • f x (K * φ x)) (K * φ x) := by
      have hd := hasDerivAt_circlePrim ((hg.center _ hp).periodic x.2) (hg.continuous _ hp _) (K * φ x)
      rwa [(hg.center _ hp).mean, sub_zero] at hd
    unfold D
    rw [evalDiff (φ := fun y => K * φ y) ((hu.cd _ hp _).differentiableAt (by simp))
        (hφ.const_mul K) hd, (hφ.hasFDerivAt.const_mul K).fderiv]
    simp only [smul_apply, smul_eq_mul, smul_smul]
    rw [mul_assoc, ← D, (h.cd x hp hy).2.2, mul_one, add_comm]
    rfl
  · have hz : (fun y => u y (K * φ y)) =ᶠ[𝓝 x] (fun _ => 0) :=
      (h.off hu hp hy).mono fun z h => congrFun h _
    rw [(h.off hf hp hy).eq_of_nhds,
      (h.off (hu.deriv h.slice v) hp hy).eq_of_nhds]
    simp [D, hz.fderiv_eq]

end Pitch

structure Regular (w : Scale) (U : Set P) (S : Hy (P → Set Y)) (T : Set Y)
    (f : Hy (P × Y → ℝ → E)) : Prop where
  good : Ev (Good U S f)
  jet (x : Hy (P × Y)) (hp : Ev (x.1 ∈ U)) (hy : Ev (x.2 ∈ T)) (t : Hy ℝ) :
    AllJetAt w.sub 1 (uncurry f) (x, t)

structure Phase (w : Scale) (v : Y) (U : Set P) (S : Hy (P → Set Y)) (T : Set Y)
    (φ d : Hy (P × Y → ℝ)) : Prop where
  pitch : Ev (Pitch v U S T φ d)
  jet (x : Hy (P × Y)) (hp : Ev (x.1 ∈ U)) (hy : Ev (x.2 ∈ T)) :
    AllJetAt w.sub 1 φ x ∧ AllJetAt w.sub 1 d x

section
variable {w : Scale} {S : Hy (P → Set Y)} {T : Set Y} {φ d : Hy (P × Y → ℝ)}
variable (h : Phase w v U S T φ d) {f g : Hy (P × Y → ℝ → E)}

namespace Regular

variable (hf : Regular w U S T f)
include hf

lemma sub (hg : Regular w U S T g) : Regular w U S T (f - g) where
  good := (hf.good.and hg.good).mono fun ⟨a, b⟩ => a.sub b
  jet x hp hy t := (hf.jet x hp hy t).sub (hg.jet x hp hy t)

lemma const_smul {c : Hy ℝ} (hc : c ≲[w.sub] 1) : Regular w U S T (c • f) where
  good := hf.good.mono fun a => a.const_smul _
  jet x hp hy t := ((hf.jet x hp hy t).const_smul hc).mono (by ugrow [])

include h

lemma deriv : Regular w U S T (diff v f) where
  good := (hf.good.and h.pitch).mono fun ⟨a, b⟩ => a.deriv b.slice _
  jet x hp hy t := ((hf.jet x hp hy t).fderiv.clm_apply_const (B := 1) (c := ((0, v), 0))
    (by ugrow [])).mono (by ugrow [])

lemma step [CompleteSpace E] :
    Regular w U S T (fun x => circlePrim (fun s => d x • f x s)) where
  good := (hf.good.and h.pitch).mono fun ⟨a, b⟩ => (b.scale a).prim
  jet x hp hy t := by
    refine allJetAt_circlePrim (x := x) (f := fun x s => d x • f x s) ?_ t
    intro s
    have hd : AllJetAt w.sub 1 (fun z => d z.1) (x, s) :=
      fun k => jetAt_precomp (g := d) (y := (x, s)) (ContinuousLinearMap.fst ℝ (P × Y) ℝ)
        ((h.jet x hp hy).2 k)
    exact (hd.smul (hf.jet x hp hy s)).mono (by ugrow [])

end Regular

/-- One-direction primitive with exact profile error of order `δ`. -/
def Inverts (U : Set P) (K : ℝ) (φ : P × Y → ℝ) (f : P × Y → ℝ → E)
    (v : Y) (g e : P × Y → ℝ → E) (δ : ℝ) : Prop :=
  EqOn (D v (read K φ g)) (read K φ f - δ • read K φ e) (Prod.fst ⁻¹' U)

include h in
lemma Phase.invert [CompleteSpace E] (hf : Regular w U S T f) (n : ℕ) :
    ∃ g e : Hy (P × Y → ℝ → E), Regular w U S T g ∧ Regular w U S T e ∧
      Ev (Inverts U w.K φ f v g e (w.K⁻¹ ^ n)) := by
  induction n generalizing f with
  | zero =>
    refine ⟨(f - f), f, hf.sub hf, hf, .of_forall fun [_] => ?_⟩
    simp [Inverts]
    intro x _
    change (fderiv ℝ (fun _ => (0:E)) x) (0, v) = 0
    simp
  | succ n ih =>
    -- apply prior-order approximation to primitive's error
    let u : Hy (P × Y → ℝ → E) := fun x => circlePrim (fun s => d x • f x s)
    have hu := hf.step h
    obtain ⟨g, e, hg, he, heq⟩ := ih (hu.deriv h)
    refine ⟨(w.K⁻¹ • (u - g)), ((-1:ℝ) • e), (hu.sub hg).const_smul (by ugrow [w.K_sub]),
      he.const_smul (by ugrow []), ?_⟩
    filter_upwards [heq, h.pitch, hf.good, hg.good, hu.good, w.K_pos] with _ heq hp hf' hg' hu' hK
    intro x hx
    change D v (w.K⁻¹ • (read w.K φ u - read w.K φ g)) x =
      read w.K φ f x - w.K⁻¹ ^ (n + 1) • ((-1:ℝ) • read w.K φ e x)
    have U' := (hp.read_cd hu' w.K x hx).differentiableAt (by simp)
    have G := (hp.read_cd hg' w.K x hx).differentiableAt (by simp)
    unfold D
    rw [((U'.hasFDerivAt.sub G.hasFDerivAt).const_smul _).fderiv]
    change w.K⁻¹ • (D v (read w.K φ u) x - D v (read w.K φ g) x) = _
    have q : D v (read w.K φ u) x = w.K • read w.K φ f x + read w.K φ (diff v u) x :=
      hp.step hf' w.K hx
    rw [q, heq hx, Pi.sub_apply, Pi.smul_apply]
    rw [smul_sub, smul_add, inv_smul_smul₀ hK.ne', pow_succ]
    change _ + w.K⁻¹ • read w.K φ (diff v u) x -
      w.K⁻¹ • (read w.K φ (diff v u) x - _) = _
    module

private def test (U : Set P) (S : P → Set Y) (T : Set Y) (K : ℝ) (f : P × Y → ℝ → E)
    (n : ℕ) : Prop :=
  Good U S f ∧ ∀ x, x.1 ∈ U → x.2 ∈ T → ∀ t,
    |jnorm n.unpair.1 (uncurry f) (x, t)| ≤ K ^ (1 / (n.unpair.2 + 1 : ℝ)) * |1|

private lemma regular_iff :
    Regular w U S T f ↔ ∀ n : ℕ, Ev (test U S T w.K f n) := by
  constructor
  · intro hf n
    refine Ev.and hf.good (ev_forall.mpr fun x => ev_imp.mpr fun hp =>
      ev_imp.mpr fun hy => ev_forall.mpr fun t => ?_)
    exact w.sub_iff.mp (hf.jet x hp hy t _).bound _ (by positivity)
  · intro hf
    refine ⟨(hf 0).left, fun x hp hy t k =>
      ⟨((hf 0).left.and hp).mono (fun ⟨a, b⟩ => (a.cd _ b _).of_le (WithTop.coe_le_coe.mpr le_top)),
        w.sub_iff.mpr fun ε he => ?_⟩⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
    filter_upwards [hf (Nat.pair k m), hp, hy, w.huge.one_lt] with _ a p y hK
    have b := a.2 x p y t
    rw [Nat.unpair_pair] at b
    exact b.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK.le hm.le)
      (abs_nonneg _))

include h in
lemma Phase.invert_negligible [CompleteSpace E] (hf : Regular w U S T f) :
    ∃ (g e : Hy (P × Y → ℝ → E)) (δ : Hy ℝ), Regular w U S T g ∧ Regular w U S T e ∧
      δ ≺[w.poly] 1 ∧ Ev (Inverts U w.K φ f v g e δ) := by
  obtain ⟨u, hu⟩ := sat (fun n (u : (P × Y → ℝ → E) × (P × Y → ℝ → E) × ℝ) =>
    test U S T w.K u.1 n ∧ test U S T w.K u.2.1 n ∧ w.K ^ n * |u.2.2| < |1| ∧
      Inverts U w.K φ f v u.1 u.2.1 u.2.2) (by
      intro n
      obtain ⟨g, e, hg, he, hi⟩ := h.invert hf (n + 1)
      refine ev_exists.mpr ⟨(g, e, w.K⁻¹ ^ (n + 1)), ?_⟩
      refine (eventually_all_finite (finite_Iic n)).mpr fun k hk => ?_
      refine Ev.and (regular_iff.mp hg k) (.and (regular_iff.mp he k) (.and ?_ hi))
      filter_upwards [w.huge.one_lt] with _ hK
      rw [inv_pow, abs_of_pos (by positivity), abs_one, ← div_eq_mul_inv,
        div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ hK (Nat.lt_succ_of_le hk))
  exact ⟨u.1, u.2.1, u.2.2, regular_iff.mpr fun n => (hu n).left,
    regular_iff.mpr fun n => (hu n).right.left, w.negl_iff.mpr fun n => (hu n).right.right.left,
    (hu 0).right.right.right⟩

lemma iter_cd {f : P × Y → E} {x} (hf : ContDiffAt ℝ ∞ f x) (v : Y) (n : ℕ) :
    ContDiffAt ℝ ∞ ((D v)^[n] f) x := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.fderiv_right le_rfl).clm_apply contDiffAt_const

attribute [local irreducible] AllJetAt

lemma ctr {b : Budget} {x : Hy E} : AllJetAt b 1 (fun y => y - x) x := by
  simp only [sub_eq_neg_add]
  exact AllJetAt.comp_add_left (f := fun z => z) (-x) (.id (by simp; ugrow []))

include h

lemma Phase.read_jet (hf : Regular w U S T f) (x : Hy (P × Y)) (hp : Ev (x.1 ∈ U)) :
    AllJetAt w.poly 1 (read w.K φ f) x := by
  by_cases hy : Ev (x.2 ∈ T)
  · have a : AllJetAt w.poly 1 (fun z => w.K * φ z) x :=
      (((h.jet x hp hy).1.mono_budget w.sub_le).const_smul w.K_poly.1).mono (by ugrow [])
    exact AllJetAt.comp_centered (f := fun z => (z, w.K * φ z)) (g := uncurry f)
      ((hf.jet x hp hy _).mono_budget w.sub_le) (ctr.prodMk (a.sub (.const a.val)))
  · refine AllJetAt.zero.congr ?_
    filter_upwards [h.pitch, hf.good, hp, ev_not.mpr hy] with _ a b p y
    exact (a.off b p y).mono fun z hz => congrFun hz _

omit h in
lemma joint_negligible {b : Budget} {A B : Hy ℝ}
    (a : A ≺[b] 1) (c : B ≺[b] 1) : ∃ d : Hy ℝ, d ≺[b] 1 ∧ A ≲[b] d ∧ B ≲[b] d := by
  rcases b.total A B with l|l
  · exact ⟨_, c, l, by ugrow []⟩
  · exact ⟨_, a, by ugrow [], l⟩

lemma Phase.primitive [CompleteSpace E] (N : ℕ) (hf : Regular w U S T f) :
    ∃ (g : Hy (P × Y → ℝ → E)) (δ : Hy ℝ), Regular w U S T g ∧ δ ≺[w.poly] 1 ∧
      ∀ x : Hy (P × Y), Ev (x.1 ∈ U) →
        AllJetAt w.poly δ ((D v)^[N] (read w.K φ g) - read w.K φ f) x := by
  induction N generalizing f with
  | zero =>
    refine ⟨f, 0, hf, by ugrow [], fun x _ => ?_⟩
    simp only [Function.iterate_zero_apply, sub_self]
    exact AllJetAt.zero
  | succ n ih =>
    obtain ⟨u, e, A, hu, he, hA, hi⟩ := h.invert_negligible hf
    obtain ⟨g, B, hg, hB, err⟩ := ih hu
    obtain ⟨δ, hδ, a, b⟩ := joint_negligible hA hB
    refine ⟨g, δ, hg, hδ, fun x hp => ?_⟩
    have s := (err x hp).fderiv.clm_apply_const (B := 1) (c := (0, v)) (by ugrow [])
    refine ((s.mono (by ugrow [b])).sub
      (((h.read_jet he x hp).const_smul a).mono (by ugrow []))).congr ?_
    filter_upwards [h.pitch, hu.good, hg.good, hp, hi] with _ c u' g' p i
    filter_upwards [continuousAt_fst.eventually (c.isOpen.eventually_mem p)] with y py
    simp only [Function.iterate_succ_apply', Pi.sub_apply,
      fderiv_sub ((iter_cd (c.read_cd g' w.K y py) v n).differentiableAt (by simp))
        ((c.read_cd u' w.K y py).differentiableAt (by simp))]
    change _ = D v _ y - D v (read w.K φ u) y - _
    rw [i py, Pi.sub_apply, Pi.smul_apply]
    abel

end
end Scratch

lemma via {b : Budget} {x y z : Hy ℝ} (h : y ≲[b] z) (a : Ev (x = y)) : x ≲[b] z :=
  Budget.Bound.trans (by ugrow [a]) h

namespace Board

open Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open Scratch (D ctr)
variable {θ : Turf} (B : Board θ)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def cell (i : Fin B.count) : Set (V 3) :=
  B.fleet.σ B.τ i '' {l | B.fleet.size l ≤ 1}

structure Shelved : Prop where
  padded : ∃ C : ℝ, B.fleet.Tail B.τ C ∧ C ≤ B.venue
  width : 0 < B.fleet.width

def Silent (P : B.Airwaves) : Prop := ∀ i l, B.fleet.size l < 5 → ∀ t, P i (l, t) = 0

def drag (i : Fin B.count) (ψ : X → B.Limits) (x : X × V 3) :=
  ψ x.1 i (B.fleet.ofPage B.τ i x.2)

open Classical in
def draw (i : Fin B.count) (P : X → B.Airwaves) (x : X × V 3) (t : ℝ) : V 2 :=
  let l := B.fleet.ofPage B.τ i x.2
  if x.2 ∈ B.fleet.page B.τ i ∧ B.fleet.size l < 5 then P x.1 i (l, t) else 0

def region (i : Fin B.count) (P : B.Airwaves) : Set (V 3) :=
  B.cell i ∩ { _z | ¬ B.Silent P }

namespace Shelved
open SmoothBranching.Ultra.Extensions

variable {B}
variable (h : B.Shelved) (i : Fin B.count)
include h

def cost (B : Board θ) := Classical.epsilon fun C => B.fleet.Tail B.τ C ∧ C ≤ B.venue

lemma tail : B.fleet.Tail B.τ (cost B) := (Classical.epsilon_spec h.padded).1

lemma roomy : cost B ≤ B.venue := (Classical.epsilon_spec h.padded).2

lemma compact : IsCompact (B.cell i) :=
  (B.fleet.compact_labels h.width 1).image_of_continuousOn (fun _ hz =>
    ((h.tail.paged i).σ_cd (lt_of_le_of_lt hz (show (1:ℝ)<17 by norm_num))).continuousAt.continuousWithinAt)

variable {i}

lemma cell_spec {z} (hz : z ∈ B.cell i) :
    z ∈ B.fleet.page B.τ i ∧ B.fleet.size (B.fleet.ofPage B.τ i z) ≤ 1 := by
  obtain ⟨l, hl, rfl⟩ := hz
  have hl' : l ∈ B.fleet.tags := lt_of_le_of_lt hl (show (1:ℝ)<17 by norm_num)
  rw [(h.tail.paged i).ofPage_σ hl']
  exact ⟨Fleet.σ_page hl', hl⟩

lemma cell_small {z} (hz : z ∈ B.cell i) :
    B.fleet.size (B.fleet.ofPage B.τ i z) < 5 :=
  (h.cell_spec hz).2.trans_lt (by norm_num)

lemma cell_cd {z} (hz : z ∈ B.cell i) :
    ContDiffAt ℝ ∞ (B.fleet.ofPage B.τ i) z :=
  (h.tail.paged i).ofPage_cd (h.cell_spec hz).1

variable (i)
variable {U : Set X} {ψ : Hy (X → B.Limits)} {P : Hy (X → B.Airwaves)}
variable (r : B.Radio U ψ P)

local notation "v" => (Pi.single 0 1 : V 3)

local notation "L" => B.fleet.ofPage B.τ i

include r

lemma drag_cd :
    Ev (∀ x, x.1 ∈ U → x.2 ∈ B.cell i → ContDiffAt ℝ ∞ (B.drag i ψ) x) :=
  r.frequency.cd.mono fun a x hp hy =>
    (a _ hp i _ (h.cell_small hy)).comp (f := fun y => (y.1, L y.2)) x
      (contDiffAt_fst.prodMk ((h.cell_cd hy).comp _ contDiffAt_snd))

lemma drag_pitch {x : Hy (X × V 3)} (hp : Ev (x.1 ∈ U)) (hy : Ev (x.2 ∈ B.cell i)) :
    ∃ a : ℝ, 0 < a ∧ Near (𝓝 a) (Scratch.D v (B.drag i ψ) x) := by
  obtain ⟨z, hz, zn⟩ := (h.compact i).exists_near hy
  have w : Near (𝓝 (ContinuousLinearMap.fst ℝ ℝ (V 2))) (fderiv ℝ (ψ x.1 i) (L x.2)) := by
    apply near_nhds_iff.mpr
    simpa [dist_eq_norm_sub, hasFDerivAt_fst.fderiv] using r.pitch _ hp i _ (hy.mono fun b => h.cell_small b)
  have a := (zn.map_nhds ((h.cell_cd hz).continuousAt_fderiv (by simp))).clm_apply (Near.const v)
  refine ⟨_, (h.tail.paged i).vertical (h.cell_spec hz).1, (w.clm_apply a).congr ?_⟩
  filter_upwards [hp, hy, r.frequency.cd, h.drag_cd i r] with _ p y b c
  have d := ((b _ p i _ (h.cell_small y)).comp (L x.2)
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  change DifferentiableAt ℝ (ψ x.1 i) _ at d
  have g := ((c _ p y).differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.mk x.1) x.2
    ((hasFDerivAt_const x.1 _).prodMk (hasFDerivAt_id _))
  exact congrArg (· v) ((d.hasFDerivAt.comp _
    ((h.cell_cd y).differentiableAt (by simp)).hasFDerivAt).unique g)

attribute [local irreducible] AllJetAt

omit r in
lemma cell_jet {y : Hy (V 3)} (hy : Ev (y ∈ B.cell i)) :
    AllJetAt B.ω.sub 1 (fun z => L z - L y) y :=
  let a := AllJetAt.of_compact (b := B.ω.sub) (h.compact i) (fun _ hz => h.cell_cd hz) hy
  a.sub (.const a.val)

lemma phase (hU : IsOpen U) :
    Scratch.Phase B.ω v U (fun p => B.region i (P p)) (B.cell i) (B.drag i ψ)
      (fun x => (Scratch.D v (B.drag i ψ) x)⁻¹) where
  pitch := by
    have nz : Ev (∀ x, x.1 ∈ U → x.2 ∈ B.cell i → 0 < Scratch.D v (B.drag i ψ) x) := by
      refine ev_forall.mpr fun x => ev_imp.mpr fun hp => ev_imp.mpr fun hy => ?_
      obtain ⟨_, a, b⟩ := h.drag_pitch i r hp hy
      exact b.ev_pos a
    filter_upwards [h.drag_cd i r, nz] with _ c n
    refine ⟨hU, (h.compact i).isClosed, fun _ => (h.compact i).isClosed.inter isClosed_const,
      fun _ => inter_subset_left, fun x hp hy => ⟨c _ hp hy, ?_, mul_inv_cancel₀ (n _ hp hy).ne'⟩⟩
    exact (((c _ hp hy).fderiv_right le_rfl).clm_apply contDiffAt_const).inv (n _ hp hy).ne'
  jet x hp hy := by
    have a : AllJetAt B.ω.sub 1 (B.drag i ψ) x := by
      have j := r.frequency.jet _ hp i _ (hy.mono fun b => h.cell_small b)
      exact j.comp_centered (x := x) (f := fun y => (y.1, L y.2))
        (ctr.fst.prodMk ((h.cell_jet i hy).comp_centered (f := Prod.snd) ctr.snd))
    obtain ⟨_, b, c⟩ := h.drag_pitch i r hp hy
    have d : AllJetAt B.ω.sub 1 (Scratch.D v (B.drag i ψ)) x :=
      (a.fderiv.clm_apply_const (B := 1) (c := (0, v)) (by ugrow [])).mono (by ugrow [])
    exact ⟨a, d.comp_left (AllJetAt.of_near (f := (·⁻¹)) (contDiffAt_id.inv b.ne') c)⟩

omit r [NormedSpace ℝ X] in
lemma germ_draw (P : X → B.Airwaves) {x : X × V 3} (hy : x.2 ∈ B.cell i) (t : ℝ) :
    Function.uncurry (B.draw i P) =ᶠ[𝓝 (x, t)] fun z => P z.1.1 i (L z.1.2, z.2) := by
  have s := (B.fleet.cd_size (m := ∞)).continuous.continuousAt.comp (h.cell_cd hy).continuousAt
  have πy := ((continuous_snd.comp continuous_fst).continuousAt (x := (x, t)))
  filter_upwards [πy.eventually ((h.tail.paged i).isOpen.eventually_mem (h.cell_spec hy).1),
    πy.eventually (s.eventually (gt_mem_nhds (h.cell_small hy)))] with z a b
  exact ite_eq_left ⟨a, b⟩

lemma regular_draw (hU : IsOpen U) :
    Scratch.Regular B.ω U (fun p => B.region i (P p)) (B.cell i) (B.draw i P) where
  good := by
    filter_upwards [r.cd, r.localize, r.circular] with _ a b c
    have off (x : X × V 3) (hp : x.1 ∈ U) (hy : x.2 ∉ B.region i (P x.1)) (t) :
        B.draw i P x t = 0 := by
      simp only [draw]
      split
      · rename_i hy'
        by_cases hs : B.Silent (P x.1)
        · exact hs _ _ hy'.2 t
        refine b _ hp _ _ hy'.2 (le_of_not_gt fun g => ?_) t
        exact hy ⟨⟨_, g.le, (Fleet.ofPage_spec hy'.1).2⟩, hs⟩
      · rfl
    have z (p) (hp : p ∈ U) (y : V 3) :
        Function.Periodic (B.draw i P (p, y)) (2 * π) ∧ circleMean (B.draw i P (p, y)) = 0 := by
      by_cases hy : y ∈ B.cell i
      · have eq : B.draw i P (p, y) = fun t => P p i (L y, t) :=
          funext fun _ => ite_eq_left ⟨(h.cell_spec hy).1, h.cell_small hy⟩
        exact eq.symm ▸ c p hp i _ (h.cell_small hy)
      · rw [funext (off (p, y) hp fun g => hy g.1)]
        exact ⟨fun _ => rfl, circleMean_zero⟩
    refine ⟨fun p hp => ⟨fun y => (z p hp y).1, fun y => (z p hp y).2,
      fun y hy => off (p, y) hp hy⟩, fun x hp t => ?_⟩
    by_cases hy : x.2 ∈ B.cell i
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (h.germ_draw i P hy t)
      exact (a _ hp i _ (h.cell_small hy) t).comp (f := fun z => (z.1.1, L z.1.2, z.2)) (x, t)
        (contDiffAt_fst.fst.prodMk (((h.cell_cd hy).comp (f := fun z => z.1.2) (x, t)
          contDiffAt_fst.snd).prodMk contDiffAt_snd))
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.fst.eventually (hU.eventually_mem hp),
      continuousAt_fst.snd.eventually ((h.compact i).isClosed.isOpen_compl.eventually_mem hy)]
      with z hz hn
    exact off _ hz (fun g => hn g.1) _
  jet x hp hy t := by
    refine AllJetAt.congr ?_ (hy.mono fun b => h.germ_draw i P b t)
    exact (r.jet _ hp i _ (hy.mono fun b => h.cell_small b) t).comp_centered
      (x := (x, t)) (f := fun z => (z.1.1, L z.1.2, z.2))
      (ctr.fst.fst.prodMk (((h.cell_jet i hy).comp_centered
        (x := (x, t)) (f := fun z => z.1.2) ctr.fst.snd).prodMk ctr.snd))

end Shelved

def stack : Set (V 3) := ⋃ i, B.cell i

abbrev hit (θ : Turf) (f : Page) : Page := Weyl.Dv θ.L (Page.long θ f)

lemma dv_slice {g : X × V 3 → V 2} {p : X} {f : Page}
    (hg : ∀ y, ContDiffAt ℝ ∞ g (p, y)) (hf : ∀ y, f y = g (p, y)) (n : ℕ) :
    ∀ y, Weyl.Dv n f y = (Scratch.D (Pi.single 0 1))^[n] g (p, y) := by
  induction n with
  | zero => rw [Weyl.Dv_zero]; exact hf
  | succ n ih =>
    intro y
    rw [Function.iterate_succ_apply', Nat.add_comm, Weyl.Dv_add, Weyl.Dv_one, Weyl.D1_apply]
    rw [funext ih]
    have d := (Scratch.iter_cd (hg y) (Pi.single 0 1) n).differentiableAt (by simp)
    exact congrArg (· (Pi.single 0 1)) (d.hasFDerivAt.comp (f := Prod.mk p) y
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv

lemma support_hit (f : Page) : Function.support (hit θ f) ⊆ tsupport f := by
  apply (subset_tsupport _).trans
  unfold hit Page.long
  rw [← Weyl.Dv_add]
  generalize θ.L + θ.μ = n
  induction n with
  | zero => rw [Weyl.Dv_zero]
  | succ n ih =>
    rw [Nat.add_comm, Weyl.Dv_add, Weyl.Dv_one,
      funext (Weyl.D1_apply _ _)]
    exact (tsupport_fderiv_apply_subset ℝ _).trans ih

structure PageRun (U : Set X) (T : Set (V 3)) (f : Hy (X → Page)) : Prop where
  cd : Ev (∀ x : X × V 3, x.1 ∈ U → ContDiffAt ℝ ∞ (fun y => f y.1 y.2) x)
  jet (x : Hy (X × V 3)) (hp : Ev (x.1 ∈ U)) : AllJetAt B.ω.poly 1 (fun y => f y.1 y.2) x
  support : Ev (∀ p ∈ U, tsupport (f p) ⊆ T)

def Captures (δ : Hy ℝ) (i : Fin B.count) (ψ : Hy B.Limits) (P : Hy B.Airwaves)
    (f : Hy Page) : Prop :=
  ∀ l : Hy Label, Ev (B.fleet.size l < 5) →
    ‖hit θ f (B.fleet.σ B.τ i l) - P i (l, B.ω.K * ψ i l)‖ ≲[B.ω.poly] δ

namespace Shelved

variable {B} (h : B.Shelved)
variable {U : Set X} {ψ : Hy (X → B.Limits)} {P : Hy (X → B.Airwaves)}
include h

lemma stack_compact : IsCompact B.stack := isCompact_iUnion h.compact

lemma leaf (hU : IsOpen U) (r : B.Radio U ψ P) (i : Fin B.count) :
    ∃ (f : Hy (X → Page)) (δ : Hy ℝ), B.PageRun U (B.cell i) f ∧
      Ev (∀ p ∈ U, B.Silent (P p) → f p = 0) ∧ δ ≺[B.ω.poly] 1 ∧
      ∀ p : Hy X, Ev (p ∈ U) → B.Captures δ i (ψ p) (P p) (f p) := by
  have a := h.phase i r hU
  obtain ⟨g, δ, b, c, d⟩ := a.primitive (θ.L + θ.μ) (h.regular_draw i r hU)
  let G : Hy (X × V 3 → V 2) := Scratch.read B.ω.K (B.drag i ψ) g
  have cg : Ev (∀ x, x.1 ∈ U → ContDiffAt ℝ ∞ G x) :=
    (a.pitch.and b.good).mono fun ⟨s, t⟩ => s.read_cd t _
  have sg : Ev (∀ p ∈ U, tsupport (fun y => G (p, y)) ⊆ B.cell i) := by
    refine b.good.mono fun t p hp => closure_minimal ?_ (h.compact i).isClosed
    intro y hy
    exact of_not_not fun hn => hy ((t.center p hp).zero y (fun hr => hn hr.1) _)
  obtain ⟨f, hf⟩ : ∃ f : Hy (X → Page), Ev (∀ p ∈ U, ∀ y, f p y = G (p, y)) := by
    apply (ev_exists (P := fun f : X → Page => ∀ p ∈ U, ∀ y, f p y = G (p, y))).mp
    filter_upwards [cg, sg] with _ t s
    choose f hf using show ∀ p, ∃ f : Page, p ∈ U → ∀ y, f y = G (p, y) from by
      intro p
      by_cases hp : p ∈ U
      · have cd : ContDiff ℝ ∞ (fun y => G (p, y)) :=
          contDiff_iff_contDiffAt.mpr fun y =>
            (t _ hp).comp y (contDiffAt_const.prodMk contDiffAt_id)
        have hc : HasCompactSupport (fun y => G (p, y)) :=
          (h.compact i).of_isClosed_subset (isClosed_tsupport _) (s p hp)
        exact ⟨hc.toSchwartzMap cd, fun _ _ => rfl⟩
      exact ⟨0, fun hl => (hp hl).elim⟩
    exact ⟨f, hf⟩
  have gg : Ev (∀ x, x.1 ∈ U → (fun y => f y.1 y.2) =ᶠ[𝓝 x] G) := hf.mono fun q x hp =>
    (continuousAt_fst.eventually (hU.eventually_mem hp)).mono fun y hy => q y.1 hy _
  refine ⟨f, δ, ⟨?_, ?_, ?_⟩, ?_, c, ?_⟩
  · exact (cg.and gg).mono fun ⟨s, t⟩ x hp => (s x hp).congr_of_eventuallyEq (t x hp)
  · exact fun x hp => (a.read_jet b x hp).congr ((gg.and hp).mono fun ⟨s, t⟩ => s _ t)
  · filter_upwards [hf, sg] with _ q r
    intro p hp
    rw [funext (q p hp)]
    exact r p hp
  · filter_upwards [hf, b.good] with _ q t p hp hs
    exact SchwartzMap.ext fun y =>
      (q p hp y).trans ((t.center p hp).zero y (fun hr => hr.2 hs) _)
  · intro p hp l hl
    apply via (d (p, B.fleet.σ B.τ i l) hp).val
    filter_upwards [cg, hf, hp, hl] with _ s t p' l'
    unfold hit Page.long
    rw [← Weyl.Dv_add, dv_slice (fun y => s _ p') (t _ p')]
    have g' : l ∈ B.fleet.tags := l'.trans (by norm_num)
    simp only [Pi.sub_apply, Scratch.read, draw, drag, (h.tail.paged i).ofPage_σ g',
      Fleet.σ_page g', l', and_self, ↓reduceIte]
    rfl

omit h in
lemma joint_finite {b : Budget} {ι : Type} [Fintype ι] (A : ι → Hy ℝ)
    (ha : ∀ i, A i ≺[b] 1) : ∃ d : Hy ℝ, d ≺[b] 1 ∧ ∀ i, A i ≲[b] d := by
  classical
  suffices ∀ s : Finset ι, ∃ d : Hy ℝ, d ≺[b] 1 ∧ ∀ i ∈ s, A i ≲[b] d by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by ugrow [], by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x, c, e⟩ := ih
    obtain ⟨d, g, u, w⟩ := Scratch.joint_negligible c (ha i)
    refine ⟨d, g, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact w
    · exact (e j hj).trans u

lemma recording (hU : IsOpen U) (r : B.Radio U ψ P) :
    ∃ (f : Hy (X → Page)) (δ : Hy ℝ), B.PageRun U B.stack f ∧
      Ev (∀ p ∈ U, B.Silent (P p) → f p = 0) ∧ δ ≺[B.ω.poly] 1 ∧
      ∀ (p : Hy X), Ev (p ∈ U) → ∀ (i : Fin B.count), B.Captures δ i (ψ p) (P p) (f p) := by
  choose g A hg hs ha hc using h.leaf hU r
  obtain ⟨δ, hd, he⟩ := joint_finite A ha
  have supp : Ev (∀ i, ∀ p ∈ U, tsupport (g i p) ⊆ B.cell i) := by
    rw [Ev, eventually_all]; exact fun i => (hg i).support
  refine ⟨(fun p => ∑ i, g i p), δ, ⟨?_, ?_, ?_⟩, ?_, hd, ?_⟩
  · have s : Ev (∀ i, ∀ x : X × V 3, x.1 ∈ U → ContDiffAt ℝ ∞ (fun y => g i y.1 y.2) x) := by
      rw [Ev, eventually_all]; exact fun i => (hg i).cd
    filter_upwards [s] with _ s x hx
    simp only [sum_apply]
    exact ContDiffAt.sum (fun i _ => s i _ hx)
  · intro x hp
    simp only [sum_apply]
    exact AllJetAt.sum (fun i _ => (hg i).jet _ hp)
  · filter_upwards [supp] with _ t p hp
    apply closure_minimal _ h.stack_compact.isClosed
    intro z hz
    by_contra a
    refine hz ((sum_apply _ _ _).trans (Finset.sum_eq_zero fun i _ =>
      of_not_not fun hn => a (mem_iUnion.mpr ⟨i, t i p hp (subset_tsupport _ hn)⟩)))
  · have s : Ev (∀ i, ∀ p ∈ U, B.Silent (P p) → g i p = 0) := by
      rw [Ev, eventually_all]; exact hs
    exact s.mono fun t p hp hs => Finset.sum_eq_zero fun i _ => t i p hp hs
  · intro p hp i l hl
    refine via ((hc i p hp l hl).trans (he i)) ?_
    filter_upwards [hp, hl, supp] with _ hp hl t
    congr 2
    unfold hit
    rw [map_sum, map_sum, sum_apply, Finset.sum_eq_single i]
    · intro j _ hj
      by_contra a
      have z := (h.cell_spec (t j p hp (support_hit (θ := θ) (g j p) a))).1
      refine hj (h.tail.unique 0 z ?_).2
      simpa [B.τ.rates.dil_zero] using (Fleet.σ_page (τ := B.τ) (i := i)
        (show l ∈ B.fleet.tags from hl.trans (by norm_num)))
    · simp

end Shelved

def amplify (d : B.Limits) (P : B.Airwaves) : B.Airwaves := fun i x => d i x.1 • P i x

def echoAmp (K : ℝ) (P : B.Airwaves) : B.Airwaves := B.amplify (fun _ _ => K⁻¹) P
def detune (d : B.Limits) (P : B.Airwaves) := B.amplify d (B.theta P)

def Catches (δ : Hy ℝ) (ψ : Hy B.Limits) (P : Hy B.Airwaves) (f : Hy Page) : Prop :=
  ∀ (i : Fin B.count) (l : Hy Label), Ev (B.fleet.size l < 5) →
    ∀ (a : Hy ℝ) (y : Hy (V 3)) (t : Hy ℝ),
      δ ≲[B.ω.poly] a → ‖y - B.fleet.σ B.τ i l‖ ≲[B.ω.poly] a →
      t - ψ i l ≲[B.ω.poly] a →
      ‖hit θ f y - P i (l, B.ω.K * t)‖ ≲[B.ω.poly] a

variable {B} {U : Set X} {ψ d : Hy (X → B.Limits)} {P : Hy (X → B.Airwaves)}

attribute [local irreducible] AllJetAt

namespace Radio

variable (h : B.Radio U ψ P)
include h

lemma amplify (a : B.Frequency U d) :
    B.Radio U ψ (fun p => B.amplify (d p) (P p)) where
  frequency := h.frequency
  pitch := h.pitch
  cd := by
    filter_upwards [a.cd, h.cd] with _ s t p hp i l hl y
    exact ((s _ hp i l hl).comp (f := fun x => (x.1, x.2.1)) (p, l, y)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)).smul (t p hp i l hl y)
  jet p hp i l hl y :=
    (((a.jet p hp i l hl).comp_centered (f := fun x => (x.1, x.2.1))
      (x := (p, l, y)) ((ctr (x := (p, l, y))).fst.prodMk ctr.snd.fst)).smul
        (h.jet p hp i l hl y)).mono (by ugrow [])
  circular := by
    filter_upwards [h.circular] with _ s p hp i l hl
    obtain ⟨g, m⟩ := s _ hp i _ hl
    refine ⟨fun t => congrArg ((d p i l) • ·) (g t),
      (circleMean_smul (d p i l) (fun t => P p i (l, t))).trans ?_⟩
    rw [m, smul_zero]
  localize := h.localize.mono fun s p hp i l hl g t => smul_eq_zero_of_right _ (s p hp i l hl g t)

lemma echoAmp : B.Radio U ψ (fun p => B.echoAmp B.ω.K (P p)) :=
  h.amplify ⟨.of_forall fun _ _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ => .const (by ugrow [B.ω.K_sub])⟩

lemma theta : B.Radio U ψ (fun p => B.theta (P p)) := by
  have g : Ev (∀ p ∈ U, ∀ i l, B.fleet.size l < 5 →
      (fun t => B.theta (P p) i (l, t)) = deriv (fun t => P p i (l, t)) ∧
      ∀ t : ℝ, (fun x : X × Label × ℝ => B.theta (P x.1) i x.2) =ᶠ[𝓝 (p, l, t)]
        fun x => fderiv ℝ (fun y => P y.1 i y.2) x (0, 0, 1)) := by
    filter_upwards [h.cd] with _ a p hp i l hl
    constructor
    · funext t
      have d := ((a p hp i l hl t).comp (l, t) (contDiffAt_const.prodMk contDiffAt_id)
        ).differentiableAt (by simp)
      change DifferentiableAt ℝ (P p i) _ at d
      exact (d.hasFDerivAt.comp (f := Prod.mk l) t
        ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).hasDerivAt.deriv.symm
    · intro t
      filter_upwards [((a p hp i l hl t).of_le (show 1 ≤ _ by simp)).eventually
        (by simp)] with x c
      exact congrArg (· (0, 1)) (((c.differentiableAt (by simp)).hasFDerivAt.comp
        (f := Prod.mk x.1) x.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv)
  refine ⟨h.frequency, h.pitch, ?_, ?_, ?_, ?_⟩
  · filter_upwards [g, h.cd] with _ a c p hp i l hl t
    exact (((c _ hp i l hl t).fderiv_right le_rfl).clm_apply contDiffAt_const
      ).congr_of_eventuallyEq ((a p hp i l hl).2 t)
  · intro p hp i l hl t
    refine (((h.jet _ hp i l hl t).fderiv.clm_apply_const
      (B := 1) (c := (0, 0, 1)) (by ugrow [])).mono (by ugrow [])).congr ?_
    filter_upwards [g, hp, hl] with _ a b c
    exact (a p b i l c).2 t
  · filter_upwards [g, h.cd, h.circular] with _ a c s p hp i l hl
    have hp' := (s p hp i l hl).1
    rw [(a p hp i l hl).1]
    refine ⟨fun t => ?_, circleMean_deriv hp' (contDiff_iff_contDiffAt.mpr fun t => ?_)⟩
    · rw [← deriv_comp_add_const, funext hp']
    · exact ((c p hp i l hl t).comp (f := fun t => (p, l, t)) t (by fun_prop)).of_le (by simp)
  · filter_upwards [g, h.localize] with _ a s p hp i l hl hk t
    have e := (a p hp i l hl).1
    rw [funext (s p hp i l hl hk)] at e
    simpa using congrFun e t

lemma detune (a : B.Frequency U d) : B.Radio U ψ (fun p => B.detune (d p) (P p)) :=
  h.theta.amplify a

end Radio

lemma PageRun.hit_jet {T} {f : Hy (X → Page)} (h : B.PageRun U T f)
    {p : Hy X} (hp : Ev (p ∈ U)) (y : Hy (V 3)) :
    AllJetAt B.ω.poly 1 (hit θ (f p)) y := by
  unfold hit Page.long
  simp only [← Weyl.Dv_add]
  generalize θ.L + θ.μ = n
  induction n with
  | zero =>
    simp only [Weyl.Dv_zero]
    exact (h.jet (p, y) hp).comp_centered (x := y) (f := Prod.mk p)
      ((show AllJetAt B.ω.poly 1 (fun _ => p - p) y from .const (by simp; ugrow [])).prodMk ctr)
  | succ n ih =>
    rw [Nat.add_comm n 1]
    simp only [Weyl.Dv_add, Weyl.Dv_one]
    refine ((ih.fderiv.clm_apply_const (c := Pi.single 0 1) (B := 1) (by ugrow [])
      ).mono (by ugrow [])).congr ?_
    exact .of_forall fun [_] => .of_forall (Weyl.D1_apply _ _)

lemma viaChord {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b : Budget} {F : Hy (X → E)}
    (h : ∀ x : Hy X, AllJetAt b 1 F x) (x y : Hy X) :
    ‖F x - F y‖ ≲[b] ‖x - y‖ := by
  refine (AllJetAt.comp_sub_centered (x := (0 : Hy ℝ))
    (A := ‖x - y‖) (f := fun _ => x) (g := fun _ => y) (.const (by ugrow []))
    (.const (by simp; ugrow [])) (.const (by simp; ugrow [])) (fun z _ => h z)).val.trans ?_
  ugrow []

omit [NormedSpace ℝ X] in
lemma viaFour {b : Budget} {x y z w : Hy X} {a : Hy ℝ} (hx : ‖x - y‖ ≲[b] a)
    (hy : ‖y - z‖ ≲[b] a) (hz : ‖w - z‖ ≲[b] a) : ‖x - w‖ ≲[b] a := by
  have h : Ev (‖x - w‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖w - z‖) :=
    .of_forall fun [_] => by
      simpa [← dist_eq_norm_sub, dist_comm w z] using dist_triangle4 x y z w
  exact (Budget.Bound.of_le (.of_forall fun [_] => norm_nonneg _) h).trans ((hx.add hy).add hz)

theorem Shelved.cast (h : B.Shelved) (hU : IsOpen U) (r : B.Radio U ψ P) :
    ∃ (f : Hy (X → Page)) (δ : Hy ℝ), B.PageRun U B.stack f ∧
      Ev (∀ p ∈ U, B.Silent (P p) → f p = 0) ∧ δ ≺[B.ω.poly] 1 ∧
      ∀ p : Hy X, Ev (p ∈ U) → B.Catches δ (ψ p) (P p) (f p) := by
  obtain ⟨f, δ, g, s, d, c⟩ := h.recording hU r
  refine ⟨f, δ, g, s, d, fun p hp i l hl a y t ha hy ht => ?_⟩
  have q (b : Hy ℝ) : AllJetAt B.ω.poly 1 (fun z => P p i (l, z)) b :=
    ((r.jet p hp i l hl b).mono_budget B.ω.sub_le).comp_centered (x := b)
      (f := fun z => (p, l, z))
      ((show AllJetAt B.ω.poly 1 (fun _ => p - p) b from .const (by simp; ugrow [])).prodMk
        ((show AllJetAt B.ω.poly 1 (fun _ => l - l) b from .const (by simp; ugrow [])).prodMk ctr))
  have ht' : B.ω.K * t - B.ω.K * ψ p i l ≲[B.ω.poly] a := by
    simp only [← mul_sub]
    ugrow [B.ω.K_poly, ht]
  have a₁ := viaChord (g.hit_jet hp) y (B.fleet.σ B.τ i l)
  have a₂ := viaChord q (B.ω.K * t) (B.ω.K * ψ p i l)
  exact viaFour (a₁.trans hy) ((c p hp i l hl).trans ha) (a₂.trans (by ugrow [ht']))

lemma Shelved.stack_box (h : B.Shelved) : B.stack ⊆ Page.box (B.venue + 2) := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨⟨a, b⟩, c⟩ := (h.tail.paged i).box (subset_closure (h.cell_spec hi).1)
  have r := h.roomy.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
  exact ⟨⟨(inv_anti₀ ((by norm_num : (0:ℝ)<10).trans h.tail.cost) r).trans a, b.trans r⟩, c.trans r⟩

lemma PageRun.freeze {T} {f : Hy (X → Page)} (h : B.PageRun U T f) {p : Hy X}
    (hp : Ev (p ∈ U)) : B.PageRun U T (fun _ => f p) where
  cd := (h.cd.and hp).mono fun ⟨a, b⟩ x _ =>
    (a (p, x.2) b).comp (f := fun y : X × V 3 => (p, y.2)) x (contDiffAt_const.prodMk contDiffAt_snd)
  jet x _ := (h.jet (p, x.2) hp).comp_centered (x := x) (f := fun y => (p, y.2))
    ((show AllJetAt B.ω.poly 1 (fun _ => p - p) x from .const (by simp; ugrow [])).prodMk (ctr (x := x)).snd)
  support := (h.support.and hp).mono fun ⟨a, b⟩ _ _ => a _ b

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
