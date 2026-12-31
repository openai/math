module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfRadius
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Coord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorEst

/-!
# Smooth-family and symbol calculus for the local beam expressions

`Ac` handles both kinds of estimates simultaneously. We include smooth auxiliary
variables, for obtaining variation estimates. A flag indicates a damping gain
(important for the correction transport).

* Estimates algebra (`est` rules).
* Assuming control of the inputs at a phase point (`Ready`), build up
  estimates for all the expressions.
* How to obtain control of normalized jet families from metric hypotheses.
* Radius and cutoff; final symbol estimates at the end.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path

set_option autoImplicit false

open scoped Dominance Est

open Roll Root Filter Topology
open scoped Accelerate
set_option synthInstance.maxSize 512 -- products of normed spaces

attribute [local instance] Run.curr

open Function

abbrev Aux := ℝ × ℝ
abbrev IP := Fin 4 ⊕ Fin 3

def costs (ρ : ℝ) : (Unit ⊕ Unit) ⊕ IP → ℝ :=
  Sum.elim (fun _ => ρ) (fun _ => 1)

/-- Center and mode of estimate; `air` requests symbol estimates. -/
structure Seat (A : ℋ Type) where
  a : ℋ A
  u : ℋ Aux
  p : ℋ Phase
  rate : ℋ ℝ
  air : Prop

section

variable [Run] {A : ℋ Type} [∀ [Cur], TopologicalSpace A]

def gain (s : Seat A) : Bool → (ℋ ℝ)
  | false => 1
  | true => w s.p.1

/-- Family estimate at a seat.

* Joint regularity: smooth to any fixed order in (auxiliary, phase),
  continuously in the external parameter.
* If `air`: soft with derivatives; auxiliary derivatives cost `s.rate` each.
  For `b = true`, also gain the damping scale `w`.

Here joint regularity is in the sense of `Joint`.
Even for symbol estimates, no symbol bounds are required on any
variation in the external parameter. -/
@[estimate f -b]
structure Ac (s : Seat A) (b : Bool) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℋ (A → Aux → Phase → E)) : Prop where
  joint (n : ℕ) : Ev (Joint n (fun a => uncurry (f a)) s.a (s.u, s.p))
  sym : s.air → N.g.Sym ⊤ (uncurry (f s.a)) (s.u, s.p) (costs s.rate) (gain s b)

namespace Ac

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {s : Seat A} {b d : Bool} {f : ℋ (A → Aux → Phase → E)}

@[est_weaken]
lemma weaken (hf : Ac s b f) (h : d ≤ b) : Ac s d f where
  joint := hf.joint
  sym hs := by
    apply (hf.sym hs).mono
    cases b <;> cases d
    · exact .refl
    · contradiction
    · apply Gauge.Dom.of_le
      refine Ev.all ?_
      intro _
      change ‖w s.p.1‖ ≤ |1|
      rw [Real.norm_of_nonneg (w_pos _).le, abs_one]
      exact w_le _
    · exact .refl

@[est 9500]
lemma fixed (x : E) :
    Ac s false (fun _ _ _ => x) :=
  ⟨fun _ => Ev.all joint_const, fun _ => Gauge.Sym.const (.const x)⟩

@[est 9700]
lemma zero : Ac s true (fun _ _ _ => (0:E)) :=
  ⟨fun _ => Ev.all joint_const, fun _ => Gauge.Sym.zero⟩

lemma const {x : ℋ E} (hx : N.g.Dom x 1) :
    Ac s false (fun _ _ _ => x) :=
  ⟨fun _ => Ev.all joint_const, fun _ => Gauge.Sym.const hx⟩

lemma clm (hf : Ac s b f) (L : E →L[ℝ] G) :
    Ac s b (fun a u p => L (f a u p)) where
  joint n := by evt [hf.joint n] with h; exact h.post' L.contDiff
  sym hs := (hf.sym hs).clm L

@[est]
lemma prod {g : ℋ (A → Aux → Phase → G)} (hf : Ac s b f) (hg : Ac s d g) :
    Ac s (b && d) (fun a u p => (f a u p, g a u p)) where
  joint n := by evt [hf.joint n, hg.joint n] with h k; exact h.prodMk k
  sym hs := ((hf.weaken (Bool.and_le_left b d)).sym hs).prodMk
    ((hg.weaken (Bool.and_le_right b d)).sym hs)

@[est]
lemma neg (hf : Ac s b f) :
    Ac s b (fun a u p => -(f a u p)) := hf.clm (-.id ℝ E)

@[est]
lemma add {g : ℋ (A → Aux → Phase → E)} (hf : Ac s b f) (hg : Ac s d g) :
    Ac s (b && d) (fun a u p => f a u p + g a u p) :=
  (hf.prod hg).clm (ContinuousLinearMap.fst ℝ E E + .snd ℝ E E)

@[est]
lemma sub {g : ℋ (A → Aux → Phase → E)} (hf : Ac s b f) (hg : Ac s d g) :
    Ac s (b && d) (fun a u p => f a u p - g a u p) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma bil {g : ℋ (A → Aux → Phase → G)} (hf : Ac s b f) (hg : Ac s d g)
    (L : E →L[ℝ] G →L[ℝ] H) :
    Ac s (b || d) (fun a u p => L (f a u p) (g a u p)) where
  joint n := by evt [hf.joint n, hg.joint n] with h k; exact (h.post' L.contDiff).clm_apply k
  sym hs := by
    apply ((hf.sym hs).bilinear (hg.sym hs) L).mono
    apply Gauge.Dom.of_le; refine Ev.all ?_; intro _
    rw [Real.norm_eq_abs, abs_mul]
    cases b <;> cases d <;>
      simp only [gain, Bool.false_or, Bool.true_or, abs_one, mul_one, one_mul, le_refl]
    rw [abs_of_pos (w_pos _)]
    exact mul_le_of_le_one_left (w_pos _).le (w_le _)

@[est]
lemma smul {𝕜 : Type} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [IsScalarTower ℝ 𝕜 E] {r : ℋ (A → Aux → Phase → 𝕜)}
    (hr : Ac s d r) (hf : Ac s b f) :
    Ac s (d || b) (fun a u p => r a u p • f a u p) :=
  hr.bil hf (.lsmul ℝ 𝕜)

@[est]
lemma mul {𝕜 : Type} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {r f : ℋ (A → Aux → Phase → 𝕜)}
    (hr : Ac s d r) (hf : Ac s b f) :
    Ac s (d || b) (fun a u p => r a u p * f a u p) := hr.smul hf

@[est]
lemma div_const {f : ℋ (A → Aux → Phase → ℝ)} (hf : Ac s b f) (r : ℝ) :
    Ac s b (fun a u p => f a u p / r) := by
  simpa only [div_eq_mul_inv, Bool.or_false] using hf.mul (fixed r⁻¹)

@[est]
lemma sq {f : ℋ (A → Aux → Phase → ℝ)} (hf : Ac s b f) :
    Ac s b (fun a u p => f a u p ^ 2) := by
  simpa [pow_two] using hf.mul hf

@[est]
lemma cons {m : ℕ} {t : ℋ (A → Aux → Phase → ℝ)} {f : ℋ (A → Aux → Phase → X m)}
    (ht : Ac s b t) (hf : Ac s d f) :
    Ac s (b && d) (fun a u p => X.cons (t a u p) (f a u p)) :=
  (ht.prod hf).clm (X.consEquiv m).toContinuousLinearEquiv.toContinuousLinearMap

variable {ι : Type} [Fintype ι]

@[est 100]
lemma apply {f : ℋ (A → Aux → Phase → ι → E)} (hf : Ac s b f) (i : ι) :
    Ac s b (fun a u p => f a u p i) := hf.clm (.proj i)

@[est 150]
lemma pi {f : ℋ (ι → A → Aux → Phase → E)}
    (hf : ∀ i, Ac s b (f i)) :
    Ac s b (fun a u p i => f i a u p) where
  joint n := by
    simp only [joint_pi]
    exact Filter.eventually_all.mpr fun i => (hf i).joint n
  sym hs := Gauge.Sym.pi fun i => (hf i).sym hs

@[est]
lemma sum {f : ℋ (ι → A → Aux → Phase → E)}
    (hf : ∀ i, Ac s b (f i)) :
    Ac s b (fun a u p => ∑ i, f i a u p) := by
  simpa [sum_apply] using
    (pi hf).clm (∑ i, ContinuousLinearMap.proj i)

lemma paste [Axes E ι] {g : ℋ (E → G)} (hf : Ac s b f)
    (hg : N.g.Sym ⊤ g (f s.a s.u s.p) 1 1) :
    Ac s false (fun a u p => g (f a u p)) where
  joint n := by evt [hf.joint n, hg.uc n le_top] with h k; exact h.post k
  sym hs := by
    refine hg.comp (f := uncurry (f s.a)) (x := (s.u, s.p)) ?_
    exact ((hf.weaken (show false ≤ b by cases b <;> decide)).sym hs).drift.fits_one

end Ac
end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {ι κ : Type} [Axes E ι] [Axes G κ]

include ι in
lemma joint_pd_side {A : Type} [TopologicalSpace A] {a : A} {n : ℕ} {x : E × G}
    {f : A → E → G → H} (hf : Joint ↑(n+1) (fun a => uncurry (f a)) a x) (i : κ) :
    Joint n (fun a z => pd i (f a z.1) z.2) a x := by
  have h : Joint n (fun a z => pd (Sum.inr i) (uncurry (f a)) z) a x :=
    (hf.fderiv (by simp)).clm_apply joint_const
  exact h.congr <| (hf.eventually (by simp)).mono fun _ hz =>
    pd_side ((hz.of_le (by simp)).contDiffAt) i

end

variable [Run] {A : ℋ Type} [∀ [Cur], TopologicalSpace A]
  {s : Seat A}

namespace Ac
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b d : Bool} {f : ℋ (A → Aux → Phase → E)}

@[est]
lemma partialPhase (hf : Ac s b f) (i : IP) :
    Ac s b (fun a u p => pd i (f a u) p) where
  joint n := by evt [hf.joint (n+1)] with h; exact joint_pd_side h i
  sym hs := by
    simpa [costs] using! sym_pd_side (hf.sym hs) i

@[est]
lemma fdPhase {v : ℋ (A → Aux → Phase → Phase)}
    (hf : Ac s b f) (hv : Ac s d v) :
    Ac s (d || b) (fun a u p => fderiv ℝ (f a u) p (v a u p)) := by
  simp only [fderiv_eq_sum]
  exact sum fun i => (hv.clm (Axes.coord i)).smul (hf.partialPhase i)

end Ac

namespace Ac
variable {b d : Bool}

@[est]
lemma load' {m : ℋ (A → Aux → Spinning)} {f : ℋ (A → Aux → Field)}
    (hm : Ac s b m) (hf : Ac s d f) :
    Ac s (b || d) (fun a u p => load (m a u p) (f a u p)) := by
  unfold load
  est

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
@[est]
lemma m₁' {l : ℋ (A → Aux → Phase → ℝ)} {f : ℋ (A → Aux → Phase → E)}
    (hl : Ac s b l) (hf : Ac s d f) :
    Ac s (b || d) (fun a u p => m₁ (l a u) (f a u) p) := by
  unfold m₁ px pv
  est
  simp

@[est]
lemma m₂' {l : ℋ (A → Aux → Phase → ℝ)} {f : ℋ (A → Aux → Phase → E)}
    (hl : Ac s b l) (hf : Ac s d f) :
    Ac s (b || d) (fun a u p => m₂ (l a u) (f a u) p) := by
  unfold m₂ px pv
  est
  simp

@[est]
lemma complex {f : ℋ (A → Aux → Phase → ℝ)} (hf : Ac s b f) :
    Ac s b (fun a u p => (f a u p : ℂ)) := hf.clm Complex.ofRealCLM

@[est]
lemma toCX' {f : ℋ (A → Aux → Field)} (hf : Ac s b f) :
    Ac s b (fun a u p => toCX (f a u p)) := by
  change Ac _ _ (fun a u p i j k => Complex.ofReal (f a u p i j k))
  est

end Ac

open Gauge

/-! ### Corner inputs -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {ι κ : Type} [Axes E ι] [Axes G κ] {x : ℋ (E × G)}
  {c : ℋ (ι ⊕ κ → ℝ)}

lemma fits_first :
    N.g.Fits ⊤ Prod.fst x c (fun i => c (.inl i)) := by
  have h : N.g.Fits ⊤ (fun y => y) x c c := .id
  exact Fits.of_scaled (h.uc.clm (.fst ℝ E G)) fun j => h.scaled (.inl j)

lemma fits_second :
    N.g.Fits ⊤ Prod.snd x c (fun i => c (.inr i)) := by
  have h : N.g.Fits ⊤ (fun y => y) x c c := .id
  exact Fits.of_scaled (h.uc.clm (.snd ℝ E G)) fun j => h.scaled (.inr j)

end

lemma Ac.fixedPhase {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Phase → E)} {b : Bool} (hf : N.g.Sym ⊤ f s.p 1 (gain s b)) :
    Ac s b (fun _ _ => f) := by
  have h := hf.comp (f := Prod.snd) (x := (s.u, s.p))
    (fits_second (c := costs s.rate))
  refine ⟨fun n => ?_, fun _ => h⟩
  evt [h.uc n le_top] with hh
  exact joint_const_param hh

section

variable {z : ℋ (X 4)}

lemma C_f (h : Ev (Large z)) : Fresh z (fun x => C (x 0)) :=
  ((Fresh.id (large_soft h)).apply 0).thenDo (C_sym _)

lemma uinv_f (h : Ev (Large z)) : Fresh z (fun x => (u x)⁻¹) :=
  Fresh.inv (u_sym h) (u_mag h).2

lemma cinv_soft : N.g.Dom (fun [Cur] => c⁻¹) 1 := by dominance only [c_mag]

lemma dir_f (h : Ev (Large z)) (a : D) : Fresh z (dir a) := by
  unfold dir
  split
  · have i := (C_f h).neg.smul (Fresh.id (large_soft h)).tail
    exact (Fresh.const cinv_soft).smul (((Fresh.fixed (1:ℝ)).pair i).clm
      (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap)
  · exact .fixed _

end

def atj [Trial] (g : Met) (p : Phase) := Tay.atx g (pun p.1)

/-- Metric-family input on a seat; no regularity on bg or g away
from the region needed here. -/
structure Centered (s : Seat A) (g : ℋ (A → Aux → Met)) : Prop where
  bank : InBank (center (g s.a s.u) s.p)
  center_ac : Ac s false (fun a u => center (g a u))
  jet_ac : Ac s false (fun a u => atj (g a u))
  jet_val : N.g.Dom (atj (g s.a s.u) s.p) 1

/-- All deck inputs controlled; damping gain on amplitude, mass and spin corrector. -/
structure Ready (s : Seat A) (d : ℋ (A → Aux → Deck)) : Prop where
  active : Active s.p
  g : Centered s (fun a u => (d a u).g)
  bg : Centered s (fun a u => (d a u).bg)
  amp : Ac s true (fun a u => (d a u).a)
  mass : Ac s true (fun a u => (d a u).m)
  spin : Ac s true (fun a u => (d a u).r)

namespace Active

variable (H : Active s.p)
include H

lemma z : Ac s false (fun _ _ p => p.1) :=
  Ac.fixedPhase (Fresh.id H.bd).fst

lemma v : Ac s false (fun _ _ p => p.2) :=
  Ac.fixedPhase (Fresh.id H.bd).snd

lemma damping : Ac s false (fun _ _ p => C (p.1 0)) :=
  H.z.paste (C_f H.large)

lemma reciprocal : Ac s false (fun _ _ p => (u p.1)⁻¹) :=
  H.z.paste (uinv_f H.large)

omit H in
lemma step : Ac s false (fun _ _ _ => c) :=
  Ac.const (Scale.Bd.zero_iff.mp c_mag.1)

lemma dir' (a : D) : Ac s false (fun _ _ p => dir a p.1) :=
  H.z.paste (dir_f H.large a)

end Active

attribute [local instance] Root.matAxes

namespace Centered

variable {g : ℋ (A → Aux → Met)} (cg : Centered s g)
include cg

lemma inv_ac : Ac s false (fun a u p => (center (g a u) p).inv) :=
  cg.center_ac.paste <| cg.bank.safe.sym fun e he =>
    CAt.matInv (by est : CAt ⊤ (fun y => y) e) he.isMetric.det

lemma jet_lo : N.g.Dom (1 : ℋ ℝ) (Tay.met (atj (g s.a s.u) s.p)).det := by
  apply cg.bank.det.congr_right
  evt [cg.bank.temporal] with h
  exact congrArg Mat.det (Tay.atx_met h.isMetric.symm).symm

variable (H : Active s.p)
include H

lemma spot : Spot (center (g s.a s.u) s.p) s.p.2 := ⟨cg.bank, H.hard⟩

lemma frame_ac : Ac s false (fun a u => F (g a u)) :=
  (cg.center_ac.prod H.v).paste (cg.spot H).frame_sym

lemma root_ac : Ac s false (fun a u => rootP (g a u)) :=
  (cg.center_ac.prod H.v).paste (cg.spot H).cov_sym

lemma flux_ac : Ac s false (fun a u p => fluxwt (center (g a u) p) p.2) :=
  (cg.center_ac.prod H.v).paste (cg.spot H).flux_sym

lemma ham_ac : Ac s false (fun a u => Roll.h (g a u)) := by
  have hr : Ac s false (fun a u p => Ray.ham ((g a u) (pun p.1)) 0 p.2) :=
    (cg.center_ac.prod H.v).paste (cg.spot H).ham_sym
  unfold Roll.h dotProduct X.tail
  est [H.v, H.z, H.damping, Active.step (s := s)]

lemma drift_ac (a : D) : Ac s false (fun b u p => drift (g b u) p a) := by
  unfold drift px
  est [H.dir', cg.ham_ac H]

lemma shift_ac : Ac s false (fun a u => shift (g a u)) := by
  unfold shift px pv
  est [cg.ham_ac H]

lemma proj_ac : Ac s false (fun a u => proj (g a u)) := by
  unfold proj dw Mat.pair Mat.trace
  dsimp only
  est [cg.frame_ac H, cg.inv_ac, cg.flux_ac H]

lemma rescue_ac (i j : D) :
    Ac s false (fun a u p => rescue (center (g a u) p) p.2 i j) :=
  (cg.center_ac.prod H.v).paste ((cg.spot H).rescue_sym i j)

lemma send_ac (i : Polar) :
    Ac s false (fun a u p => send (center (g a u) p) (rootP (g a u) p)
      0 (F (g a u) p i)) := by
  have hp : Ac s false (fun a u p => pr (center (g a u) p)) :=
    cg.center_ac.paste <| cg.bank.safe.sym fun _ he => pr_reg (Tay.det_base he.isMetric)
  unfold send sl
  est [cg.root_ac H, cg.frame_ac H]

variable {b : Bool} {f : ℋ (A → Aux → Field)} (hf : Ac s b f)
include hf

lemma cascade_ac : Ac s b (fun a u p => cascade (g a u) p (f a u p)) := by
  unfold cascade
  est [cg.rescue_ac H]
  simp

lemma compress_ac : Ac s b (fun a u p => compress (g a u) p (f a u p)) := by
  unfold compress Tay.dot
  est [cg.frame_ac H, Active.step (s := s)]

lemma D0_ac (i : D) : Ac s b (fun a u => D₀ (g a u) i (f a u)) := by
  unfold D₀
  est [cg.root_ac H]

lemma A0_ac (w : List D) : Ac s b (fun a u => A₀ (g a u) (f a u) w) := by
  induction w with
  | nil => exact hf
  | cons i _ h => exact cg.D0_ac H h i

variable {K : ℋ (A → Aux → Spinning)} (hk : Ac s false K)
include hk

lemma D1_ac (i : D) (n : ℕ) :
    Ac s b (fun a u => D₁ (g a u) (K a u) i n (f a u)) := by
  unfold D₁
  est [H.dir', cg.drift_ac H, cg.shift_ac H, H.damping]
  simp

lemma D2_ac (i : D) :
    Ac s b (fun a u => D₂ (g a u) (K a u) i (f a u)) := by
  unfold D₂
  est [H.dir', cg.ham_ac H]
  simp

lemma A1_ac (w : List D) : Ac s b (fun a u => A₁ (g a u) (K a u) (f a u) w) := by
  induction w with
  | nil => exact Ac.zero.weaken (by simp)
  | cons i w ih =>
    simpa only [Bool.and_self] using! (cg.D0_ac H ih i).add (cg.D1_ac H (cg.A0_ac H hf w) hk i w.length)

lemma A2_ac (w : List D) : Ac s b (fun a u => A₂ (g a u) (K a u) (f a u) w) := by
  induction w with
  | nil => exact Ac.zero.weaken (by simp)
  | cons i w ih =>
    simpa only [Bool.and_self] using! ((cg.D0_ac H ih i).add
      (cg.D1_ac H (cg.A1_ac H hf hk w) hk i w.length)).add
        (cg.D2_ac H (cg.A0_ac H hf w) hk i)

end Centered

namespace Ready

variable {d : ℋ (A → Aux → Deck)} (h : Ready s d)
include h

lemma coeff_ac :
    Ac s false (fun a u => coeff (d a u).bg (d a u).g) := by
  exact (h.bg.jet_ac.prod h.g.jet_ac).paste
    (Tay.l_est h.bg.jet_val h.bg.jet_lo h.g.jet_val h.g.jet_lo)

variable {b : Bool}

lemma block_ac (b : Bool) (f : ℋ (A → Aux → List D → Field))
    (hf : ∀ w, Ac s b (fun a u => f a u w)) (dr : Tay.Dr) :
    Ac s b (fun a u => block (d a u).bg (d a u).g (f a u) dr) := by
  unfold block
  est [h.coeff_ac]
  simp

section
variable {f : ℋ (A → Aux → Field)} {K : ℋ (A → Aux → Spinning)}
    (hf : Ac s b f) (hk : Ac s false K)
include hf hk

lemma R1_ac :
    Ac s b (fun a u => R₁ (d a u).bg (d a u).g (K a u) (f a u)) := by
  unfold R₁ two one
  est [h.block_ac b, h.g.A0_ac h.active hf, h.g.A1_ac h.active hf hk, h.active.reciprocal]
  simp

lemma R2_ac :
    Ac s b (fun a u => R₂ (d a u).bg (d a u).g (K a u) (f a u)) := by
  unfold R₂ two one zero
  est [h.block_ac b, h.g.A0_ac h.active hf, h.g.A1_ac h.active hf hk, h.g.A2_ac h.active hf hk,
    h.active.reciprocal]
  simp

end

lemma K_ac : Ac s false (fun a u => (d a u).K) := by
  have hr := h.R1_ac (K := fun _ _ => 0) (h.g.frame_ac h.active) (Ac.zero.weaken (by decide))
  have hc := h.g.compress_ac h.active hr
  have hm : Ac s false (fun a u => driftM (d a u).bg (d a u).g) := by
    unfold driftM
    est [h.g.proj_ac h.active, h.active.damping]
  unfold Deck.K axle skewPart mm
  dsimp only
  simp only [Pi.sub_apply, Pi.add_apply]
  est [h.g.proj_ac h.active]

lemma B_ac : Ac s true (fun a u => (d a u).B) :=
  h.amp.smul (h.g.frame_ac h.active)

lemma j_ac : Ac s true (fun a u => (d a u).j) :=
  h.spin.load' (h.g.frame_ac h.active)

lemma b_ac : Ac s true (fun a u => (d a u).b) :=
  h.g.cascade_ac h.active (h.R1_ac h.B_ac h.K_ac)

lemma drive_ac : Ac s true (fun a u => (d a u).drive) :=
  ((h.R2_ac h.B_ac h.K_ac).add (h.R1_ac h.b_ac h.K_ac)).sub
    (h.active.reciprocal.sq.smul h.mass)

lemma source_ac : Ac s true (fun a u => (d a u).source) :=
  (h.g.compress_ac h.active h.drive_ac).neg

lemma last_ac : Ac s true (fun a u => (d a u).last) :=
  h.g.cascade_ac h.active (h.drive_ac.add (h.R1_ac h.j_ac h.K_ac))

lemma song_ac {ε : ℋ ℝ} (he : N.g.Dom ε 1) :
    Ac s true (fun a u => (d a u).song ε) := by
  unfold Deck.song Deck.spiral
  simp only [pow_two]
  est [h.B_ac, h.b_ac, h.j_ac, h.last_ac, Ac.const (s := s) he]

lemma bad_ac : Ac s true (fun a u => (d a u).bad2) := by
  unfold Deck.bad2 transport ham vh Roll.commutator
  est [h.spin, h.g.ham_ac h.active, h.active.damping, h.source_ac, h.K_ac]

end Ready

/-! ### Accessing metric jets -/

lemma fits_pun {z : ℋ (X 4)} (hz : Ev (Large z)) :
    N.g.Fits ⊤ pun z 1 (fun _ => (len (pun z))⁻¹) := by
  have h : N.g.Dom (u z)⁻¹ 1 := by dominance only [u_mag hz]
  refine (pun_sym hz).drift.fits (fun _ => h.congr ?_)
  apply Ev.all; intro _
  unfold u; rw [inv_div, div_eq_mul_inv, mul_comm]

def rawCosts (r : ℝ) (x : X 4) : (Unit ⊕ Unit) ⊕ D → ℝ :=
  Sum.elim (fun _ => r) (fun _ => (len x)⁻¹)

lemma atx_side {g : ℋ (Aux → Met)} {u : ℋ Aux} {x : ℋ (X 4)} {r φ : ℋ ℝ}
    (hg : N.g.Sym ⊤ (uncurry g) (u, x) (rawCosts r x) φ)
    (hx : Ev (x ≠ 0)) :
    N.g.Sym ⊤ (fun y => Tay.atx (g y.1) y.2) (u, x) (rawCosts r x) φ := by
  have hw (w : List D) : N.g.Sym ⊤ (fun y => pds w (g y.1) y.2) (u, x) (rawCosts r x)
      (φ * (len x)⁻¹ ^ w.length) := by
    induction w with
    | nil => simpa using! hg
    | cons a w h =>
      simpa [pow_succ, rawCosts, mul_assoc] using!
        sym_pd_side (f := fun u => pds w (g u)) h a
  have hl := (N.g.sym_lenX hx).comp (x := (u, x)) (f := Prod.snd)
    (fits_second (c := rawCosts r x))
  refine Sym.pi fun s => ?_
  apply ((hl.pow s.1.word.length).mul (((hw s.1.word).apply s.2.1).apply s.2.2)).mono
  apply Dom.of_le
  evt [hx]
  have hn := (len_pos.mpr hx).ne'
  rw [inv_pow, mul_comm φ, mul_inv_cancel_left₀ (pow_ne_zero _ hn), Real.norm_eq_abs]

lemma fetch_sym {g : ℋ (Aux → Met)} {u : ℋ Aux} {p : ℋ Phase} {r φ : ℋ ℝ}
    (hp : Ev (Large p.1))
    (hg : N.g.Sym ⊤ (uncurry g) (u, pun p.1) (rawCosts r (pun p.1)) φ) :
    N.g.Sym ⊤ (fun y => center (g y.1) y.2) (u, p) (costs r) φ ∧
    N.g.Sym ⊤ (fun y => atj (g y.1) y.2) (u, p) (costs r) φ := by
  have ht : N.g.Fits ⊤ (fun y => (y.1, pun y.2.1)) (u, p) (costs r) (rawCosts r (pun p.1)) :=
    fits_first.prodMk <|
      ((fits_pun hp).comp (f := Prod.fst) (x := p) (fits_first (c := 1))).comp
        (f := Prod.snd) (x := (u, p)) fits_second
  exact ⟨hg.comp (x := (u, p)) (f := fun y => (y.1, pun y.2.1)) ht,
    (atx_side hg (hp.mono fun h => h.ne)).comp (x := (u, p)) (f := fun y => (y.1, pun y.2.1)) ht⟩

omit [Run] in
lemma uncurry_jet_joint {y : ℋ (Aux × X 4)} {a : ℋ A} {g : ℋ (A → Aux → Met)}
    (hg : ∀ n : ℕ, Ev (Joint n (fun a => uncurry (g a)) a y))
    (hn : Ev (y.2 ≠ 0)) (n : ℕ) :
    Ev (Joint n (fun a y => Tay.atx (g a y.1) y.2) a y) := by
  have hw (w : List D) (n : ℕ) :
      Ev (Joint n (fun a y => pds w (g a y.1) y.2) a y) := by
    induction w generalizing n with
    | nil => exact hg n
    | cons i w h =>
      evt [h (n+1)] with ht
      exact joint_pd_side (f := fun a u => pds w (g a u)) ht i
  simp only [joint_pi]
  apply Filter.eventually_all.mpr
  intro s
  evt [hw s.1.word n, hn] with h hn
  exact (joint_const_param
      (show CAt n (fun y => len y.2 ^ Tay.deg s) y by est)).smul
    (joint_pi.mp (joint_pi.mp h s.2.1) s.2.2)

lemma fetch_joint {g : ℋ (A → Aux → Met)}
    (hp : Ev (Large s.p.1))
    (hg : ∀ n : ℕ, Ev (Joint n (fun a => uncurry (g a)) s.a (s.u, pun s.p.1))) (n : ℕ) :
    Ev (Joint n (fun a y => center (g a y.1) y.2) s.a (s.u, s.p)) ∧
    Ev (Joint n (fun a y => atj (g a y.1) y.2) s.a (s.u, s.p)) := by
  rw [← Ev.and_iff]
  evt [hg n, uncurry_jet_joint hg (hp.mono fun h => h.ne) n] with h k
  have h0 : CAt n pun s.p.1 :=
    (show CAt ⊤ _ _ from pun_contDiff.contDiffAt).lower le_top
  have hu : Joint n (fun _ y => (y.1, pun y.2.1)) s.a (s.u, s.p) :=
    joint_const_param (show CAt n _ _ by est)
  exact ⟨h.comp hu, k.comp hu⟩

/-! ### Symbolic cutoff -/

namespace Radius
open scoped StableAttractors.Price

variable {R : ℋ ℝ} (h : Radius R)
include h

open Deck

lemma curtain_sym (p : ℋ Phase) :
    N.g.Sym ⊤ (curtain R) p 1 1 := (h.mul 2 (by norm_num)).veil_sym 0 p

lemma stage {p : ℋ Phase} (hp : Ev (p ∈ tsupport (curtain R))) : Active p :=
  (h.mul 2 (by norm_num)).active _ hp

lemma curtain_support :
    Ev (∀ p ∈ tsupport (curtain R), p.1 ∈ tsupport (zone 0) ∧ p.2 ∈ band (4*R)) := by
  evt [(h.mul 2 (by norm_num)).pos] with hp
  rw [show 4 * R = 2 * (2*R) by ring]
  exact veil_supp 0 hp

lemma curtain_eq :
    Ev (∀ p : Phase, Region p.1 → p.2 ∈ band R → curtain R =ᶠ[𝓝 p] 1) := by
  evt [h.pos, zone_spec 0] with hr hz
  rintro p ha ⟨lo, hi⟩
  have hc := (continuous_len.comp continuous_snd).continuousAt (x := p)
  have hnear : ∀ᶠ y in 𝓝 p, y.2 ∈ band (2*R) :=
    hc.eventually (Icc_mem_nhds (by change _ < len p.2; price)
      (by change len p.2 < _; price))
  filter_upwards [hnear, continuous_fst.continuousAt.eventually (hz.2.2.1 _ ha)]
    with y hy hzy
  exact (veil_eq 0 (by price : 1 ≤ 2*R) _ hy).trans hzy

lemma cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Bool}
    {f : ℋ (A → Aux → Phase → E)} (hf : Active s.p → Ac s b f) :
    Ac s b (fun a u p => curtain R p • f a u p) := by
  by_cases hp : Ev (s.p ∈ tsupport (curtain R))
  · have hz : Ac s false (fun _ _ => curtain R) := Ac.fixedPhase (h.curtain_sym _)
    simpa using hz.smul (hf (h.stage hp))
  rw [← Ev.not_iff] at hp
  have hnear := hp.mono fun hp => notMem_tsupport_iff_eventuallyEq.mp hp
  constructor
  · intro n
    evt [hnear]
    apply (joint_const (y := (0:E))).congr
    filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually hnear] with x hx
    change curtain R x.2.2 • _ = 0
    rw [show curtain R x.2.2 = 0 from hx, zero_smul]
  · intro _
    apply Sym.zero.congr
    evt [hnear]
    filter_upwards [continuous_snd.continuousAt.eventually hnear] with x hx
    change curtain R x.2 • _ = 0
    rw [show curtain R x.2 = 0 from hx, zero_smul]

variable {d : ℋ (A → Aux → Deck)}

lemma reel_ac (hd : Active s.p → Ready s d) {ε : ℋ ℝ} (he : N.g.Dom ε 1) :
    Ac s false (fun a u => (d a u).reel R ε) :=
  h.cut (f := fun a u p =>
    (Roll.h (d a u).g p, (d a u).K p, (d a u).song ε p)) fun H =>
      ((hd H).g.ham_ac H).prod ((hd H).K_ac.prod ((hd H).song_ac he))

end Radius

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path
