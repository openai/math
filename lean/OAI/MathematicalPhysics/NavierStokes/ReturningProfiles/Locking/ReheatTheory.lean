module
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Jets
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Display
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Vantage
import OAI.Analysis.IncompressibleFlow.Vorticity.Statements

/-!
# Heat upgrade for slot secants

Paper V §11. Parabolic bootstrapping of the high spatial orders
on the actual trajectories. Feed in the supremum secant prices
available from analyses particular to the chambers' different
programs (Minus; Main through writing; Main through activation),
and high orders of the *inputs*. Leave with these orders throughout,
and even a half-Hölder bonus after a short wait.

-/

open OAI.Analysis.AsymptoticField
open SeparatedParameters OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Reheat

open Set StableCascade.CavityDisplay Metric Analysis.AsymptoticField.Tropical StableCascade.PhysicalCascade
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [Params]

/-- Whirl, drift and scalar inputs. -/
structure Offered (i : ℕ) (P : Sec) (A a b : ℝ) (z : Fork → Span) : Prop where
  room : vpow 5 i ≤ A
  small : P.Small 1
  lit (l) : (z l).Lit i (Icc a b)
  up : ∀ t ∈ Icc a b, ∀ x, P.Bill A (fun l => (z l).w t x)
  visc : ∀ t ∈ Icc a b, P.Bill A (fun l => (z l).ν t)
  speed : ∀ t ∈ Icc a b, P.Bill A (fun l => (z l).σ t)
  ambient : ∀ t ∈ Icc a b,
    P.Jets (m+2) (m+1) m A A (fun l => (z l).H t) univ
  ic : P.Jets (m+2) (m+1) m A A (fun l => (z l).w a) univ

abbrev fee (A : ℝ) := A ^ 1000000000000

structure Warmed (i : ℕ) (P : Sec) (A a b : ℝ) (z : Fork → Span) : Prop where
  w : ∀ t ∈ Icc a b,
    P.Jets (m+2) (m+1) m (fee A) (fee A) (fun l => (z l).w t) univ
  v : ∀ t ∈ Icc a b,
    P.Jets (m+2) (m+1) m (fee A) (fee A) (fun l => (z l).v t) univ
  q : ∀ t ∈ Icc a b,
    P.Jets (m+2) (m+1) m (fee A) (fee A) (fun l => (z l).q i t) univ
  bonus : ∀ t ∈ Icc a b, vpow (-3) i ≤ t-a →
    P.Holders (m+2) (m+1) (fee A) (fee A)
      (fun l => (z l).q i t) (closedBall 0 (cabin i))

class Upgrade : Prop where
  good : Ev i, ∀ {P A a b z},
    Offered i P A a b z → Warmed i P A a b z

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Reheat

/-!
## Display bills

For chamber vorticity secants with column bounds (e.g. obtained by heat
upgrade), pay secants of the full-space trimmed display. The interior
cabin gets the Hölder upgrade for free because display is locally the identity.
-/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec

open Set Metric Analysis.AsymptoticField.Tropical StableCascade.PhysicalCascade StableCascade.CavityDisplay
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [p : Params]
variable {P : Sec} {kb kd k : ℕ} {A₀ A : ℝ} {f : Fork → VF}

theorem Jets.display [Separated p] (hf : P.Jets kb kd k A₀ A f univ)
    (i : ℕ) [Funded i] [Display.Ready i]
    (hb : kb ≤ 1000200) (hd : kd ≤ 1000200) (hk : k ≤ 1000200) :
    P.Jets kb kd k (vpow 1 i * A₀) (vpow 1 i * A)
      (fun b => display i (f b)) univ := by
  have hc (b) : Continuous (f b) := by
    cases b with
    | base => exact hf.base.contDiff.continuous
    | tip l =>
      exact ((hf.order le_rfl (Nat.zero_le _) le_rfl).tip (Nat.zero_le _) l).contDiff.continuous
  refine .of_read fun g => ?_
  have e := g.read_on P Continuous (CavityDisplay.display i) (fun _ _ u v => ⟨u.sub v, display_sub u v⟩)
    (fun _ _ u => ⟨u.const_smul _, funext fun _ => Display.full.smul _ u.continuousOn trivial⟩) hc
  rw [← e.2, g.pick_mul]
  exact fun _ _ =>
    (display_jet (g.pick_le hb hd hk) ((hf.read g).subset (subset_univ _))).weaken (by
      bank [(hf.read g).nonneg univ_nonempty, Display.one_le, display_K (i := i)])

theorem Holders.display (hf : P.Holders kb kd A₀ A f univ) (i : ℕ) :
    P.Holders kb kd A₀ A (fun b => display i (f b)) (closedBall 0 (cabin i)) :=
  (hf.subset (subset_univ _)).congr fun _ _ hx =>
    Display.germ ((mem_closedBall_zero_iff.mp hx).trans_lt Display.cabin_lt)

/-- The more regular wire output: through the entire proxy tape
(off duty as well). Thanks to core deletion we need only pointwise
secant charges here, not yet the higher jets of the input. -/
theorem proxy_bill [KernelTheory] {i : ℕ} {r a c D : ℝ} {s : Fork → Span}
    {F : Fork → SmTime 1000200 (cash 218 i)}
    (v : Vantage i) (hr : Usable i r)
    (fee : ∀ b, (s b).Fee i a c D r (F b)) (hA : 0 ≤ A)
    (hw : ∀ t ∈ Icc a c, ∀ x, P.Bill A (fun b => (s b).w t x)) :
    P.Bill (big 355 i * A) F := by
  refine .of_read fun g hg => SmTime.norm_le_iff.mpr fun t => ?_
  have eval : ⇑(g.read P F t) = g.read P (fun b => ⇑(F b t)) := by cases g <;> rfl
  rw [SolX.norm_le_iff, eval]
  by_cases ht : t ∈ Ico a c
  · have ht' := Ico_subset_Icc_self ht
    let w b := (s b).w t
    let T : VF → VF := box (cash 218 i) r
    have hc (b) : Continuous (w b) := ((fee b).whirl.slice t ht').smooth.continuous
    have eq : (fun b => ⇑(F b t)) = fun b => T (w b) := funext fun b => (fee b).on t ht
    have e := g.read_on P Continuous T
      (fun _ _ u v => ⟨u.sub v, BoxTheory.box_sub hr.pos (reach_pos i) u v⟩)
      (fun _ _ u => ⟨u.const_smul _, BoxTheory.box_smul ..⟩) hc
    rw [eq, ← e.2]
    refine v.whole hr e.1 fun x => ?_
    rw [g.read_apply]
    exact (hw t ht' x).read hg
  · have eq : (fun b => ⇑(F b t)) = 0 := by
      funext b; rw [(fee b).off t ht]; rfl
    rw [eq, g.read_zero]
    exact fun _ _ => JetBoundAt.zero.weaken (mul_nonneg (scalePower_pos ..).le hA)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec
