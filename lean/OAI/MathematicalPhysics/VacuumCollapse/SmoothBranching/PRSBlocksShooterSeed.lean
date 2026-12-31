module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Primary

/-!
# Interior primary analysis on compacta

API for upgrading the radial ODE shots (`Sphere.Shooting.Launch`) for
use in PRS I.B, I.C and SB Ra. Uniqueness across launches (different
shot regularity orders), uniqueness of positive-rate limits as
bandwidth tends to zero, and analyticity on amplitude slices in the
primary interior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff FastInstances

/-! ## Inverting the potential -/

section
namespace Sphere.Shooting.Launch

def yin (L : Launch) (p : Plane) : ℝ → ℝ :=
  Function.invFunOn (fun y => -(L.incoming p y).q) (Iic (L.c p))

namespace Success
open scoped RealArith

variable {L : Launch} {p : Plane} (h : L.Success p) {x y : ℝ}
include h

theorem q_mono : StrictMonoOn (fun y => (L.incoming p y).q) (Iic (L.c p)) :=
  fun _ _ _ hb hab => grow_pos _ hab fun t ht =>
    let hu : t ≤ _ := ht.2.trans hb
    ⟨_, (h.run hu).dq, neg_pos.mpr (h.point hu).k⟩

theorem yin_q (hy : y ≤ L.c p) : L.yin p (-(L.incoming p y).q) = y :=
  h.q_mono.neg.injOn.leftInvOn_invFunOn hy

theorem yin_spec (hx : 0 ≤ x) :
    L.yin p x ≤ L.c p ∧ (L.incoming p (L.yin p x)).q = -x := by
  let a := -4 - x
  have ha : a ≤ -4 := sub_le_self _ hx
  have ab := ha.trans h.inbound.lt.le
  obtain ⟨y,hy,e⟩ := intermediate_value_Icc ab
    (fun u hu => (h.run hu.2).dq.continuousAt.continuousWithinAt)
    (show -x ∈ Icc (L.incoming p a).q (L.incoming p (L.c p)).q from
      ⟨by rw [(h.core ha).q]; dsimp [a]; rarith [hx,hx*hx], by rw [h.peak_eq,h.root]; exact neg_nonpos.mpr hx⟩)
  dsimp only at e
  have ey := h.yin_q hy.2
  rw [e, neg_neg] at ey
  exact ey.symm ▸ (And.intro hy.2 e)

theorem yin_zero : L.yin p 0 = L.c p := by
  simpa only [h.peak_eq,h.root,neg_zero] using h.yin_q le_rfl

theorem yin_lt (hx : 0 < x) : L.yin p x < L.c p := by
  obtain ⟨hy,hq⟩ := h.yin_spec hx.le
  refine hy.lt_of_ne fun e => ?_
  rw [e,h.peak_eq,h.root] at hq
  exact (neg_neg_of_pos hx).ne hq.symm

theorem yin_tendsto {ι : Type*} {l : Filter ι} {f : ι → Plane} {g : ι → ℝ} (hx : 0 ≤ x)
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 x)) (hn : ∀ᶠ i in l, 0 ≤ g i) :
    Tendsto (fun i => L.yin (f i) (g i)) l (𝓝 (L.yin p x)) := by
  obtain ⟨hy,e⟩ := h.yin_spec hx
  have c := h.cd.continuousAt.tendsto.comp hf
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have ac := ha.trans_le hy
    have aq := (h.low ac.le).q.tendsto.comp (hf.prodMk_nhds tendsto_const_nhds)
    have ord : (L.incoming p a).q < -x := e ▸ h.q_mono ac.le hy ha
    filter_upwards [hf.eventually h.ev, hn, c (lt_mem_nhds ac), aq.eventually_lt hg.neg ord]
      with i hi n ca lt
    obtain ⟨z,q⟩ := hi.yin_spec n
    exact (hi.q_mono.lt_iff_lt (show a ≤ L.c (f i) from le_of_lt ca) z).mp (lt_of_lt_of_eq lt q.symm)
  · rcases lt_or_ge (L.c p) b with cb|bc
    · filter_upwards [hf.eventually h.ev, hn, c (gt_mem_nhds cb)] with i hi n cb
      exact (hi.yin_spec n).1.trans_lt cb
    obtain ⟨a,ha,ab⟩ := exists_between hb
    have ac := ab.trans_le bc
    have aq := (h.low ac.le).q.tendsto.comp (hf.prodMk_nhds tendsto_const_nhds)
    have ord : -x < (L.incoming p a).q := e ▸ h.q_mono hy ac.le ha
    filter_upwards [hf.eventually h.ev, hn, c (lt_mem_nhds ac), hg.neg.eventually_lt aq ord]
      with i hi n ca lt
    obtain ⟨z,q⟩ := hi.yin_spec n
    exact ((hi.q_mono.lt_iff_lt z (show a ≤ L.c (f i) from le_of_lt ca)).mp (lt_of_eq_of_lt q lt)).trans ab

theorem yin_cont (hx : 0 < x) : ContinuousAt (Function.uncurry L.yin) (p,x) :=
  h.yin_tendsto hx.le continuousAt_fst continuousAt_snd
    (continuousAt_snd (le_mem_nhds hx))

theorem yin_deriv (hx : 0 < x) :
    HasDerivAt (L.yin p) (L.incoming p (L.yin p x)).k⁻¹ x := by
  have hy := (h.yin_lt hx).le
  have d := (h.run hy).dq.neg
  rw [neg_neg] at d
  refine HasDerivAt.of_local_left_inverse ?_ d (h.point hy).k.ne ?_
  · exact (h.yin_cont hx).comp (f := (p,·)) (continuousAt_const.prodMk continuousAt_id)
  · exact (eventually_ge_nhds hx).mono fun _ hn => neg_eq_iff_eq_neg.mpr (h.yin_spec hn).2

end Success
end Sphere.Shooting.Launch
end

namespace PRS.Shooter

open Sphere Sphere.Shooting

namespace Seed

/-- Metric column: y, k, r, l, dk, dl. -/
abbrev M := (ℂ × ℂ) × (ℂ × ℂ) × (ℂ × ℂ)

/-- Gas column: f, ∂y f, z ∂z f. -/
abbrev G := ℂ × ℂ × ℂ

def column (y : ℝ) (s : Point) : M :=
  ((y,s.k),(s.r,s.l),(s.dk,s.dl))

def gas (P : ℝ → Point) (y z : ℝ) : G :=
  ((P y).f z, Pair.fy (Point.radial P) y z, ↑(z * Pair.fz (Point.radial P) y z))

structure Sheet where
  met : ℂ → ℝ → M
  packet : ℂ → ℝ → ℝ → G

namespace Sheet

variable (S : Sheet) (A : Set ℂ) (X : Set ℝ)

structure Good : Prop where
  met : ∀ a ∈ A, ∀ x ∈ X,
    DifferentiableAt ℂ (fun b => S.met b x) a ∧
    ContinuousAt (Function.uncurry S.met) (a,x) ∧
    (S.met a x).1.2 ≠ 0
  packet : ∀ a ∈ A, ∀ x ∈ X, ∀ z : ℝ,
    DifferentiableAt ℂ (fun b => S.packet b x z) a ∧
    ContinuousAt (fun p : ℂ × ℝ × ℝ => S.packet p.1 p.2.1 p.2.2) (a,x,z)

def Realizes (L : Launch) (p : Plane) (a : ℝ) : Prop :=
  ∀ x ∈ X, let y := L.yin p x
    S.met a x = column y (L.incoming p y) ∧
    ∀ z, S.packet a x z = gas (L.incoming p) y z

end Sheet

/-- A sequence of successful primaries (energy width going to zero)
with converging normalized pulse mass and a positive limiting rate. -/
structure Thin (L : Launch) (p : ℕ → Plane) (b k : ℝ) : Prop where
  success : ∀ n, L.Success (p n)
  width : Tendsto (fun n => Primary.scale (p n)) atTop (𝓝 0)
  charge : Tendsto (fun n => mass 0 (Primary.pulse (p n))) atTop (𝓝 b)
  positive : 0 < k
  rate : Tendsto (fun n => L.κ (p n)) atTop (𝓝 k)

end Seed

open Seed

class Primaries : Prop where
  unique : ∀ {L J : Launch} {p : Plane}, L.Success p → J.Success p →
    L.c p = J.c p ∧ L.κ p = J.κ p ∧
    ∀ y, y < L.c p → L.incoming p y = J.incoming p y
  limit : ∀ {L : Launch} {p q : ℕ → Plane} {b k k' : ℝ},
    Thin L p b k → Thin L q b k' → k = k'
  analytic : ∀ {L : Launch} {v m a : ℝ}, L.Success (v,m*a) →
    ∀ d > 0, ∃ r > 0, ∃ S : Sheet, S.Good (Metric.ball a r) (Ioi d) ∧
      ∀ b : ℝ, (b : ℂ) ∈ Metric.ball (a : ℂ) r →
        S.Realizes (Ioi d) L (v,m*b) b

end PRS.Shooter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
