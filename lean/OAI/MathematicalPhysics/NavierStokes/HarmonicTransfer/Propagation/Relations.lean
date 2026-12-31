module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweepsStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Propagation
open Analysis.AsymptoticField Packet Set Filter Topology
open scoped FastPack

variable [Scale]

abbrev Binary := Qpkt → Qpkt → Prop

abbrev unary (p : Qpkt → Prop) : Binary := fun f _ => p f

/-- Linear part of a differential relation. -/
structure Stable (P : Binary) : Prop where
  closed : IsClosed {p : Qpkt × Qpkt | P p.1 p.2}
  zero : P 0 0
  add {f f' g g'} : P f f' → P g g' → P (f + g) (f' + g')
  sub {f f' g g'} : P f f' → P g g' → P (f - g) (f' - g')
  pd {f f'} (v) : P f f' → P (pd v f) (pd v f')
  da {f f'} : P f f' → P (da f) (da f')

/-- Algebra and constants for these dynamics. -/
structure AlgRel (P : Binary) : Prop extends Stable P where
  scalar (c : 𝓡) : P (c • 1) (c • 1)
  mul {f f' g g'} : P f f' → P g g' → P (f * g) (f' * g')

variable {P : Binary}

theorem Stable.limit (d : Stable P) {ι : Type} {l : Filter ι} [l.NeBot]
    {u v} {f g} (hu : Tendsto u l (𝓝 f)) (hv : Tendsto v l (𝓝 g))
    (h : ∀ i, P (u i) (v i)) : P f g :=
  d.closed.mem_of_tendsto (hu.prodMk_nhds hv) (Eventually.of_forall h)

namespace Stable

variable (d : Stable P) {f f' : Qpkt}
include d

theorem dt (h : P f f') : P (dt f) (dt f') := d.pd _ h
theorem dz (h : P f f') : P (dz f) (dz f') := d.pd _ h
theorem dq (h : P f f') : P (Packet.pd (0, 1) f) (Packet.pd (0, 1) f') := d.pd _ h
theorem neg (h : P f f') : P (-f) (-f') := by simpa only [zero_sub] using d.sub d.zero h

end Stable

namespace AlgRel

variable (d : AlgRel P) {f f' : Qpkt}
include d

theorem one : P 1 1 := by simpa using d.scalar 1

theorem two : P 2 2 := by rw [← one_add_one_eq_two]; exact d.add d.one d.one

theorem pow (h : P f f') (n : ℕ) : P (f ^ n) (f' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact d.one
  | succ n ih => rw [pow_succ, pow_succ]; exact d.mul ih h

theorem inverse (h : P f f') (hf : ‖f - 1‖ < 1) (hf' : ‖f' - 1‖ < 1) :
    P (Ring.inverse f) (Ring.inverse f') := by
  refine d.limit (hasSum_inverse hf).tendsto_sum_nat (hasSum_inverse hf').tendsto_sum_nat ?_
  intro n
  induction n with
  | zero => simpa using d.zero
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact d.add ih (d.pow (d.sub d.one h) _)

end AlgRel

def ByRet (P : Binary) (L : Qpkt → Qpkt) : Prop :=
  ∀ ⦃f f'⦄, P f f' → Silent f → Silent f' → P (L f) (L f')

theorem agree_rel {S} (hs : IsOpen S) : AlgRel (Agree S) where
  closed := isClosed_agree _
  zero := .refl _ _
  add := Agree.add
  sub := Agree.sub
  da := Agree.da
  pd v h := h.pd hs v
  scalar _ := .refl _ _
  mul := Agree.mul

theorem rate_rel : AlgRel (unary Qpkt.YRate) where
  closed := (isClosed_rate qyRateOK).preimage continuous_fst
  zero := Rate.zero
  add := Rate.add
  sub := Rate.sub
  da := Rate.da
  pd := fun v hf => Rate.pd hf v qyRateOK
  scalar _ := (Rate.one qyRateOK).smul _
  mul := fun hf hg => Rate.mul hf hg qyRateOK

open InverseSweeps

theorem ByRet.agree {p : TrigonometricField qSlab} (hp : FlatLaw p)
    (fast : ∀ x ∈ qSlab.dom, 1 ≤ ‖p x‖)
    {S} (back : ∀ x ∈ qSlab.dom, x ∈ S → ∀ s ∈ Icc Time.start (Frame.t x), ray p x s ∈ S) :
    ByRet (Agree S) (op p) := by
  intro f g he hf hg i x hx hxs
  have h : ‖op p (f - g) i x‖ ≤ 0 := by
    refine hp.ray_bound ((hf.sub hg) i).still hx (fast x hx) le_rfl fun s hs => ?_
    have hy := ray_mem p hx (Time.ordConnected.out Time.start_mem (Panel.t_dom hx) hs)
    rw [Pack.sub_apply, TrigonometricField.sub_apply, he i _ hy
      (back x hx hxs s hs), sub_self, norm_zero, mul_zero]
  rw [norm_le_zero_iff, map_sub, Pack.sub_apply, TrigonometricField.sub_apply] at h
  exact sub_eq_zero.mp h

theorem ByRet.rate {L : Qpkt →L[𝓒] Qpkt}
    (comm : ∀ ⦃f⦄, Silent f → pd ((0, 1), 0) (L f) = L (pd ((0, 1), 0) f)) :
    ByRet (unary Qpkt.YRate) L :=
  fun _ _ hf s _ => Rate.of_commute hf qyRateOK s (fun _ hs => hs.pd _) L comm

end HarmonicTransfer.Propagation

end

end OAI.MathematicalPhysics.NavierStokes
