module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.MomentUpgradeOnInterval
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealTheory
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Restart.AmbientLift
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set Filter Topology

open scoped ContDiff FastVector

open Restart

section
variable [Scale]

private theorem Restart.Marks.congr {J K A B} (m : Marks J K) (e : Ev i, A i = J i ∧ B i = K i) :
    Marks A B :=
  ⟨m.j.congr (e.mono fun _ g => g.1.symm), m.k.congr (e.mono fun _ g => g.2.symm),
    fun x => (m.corr x).congr (e.mono fun _ g => by rw [g.1, g.2])⟩

end

namespace splice

section

variable {a b c L : ℝ}

private def cut (b : ℝ) {Y : Type} (f g : ℝ → Y) :=
  fun t => if t < b then f t else g t

private theorem scal {f g : ℝ → ℝ}
    (h : ContinuousOnR f (Ico a b)) (k : ContinuousOnR g (Ico b c)) :
    ContinuousOnR (cut b f g) (Ico a c) :=
  (h.congr (fun _ ht => ite_eq_left ht.2)).union_open
    (k.congr (fun _ ht => ite_eq_right ht.1.not_gt))

variable {H J K H' J' K' : Movie} {ν σ ν' σ' : ℝ → ℝ}

/-- Paste real logs. -/
private theorem insert
    (h : Rolls a b L ν σ H J K)
    (k : Rolls b c L ν' σ' H' J' K') :
    Rolls a c L (cut b ν ν') (cut b σ σ') (cut b H H') (cut b J J')
      (cut b K (fun t => K' t + (K b - K' b))) := by
  let gap := K b - K' b
  let shifted := fun t => K' t + gap
  let wire := cut b K shifted
  have el : EqOn wire K (Icc a b) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with lt | e
    · exact ite_eq_left lt
    · subst t; simp [wire, cut, shifted, gap]
  have er : EqOn wire shifted (Icc b c) := fun _ ht => ite_eq_right ht.1.not_gt
  have lb := right_mem_Icc.mpr h.hab
  have rb := left_mem_Icc.mpr k.hab
  have l := h.corr.slice _ lb
  have r := k.corr.slice _ rb
  have free : CxPer ∞ L (fun _ => gap) (Icc b c) :=
    l.cxPer.sub r.cxPer
  refine ⟨h.hab.trans k.hab, h.period, scal h.nu k.nu, scal h.speed k.speed,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    unfold cut
    split
    · exact h.bounds _ ⟨ht.1, by assumption⟩
    · exact k.bounds _ ⟨not_lt.mp (by assumption), ht.2⟩
  · exact (h.ambient.congr (fun _ ht => ite_eq_left ht.2)).union_open
      (k.ambient.congr (fun _ ht => ite_eq_right ht.1.not_gt))
  · exact ((h.vort.mono Ico_subset_Icc_self).congr (fun _ ht => ite_eq_left ht.2)).union_Ico
      (k.vort.congr (fun _ ht => ite_eq_right ht.1.not_gt))
  · exact (h.corr.congr el).join ((k.corr.add free).congr er)
  · intro t ht
    unfold cut
    split
    · exact h.hdiv _ ⟨ht.1, by assumption⟩
    · exact k.hdiv _ ⟨not_lt.mp (by assumption), ht.2⟩
  · intro t ht
    unfold cut
    split
    · exact h.kdiv _ ⟨ht.1, le_of_lt (by assumption)⟩
    · have bt : t ∈ Icc b c := ⟨not_lt.mp (by assumption), ht.2⟩
      funext x
      have d {v : VF} (g : SpatiallyPeriodic ∞ L v) := g.smooth.differentiable (by simp) x
      rw [coordDivergence_op.add_pi (d (k.corr.slice _ bt)) ((d l).sub (d r)),
        coordDivergence_op.sub_pi (d l) (d r), h.kdiv _ lb, k.kdiv _ rb, k.kdiv _ bt]
      simp
  · refine HasDtR.join (h.eqn.congr_Ico el ?_)
      ((k.eqn.add (HasDtR.const gap _)).congr_Ico er ?_)
    · intro t ht; simp only [cut, ite_eq_left ht.2]
    · intro t ht; simp only [cut, ite_eq_right ht.1.not_gt, add_zero]

end

variable {w z : Reel} {t : RepresentativeSequence ℝ}

/-- Which sublog's ambient and vorticity do we see? -/
private theorem active (h : w.adjacent z) (g : (w.join z).At t) (P : Reel → Prop)
    (pw : P w) (pz : P z) :
    ∃ u, P u ∧ u.At t ∧ Ev i,
      (w.join z).ν i (t i) = u.ν i (t i) ∧
      (w.join z).σ i (t i) = u.σ i (t i) ∧
      (w.join z).H i (t i) = u.H i (t i) ∧
      (w.join z).J i (t i) = u.J i (t i) ∧
      (w.join z).vel i (t i) = u.vel i (t i) := by
  have cases : (Ev i, t i < w.b i) ∨ (Ev i, w.b i ≤ t i) :=
    holds_or.mp (holds_of_all fun _ => lt_or_ge ..)
  rcases cases with l | r
  · exact ⟨w, pw, (g.and l).mono (fun _ p => ⟨p.1.1, p.2⟩),
      l.mono (fun _ lt => by simp [Reel.vel, Reel.join, ite_eq_left lt])⟩
  · refine ⟨z, pz, ?_, ?_⟩
    · filter_upwards [h, g, r] with i hi gi ri using ⟨hi.1 ▸ ri, gi.2⟩
    · filter_upwards [h, r] with i hi ri
      simp [Reel.vel, Reel.join, ite_eq_right ri.not_gt, hi.2]

variable [Scale] {P : ℝ} {ν σ : 𝓡}

private theorem fee {u v : RepresentativeSequence VF} {x : RepresentativeSequence R3}
    (h : Fee (fun i => ‖u i (x i)‖) P) (e : Ev i, v i = u i) :
    Fee (fun i => ‖v i (x i)‖) P :=
  h.of_abs_le (e.mono fun _ g => by rw [g])

private theorem joinFees (l : Fees w P ν σ) (r : Fees z P ν σ) (h : w.adjacent z) :
    Fees (w.join z) P ν σ := by
  refine ⟨l.nu_pos, fun t g => ?_, fun t g => ?_, fun t x g => ?_, fun t x g => ?_, fun t x g => ?_⟩
  all_goals obtain ⟨u, f, p, e⟩ := active h g (fun u => Fees u P ν σ) l r
  · exact (f.nu t p).congr (e.mono fun _ g => g.1.symm)
  · exact (f.speed t p).congr (e.mono fun _ g => g.2.1.symm)
  · exact fee (u := slice u.H t) (v := slice (w.join z).H t)
      (f.ambient t x p) (e.mono fun _ g => g.2.2.1)
  · exact fee (u := slice u.J t) (v := slice (w.join z).J t)
      (f.vort t x p) (e.mono fun _ g => g.2.2.2.1)
  · exact fee (u := slice u.vel t) (v := slice (w.join z).vel t)
      (f.vel t x p) (e.mono fun _ g => g.2.2.2.2)

private theorem joinLogs (l : Logs w) (r : Logs z) (h : w.adjacent z)
    (jump : ∀ x : RepresentativeSequence R3, Rapid fun i => w.J i (w.b i)
      (x i) - z.J i (z.a i) (x i)) :
    Logs (w.join z) := by
  have m (t) (g : (w.join z).Has t) : Marks (slice (w.join z).J t) (slice (w.join z).K t) := by
    have cases : (Ev i, t i < w.b i) ∨ (Ev i, w.b i ≤ t i) :=
      holds_or.mp (holds_of_all fun _ => lt_or_ge ..)
    rcases cases with lt | ge
    · have a : w.Has t := (g.and lt).mono fun _ p => ⟨p.1.1, p.2.le⟩
      exact (marks l a).congr (lt.mono fun _ e => ⟨ite_eq_left e, ite_eq_left e⟩)
    have a : z.Has t := by
      filter_upwards [h, g, ge] with i hi gi le using ⟨hi.1 ▸ le, gi.2⟩
    have wl := marks l (t := w.b) (l.rolls.mono fun _ u => ⟨u.hab, le_rfl⟩)
    have zr := marks r (t := z.a) (r.rolls.mono fun _ u => ⟨le_rfl, u.hab⟩)
    have m := marks r a
    refine Marks.congr ⟨m.j, m.k.add (wl.k.sub zr.k), ?_⟩
      (ge.mono fun _ e => ⟨ite_eq_right e.not_gt, ite_eq_right e.not_gt⟩)
    intro x
    refine ((m.corr x).add (((wl.corr x).add (jump x)).sub (zr.corr x))).congr ?_
    exact holds_of_all fun i => by simp only [slice, Pi.add_apply, Pi.sub_apply]; abel
  refine ⟨?_, l.per, ?_, fun t g => (m t g).j.bc, fun t g => (m t g).k.bc,
    fun t x g => (m t g).corr x⟩
  · filter_upwards [l.rolls, r.rolls, h] with i li ri e
    dsimp only [Reel.join]
    rw [← e.1]
    exact insert li (by rw [e.1, e.2]; exact ri)
  · intro t g
    obtain ⟨u, f, p, e⟩ := active h g Logs l r
    exact (f.hpoly t p).congr (e.mono fun _ g => by rw [g.2.2.1])

end splice

open Chamber

public theorem moment [Chamber.VarPairTheory] [Chamber.ViscousTheory] [KernelTheory] : Moment where
  joinLogs := splice.joinLogs
  joinFees := splice.joinFees
  collect := by
    intro _ w a b P R r ν σ H l f ha hb d n sky warp
    subst a b
    refine Goal.echo
      ⟨w, P, R, ν, σ, r, H, l, f, d, n, sky, warp.reprice d.toSpan ⟨n.rate, n.slow⟩ ?_⟩
    intro t ht X
    obtain ⟨x, hx⟩ := VRep.exists_rep X
    rw [← Hyper.mk_seq t] at ht ⊢
    exact (f.ambient t.seq x (raw_Ico.mp ht)).vec (sky ht hx)

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
