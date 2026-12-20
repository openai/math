module
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Shadow
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sim
public import OAI.NumberTheory.BSD.RADCOM.Pressure.SlicedDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
import OAI.NumberTheory.BSD.RADCOM.Pressure.Sliced
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Transferring the prefix comparison with a pad spectator
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet Coh MeasureTheory

variable {D : Coh} [D.Here] {Q : D.G.Ob} {s : D.G.Slice}
  {d d' : Deg D.G.Cut ℝ}

omit [D.Here] in
private theorem ae_diff {a : Deg D.G.Cut ℝ} (h : a.ClosedLaw) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ a.H t :=
  ae_iff.mpr ((countable_not_diff h.convexOn_H).measure_zero volume)

private theorem ae_opt {A B : D.C.Ob} {b : Deg D.G.Cut ℝ}
    (hs : d.Sliced s d')
    (ha : D.Shadowing Q A B d.Reg)
    (hb : (D.D B).Sliced (Q.whole * s) b) :
    ∀ᵐ t : ℝ,
      let I := (D.D A).onSeg s.lo s.hi
      I.lo t = I.hi t ∧
      b.lo t = b.hi t ∧
      b.H t = I.H t - (D.D A).score t s.lo ∧
      ∀ x, b.Opt t x → ∃ y ∈ Set.Icc s.lo s.hi,
        I.Opt t y ∧ (Q.whole * s).pull x = Q.full * y := by
  have GA := (ha.left hs.lo).bundle.good
  have GB := (ha.right hs.lo).bundle.good
  have ga := GA.segment (ha.left hs.lo) (ha.left hs.hi) s.lo_le_hi
  have gb := GB.segment (ha.right hs.lo) (ha.right hs.hi) (mul_le_mul' le_rfl s.lo_le_hi)
  have g := (hb.good GB.closedLaw).closedLaw
  have el : (Q.whole * s).lo = Q.full * s.lo := hs.valid.lo_whole_mul Q
  have eu : (Q.whole * s).hi = Q.full * s.hi := by rw [Slice.hi_mul, Ob.hi_whole]
  filter_upwards [ae_diff ga.closedLaw, ae_diff gb.closedLaw, ae_diff g] with t da db diff
  refine ⟨(ga.closedLaw.differentiableAt_H_iff.mp da).symm,
    (g.differentiableAt_H_iff.mp diff).symm, ?_, ?_⟩
  · rw [hb.H GB.feasible, el, eu]
    exact (gb.call t).symm.trans ((congrArg (fun a : SLaw => a.call t)
      (ha.slope hs.lo hs.hi s.lo_le_hi)).trans (ga.call t))
  · intro x hx
    obtain ⟨y,z,hy,hz,he⟩ := ha.opt hs.lo hs.hi s.lo_le_hi t
    refine ⟨y,y.prop,(ga.opt_interval y).mp hy,?_⟩
    rw [g.opt_unique diff hx (g.hi_opt t), hb.pull_hi GB.closedLaw, el, eu, ← he]
    exact gb.closedLaw.opt_unique db (gb.closedLaw.hi_opt t) ((gb.opt_interval z).mp hz)

/-- Slice and pad: transfer of the prefix comparison at simultaneous
non-jump thresholds. Use with cylinder descent of out-clear cuts. -/
public theorem dense_prefix {A B A' B' : D.C.Ob} {b b' : Deg D.G.Cut ℝ}
    {out out' : D.G.Cut → Prop}
    (hq : Q.rk = 1) (hd : d.Feasible) (hs : d.Sliced s d')
    (hp : d.PrefixCall (D.D A) (D.D A') out)
    (ha : D.Shadowing Q A B d.Reg) (ha' : D.Shadowing Q A' B' d.Reg)
    (agree : d.deg s.lo = D.deg A s.lo)
    (hb : (D.D B).Sliced (Q.whole * s) b)
    (hb' : (D.D B').Sliced (Q.whole * s) b')
    (desc : ∀ {x y}, out' x → y ≤ s.host.full →
      (Q.whole * s).pull x = Q.full * y → out y) :
    _root_.Dense {t | PrefixAt d' b b' out' t} := by
  apply Measure.dense_of_ae (μ := volume)
  filter_upwards [ae_opt hs ha hb, ae_opt hs ha' hb'] with t h h'
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨h1',h2',-,h4'⟩ := h'
  refine ⟨h2,h2',?_⟩
  intro x ho hx hx'
  obtain ⟨y,my,hy,ey⟩ := h4 x hx
  obtain ⟨z,mz,hz,ez⟩ := h4' x hx'
  have ly : y ≤ s.host.full := my.2.trans hs.valid.hi_le
  have lz : z ≤ s.host.full := mz.2.trans hs.valid.hi_le
  have d0 : dist (Q.full * y) (Q.full * z) = 0 := by rw [← ey, ← ez, dist_self]
  rw [Cut.dist_mul_left le_rfl ly lz, show OAI.NumberTheory.HeckeWeil.AR.len Q.full = 1 from hq, one_mul] at d0
  obtain rfl := dist_eq_zero.mp d0
  rw [h3, hs.H hd]
  exact congrArg₂ (· - ·)
    (hp.call hs.lo hs.hi s.lo_le_hi h1 h1' hy hz (desc ho ly ey)).symm
    (congrArg (· - _) agree.symm)

end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
