module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureInducedByStress
import OAI.Analysis.AsymptoticField.SkewCorrection

/-!
# Restoration

Paper III Part N. The full pressure/reduced pressure dictionary
at the level of flux. Internal argument applies also to cleared motions.

Let K be skew, d scalar, compact in space. Adding (DK+AK−KAᵀ)−(Dd)I
to a stress has the following effect: we can also subtract
divK−grad d from state, and divK from Leray velocity. These two
subtractions respect the velocity relation and preserve exterior
emissions. See also the spool construction for the weak (temporal-adjoint)
version, used for sensing.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-- Adjustment to subtract from state upon adding the stress. -/
def Vie.restore (g : Vie) (K : FieldOn AsymptoticMatrix3)
    (d : FieldOn 𝓡) : FieldOn AsymptoticVector3 :=
  g.div K - g.grad d

/-- One frame of `Vie.restore`. -/
def Shot.restore (s : Shot) (K : AsymptoticVector3 → AsymptoticMatrix3)
    (d : AsymptoticVector3 → 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  s.div K - s.grad d

open Matrix

/-! ## Static identities -/

namespace Shot.OK

variable {s : Shot} {Ω : Set AsymptoticVector3}
  {K : AsymptoticVector3 → AsymptoticMatrix3} {d : AsymptoticVector3 → 𝓡}

variable (hs : s.OK Ω) (ho : OpenRep Ω)
include hs ho

/-- The state adjustment pairs to zero with all harmonic-gradient tests. -/
lemma restore_harmonic (hk : Source Ω K) (hd : Source Ω d)
    (hsk : ∀ x ∈ Ω, (K x)ᵀ = -K x)
    {Q} (hr : RegularOn Q Ω) (hq : ∀ x ∈ Ω, STF (s.jac Q x)) :
    s.vol Ω (fun x => s.restore K d x ⬝ᵥ Q x) = 0 := by
  have hS := hk.sub (hd.smul_right (.const (1 : AsymptoticMatrix3)))
  refine (s.vol_congr (g := fun x => s.div (fun y => K y - d y • 1) x ⬝ᵥ Q x) ?_).trans ?_
  · intro x hx
    have nh := ho.isOpen.mem_nhds hx
    have rd := hd.reg.regAt nh
    simp only [restore, Pi.sub_apply, hs.div_sub ho hx (hk.reg.regAt nh) (rd.smul (.const 1)),
      hs.div_isotropic ho hx rd]
  · rw [hs.div_ibp ho hS hr, neg_eq_zero]
    exact (s.vol_congr (g := fun _ => 0) (fun x hx => STF.annihilate (hsk x hx) (hq x hx) _)).trans
      (s.vol_zero Ω)

open Filter Topology
lemma restore_zero {x} (hx : x ∈ Ω)
    (h : ∀ᶠ y in 𝓝 x, K y = 0 ∧ d y = 0) :
    s.div K x = 0 ∧ s.restore K d x = 0 := by
  have hk := (s.div_congr (h.mono fun _ hy => hy.1)).trans (hs.div_const ho hx 0)
  have hd : d =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ hy => hy.2
  refine ⟨hk, ?_⟩
  rw [restore, Pi.sub_apply, hk, Shot.grad, cgrad_congr hd, cgrad_const, mulVec_zero, sub_self]

variable [NearlyInternal.ColKernelTheory]

lemma output_sub {m n} (hm : Source Ω m) (hn : Source Ω n) :
    s.output Ω (m - n) = s.output Ω m - s.output Ω n :=
  have h : s.push Ω (m - n) = s.push Ω m - s.push Ω n := MovingDomain.put_sub
  (congrArg NearlyInternal.cLeray h).trans
    (NearlyInternal.cLeray_op.sub (hs.regular_push ho hm) (hs.regular_push ho hn)
    (hs.bounded_push ho hm) (hs.bounded_push ho hn))

/-- The corresponding velocity adjustment is `div K`. -/
lemma restore_output (hk : Source Ω K) (hd : Source Ω d)
    (hsk : ∀ x ∈ Ω, (K x)ᵀ = -K x) :
    s.output Ω (s.restore K d) = s.push Ω (s.div K) := by
  have h := (hs.div_adj ho hk).src
  rw [restore, hs.output_sub ho h (hs.grad_source ho hd), Shot.output, Shot.output,
    NearlyInternal.cLeray_of_cdiv_zero (hs.regular_push ho h)
      (hs.bounded_push ho h) (hs.div_free ho hk hsk),
    ← hs.cgrad_push ho hd, NearlyInternal.cLeray_cgrad
      (hs.regular_push ho hd) (hs.bounded_push ho hd), sub_zero]

end Shot.OK

/-! ## Dynamic identity -/

namespace Vie.OK

open Filter

variable {b : Board} {g : Vie} {K S W : FieldOn AsymptoticMatrix3} {d : FieldOn 𝓡}

private lemma drag (hg : g.OK b) (hb : b.OK) (hk : RegularOn K b.dom) (hd : RegularOn d b.dom)
    {p} (hp : p ∈ b.dom) (hsk : (K p)ᵀ = -K p) :
    dot (g.restore K d) p + (g.A p)ᵀ *ᵥ g.restore K d p - g.B p *ᵥ g.div K p =
      g.div (MovingDomain.recoilStress g.Y K) p - g.grad (dot d) p := by
  -- Transport K and d separately using earlier physical-coordinate calculus.
  have travel := hg.toTravel hb
  have nh := travel.op.isOpen.mem_nhds hp
  have rv := (travel.reg_sdivY hk).regAt nh
  have rg := (travel.reg_gradY hd).regAt nh
  have hrec := travel.recoil_sdivY hp hk hsk fun z hz => by
    rw [hg.strainY hb hz]
    exact (hg.spot _ hz).trace
  have germ : g.restore K d =ᶠ[nhds p]
      (fun q => MovingDomain.sdivY g.Y K q - MovingDomain.gradY g.Y d q) :=
    eventually_of_mem nh fun _ hq =>
      (congrArg₂ (· - ·) (hg.sdivY hb hq (hk.regAt (travel.op.isOpen.mem_nhds hq)))
        (hg.gradY hq d)).symm
  have temporal : dot (g.restore K d) p =
      MovingDomain.dot (MovingDomain.sdivY g.Y K) p - MovingDomain.dot (MovingDomain.gradY g.Y d) p :=
    (MovingDomain.dot_congr germ).trans (rv.cdr.dirDerivWithin_sub rg.cdr _)
  have hB : g.B p = (g.A p)ᵀ - g.A p := rfl
  rw [temporal, germ.eq_of_nhds, ← hg.sdivY hb hp (hk.regAt nh),
    ← hg.sdivY hb hp ((travel.reg_recoilStress hk).regAt nh),
    ← hg.gradY hp, ← hrec, MovingDomain.recoil,
    travel.dot_gradY (hd.regAt nh) hp, hg.strainY hb hp, hB, mulVec_sub, sub_mulVec]
  rw [show dot d = MovingDomain.dot d from rfl]
  abel

/-- Restoring the stress in the evolution. Only the relation on
this time-slice is required. -/
lemma restore_div (hg : g.OK b) (hb : b.OK) (hs : RegularOn S b.dom)
    (hk : RegularOn K b.dom) (hd : RegularOn d b.dom)
    (hsk : ∀ p ∈ b.dom, (K p)ᵀ = -K p) (t) (ht : t ∈ b.U)
    (hw : ∀ x ∈ b.Ω, W (t, x) = S (t, x) + dot K (t, x) +
      termR (g.A (t, x)) (K (t, x)) - dot d (t, x) • 1) :
    ∀ x ∈ b.Ω, let p := (t, x)
      g.div W p = g.div S p +
        (dot (g.restore K d) p + (g.A p)ᵀ *ᵥ g.restore K d p - g.B p *ᵥ g.div K p) := by
  intro x hx
  have travel := hg.toTravel hb
  let R := MovingDomain.recoilStress g.Y K
  have form : EqOn (slice W t)
      (fun y => slice S t y + (slice R t y - slice (dot d) t y • 1)) b.Ω := by
    intro y hy
    have hy' : (t, y) ∈ b.dom := ⟨ht, hy⟩
    dsimp only [slice, R, MovingDomain.recoilStress]
    rw [hw y hy, hg.strainY hb hy', termR, show MovingDomain.dot K = dot K from rfl]
    abel
  have hp : (t, x) ∈ b.dom := ⟨ht, hx⟩
  have nh := travel.op.isOpen.mem_nhds hp
  have sr : RegularAt (slice S t) x := (hs.regAt nh).freeze
  have rr : RegularAt (slice R t) x := ((travel.reg_recoilStress hk).regAt nh).freeze
  have dr : RegularAt (slice (dot d) t) x :=
    ((hd.cds_univ travel.op.isOpen [(1, 0)]).regAt nh).freeze

  have chart := hg.shot ht
  have ho := hb.openΩ
  have tr := dr.smul (.const (1 : AsymptoticMatrix3))
  dsimp only
  rw [hg.drag hb hk hd hp (hsk _ hp)]
  refine ((g.shot t).div_congr (form.eventuallyEq_of_mem (ho.isOpen.mem_nhds hx))).trans ?_
  rw [chart.div_add ho hx sr (rr.sub tr), chart.div_sub ho hx rr tr,
    chart.div_isotropic ho hx dr]
  rfl


/-- Adjustment doesn't spoil regularity. -/
lemma reg_restore (hg : g.OK b) (hb : b.OK)
    (hk : RegularOn K b.dom) (hd : RegularOn d b.dom) : RegularOn (g.restore K d) b.dom :=
  ((hg.div hb).reg hk).sub <|
    ((hg.toTravel hb).reg_gradY hd).congr fun _ hp => (hg.gradY hp d).symm

/-- Adjustment doesn't spoil spatial support. -/
lemma holds_restore (hg : g.OK b) (hb : b.OK)
    {A} (ha : IsClosed A) (hk : b.Holds A K) (hd : b.Holds A d) :
    b.Holds A (g.restore K d) := by
  refine .of_zero fun (t, x) hp hx =>
    ((hg.shot hp.1).restore_zero hb.openΩ hp.2 (K := slice K t) (d := slice d t) ?_).2
  have ho := hb.openΩ.isOpen
  exact ((hk _ hp.1).germ ho ha hp.2 hx).and ((hd _ hp.1).germ ho ha hp.2 hx)

end Vie.OK
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
