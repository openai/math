module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.ArmCutSpec
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox

import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Scale.TripleScale
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic

/-!
## Planar cuts give Darboux variables

Proof of `PlanarSpec`, using the Jacobi Hamiltonian and angular momentum.
We check directly by substitution that the two conserved quantities, at
the values supplied to the section as parameters, give precisely the
constraints used to solve for the two components of X velocity. Resolving
the sign makes the cut analytic, on the stated domain. The derivative of
that velocity doesn't enter the two-form pullback as X is fixed on the
section. We also include the variant in the Euler frame with varying
masses and the fact that in a reduced passage to a cut, the cut
coordinates are uniquely determined by the elapsed physical time.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
open Triple Filter
open scoped ComplexConjugate RealInnerProductSpace Topology ContDiff
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

namespace PFrame

variable {o : PFrame} {s : Side} {ρ h j : ℝ} {z : W}

/-! ### The conserved quantities -/

def point (o : PFrame) (ρ : ℝ) (z : W) (a : ℂ) : Pt 2 :=
  scale (ρ ^ 2) ρ⁻¹ (o.push (1, z.w), o.push (a, z.p))

lemma cut_point (s ρ h j z) :
    o.cut s ρ h j z = point o ρ z (o.vel s (h * ρ ^ 2) (j / ρ) z) :=
  rfl

lemma dom_point (hρ : 0 < ρ) (a) :
    point o ρ z a ∈ Split.A.dom o.m ↔ o.push (1, z.w) ∈ Split.A.domQ o.m := by
  have h := Split.A.pt_mem_dom o.m (pos_dilation hρ) (z := (o.push (1, z.w), o.push (a, z.p)))
  rw [dilation_mass, one_smul, Scale.pt, dilation_pos, dilation_vel] at h
  exact h

lemma J_point (hu : o.Unitary) (hρ : 0 < ρ) (a) :
    J (point o ρ z a) 0 = j ↔ a.im = spin (j / ρ) z := by
  rw [point, J_scale, PiLp.smul_apply, smul_eq_mul, hu.J_push, herm, map_one, one_mul,
    Complex.add_im, spin]
  constructor <;> intro he <;> vector [hρ, he]

lemma H_point (hu : o.Unitary) (hρ : 0 < ρ) {a : ℂ} (ha : a.im = spin (j / ρ) z) :
    Split.A.H o.m (point o ρ z a) = h ↔ a.re ^ 2 = o.rad (h * ρ ^ 2) (j / ρ) z := by
  have e := Split.A.H_pt o.m (pos_dilation hρ) (o.push (1, z.w), o.push (a, z.p))
  rw [dilation_mass, one_smul, Scale.pt, dilation_pos, dilation_vel, dilation_energy] at e
  rw [point, e, Split.H, hu.K_push, Complex.sq_norm, rad, ← ha]
  dsimp only
  constructor <;> intro he <;> vector [hρ, he]

lemma cut_dom (s) (hz : o.On ρ h j z) : o.cut s ρ h j z ∈ Split.A.dom o.m :=
  (dom_point hz.pos _).mpr hz.dom

lemma cut_J (hu : o.Unitary) (s) (hz : o.On ρ h j z) : J (o.cut s ρ h j z) 0 = j :=
  (J_point hu hz.pos _).mpr rfl

lemma sq_time (s : Side) (x) : s.time x ^ 2 = x ^ 2 := by
  cases s; rfl; exact neg_sq x

lemma cut_H (hu : o.Unitary) (s) (hz : o.On ρ h j z) : Split.A.H o.m (o.cut s ρ h j z) = h := by
  rw [cut_point, H_point hu hz.pos (j := j) rfl]
  rw [vel, sq_time, Real.sq_sqrt hz.rad.le]

lemma hit (hu : o.Unitary) {x : Pt 2} (hρ : 0 < ρ)
    (hdom : x ∈ Split.A.dom o.m) (hH : Split.A.H o.m x = h) (hJ : J x 0 = j)
    (hq : o.pull x.1 = ρ ^ 2 • (1, z.w)) (hp : (o.pull x.2).2 = ρ⁻¹ • z.p)
    (hs : 0 < s.time (o.pull x.2).1.re) :
    o.On ρ h j z ∧ o.cut s ρ h j z = x := by
  let a := ρ • (o.pull x.2).1
  have e : x = point o ρ z a := by
    apply Prod.ext <;> apply hu.pull_injective <;> rw [point, scale_apply, map_smul, hu.pull_push]
    · exact hq
    · exact Prod.ext (inv_smul_smul₀ hρ.ne' _).symm hp
  rw [e, dom_point hρ] at hdom
  rw [e, J_point hu hρ] at hJ
  rw [e, H_point hu hρ hJ, ← sq_time s] at hH
  have ha : 0 < s.time a.re := by
    have eq : s.time a.re = ρ * s.time (o.pull x.2).1.re := by
      rw [show a.re = _ from Complex.smul_re .., smul_eq_mul]
      cases s; rfl; exact (mul_neg ..).symm
    rw [eq]
    exact mul_pos hρ hs
  refine ⟨⟨hρ, hdom, hH ▸ sq_pos_of_pos ha⟩, ?_⟩
  rw [e, cut_point, vel, ← hH, Real.sqrt_sq ha.le]
  congr 1
  refine Complex.ext ?_ hJ.symm
  cases s; rfl; exact neg_neg _

/-! ### Analyticity -/

local notation "P" => ℝ × ℝ × ℝ × W

lemma slice_eq (hm : o.m.Pos) (s ρ h x) :
    o.slice s ρ h x = Split.A.ord o.m (o.cut s ρ h x.1 x.2) :=
  (Split.ord_A hm _).symm

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Frame fields needed for a cut vary analytically. -/
structure Vary (f : E → PFrame) (x : E) : Prop where
  pos : (f x).m.Pos
  ma : AnalyticAt ℝ (fun y => (f y).m) x
  ea : AnalyticAt ℝ (fun y => (f y).e) x
  fa : AnalyticAt ℝ (fun y => (f y).f) x

lemma Vary.const (hm : o.m.Pos) (x : E) : Vary (fun _ => o) x :=
  ⟨hm, analyticAt_const, analyticAt_const, analyticAt_const⟩

lemma Vary.wedge {m : E → Wedge} {x} (ma : AnalyticAt ℝ m x) (hp : (m x).Pos) :
    Vary (fun y => (m y).frame) x := by
  refine ⟨hp, ma, ?_, ?_⟩ <;>
    dsimp only [Wedge.frame] <;> cd [ma, hp.analyticAt_theta .B]

lemma Vary.push {f : E → PFrame} {x} (h : Vary f x) {v : E → ℂ × ℂ}
    (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun y => (f y).push (v y)) x := by
  simp only [push_apply]
  cd [hv, h.ea, h.fa]

structure Input (F : E → PFrame) (ρ h j : E → ℝ) (z : E → W) (x : E) : Prop where
  frame : Vary F x
  ra : AnalyticAt ℝ ρ x
  ha : AnalyticAt ℝ h x
  ja : AnalyticAt ℝ j x
  za : AnalyticAt ℝ z x
  on : (F x).On (ρ x) (h x) (j x) (z x)

namespace Input
variable {F : E → PFrame} {r k l : E → ℝ} {v : E → W} {x}
  (d : Input F r k l v x)
include d

lemma qAna : AnalyticAt ℝ (fun y => (F y).push (1, (v y).w)) x := by
  refine d.frame.push ?_
  simp only [← W.wL_apply]
  cd [d.za]

lemma spinAna : AnalyticAt ℝ (fun y => spin (l y / r y) (v y)) x := by
  unfold spin
  simp only [← W.wL_apply, ← W.pL_apply]
  cd [d.za, d.ja, d.ra]
  exact d.on.pos.ne'

lemma radAna :
    AnalyticAt ℝ (fun y => (F y).rad (k y * r y ^ 2) (l y / r y) (v y)) x := by
  unfold rad
  simp only [← W.pL_apply]
  cd [d.qAna, d.za, d.ha, d.ra, d.spinAna, d.frame.ma,
    (Split.A.ncAt_U d.frame.pos d.on.dom).analyticAt]

lemma eventually :
    ∀ᶠ y in 𝓝 x, (F y).m.Pos ∧ (F y).On (r y) (k y) (l y) (v y) := by
  have h₁ := d.ra.continuousAt.eventually (lt_mem_nhds d.on.pos)
  have h₂ := d.radAna.continuousAt.eventually (lt_mem_nhds d.on.rad)
  have h₃ := (d.frame.ma.continuousAt.prodMk_nhds d.qAna.continuousAt).eventually
    ((Split.A.isOpen_domQ_joint 2).mem_nhds ⟨d.frame.pos, d.on.dom⟩)
  filter_upwards [h₁, h₂, h₃] with y hp hr hd
  exact ⟨hd.1, hp, hd.2, hr⟩

lemma velAna (s) :
    AnalyticAt ℝ (fun y => (F y).vel s (k y * r y ^ 2) (l y / r y) (v y)) x := by
  have st (t) : AnalyticAt ℝ s.time t := by
    cases s; exact analyticAt_id; exact analyticAt_id.neg
  simp only [vel, Complex.mk_eq_add_mul_I]
  cd [d.radAna, d.spinAna, st]
  exact d.on.rad.ne'

lemma cutAna (s) :
    AnalyticAt ℝ (fun y => (F y).cut s (r y) (k y) (l y) (v y)) x := by
  unfold cut
  refine ((d.ra.pow _).smul d.qAna).prod
    ((d.ra.inv d.on.pos.ne').smul (d.frame.push ((d.velAna s).prod ?_)))
  simp only [← W.pL_apply]
  cd [d.za]

attribute [local irreducible] Split.ord cut

lemma sliceAna (s) :
    AnalyticAt ℝ (fun y => (F y).slice s (r y) (k y) (l y, v y)) x := by
  have a : AnalyticAt ℝ (fun y => Split.A.ord (F y).m
      ((F y).cut s (r y) (k y) (l y) (v y))) x :=
    (Split.A.ncAt_ord d.frame.pos (cut_dom s d.on)).analyticAt.comp_of_eq
      (d.frame.ma.prod (d.cutAna s)) rfl
  exact a.congr (d.eventually.mono fun y hy => (slice_eq hy.1 s (r y) (k y) (l y, v y)).symm)

end Input
end

lemma fixed (hm : o.m.Pos) (hz : o.On ρ h j z) :
    Input (fun _ => o) Prod.fst (fun x => x.2.1) (fun x => x.2.2.1)
      (fun x => x.2.2.2) (ρ, h, j, z) :=
  ⟨Vary.const hm _, by cd, by cd, by cd, by cd, hz⟩

lemma open_on (hm : o.m.Pos) :
    IsOpen {x : P | o.On x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨ρ, h, j, z⟩ hz
  exact (fixed hm hz).eventually.mono fun _ h => h.2

lemma fixedSlice (hm : o.m.Pos) (hz : o.On ρ h j z) :
    Input (fun _ => o) (fun _ => ρ) (fun _ => h) Prod.fst Prod.snd (j, z) :=
  ⟨Vary.const hm _, analyticAt_const, analyticAt_const, by cd, by cd, hz⟩

lemma tangent (hm : o.m.Pos) (s) (hz : o.On ρ h j z) (u) :
    ∃ a, fderiv ℝ (fun x : ℝ × W => o.cut s ρ h x.1 x.2) (j, z) u =
      scale (ρ ^ 2) ρ⁻¹ (o.push (0, u.2.w), o.push (a, u.2.p)) := by
  let a (x : ℝ × W) := o.vel s (h * ρ ^ 2) (x.1 / ρ) x.2
  have da : DifferentiableAt ℝ a (j, z) := ((fixedSlice hm hz).velAna s).differentiableAt
  refine ⟨fderiv ℝ a (j, z) u, ?_⟩
  change fderiv ℝ (fun x : ℝ × W => scale (ρ ^ 2) ρ⁻¹
    (o.push (1, W.wL x.2), o.push (a x, W.pL x.2))) _ _ = _
  simp only [← W.wL_apply, ← W.pL_apply]
  fd lhs [da]

/-! ### Reduced slice -/

lemma cut_form (hu : o.Unitary) (hm : o.m.Pos) (s) (hz : o.On ρ h j z) (u v) :
    form 2 (fderiv ℝ (fun x : ℝ × W => o.cut s ρ h x.1 x.2) (j, z) u)
      (fderiv ℝ (fun x : ℝ × W => o.cut s ρ h x.1 x.2) (j, z) v) =
      sliceForm ρ u.2 v.2 := by
  obtain ⟨a, ha⟩ := tangent hm s hz u
  obtain ⟨b, hb⟩ := tangent hm s hz v
  change _ = ρ * portForm 2 u.2 v.2
  rw [ha, hb, form_scale, form_apply, hu.pairing_push, hu.pairing_push, W.portForm_apply]
  dsimp only
  rw [inner_zero_left, inner_zero_left, zero_add, zero_add]
  rw [show ρ ^ 2 * ρ⁻¹ = ρ by vector]

lemma sliceAt (hu : o.Unitary) (hm : o.m.Pos) (s) (hz : o.On ρ h j z) :
    SliceAt ω o.m h (sliceForm ρ) (o.slice s ρ h) (j, z) := by
  rw [funext (slice_eq hm s ρ h)]
  refine SliceAt.of_ord le_top hm ((isSymp_portForm 2).smul hz.pos.ne') (.inl rfl)
    (finrank_port (d := 2) (by decide)) (by simp) ?_
  have e : ∀ᶠ x : ℝ × W in 𝓝 (j, z), o.On ρ h x.1 x.2 := by
    have f : ContinuousAt (fun x : ℝ × W => (ρ, h, x)) (j, z) :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    exact f.eventually ((open_on hm).mem_nhds hz)
  filter_upwards [e] with x hx
  refine ⟨?_, cut_dom s hx, cut_H hu s hx, ?_, cut_form hu hm s hx⟩
  · exact ((fixedSlice hm hx).cutAna s).contDiffAt
  · rw [biv_two_eq (J _), cut_J hu s hx]

/-! ### Reflection -/

local notation "M" => flipAxis 2 1

lemma isoM (x) : ‖M x‖ = ‖x‖ :=
  isOrth_flipAxis _ _ x

lemma flip_cart (x) : M (cart x) = cart (conj x) := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [flipAxis_apply_apply, cart_zero, cart_zero, Complex.conj_re]
    exact ite_eq_right (by decide)
  · rw [flipAxis_apply_apply, cart_one, cart_one, Complex.conj_im]
    exact ite_eq_left rfl

lemma flip_w (hr : o.IsReal) (z : W) :
    o.push (1, z.mirror.w) = mapQ M (o.push (1, z.w)) := by
  rw [hr.map_star M flip_cart]
  exact congrArg o.push (Prod.ext (star_one ℂ).symm rfl)

lemma spin_mirror (J) (z : W) : spin (-J) z.mirror = -spin J z := by
  rw [spin, spin, W.w_mirror, W.p_mirror, ← map_mul, Complex.conj_im, neg_sub_neg, neg_sub]

lemma rad_mirror (hr : o.IsReal) (H J) (z : W) : o.rad H (-J) z.mirror = o.rad H J z := by
  rw [rad, flip_w hr, Split.U_mapQ _ _ isoM, W.p_mirror, Complex.norm_conj, spin_mirror,
    neg_sq, rad]

lemma on_mirror (hr : o.IsReal) (hz : o.On ρ h j z) : o.On ρ h (-j) z.mirror := by
  refine ⟨hz.pos, ?_, ?_⟩
  · rw [flip_w hr, Split.mapQ_mem_domQ _ _ isoM]; exact hz.dom
  · rw [neg_div, rad_mirror hr]; exact hz.rad

lemma vel_mirror (hr : o.IsReal) (s H J) (z : W) :
    o.vel s H (-J) z.mirror = conj (o.vel s H J z) := by
  rw [vel, rad_mirror hr, spin_mirror]
  rfl

lemma cut_mirror (hr : o.IsReal) (s ρ h j) (z : W) :
    o.cut s ρ h (-j) z.mirror = mapPt M (o.cut s ρ h j z) := by
  rw [cut, flip_w hr, neg_div, vel_mirror hr, cut, mapPt_apply]
  dsimp only
  rw [map_smul, map_smul, hr.map_star M flip_cart (o.vel .., _)]
  rfl

/-! ### Assembly -/

lemma good (hc : o.Central) : o.Good where
  central := hc
  U_pos := Split.A.U_pos hc.pos hc.dom
  open_on := open_on hc.pos
  analytic_cut s _ _ _ _ hz := (fixed hc.pos hz).cutAna s
  cut_dom s := cut_dom s
  cut_H s := cut_H hc.unitary s
  cut_J s := cut_J hc.unitary s
  hit := hit hc.unitary
  sliceAt s := sliceAt hc.unitary hc.pos s
  analytic_slice s _ _ _ _ hz := (fixed hc.pos hz).sliceAna s
  ordinary s _ _ _ _ hz := by
    rw [slice_eq hc.pos, Split.ordinary_ord _ hc.pos]
    exact cut_dom s hz
  read s _ _ _ _ hz := by
    rw [slice_eq hc.pos, Split.read_ord _ hc.pos (cut_dom s hz), Split.change_self _ hc.pos]
  slice_rev s _ _ _ _ _ := by
    rw [slice_eq hc.pos, slice_eq hc.pos, Split.revR_ord _ hc.pos, cut_rev]
  on_mirror := on_mirror
  slice_mirror s _ _ _ _ hr _ := by
    rw [slice_eq hc.pos, slice_eq hc.pos, Split.mapR_ord _ hc.pos isoM, cut_mirror hr]

end PFrame

public theorem planarSpec : PlanarSpec :=
  fun {_} => PFrame.good

/-! ### Varying masses -/

namespace Wedge

variable {m : Wedge} {ρ h j : ℝ} {z : W}

local notation "X" => Wedge × ℝ × ℝ × ℝ × W

lemma data (hm : m.Pos) (hz : m.frame.On ρ h j z) :
    PFrame.Input (fun x : X => x.1.frame) (fun x => x.2.1) (fun x => x.2.2.1)
      (fun x => x.2.2.2.1) (fun x => x.2.2.2.2) (m, ρ, h, j, z) :=
  ⟨PFrame.Vary.wedge (by cd) hm, by cd, by cd, by cd, by cd, hz⟩

public lemma open_frame_on :
    IsOpen {x : X | x.1.Pos ∧ x.1.frame.On x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨m, ρ, h, j, z⟩ ⟨hm, hz⟩
  exact (data hm hz).eventually

public lemma analytic_cut (hm : m.Pos) (s) (hz : m.frame.On ρ h j z) :
    AnalyticAt ℝ (fun x : X => x.1.frame.cut s x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (m, ρ, h, j, z) :=
  (data hm hz).cutAna s

public lemma analytic_slice (hm : m.Pos) (s) (hz : m.frame.On ρ h j z) :
    AnalyticAt ℝ (fun x : X => x.1.frame.slice s x.2.1 x.2.2.1 x.2.2.2)
      (m, ρ, h, j, z) :=
  (data hm hz).sliceAna s

public lemma sliceFamily (fs : FrameSpec) (hm : m.Pos) (s) (hz : m.frame.On ρ h j z) :
    SliceFamilyAt ω (PFrame.sliceForm ρ)
      (fun x : Vars W => (frame x.1).slice s ρ x.2.1 x.2.2) (m, h, j, z) := by
  have e : ∀ᶠ x : Wedge × ℝ × ℝ × W in 𝓝 (m, h, j, z),
      x.1.Pos ∧ x.1.frame.On ρ x.2.1 x.2.2.1 x.2.2.2 := by
    have c : ContinuousAt (fun x => (x.1, ρ, x.2)) (m, h, j, z) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
    exact c.eventually (open_frame_on.mem_nhds ⟨hm, hz⟩)
  refine ⟨e.mono fun x hx => ?_, e.mono fun x hx => (fs.frame hx.1).sliceAt s hx.2⟩
  cd [analytic_slice hx.1 s hx.2]

end Wedge

/-! ### Uniqueness given elapsed time -/

private lemma radius {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (a b : ℝ)
    (e : Complex.exp (a * Complex.I) • (r ^ 2 • (1 : ℂ)) =
      Complex.exp (b * Complex.I) • (r' ^ 2 • (1 : ℂ))) :
    r = r' ∧ Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) := by
  have n := congrArg norm e
  simp only [norm_smul, norm_one, mul_one, Complex.norm_exp_ofReal_mul_I, one_mul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] at n
  have ne := smul_ne_zero (sq_pos_of_pos hr').ne' (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [n] at e
  exact ⟨(sq_eq_sq₀ hr.le hr'.le).mp n, (smul_left_inj ne).mp e⟩

namespace PFrame

public lemma Good.eq_of_hop {o : PFrame} (ho : o.Good) {s s' : Side} {ρ ρ' h j : ℝ} {z z' : W}
    {x : RPt 2} {a b : Pair}
    (hz : o.On ρ h j z) (hz' : o.On ρ' h j z')
    (ha : Hop o.m h x (o.slice s ρ h (j, z)) a)
    (hb : Hop o.m h x (o.slice s' ρ' h (j, z')) b)
    (he : a.1 = b.1) : ρ = ρ' ∧ z = z' := by
  unfold Hop at ha hb
  rw [he] at ha
  have e := congrArg (RegPoint.read none) (ha.unique hb ho.central.pos)
  rw [read_mapR, read_mapR, ho.read s hz, ho.read s' hz', mapPt_apply, mapPt_apply] at e
  rw [Prod.mk.injEq] at e
  have hu := ho.central.unitary
  have e₁ := congrArg o.pull e.1
  have e₂ := congrArg o.pull e.2
  rw [o.pull_azimuth, o.pull_azimuth, hu.pull_cut_fst, hu.pull_cut_fst] at e₁
  rw [o.pull_azimuth, o.pull_azimuth, hu.pull_cut_snd, hu.pull_cut_snd] at e₂
  obtain ⟨rfl, E⟩ := radius hz.pos hz'.pos a.2 b.2 (congrArg Prod.fst e₁)
  rw [E] at e₁ e₂
  have w := smul_right_injective _ (sq_pos_of_pos hz.pos).ne'
    (smul_right_injective _ (Complex.exp_ne_zero _) e₁)
  have p := smul_right_injective _ (inv_ne_zero hz.pos.ne')
    (smul_right_injective _ (Complex.exp_ne_zero _) e₂)
  exact ⟨rfl, W.ext (congrArg Prod.snd w) (congrArg Prod.snd p)⟩

end PFrame
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

/-!
## The central frames

* First general formulas for the Hessian in terms of the three
  physical gaps.
* For the Euler frame, differentiate the polar force. Thanks to
  the pair form we get also the transverse mode.
* For Lagrange, follow §J: the weighted inner-product identity and
  rigidity of a triangle show that the shape Hessian is positive
  definite, with trace 3 (in units of U). Choose the normal phase
  to diagonalize.

Throughout we are in split A, writing g for the pairing.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple Filter
open scoped ComplexConjugate RealInnerProductSpace Topology
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

namespace CentralProof

local notation "g" => pairing 2
local notation "R" => mapQ perp

variable {m : M}

/-! ### Physical gaps -/

open ContinuousLinearMap in
def gap (m : M) (t : Split) : Q 2 →L[ℝ] V 2 :=
  let e (i) : Config (Fin 3) 2 →L[ℝ] V 2 := proj i
  comp (e t.b - e t.a) (Split.A.writeQ m)

def weight (m : M) (t : Split) := m t.a * m t.b

lemma weight_pos (hm : m.Pos) (t) : 0 < weight m t := mul_pos (hm _) (hm _)

lemma gap_eq (m : M) (t q) :
    gap m t q = Split.A.writeQ m q t.b - Split.A.writeQ m q t.a := rfl

lemma gap_triangle (m : M) (q) : gap m .C q = gap m .B q + gap m .A q :=
  (sub_add_sub_cancel ..).symm

lemma gap_map (m : M) (t) (A : V 2 →L[ℝ] V 2) (q) :
    gap m t (mapQ A q) = A (gap m t q) := by
  rw [gap_eq, Split.writeQ_mapQ, Split.writeQ_mapQ, gap_eq, map_sub]

lemma gap_read (hm : m.Pos) (t x) : gap m t (Split.A.readQ m x) = x t.b - x t.a := by
  rw [gap_eq, Split.A.writeQ_readQ hm]
  exact sub_sub_sub_cancel_right ..

lemma gap_snd (hm : m.Pos) (t q) :
    (Split.A.changeQ t m q).2 = √(t.yMode.red m) • gap m t q :=
  t.readQ_snd hm _

lemma dom_iff (hm : m.Pos) {q} : q ∈ Split.A.domQ m ↔ ∀ t, gap m t q ≠ 0 :=
  forall_congr' fun t => by
    rw [gap_snd hm, smul_ne_zero_iff]
    exact and_iff_right (Real.sqrt_pos_of_pos (t.yMode_red_pos hm)).ne'

lemma variance_raw (hm : m.Pos) (x y : Config (Fin 3) 2) (hx : m.cm x = 0) :
    (∑ t, weight m t * ⟪x t.b - x t.a, y t.b - y t.a⟫) = m.total * m.pairing x y := by
  have h : ⟪∑ i, m i • x i, ∑ i, m i • y i⟫ = 0 := by
    rw [← hm.smul_cm, hx, smul_zero, inner_zero_left]
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  rw [show Finset.univ = {Split.A, .B, .C} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Split.A.total_eq, Mass.pairing_apply, Fin.sum_univ_three]
  simp only [weight, Split.a, Split.b, Split.c]
  vector [h]

lemma variance (hm : m.Pos) (u v) :
    (∑ t, weight m t * ⟪gap m t u, gap m t v⟫) = m.total * g u v := by
  rw [← Split.A.pairing_writeQ hm]
  simp only [gap_eq]
  exact variance_raw hm _ _ (Split.A.cm_writeQ hm u)

lemma U_eq (hm : m.Pos) (q) :
    Split.A.U m q = ∑ t, weight m t / ‖gap m t q‖ := by
  refine Finset.sum_congr rfl fun t _ => ?_
  have hp := Real.sqrt_pos_of_pos (t.yMode_red_pos hm)
  rw [gap_snd hm, norm_smul, Real.norm_eq_abs, abs_of_pos hp, Split.k,
    mul_comm (_ * _), mul_div_mul_left _ _ hp.ne', weight]

/-! ### Pair formulas

At position q, L pairs two variations using the frozen attraction weights,
while B inserts projection in the direction of each side of the physical
triangle. As a result B plus B-with-quarter-turn is L. We take the
derivatives by differentiating the expression for U in terms of the three
gaps; Hessian here means Hessian in the ambient configuration space.
-/

def L (m : M) (q u v : Q 2) :=
  ∑ t, weight m t * ⟪gap m t u, gap m t v⟫ / ‖gap m t q‖ ^ 3

def B (m : M) (q u v : Q 2) :=
  ∑ t, weight m t * (⟪gap m t q, gap m t u⟫ * ⟪gap m t q, gap m t v⟫) / ‖gap m t q‖ ^ 5

local notation "F" => Split.A.accel
local notation:max "D" m:max => fderiv ℝ (Split.A.accel m)

variable {q : Q 2}

lemma force (hm : m.Pos) (hq : q ∈ Split.A.domQ m) (v) :
    g (F m q) v = -L m q q v := by
  rw [← (Split.A.hasFDerivAt_U hm hq).fderiv, funext (U_eq hm)]
  fd
  · rw [L, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    vector
  · exact (dom_iff hm).mp hq _
  · exact norm_ne_zero_iff.mpr ((dom_iff hm).mp hq _)

lemma analyticF (hm : m.Pos) (hq : q ∈ Split.A.domQ m) :
    AnalyticAt ℝ (F m) q := by
  cd [(Split.A.ncAt_accel hm hq).analyticAt]

lemma Hess (hm : m.Pos) (hq : q ∈ Split.A.domQ m) (u v) :
    g (D m q u) v = -L m q u v + 3 * B m q u v := by
  have h : (fun x => g (F m x) v) =ᶠ[𝓝 q] (fun x => -L m x x v) :=
    Eventually.mono ((Split.A.isOpen_domQ ..).mem_nhds hq) fun _ hx => force hm hx v
  have e := AutoDiff.diffEq ℝ h u
  fd lhs [analyticF hm hq] at e
  rw [e]
  unfold L
  fd
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, B, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    vector
  · exact (dom_iff hm).mp hq _
  · exact pow_ne_zero _ (norm_ne_zero_iff.mpr ((dom_iff hm).mp hq _))

lemma two_axes (x u v : V 2) :
    ⟪x, u⟫ * ⟪x, v⟫ + ⟪x, perp u⟫ * ⟪x, perp v⟫ = ⟪x, x⟫ * ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, perp_zero, perp_one]
  vector

lemma trace (m : M) (q u v) : B m q u v + B m q (R u) (R v) = L m q u v := by
  rw [B, B, L, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [gap_map, gap_map, ← add_div, ← mul_add, two_axes, real_inner_self_eq_norm_sq]
  vector

lemma B_comm (m : M) (q u v) : B m q u v = B m q v u :=
  Finset.sum_congr rfl fun t _ => by vector

lemma B_self (m : M) (q v) : B m q v q = L m q v q := by
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [real_inner_self_eq_norm_sq]
  vector

lemma B_perp (m : M) (q v) : B m q v (R q) = 0 := by
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [gap_map, inner_self_perp, mul_zero, mul_zero, zero_div]

lemma L_R (m : M) (q u v) : L m q (R u) (R v) = L m q u v := by
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [gap_map, gap_map, inner_perp_perp]

lemma RR (q) : R (R q) = -q :=
  Prod.ext (perp_perp _) (perp_perp _)

lemma g_R (x y) : g (R x) (R y) = g x y :=
  pairing_mapQ norm_perp x y

lemma g_pos (x) (hx : x ≠ 0) : 0 < g x x := by
  rw [pairing_apply]
  by_cases h : x.1 = 0
  · exact add_pos_of_nonneg_of_pos real_inner_self_nonneg
      (real_inner_self_pos.mpr fun e => hx (Prod.ext h e))
  · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr h) real_inner_self_nonneg

lemma g_ext {x y} (h : ∀ z, g x z = g y z) : x = y := by
  by_contra hxy
  exact (g_pos _ (sub_ne_zero.mpr hxy)).ne' (by vector [h (x - y)])

/-! ### Eigenmodes criterion -/

lemma R_cart (x) : R (cartQ x) = cartQ (Complex.I • x) := by
  rw [← cmul_I, cmul_cartQ]

lemma complex_cart (x) (z : ℂ) :
    cartQ (z • x) = z.re • cartQ x + z.im • R (cartQ x) := by
  rw [R_cart, ← map_smul, ← map_smul, ← map_add]
  congr 1
  conv_lhs =>
    rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

lemma central (o : PFrame) (hm : o.m.Pos) (hu : o.Unitary) (hd : o.full ∈ Split.A.domQ o.m)
    (hc : F o.m o.full = (-o.U) • o.full)
    (h₁ : D o.m o.full (cartQ o.f) = (o.U * (o.k₁ - 1)) • cartQ o.f)
    (h₂ : D o.m o.full (R (cartQ o.f)) = (o.U * (o.k₂ - 1)) • R (cartQ o.f)) :
    o.Central := by
  refine ⟨hm, hu, hd, hc, fun z => ?_⟩
  rw [o.push_apply, o.push_apply]
  simp only [zero_smul, zero_add, complex_cart, PFrame.mat]
  vector [h₁, h₂]

/-! ### Euler

Axes: e is the Euler position and f is the **negative** global-angle tangent.
By differentiating the force formula on the circle, f is an eigenvector
of the ambient Hessian with eigenvalue V'' − V, i.e. U times 2ν. The
eigenvalue on i f follows by the pair formula as projected transverse
motions all vanish.
-/

local notation "Z" => flipAxis 2 1

lemma transverse (hm : m.Pos) (hq : q ∈ Split.A.domQ m) (hqc : mapQ Z q = q)
    {u} (hu : mapQ Z u = u) :
    D m q (R u) = (-1 / 2 : ℝ) • R (D m q u) := by
  apply g_ext
  intro v'
  obtain ⟨v, rfl⟩ : ∃ v, v' = R v := ⟨-R v', by rw [map_neg, RR, neg_neg]⟩
  have b : B m q (R u) (R v) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have eq : Z (gap m t q) = gap m t q := by rw [← gap_map, hqc]
    have eu : Z (gap m t u) = gap m t u := by rw [← gap_map, hu]
    have h : ⟪gap m t q, perp (gap m t u)⟫ = 0 := by
      rw [Wedge.axial_of_flip eq, Wedge.axial_of_flip eu]
      vector [inner_self_perp (axis 2 0)]
    rw [gap_map, h, zero_mul, mul_zero, zero_div]
  rw [Hess hm hq, L_R, map_smul, smul_apply, g_R, Hess hm hq]
  vector [b, trace m q u v]

section Euler
variable (w : Wedge)
local notation "θ" => w.theta Wall.A
local notation "wb" => Wall.B

lemma cart_axis (x : ℝ) : cart x = x • axis 2 0 := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [cart_zero, PiLp.smul_apply, axis_apply, ite_eq_left (by decide), smul_eq_mul, mul_one]
    rfl
  · rw [cart_one, PiLp.smul_apply, axis_apply, ite_eq_right (by decide), smul_zero]
    rfl

lemma frame_q : w.frame.full = w.polar wb θ := by
  rw [PFrame.full_eq, Wedge.frame, cartQ_apply, cart_axis, cart_axis]
  rfl

lemma frame_f : cartQ w.frame.f = -w.polar' wb θ := by
  rw [Wedge.frame, cartQ_apply, map_neg, cart_axis, cart_axis, Wedge.polar', Wall.sgn_B,
    w.ang_theta]
  vector

lemma frame_unit : w.frame.Unitary := by
  rw [Wedge.frame]
  constructor <;> dsimp only [herm] <;> vector [Real.sin_sq_add_cos_sq (w.theta wb)]

variable {w} (hw : w.Pos)
include hw

lemma frame_U : w.frame.U = w.star := by
  rw [PFrame.U, frame_q]
  exact hw.U_polar wb (Set.Ioo_subset_Icc_self (hw.theta_mem .A))

attribute [local irreducible] Triple.Split.accel

lemma eig_polar :
    D w (w.polar wb θ) (w.polar' wb θ) =
      (w.star * (2 * w.nu)) • w.polar' wb θ := by
  have ht := hw.theta_mem .A
  have h := analyticF hw (hw.dom_polar wb ht)
  apply (h.differentiableAt.hasFDerivAt.comp_hasDerivAt θ (w.hasDerivAt_polar wb θ)).unique
  have e : (F w ∘ w.polar wb) =ᶠ[𝓝 θ]
      (fun t => -w.V t • w.polar wb t + w.V' t • w.polar' wb t) :=
    Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ h' => hw.accel_polar wb h'
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  cd [hw.hasDerivAt_V ht, hw.hasDerivAt_V' ht, w.hasDerivAt_polar wb θ, w.hasDerivAt_polar' wb θ]
  rw [hw.V'_theta, hw.V''_theta, Wedge.star]
  vector

lemma frame : w.frame.Central := by
  have hd : w.polar wb θ ∈ Split.A.domQ w := hw.dom_polar wb (hw.theta_mem .A)
  apply central w.frame hw (frame_unit w)
  · rw [frame_q, Wedge.frame_m]
    exact hd
  · have e := hw.accel_polar wb (hw.theta_mem .A)
    rw [hw.V'_theta, zero_smul, add_zero] at e
    rw [frame_q, frame_U hw, Wedge.frame_m]
    exact e
  · rw [frame_q, frame_f, frame_U hw, Wedge.frame_k₁, Wedge.frame_m, map_neg, eig_polar hw]
    vector
  · rw [frame_q, frame_f, frame_U hw, Wedge.frame_k₂, Wedge.frame_m, map_neg, map_neg,
      transverse hw hd (w.flip_polar ..) (w.flip_polar' ..), eig_polar hw]
    vector

end Euler

/-! ### Lagrange: equilateral geometry

All gaps have equal length, so L is just U times the configuration pairing
by the variance identity. Thus 3B on the normal plane is the shape Hessian
(the restriction of the ambient Hessian shifted by U). Its trace there is
3U; if a normal variation annihilates B then all distances are stationary,
so it's zero (rigidity). Thus once we diagonalize, eigenvalues k₁ U and
k₂ U have k₁, k₂ > 0, k₁+k₂=3. `eigen_pair` below includes that they
yield genuine eigenvalues kᵢ U − U of the ambient Hessian (no mixing
with e or i e).

`Tri.frame` gives a frame at *any* unit equilateral configuration, before
our explicit witness of such configurations.
-/

structure Tri (m : M) (q : Q 2) (d : ℝ) : Prop where
  mpos : m.Pos
  unit : g q q = 1
  pos : 0 < d
  gap_norm (t) : ‖gap m t q‖ = d

namespace Tri

variable {d : ℝ} (h : Tri m q d)
include h

local notation "a" => gap m Split.A q
local notation "b" => gap m Split.B q
local notation "U" => Split.A.U m q

lemma gap_sq (t) : ⟪gap m t q, gap m t q⟫ = d ^ 2 := by
  rw [real_inner_self_eq_norm_sq, h.gap_norm]

lemma area : ⟪perp b, a⟫ ≠ 0 := by
  intro he
  apply (pow_ne_zero 4 h.pos.ne')
  have hc := h.gap_sq .C
  rw [gap_triangle] at hc
  vector [he, hc, h.gap_sq .A, h.gap_sq .B, two_axes a b b]

lemma dom : q ∈ Split.A.domQ m :=
  (dom_iff h.mpos).mpr fun t => norm_pos_iff.mp (by rw [h.gap_norm]; exact h.pos)

lemma U_pos : 0 < U := Split.A.U_pos h.mpos h.dom

lemma scalar (u v) : L m q u v = U * g u v := by
  have e (x y) : L m q x y = m.total * g x y / d ^ 3 := by
    simp only [L, h.gap_norm, ← Finset.sum_div, variance h.mpos]
  rw [e]
  have f := force h.mpos h.dom q
  rw [Split.A.pairing_accel_self h.mpos, e, h.unit] at f
  vector [f]

lemma central_force : F m q = (-U) • q := by
  apply g_ext
  intro v
  rw [force h.mpos h.dom v, h.scalar]
  vector

lemma wedge_q : ⟪perp q.1, q.2⟫ ≠ 0 := by
  let x := Split.A.writeQ m q
  have e : q = Split.A.readQ m x := (Split.A.readQ_writeQ h.mpos q).symm
  have x₁ : x 1 = a + x 0 := (sub_add_cancel _ _).symm
  have x₂ : x 2 = b + x 1 := (sub_add_cancel _ _).symm
  rw [e, Split.readQ_fst _ h.mpos, Split.readQ_snd _ h.mpos]
  simp only [Split.a, Split.b, Split.c, Split.sign, one_mul, x₂, x₁]
  have sx := Real.sqrt_pos_of_pos (Split.A.xMode_red_pos h.mpos)
  have sy := Real.sqrt_pos_of_pos (Split.A.yMode_red_pos h.mpos)
  intro he
  apply h.area
  vector [he, sx, sy, add_pos (h.mpos 0) (h.mpos 1), inner_perp_self a]

lemma rigid_fixed {v} (hv : ∀ t, ⟪gap m t q, gap m t v⟫ = 0)
    (hp : ⟪perp a, gap m .A v⟫ = 0) : v = 0 := by
  have ha : gap m .A v = 0 := by
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    vector [two_axes (gap m .A v) a a, hv .A, hp, h.gap_sq .A, h.pos]
  have hc := hv .C
  rw [gap_triangle, gap_triangle, ha, add_zero] at hc
  have hb : gap m .B v = 0 := by
    have ht := two_axes (gap m .B v) (perp b) a
    rw [perp_perp] at ht
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    vector [ht, hv .B, hc, h.area]
  have h0 (t) : gap m t v = 0 := by
    cases t
    · exact ha
    · exact hb
    · rw [gap_triangle, ha, hb, add_zero]
  apply g_ext
  intro z
  have e := variance h.mpos v z
  simp only [h0, inner_zero_left, mul_zero, Finset.sum_const_zero] at e
  vector [e, h.mpos.total_pos]

lemma rigid {v} (hv : ∀ t, ⟪gap m t q, gap m t v⟫ = 0) : ∃ c : ℝ, v = c • R q := by
  refine ⟨⟪perp a, gap m .A v⟫ / d ^ 2, sub_eq_zero.mp (h.rigid_fixed ?_ ?_)⟩
  · intro t
    rw [map_sub, map_smul, gap_map]
    vector [hv t, inner_self_perp (gap m t q)]
  · rw [map_sub, map_smul, gap_map]
    vector [inner_perp_perp a a, h.gap_sq .A, h.pos]

lemma B_pos {u} (hu : g u u = 1) (hp : g u (R q) = 0) : 0 < B m q u u := by
  obtain ⟨t, ht⟩ : ∃ t, ⟪gap m t q, gap m t u⟫ ≠ 0 := by
    by_contra! hh
    obtain ⟨c, rfl⟩ := h.rigid hh
    exact (show (1 : ℝ) ≠ 0 from one_ne_zero) (by vector [hu, hp])
  refine Finset.sum_pos' (fun j _ => ?_) ⟨t, Finset.mem_univ _, ?_⟩
  · exact div_nonneg (mul_nonneg (weight_pos h.mpos j).le (mul_self_nonneg _))
      (pow_nonneg (norm_nonneg _) _)
  · rw [h.gap_norm]
    exact div_pos (mul_pos (weight_pos h.mpos _) (mul_self_pos.mpr ht)) (pow_pos h.pos _)

lemma eigen_pair {u} (hcross : B m q u (R u) = 0)
    (hu : g u u = 1) (h₁ : g u q = 0) (h₂ : g u (R q) = 0)
    (span : ∀ v, ∃ x y z w : ℝ, v = x • q + y • R q + (z • u + w • R u)) :
    ∃ k l : ℝ, 0 < k ∧ 0 < l ∧ k + l = 3 ∧
      D m q u = (U * (k - 1)) • u ∧ D m q (R u) = (U * (l - 1)) • R u := by
  let k := 3 * B m q u u / U
  let l := 3 * B m q (R u) (R u) / U
  have pk : 0 < k := div_pos (mul_pos (by norm_num) (h.B_pos hu h₂)) h.U_pos
  have pl : 0 < l := by
    refine div_pos (mul_pos (by norm_num) (h.B_pos ?_ ?_)) h.U_pos
    · rwa [g_R]
    · rwa [g_R]
  have sum : k + l = 3 := by
    unfold k l
    rw [← add_div, ← mul_add, trace, h.scalar, hu, mul_one, mul_div_cancel_right₀ _ h.U_pos.ne']
  have pair (v) : g (D m q u) v = (U * (k - 1)) * g u v := by
    have p₁ : g (D m q u) q = 0 := by
      rw [Hess h.mpos h.dom, B_self, h.scalar, h₁, mul_zero, neg_zero, mul_zero, zero_add]
    have p₂ : g (D m q u) (R q) = 0 := by
      rw [Hess h.mpos h.dom, B_perp, h.scalar, h₂, mul_zero, neg_zero, mul_zero, zero_add]
    have p₃ : g (D m q u) u = U * (k - 1) := by
      rw [Hess h.mpos h.dom, h.scalar, hu]
      unfold k
      vector [h.U_pos]
    have h₄ : g u (R u) = 0 := by
      rw [pairing_apply, mapQ_apply, inner_self_perp, inner_self_perp, add_zero]
    have p₄ : g (D m q u) (R u) = 0 := by
      rw [Hess h.mpos h.dom, hcross, h.scalar, h₄, mul_zero, neg_zero, mul_zero, zero_add]
    obtain ⟨_, _, _, _, rfl⟩ := span v
    vector [h₁, h₂, hu, h₄, p₁, p₂, p₃, p₄]
  refine ⟨k, l, pk, pl, sum, g_ext fun v => ?_, g_ext fun v' => ?_⟩
  · vector [pair v]
  · obtain ⟨v, rfl⟩ : ∃ v, v' = R v := ⟨-R v', by rw [map_neg, RR, neg_neg]⟩
    rw [Hess h.mpos h.dom, L_R, map_smul, smul_apply, g_R]
    vector [Hess h.mpos h.dom u v, pair v, h.scalar u v, trace m q u v, sum]

end Tri

/-! ### Normal phase by intermediate value -/

lemma continuous_B (m : M) (q) :
    Continuous (fun u => B m q u (R u)) := by
  unfold B
  refine continuous_finsetSum _ fun t _ => ?_
  have c := (gap m t).continuous
  exact (continuous_const.mul ((continuous_const.inner c).mul
    (continuous_const.inner (c.comp (R).continuous)))).div_const _

lemma B_neg (m : M) (q u v) : B m q u (-v) = -B m q u v := by
  simp only [B, map_neg, inner_neg_right, mul_neg, neg_div, Finset.sum_neg_distrib]

lemma normal (m : M) (q)
    {e} (he : herm e e = 1) :
    ∃ f, herm f f = 1 ∧ herm e f = 0 ∧ B m q (cartQ f) (R (cartQ f)) = 0 := by
  let f₀ := (-conj e.2, conj e.1)
  let f (t : ℝ) := Complex.exp (t * Complex.I) • f₀
  let cross (t) := B m q (cartQ (f t)) (R (cartQ (f t)))
  have hc : Continuous cross := by
    have cf : Continuous f :=
      ((Complex.continuous_ofReal.mul continuous_const).cexp).smul continuous_const
    exact (continuous_B m q).comp (cartQ.continuous.comp cf)
  have cs : cross (Real.pi / 2) = -cross 0 := by
    simp only [cross, f, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, Complex.exp_pi_div_two_mul_I]
    rw [← R_cart, RR, B_neg, B_comm]
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ Set.range cross := by
    rcases le_total (cross 0) 0 with h | h
    · exact intermediate_value_univ 0 (Real.pi / 2) hc
        ⟨h, by rw [cs]; exact neg_nonneg.mpr h⟩
    · exact intermediate_value_univ (Real.pi / 2) 0 hc
        ⟨by rw [cs]; exact neg_nonpos.mpr h, h⟩
  have ff : herm f₀ f₀ = 1 := by
    unfold f₀ herm
    rw [herm] at he
    vector [he]
  have ef : herm e f₀ = 0 := by
    unfold f₀ herm
    vector
  refine ⟨f t, ?_, ?_, ht⟩
  · unfold f
    rw [smul_herm, herm_smul, ff, mul_one, Complex.conj_mul',
      Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
  · unfold f
    rw [herm_smul, ef, mul_zero]

lemma spans (o : PFrame) (hu : o.Unitary) (v) :
    ∃ x y z w : ℝ, v = x • cartQ o.e + y • R (cartQ o.e)
      + (z • cartQ o.f + w • R (cartQ o.f)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hu.push_surjective v
  refine ⟨a.re, a.im, b.re, b.im, ?_⟩
  rw [o.push_apply, map_add, complex_cart, complex_cart]

lemma Tri.frame {d} (h : Tri m q d) :
    ∃ o : PFrame, o.m = m ∧ o.full = q ∧ o.Lagrange := by
  obtain ⟨e, rfl⟩ := cartQ.surjective q
  have he : herm e e = 1 := by
    apply Complex.ext
    · rw [← pairing_cartQ, h.unit]; rfl
    · vector [herm_conj e e]
  obtain ⟨f, ff, ef, cross⟩ := normal m (cartQ e) he
  have fe : herm f e = 0 := by rw [← herm_conj, ef, map_zero]
  let o k l : PFrame := ⟨m, e, f, k, l⟩
  have un (k l) : (o k l).Unitary := ⟨he, ff, ef⟩
  obtain ⟨k, l, pk, pl, sum, eig₁, eig₂⟩ :=
    h.eigen_pair cross (by rw [pairing_cartQ, ff]; rfl) (by rw [pairing_cartQ, fe]; rfl)
      (by rw [R_cart, pairing_cartQ, herm_smul, fe, mul_zero]; rfl) (spans (o 0 0) (un _ _))
  have oe : (o k l).full = cartQ e := (o k l).full_eq
  refine ⟨o k l, rfl, oe, planarSpec ?_, ?_, pk, pl, sum⟩
  · apply central (o k l) h.mpos (un _ _)
    · rw [oe]; exact h.dom
    · rw [PFrame.U, oe]
      exact h.central_force
    · rw [PFrame.U, oe]
      exact eig₁
    · rw [PFrame.U, oe]
      exact eig₂
  · have a := h.wedge_q
    rw [inner_perp_left, cartQ_apply, wedge_cart] at a
    exact a

lemma triangle_unit : ∃ x : Config (Fin 3) 2, ∀ t : Split, ‖x t.b - x t.a‖ = 1 := by
  let z : ℂ := ⟨1 / 2, √3 / 2⟩
  have h : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have test (u v : ℂ) : Complex.normSq (v - u) = 1 → ‖cart v - cart u‖ = 1 := by
    intro hv
    rw [← map_sub, cart.norm_map, Complex.norm_def, hv, Real.sqrt_one]
  refine ⟨![cart 0, cart 1, cart z], fun t => ?_⟩
  cases t
  · exact test 0 1 (by vector)
  · exact test 1 z (by unfold z; vector [h])
  · exact test 0 z (by unfold z; vector [h])

lemma exists_tri (hm : m.Pos) : ∃ q d, Tri m q d := by
  obtain ⟨x, hx⟩ := triangle_unit
  let q := Split.A.readQ m x
  have h (t) : ‖gap m t q‖ = 1 := by rw [gap_read hm]; exact hx t
  have hq : q ≠ 0 := by
    intro e
    have := h .A
    rw [e, map_zero, norm_zero] at this
    exact zero_ne_one this
  let d := (√(g q q))⁻¹
  have hd := Real.sqrt_pos_of_pos (g_pos q hq)
  have dp : 0 < d := inv_pos.mpr hd
  refine ⟨d • q, d, hm, ?_, dp, fun t => ?_⟩
  · unfold d
    vector [hd, Real.sq_sqrt (g_pos q hq).le]
  · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos dp, h, mul_one]

end CentralProof

public theorem frameSpec : FrameSpec where
  frame hm := planarSpec (CentralProof.frame hm)
  U_eq := CentralProof.frame_U
  lagrange hm := by
    obtain ⟨_, _, h⟩ := CentralProof.exists_tri hm
    obtain ⟨o, hm', _, ho⟩ := h.frame
    exact ⟨o, hm', ho⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
