module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Proxy
public import OAI.Analysis.AsymptoticField.Vacuum
public import OAI.Analysis.AsymptoticField.Vector
import OAI.LinearAlgebra.CrossProduct.Adjugate

/-!
# Q slicing: refund by impulse correction

In this file we do the one-lane transaction (`Mock.lane`) in two steps.
First, accounting with horizontal oscillations and a hypothetical
impulse correction satisfying a transverse identity (`Mock.trade`).
Then, construction of this correction.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.LinearAlgebra.CrossProduct
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript.Slice

open Analysis.AsymptoticField Set
open Orr NonlinearStack MovingDomain StressInverse
open PolarPhase (pr)
open scoped Matrix Matrix.Norms.Elementwise FastCol FastMatrix

variable [Scale]

/-!
## Horizontal refund for Q

After the normal impulse has been removed, there is an oscillating
stress $η W$ whose coefficient has proxy-normal column zero (modulo
a scalar). Each of its rows $r$ can thus be written $n × v$. Write
$b$ for a small vertical primitive of $η$. Then

$$ηr - \operatorname{curl}_Y(bv)
  = η (n-n_{actual})×v - b\operatorname{curl}_Y v .$$

The right hand side is small in the journal: for the last term
we use the prices through one anchor derivative.
-/

section

open Matrix

private lemma curl_smul {f : Signal} {v : Vec} {p : ST} (Y : Vec)
    (hf : RegularAt f p) (hv : RegularAt v p) :
    MovingDomain.curlY Y (fun q => f q • v q) p =
      MovingDomain.gradY Y f p ⨯₃ v p + f p • MovingDomain.curlY Y v p := by
  have e : MovingDomain.frame (fun q => f q • v q) p =
      vecMulVec (v p) (MovingDomain.labelGrad f p) + f p • MovingDomain.frame v p := by
    ext i j
    rw [MovingDomain.frame_apply (hf.smul hv), hf.cdr.dirDerivWithin_smul hv.cdr]
    simp [vecMulVec, MovingDomain.labelGrad_apply hf, MovingDomain.frame_apply hv, mul_comm]
  change axial (MovingDomain.frame _ _ * (MovingDomain.frame Y p)⁻¹) = _
  rw [e, add_mul, vecMulVec_mul, smul_mul, axial_add, axial_vecMulVec, axial_smul,
    MovingDomain.gradY_eq, mulVec_transpose]
  rfl

/-- Normal column zero modulo isotropic stress (the normal is nonzero
where we use this). -/
def transverse (p : Proxy) (W : Stress) (z : ST) :=
  p.n z ⨯₃ (W z *ᵥ p.n z) = 0

def amplify (χ : Signal) (W : Stress) (z : ST) := χ z • W z

def scatter (χ : Signal) (W : Stress) (z : ST) := (χ z - 1) • W z

variable [Params] {d : ProbeBudget} {p : Proxy} {b : Base d}

omit [Params] in
private lemma Snapshot.rotate {z} (s : Snapshot p z) {u : AsymptoticVector3}
    (hu : u ⬝ᵥ p.n z = 0) :
    p.n z ⨯₃ (p.den z • (u ⨯₃ p.n z)) = u := by
  rw [map_smul, cross_cross_eq_smul_sub_smul',
    hu, zero_smul, sub_zero, Proxy.den, inv_smul_smul₀ s.square]

namespace Mock

variable [HarmonicTransfer.FarApart] (m : Mock b p) {χ : Signal}
include m

private lemma potential {r : Vec} (q : Bell d χ)
    (hr : b.Tag r (pr 553)) (hi : MovingDomain.Inside d.yard (belt d) r)
    (ht : ∀ z ∈ d.yard, r z ⬝ᵥ p.n z = 0) :
    ∃ u : Vec, MovingDomain.HasLineExtensionBound d.journal u ∧
      MovingDomain.Inside d.yard (belt d) u ∧
      MovingDomain.LineExtensionBound d.journal
        (fun z => (χ z - 1) • r z - MovingDomain.curlY d.Y u z) (1 / 2) := by
  obtain ⟨f, hf', hg⟩ := q.primitive
  have hf := (hf'.restrict b.merge).restrict b.journal
  let v (z) := p.den z • (r z ⨯₃ p.n z)
  have hv : b.Tag v (pr 554) :=
    ((Duty.tag (b.trim m.den)).smul
      (hr.cross (Duty.tag m.normal_fee))).mono (by trop)

  have vl := hv.loan.restrict b.journal
  refine ⟨_, (hf.smul vl).filed, ?_, ?_⟩
  · exact hi.of_imp fun _ _ he => by unfold v; rw [he, LinearMap.map_zero₂, smul_zero, smul_zero]
  have la := (q.ac.restrict b.merge).restrict b.journal
  have ne := (m.normal.restrict b.merge).restrict b.journal
  refine (((la.smul (ne.cross vl)).sub
    (hf.smul (b.curl (Duty.watch hv)))).congr ?_).mono ?_
  · intro z hz
    have ok := b.c.journal_ok.sheet
    have h := ok.open_dom.mem_nhds hz
    have e : p.n z ⨯₃ v z = r z := (m.snap hz).rotate (ht z hz)
    beta_reduce
    rw [curl_smul d.Y ((hf.reg ok).regAt h) ((vl.reg ok).regAt h), MovingDomain.gradY_eq,
      hg z hz, mulVec_smul, LinearMap.map_smul₂,
      ← sub_sub, ← smul_sub, Pi.sub_apply, LinearMap.map_sub₂, e]
    rfl
  · rw [b.k]; trop [smallTwo]

lemma horizontal [HarmonicTransfer.Return.Baseline] (o : d.Office)
    {W : Stress} (q : Bell d χ)
    (hw : b.Tag W (pr 552)) (hi : MovingDomain.Inside d.yard (belt d) W)
    (ht : ∀ z ∈ d.yard, transverse p W z) :
    Cancel d (scatter χ W) := by
  let c (z) := p.den z * ((W z *ᵥ p.n z) ⬝ᵥ p.n z)
  let U (z) := W z - c z • (1 : AsymptoticMatrix3)
  have hu : b.Tag U (pr 553) := by
    have hn := Duty.tag m.normal_fee
    exact (hw.sub ((((Duty.tag (b.trim m.den)).mul ((hw.mulVec hn).dot hn))).smul
      (Duty.const _))).mono (by rw [norm_one]; trop)
  have he (z) (hz : z ∈ d.yard) : U z *ᵥ p.n z = 0 := by
    have r := cross_cross_eq_smul_sub_smul (p.n z) (W z *ᵥ p.n z) (p.n z)
    rw [ht z hz, LinearMap.map_zero₂] at r
    unfold U
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    unfold c
    rw [mul_smul, ← (sub_eq_zero.mp r.symm), Proxy.den,
      inv_smul_smul₀ (m.snap hz).square]
  have h : Cancel d (scatter χ U) := by
    refine Cancel.of_row o b.c fun i =>
      m.potential (r := fun z => U z i) q ?_ ?_ (fun z hz => congrFun (he z hz) i)
    · exact hu.row i
    · exact hi.of_imp fun _ _ h => by simp [U, c, h]; rfl
  refine h.spherical (fun z _ => ⟨(χ z - 1) * c z, ?_⟩)
  unfold scatter U
  rw [← smul_sub, sub_sub_cancel, smul_smul]

end Mock

/-! ## A lane correction

Consider slicing a proxy-compatible plane stress $V$ by the signal $ζ$
on its lane. To trade the delivered $ζV$ back at the Ports desk, we
apply the negative recoil credit from field $(ζ-1)H$; $H$ is a skew
correction worked out using proxy dynamics. The actual recoil uses the
actual strain field, which also includes an oscillatory wave with
profile $χ$. These two profiles have disjoint supports. Thus in
addition to horizontal oscillations there is a *nonoscillatory*
swap depending linearly on $H$.

The ledger identity this gives is

$$ ζ V ≡ V + \operatorname{swap}(H). $$

We will account for the swaps when choosing the total stress to
decompose.
-/

def Proxy.swap (p : Proxy) (H : Stress) (z : ST) :=
  H z * (p.wave z)ᵀ - p.wave z * H z

def Proxy.adjust (p : Proxy) (V H : Stress) (z : ST) :=
  V z + MovingDomain.dot H z + p.D z * H z - H z * (p.D z)ᵀ

variable {V H : Stress}

section

omit [Params]

lemma Proxy.swap_symm (p : Proxy) {z} (hs : (H z)ᵀ = -H z) :
    (p.swap H z)ᵀ = p.swap H z := by
  simp [swap, hs]; exact neg_add_eq_sub ..

lemma Snapshot.swap_axis {z} (s : Snapshot p z) (hs : (H z)ᵀ = -H z) :
    p.swap H z *ᵥ p.n z = 0 := by
  have e : p.n z ⬝ᵥ (H z *ᵥ p.n z) = 0 := by
    rw [← neg_eq_self]
    nth_rw 2 [dotProduct_mulVec]
    rw [← mulVec_transpose, hs, neg_mulVec]
    rw [dotProduct_comm, neg_dotProduct]
  simp [Proxy.swap, sub_mulVec, ← mulVec_mulVec, Proxy.wave, vecMulVec_mulVec, s.tangent, e]

lemma Proxy.swap_inside (p : Proxy) {D S} (hi : MovingDomain.Inside D S H) :
    MovingDomain.Inside D S (p.swap H) :=
  hi.of_imp fun _ _ e => by simp [swap, e]

end

variable [HarmonicTransfer.FarApart]

lemma Mock.wave_price (m : Mock b p) :
    b.Dated p.wave (ink * ink) :=
  (b.trim m.tangent).vecMulVec m.normal_fee

lemma Mock.swap_price (m : Mock b p) {a} (h : b.Dated H a) :
    b.Dated (p.swap H) (a * (ink * ink)) :=
  ((h.matMul m.wave_price.transpose).sub (m.wave_price.matMul h)).mono
    (max_le le_rfl (mul_comm ..).le)

variable {ζ : Signal}

section

omit [HarmonicTransfer.FarApart]

lemma Bell.cdAt (q : Bell d ζ) (b : Base d) {z} (hz : z ∈ d.yard) :
    HasRegularDerivAlongAt z (1, 0) ζ 0 := by
  rw [← q.still z hz]
  have ok := b.thick.ok
  exact ((q.fee.reg ok).regAt (ok.open_dom.mem_nhds hz)).cdat _

lemma Base.adjust_inside (b : Base d) (p : Proxy) (hv : MovingDomain.Inside d.yard (belt d) V)
    (hi : MovingDomain.Inside d.yard (belt d) H) :
    MovingDomain.Inside d.yard (belt d) (p.adjust V H) := by
  have ho : IsOpen (d.yard \ belt d) := by
    have e : d.yard \ belt d = d.yard ∩ (d.D \ d.roof) :=
      Set.ext fun _ => and_congr_right fun hz =>
        (roof_belt b.c hz).not.symm.trans (and_iff_right (b.c.yard_sub hz)).symm
    exact e ▸ b.c.open_yard.isOpen.inter b.c.diff_roof
  intro z hz hn
  by_contra he
  have hd : MovingDomain.dot H z = 0 := (hi.cd ho _).eq_zero hz he
  exact hn (by simp [Proxy.adjust, hv.eq_zero hz he, hi.eq_zero hz he, hd])

/-- The balance identity for one lane: pass from the sliced stress back to
the unsliced stress plus a swap, if we can pay the RHS. It consists of two
oscillations, a comparison error, and a negative recoil. -/
private lemma account {a} (h : b.Dated H a) (q : Bell d ζ)
    (eo : ∀ z ∈ d.yard, ζ z * p.χ z = 0) :
    let K := scatter ζ H
    let err z := p.error d z * K z - K z * (p.error d z)ᵀ
    EqOn (amplify ζ V - (V + p.swap H))
      (scatter ζ (p.adjust V H) + scatter p.χ (p.swap H) +
        err + -MovingDomain.recoilStress d.Y K) d.yard := by
  intro K err z hz
  have e : MovingDomain.dot K z = (ζ z - 1) • MovingDomain.dot H z := by
    have dc := ((q.cdAt b hz).sub (HasRegularDerivAlongAt.const 1)).smul (h.cdAt hz _)
    rw [sub_zero, zero_smul, zero_add] at dc
    exact dc.eqn
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, MovingDomain.recoilStress, e]
  have eA : MovingDomain.strainY d.Y z = p.D z + p.χ z • p.wave z + p.error d z :=
    (add_sub_cancel ..).symm
  rw [eA]
  have eo' : (ζ z - 1) * p.χ z = -(p.χ z) := by
    rw [sub_mul, eo z hz, one_mul, zero_sub]
  simp only [err, K, scatter, amplify, Proxy.swap, Proxy.adjust, transpose_add, transpose_smul,
    Matrix.mul_smul, add_mul, smul_mul, mul_add, smul_add, smul_sub, smul_smul,
    eo', (mul_comm ..).trans eo', neg_smul]
  rw [sub_smul (ζ z) 1 (V z), one_smul]
  simp only [sub_smul (p.χ z), one_smul]
  abel

end

abbrev spare := pr 551.5

variable [HarmonicTransfer.Return.Baseline] [StressInverse.Law]

/-- If $H$ cancels the normal column, effect the lane slicing. -/
lemma Mock.trade (m : Mock b p) (w : d.World)
    (q : Bell d ζ) (eo : ∀ z ∈ d.yard, ζ z * p.χ z = 0)
    (hv : b.Tag V spare) (vi : MovingDomain.Inside d.yard (belt d) V)
    (hh : b.Dated H spare) (hd : b.Tag (MovingDomain.dot H) spare)
    (hi : MovingDomain.Inside d.yard (belt d) H)
    (hs : ∀ z ∈ d.yard, (H z)ᵀ = -H z)
    (ht : ∀ z ∈ d.yard, transverse p (p.adjust V H) z) :
    Cancel d (amplify ζ V - (V + p.swap H)) := by
  have o := w.office
  have hw : b.Tag (p.adjust V H) (pr 552) := by
    have g := Duty.tag (b.trim m.grad)
    exact (((hv.add hd).add (g.matMul (Duty.tag hh))).sub
      ((Duty.tag hh).matMul g.transpose)).mono (by trop)
  have ha := m.horizontal o q hw (b.adjust_inside _ vi hi) ht
  have hc := m.horizontal o m.bell
    ((Duty.tag (m.swap_price hh)).mono (by trop)) (p.swap_inside hi)
    (fun z hz => by rw [transverse, (m.snap hz).swap_axis (hs z hz), map_zero])

  let K := scatter ζ H
  have hk : MovingDomain.LineExtensionBound d.journal K (1 * spare) :=
    ((q.ac.restrict b.merge).smul hh.loan).restrict b.journal
  have kr : Cancel d (-MovingDomain.recoilStress d.Y K) := by
    apply Cancel.kickback o w (hk.mono (by rw [b.k]; trop))
    · exact hi.smul _
    · intro z hz
      unfold K scatter
      rw [transpose_smul, hs z hz, smul_neg]
  have e := (m.error.restrict b.merge).restrict b.journal
  have r := Cancel.small o (((e.matMul hk).sub (hk.matMul e.transpose)).mono
    (by trop [smallTwo]))
  exact (((ha.add o hc).add o r).add o kr).congr (account hh q eo)

end

/-!
## Clearing the normal impulse

Here is the small piece of dynamics used on Q lanes.
With variables as in Proxy and all equations over a fixed label
on the active days, suppose we want to use recoil to clear the
$n$-column of a stress $V$, modulo multiples of $n$. Take $H$
skew, $k=Hn$, $h=n×k$. We want

$$ n×(V+\dot H+DH-HD^T)n = 0.$$

Since $\dot n=-Dn$, $\operatorname{tr}D=0$, $D^T=D$, the
left hand side is $n×Vn+\dot h-Dh$. So we simply evolve $h$
from zero initial data, by integrating in the $F$ frame. This gives
$h$ tangent to $n$; thus we achieve our aim with

$$ H=\frac{h×}{n·n}.$$

Here $F$ need only solve $\dot F=DF$ on horizontal columns,
because $F^{-1}h$ stays horizontal.
-/

section

open Matrix

private lemma transport_cross {A : AsymptoticMatrix3}
    (tr : A.trace = 0) (sym : Aᵀ = A) (x y : AsymptoticVector3) :
    -((A *ᵥ x) ⨯₃ y + x ⨯₃ (A *ᵥ y)) = A *ᵥ (x ⨯₃ y) := by
  rw [CrossMatrix.cross_trace, tr, sym, zero_smul, zero_sub, neg_neg]

namespace Proxy
variable (p : Proxy)

/-- The target torque to clear with a skew impulse correction. -/
def torque (V : Stress) (z : ST) := -(p.n z ⨯₃ (V z *ᵥ p.n z))

def kick (V : Stress) (z : ST) := p.inv z *ᵥ p.torque V z

variable [Params] (d : ProbeBudget) (V : Stress)

/-- Integrated torque h in the proxy frame. -/
def spin (z : ST) := p.F z *ᵥ d.bank (p.kick V) z

/-- That primitive converted to the skew impulse correction H. -/
def brake (z : ST) := p.den z • crossHat (p.spin d V z)

/-- Nonoscillatory interaction to prepay (zero normal column). -/
def swapBill (z : ST) := p.swap (p.brake d V) z

end Proxy

private lemma hat_lineExtensionBound {s : MovingDomain.Sheet ST}
    {u : Vec} {a} (h : MovingDomain.LineExtensionBound s u a) :
    MovingDomain.LineExtensionBound s (fun z => crossHat (u z)) a := by
  exact h.clm_of crossHatL fun y hy => (norm_crossHat y).trans_le hy

private lemma hat_fee {s : MovingDomain.Sheet ST} {ok : s.OK}
    {g} {u : Vec} {a} (h : MovingDomain.Duty ok g u a) :
    MovingDomain.Duty ok g (fun z => crossHat (u z)) a :=
      h.unary _ hat_lineExtensionBound HasRegularDerivAlongAt.crossHat

variable [Params] {d : ProbeBudget} {p : Proxy} {b : Base d} {V : Stress} {z : ST}

namespace Proxy

section

omit [Params]

lemma brake_skew : (p.brake d V z)ᵀ = -p.brake d V z := by
  rw [brake, transpose_smul, transpose_crossHat, smul_neg]

lemma swapBill_symm : (p.swapBill d V z)ᵀ = p.swapBill d V z :=
  p.swap_symm brake_skew

lemma no_push (s : Snapshot p z) : p.swapBill d V z *ᵥ p.n z = 0 :=
  s.swap_axis brake_skew

end

variable [HarmonicTransfer.FarApart] (p) {S : Set AsymptoticVector3}

lemma brake_inside (b : Base d) (h : MovingDomain.Inside d.yard (d.late ×ˢ S) V) :
    MovingDomain.Inside d.yard (d.late ×ˢ S) (p.brake d V) := by
  have k : MovingDomain.Inside d.yard (d.late ×ˢ S) (p.kick V) :=
    h.of_imp fun _ _ e => by simp [kick, torque, e]
  exact (b.c.bank_inside k).of_imp fun _ _ e => by simp [brake, spin, e, crossHat_zero]

lemma swapBill_inside (b : Base d) (h : MovingDomain.Inside d.yard (d.late ×ˢ S) V) :
    MovingDomain.Inside d.yard (d.late ×ˢ S) (p.swapBill d V) :=
  p.swap_inside (p.brake_inside b h)

end Proxy

lemma Base.path (b : Base d) (hz : z ∈ d.yard) {t}
    (ht : t ∈ uIcc d.act z.1) : (t, z.2) ∈ d.yard :=
  ⟨b.c.timing.days_ord.uIcc_subset b.c.timing.act_days hz.1 ht, hz.2⟩

namespace Mock

variable [HarmonicTransfer.FarApart] (m : Mock b p) {a : ℝ}
include m

lemma torque_fee (h : b.Tag V a) :
    b.Tag (p.torque V) (ink * (a * ink)) :=
  ((Duty.tag m.normal_fee).cross (h.mulVec (Duty.tag m.normal_fee))).neg

lemma kick_fee (h : b.Tag V a) :
    b.Tag (p.kick V) (ink ^ 3 * a) :=
  ((Duty.tag (b.trim m.inv)).mulVec (m.torque_fee h)).mono (by exact le_of_eq (by ring))

lemma integral_fee (h : b.Tag V a) :
    b.Tag (d.bank (p.kick V)) (ink ^ 3 * a) :=
  ((Duty.watch (m.kick_fee h)).prim b.thin b.c.timing.act_days).bridge b.thin.ok

lemma spin_fee (h : b.Tag V a) :
    b.Tag (p.spin d V) (ink ^ 4 * a) :=
  ((Duty.tag (b.trim m.frame)).mulVec (m.integral_fee h)).mono (by trop [h.nonneg])

lemma curve (h : b.Tag V a) (hz : z ∈ d.yard) :
    NearlyInternalOn (fun t => p.kick V (t, z.2)) (uIcc d.act z.1) :=
  (m.kick_fee h).loan.ni.comp (.prod .id (.const _)) (fun _ => b.path hz)

lemma last (h : b.Tag V a) (hz : z ∈ d.yard) :
    d.bank (p.kick V) z 2 = 0 := by
  refine (intervalIntegral_eval (m.curve h hz) 2).symm.trans
    (intervalIntegral_eq_zero_of_uIcc fun _ _ => ?_)
  rw [Proxy.kick, ← Snapshot.inv_last, Proxy.torque, dotProduct_neg, dot_self_cross, neg_zero]

lemma axis (h : b.Tag V a) (hz : z ∈ d.yard) :
    p.n z ⨯₃ (p.brake d V z *ᵥ p.n z) = p.spin d V z := by
  have e : p.spin d V z ⬝ᵥ p.n z = 0 := by
    rw [dotProduct_comm, Proxy.spin, (m.snap hz).last, m.last h hz]
  rw [Proxy.brake, smul_mulVec, crossHat_mulVec, (m.snap hz).rotate e]

lemma velocity (h : b.Tag V a) (hz : z ∈ d.yard) :
    HasRegularDerivAlongAt z (1, 0) (p.spin d V)
      (p.D z *ᵥ p.spin d V z + p.torque V z) := by
  have e : dirDerivWithin univ (1, 0) (d.bank (p.kick V)) z = p.kick V z :=
    b.thin.prim_tick b.c.timing.act_days hz (m.kick_fee h).loan
  have dc := (m.frame.cdAt hz (1, 0)).mulVec ((m.integral_fee h).cdAt hz _)
  have ne : p.F z *ᵥ p.kick V z = p.torque V z := by
    rw [Proxy.kick, Proxy.inv, mulVec_inv _ (m.snap hz).unit]
  rw [e, ne] at dc
  have col := (m.snap hz).column _ (m.last h hz)
  unfold MovingDomain.dot at col
  rw [col] at dc
  exact dc

lemma brake_tag (h : b.Tag V a) :
    b.Tag (p.brake d V) (ink ^ 9 * a) :=
  ((Duty.tag (b.trim m.den)).smul (hat_fee (m.spin_fee h))).mono (by trop [h.nonneg])

/-! The dot bill for the brake, including one lever derivative, is essential
for horizontal cancellation. Crucially the evolution (`velocity`) charges no
mixed derivative. The same is true of the denominator by the normal equation.
-/
lemma den_fee : b.Tag (MovingDomain.dot p.den) (ink ^ 5) := by
  have n := Duty.tag m.normal_fee
  have r := ((Duty.tag (b.trim m.grad)).mulVec n).neg
  have s := Duty.tag (b.trim m.den)
  refine ((((r.dot n).add (n.dot r)).mul (s.mul s)).neg.mono (by trop)).congr ?_
  intro z hz
  have dn : HasRegularDerivAlongAt z (1, 0) p.n (-(p.D z *ᵥ p.n z)) :=
    (m.snap hz).normal ▸ m.normal_price.cdAt hz _
  have e := ((dn.dot dn).inv (m.snap hz).square).eqn
  rw [div_eq_mul_inv, ← inv_pow, pow_two] at e
  exact e

lemma dot_tag (h : b.Tag V a) :
    b.Tag (MovingDomain.dot (p.brake d V)) (ink ^ 9 * a) := by
  have g := m.spin_fee h
  have v := ((Duty.tag (b.trim m.grad)).mulVec g).add (m.torque_fee h)
  refine (((m.den_fee.smul (hat_fee g)).add
    ((Duty.tag (b.trim m.den)).smul (hat_fee v))).mono (by trop [h.nonneg])).congr ?_
  exact fun z hz => ((m.den.cdAt hz _).smul (m.velocity h hz).crossHat).eqn

lemma brake_fee (h : b.Tag V a) :
    b.Dated (p.brake d V) (ink ^ 9 * a) :=
  stamp (m.brake_tag h) (m.dot_tag h).loan

lemma swapBill_fee (h : b.Tag V a) :
    b.Dated (p.swapBill d V) (ink ^ 11 * a) :=
  (m.swap_price (m.brake_fee h)).mono (by trop [h.nonneg])

lemma clear (h : b.Tag V a) (hz : z ∈ d.yard) :
    transverse p (p.adjust V (p.brake d V)) z := by
  have s := m.snap hz
  have dn : HasRegularDerivAlongAt z (1, 0) p.n (-(p.D z *ᵥ p.n z)) :=
    s.normal ▸ m.normal_price.cdAt hz _
  let K := p.brake d V
  have e : (fun z => p.n z ⨯₃ (K z *ᵥ p.n z)) =ᶠ[nhds z] p.spin d V :=
    (b.c.open_yard.isOpen.eventually_mem hz).mono fun _ => m.axis h
  have r := dirDerivWithin_congr_near e (1, 0)
  have dk : HasRegularDerivAlongAt z (1, 0) K (MovingDomain.dot K z) := (m.brake_tag h).cdAt hz _
  rw [(dn.cross (dk.mulVec dn)).eqn, (m.velocity h hz).eqn, ← m.axis h hz,
    ← transport_cross s.trace s.symm, Proxy.torque] at r
  unfold transverse Proxy.adjust
  rw [sub_mulVec, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, s.symm]
  simp only [K, mulVec_neg, map_neg, LinearMap.neg_apply, map_sub, map_add] at r ⊢
  linear_combination (norm := abel) r

/-- Lane delivery and its impulse refund. -/
lemma lane [HarmonicTransfer.Return.Baseline] [StressInverse.Law]
    (w : d.World) {ζ} (q : Bell d ζ)
    (eo : ∀ z ∈ d.yard, ζ z * p.χ z = 0)
    (hv : b.Tag V (pr 551)) (vi : MovingDomain.Inside d.yard (belt d) V) :
    Cancel d (amplify ζ V - (V + p.swapBill d V)) :=
  m.trade w q eo (hv.mono (by trop)) vi ((m.brake_fee hv).mono (by trop))
    ((m.dot_tag hv).mono (by trop)) (p.brake_inside b vi)
    (fun _ _ => Proxy.brake_skew) (fun _ => m.clear hv)

lemma swapBill_lineExtensionBound
    (h : MovingDomain.LineExtensionBound (narrow d).sheet (d.bank (p.kick V)) a) :
    MovingDomain.LineExtensionBound (narrow d).sheet (p.swapBill d V) (ink ^ 4 * a) := by
  have k := (b.trim m.den).loan.smul (hat_lineExtensionBound ((b.trim m.frame).loan.mulVec h))
  have g := m.wave_price.loan
  exact ((k.matMul g.transpose).sub (g.matMul k)).mono (by trop [h.nonneg])

/-- The sum of the swaps is determined by the net torque on the yard. -/
lemma swapBill_sum {ι : Type} [Fintype ι] {W : ι → Stress}
    (h : ∀ i, b.Tag (W i) a)
    (ht : EqOn (p.torque V) (p.torque (∑ i, W i)) d.yard)
    (hz : z ∈ d.yard) :
    p.swapBill d V z = ∑ i, p.swapBill d (W i) z := by
  have e : p.spin d V z = ∑ i, p.spin d (W i) z := by
    unfold Proxy.spin ProbeBudget.bank
    rw [← mulVec_sum, ← intervalIntegral_sum (fun i _ => m.curve (h i) hz)]
    refine congrArg _ (intervalIntegral_congr (fun t ht' => ?_))
    dsimp only [Proxy.kick]
    rw [ht (b.path hz ht'), ← mulVec_sum]
    simp only [Proxy.torque, Finset.sum_apply, sum_mulVec, map_sum, Finset.sum_neg_distrib]
  have f : crossHat (p.spin d V z) = ∑ i, crossHat (p.spin d (W i) z) := by
    rw [e]; exact map_sum crossHatLinear ..
  simp only [Proxy.swapBill, Proxy.swap, Proxy.brake, f, Finset.smul_sum,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

end Mock
end

end PressureFeedback.ApertureScript.Slice

end

end OAI.MathematicalPhysics.NavierStokes
