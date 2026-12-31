module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEH
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinPolyMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTangent
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Approximate intertwining identities

Proofs for BoundsAPI.

First: ordinary fields. The identities behind the approximate
intertwining statements are the gauge and Bianchi identities
for the vacuum equation. We put the errors entirely in terms of
Einstein, stress, and tension/gauge residuals
(including divergence and Lie derivative terms).
In the divergence identity we use that div on stress-type fields
agrees in derivative terms with linC on acceleration-type fields
up to a nonzero factor.

Second: estimates. The target results are `Near.gauge` and
`Near.constraint`; the latter must accommodate derivative loss if
only pointwise control of linF is given, but its linC is needed.
Sizes: a for equation/constraint residuals, b for variations, c
for linearized constraint, d for pointwise reduced equation variation.
The common estimate is `Near.error`, of size a*b+c, on the difference
between linF and accelerated linearized Einstein.
* For a gauge variation there really is just this error and the
  Lie derivative of Einstein (see `At.gauge`).
* For constraint, invoke `At.c_div` on the same decomposition;
  derivatives hitting linearized Einstein enter as a divergence
  that's small by linearized Bianchi (see `At.bianchi`).
  Zeroth order terms on linearized Einstein are controlled via
  the pointwise linF assumption.

Since scale may vary, we use formulas cleared of all bare exponentials.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.Intertwine

set_option autoImplicit false

open scoped Dominance PolyRel.Tactic

open Filter Topology
open scoped Accelerate FastAdditive

/-! ## Identities -/

section
variable {s : Frozen} {g h : TenF} {x : X 4} {ell : ScalF}

local notation "U" => (invTen (g x))
local notation "N" => (normalizer (g x))

structure At (s : Frozen) (g : TenF) (ell : ScalF) (x : X 4) : Prop where
  metric : CAt 3 g x
  aux : CAt 2 s.a x
  temp : Temporal (tensor g x)
  scale : CAt 3 ell x
  z : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell
  lam : s.lam =ᶠ[𝓝 x] 0
  f : s.f =ᶠ[𝓝 x] 0

namespace At
open scoped Tensor
variable (r : At s g ell x)
include r

lemma ev : ∀ᶠ y in 𝓝 x, At s g ell y := by
  filter_upwards [r.metric.ev (by simp), r.aux.ev (by simp),
    r.metric.continuousAt.eventually (temporal_eventually r.temp),
    r.scale.ev (by simp), r.z.eventually_nhds, r.lam.eventually_nhds, r.f.eventually_nhds] with y
  exact At.mk

lemma det : (tensor g x).det ≠ 0 := r.temp.lorentz.det
lemma u : Raw.IsInv (g x) U := invTen_isInv r.det
lemma metric₂ : CAt 2 g x := r.metric.lower (by decide)
lemma aux₁ : CAt 1 s.a x := r.aux.lower (by decide)
lemma scale₂ : CAt 2 ell x := r.scale.lower (by decide)

lemma stress : s.stress g x = unaccel (g x) (s.F g x) := by
  rw [F_eq_accel s r.temp]
  exact (Raw.stressToF_left r.u (mul_normalizer r.temp) _).symm

lemma ein : einPhys ell g x = s.stress g x - s.B g (s.C g) x := by
  rw [stress_eq r.metric₂ r.det r.aux₁, ein_eq r.aux₁ r.scale₂ r.z,
    r.lam.self_of_nhds, r.f.self_of_nhds]
  simp

omit r in
def base (s : Frozen) (g : TenF) (x : X 4) (w : Ten ℝ) :=
  accel (g x) (Raw.deltaB (g x) (invTen (g x)) (s.a x) w 0
    (s.C g x) (grad4 (s.C g) x)) +
  Raw.dStressToF (g x) (invTen (g x)) (normalizer (g x)) w (s.stress g x)

omit r in
lemma base_linear : IsLinearMap ℝ (base s g x) := by
  unfold base accel
  polylinear

/-- Linearized acceleration, minus converted linearized Einstein. -/
def error (s : Frozen) (g h : TenF) (x : X 4) :=
  base s g x (h x) + accel (g x) (s.B g (s.linC g h) x)

lemma lin (hh : CAt 2 h x) :
    s.linF g h x = accel (g x) (linEinPhys ell g h x) + error s g h x := by
  have H : s.linF g h x = accel (g x) (s.linStress g h x) +
      Raw.dStressToF (g x) U N (h x) (s.stress g x) :=
    Inp.linF_eq (j := s.input g x) r.u N ((0 : Frozen).input h x)
  rw [H, linStress, varStress_eq (ds := 0) r.metric₂ r.det r.aux₁ hh contDiffAt_const,
    ← linEin_eq r.aux₁ r.scale₂ r.z,
    show (0 : Frozen).lam x = 0 from rfl, show (0 : Frozen).f x = 0 from rfl,
    show s.lam x = 0 from r.lam.self_of_nhds, zero_smul, zero_smul, add_zero, add_zero, sub_zero]
  unfold error base linC linEin
  rw [show (0 : Frozen).a x = 0 from rfl, (accel_linear _).map_add, (accel_linear _).map_add]
  abel

local notation "EE" => (einPhys ell g)

lemma gauge {v : VecF} (hv : CAt 3 v x) :
    linEinPhys ell g (s.J g v) x = Raw.J (EE x) (grad4 EE x) 0 (v x) (grad4 v x) := by
  have e : s.J g v =ᶠ[𝓝 x] JPhys ell g v := r.z.mono fun _ hz => J_eq hz
  apply unpack_injective
  have eq : linEinPhys ell g (s.J g v) x = linEinPhys ell g (JPhys ell g v) x := by
    simp only [linEinPhys, linEin, varEin, input_congr_at (s := 0) e rfl]
  rw [eq, linEinPhys_J r.metric r.det r.scale hv]
  delta lie
  simp only [pd_tensor]
  ein_tensor [tensor, Raw.J, grad4, Raw.physD, Raw.mv]

local notation "M" => (tensor (physical ell g))
local notation "H" => (tensor (physical ell h))
local notation "ρ" => (Real.exp (2 * ell x))
local notation "Z" => (Raw.z (s.a x))
local notation "P" => (Raw.physD (g x) (grad4 g x) Z)
local notation "Dh" => (Raw.physD (h x) (grad4 h x) Z)

lemma bianchi (hh : CAt 3 h x) :
    s.div g (linEinPhys ell g h) x =
      Raw.div (Raw.raiseBoth U (h x)) (Raw.gamma U P) (EE x) (grad4 EE x) -
      Raw.div U (Raw.deltaGamma U P (h x) Dh) (EE x) 0 := by
  have hz : grad4 ell x = Z := r.z.self_of_nhds.symm
  have g1 := r.metric.lower (l := 1) (by decide)
  have e1 := r.scale.lower (l := 1) (by decide)
  have d (k : TenF) (hk : CAt 1 k x) (i : Fin 4) : pd i (tensor (physical ell k)) x =
      ρ • unpack (Raw.physD (k x) (grad4 k x) Z i) := by
    rw [pd_tensor]
    change unpack (grad4 (physical ell k) x i) = _
    rw [grad4_physical hk e1, hz]
    rfl
  have cancel : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ (Real.exp_ne_zero _)
  have du : (M x).dInv (H x) =
      -(ρ⁻¹ • unpack (Raw.raiseBoth U (h x))) := by
    rw [Mat.dInv, physical_inv]
    ein_tensor [tensor, physical, Mat.mm, Raw.raiseBoth_pair] with [cancel]
  have dc (i) : dChrist M H x i = unpack (Raw.deltaGamma U P (h x) Dh i) := by
    delta dChrist
    simp only [du, d g g1, d h (hh.lower (by decide)), physical_inv]
    ein_tensor [Raw.deltaGamma, Raw.gamma_pair] with [cancel]

  rw [div_eq r.z.self_of_nhds, div_linEinPhys_off r.metric r.det r.scale hh]
  delta dDiv2 nabla2
  simp only [du, dc, ← unpack_gammaPhys g1 r.det e1, hz, physical_inv, pd_tensor]
  ein_tensor [tensor, Raw.div, grad4] with [cancel]

lemma pd_accel {w : TenF} (hw : CAt 1 w x) :
    DifferentiableAt ℝ (fun y => accel (g y) (w y)) x ∧
    ∀ i, pd i (fun y => accel (g y) (w y)) x =
      accel (g x) (pd i w x) + Raw.dStressToF (g x) U N (pd i g x) (w x) := by
  have hu : unpack U 0 0 ≠ 0 := by rw [invTen_unpack]; exact r.temp.inv_zero_neg.ne
  refine ⟨((accel_cAt r.det hu (w x)).diff le_top).comp (f := fun y => (g y, w y)) x
    ((r.metric.diff (by decide)).prodMk (hw.diff le_rfl)), fun i => ?_⟩
  have tg : TangentAt Set.univ x _ g (g x) (pd i g x) :=
    TangentAt.of_fderiv (r.metric.diff (by decide)) rfl
  have tw : TangentAt Set.univ x _ w (w x) (pd i w x) := TangentAt.of_fderiv (hw.diff le_rfl) rfl
  have h1 := tg.poly
  have h2 := tw.poly
  have h3 := ((TangentAt.of_fderiv ((invTen_cAt r.det).diff le_top)
    (fderiv_invTen r.det _)).comp tg).poly
  have h4 := ((TangentAt.of_fderiv ((normalizer_cAt r.det hu).diff le_top)
    (fderiv_normalizer r.det hu _)).comp tg).rel
  rw [sq] at h4
  unfold accel
  refine (TangentAt.of_poly (Raw.stressToF (withVar (g x) (pd i g x)) (withU U (pd i g x))
    (withR U N (pd i g x)) (withVar (w x) (pd i w x))) ?_).fderiv_eq.trans ?_
  · polyrel0
    · exact h3 _
    · exact h4
  · exact Raw.var_stressToF ..

omit r in
lemma c_freeze (s : Frozen) (g k : TenF) (x : X 4) :
    s.linC g k x = s.linC g (fun _ => k x) x + Raw.lorenz (invTen (g x)) (grad4 k x) := by
  unfold linC varC
  conv_lhs => rw [Inp.linC_decomp]
  conv_rhs => rw [Inp.linC_decomp]
  have zero : Raw.lorenz (s.input g x).u ((0 : Frozen).input (fun _ => k x) x).p = 0 := by
    change Raw.lorenz _ (grad4 (fun _ => k x) x) = 0
    ein_tensor [Raw.lorenz, grad4, pd_const]
  rw [zero, zero_add, add_comm]
  rfl

/-- For converted stress plus error. Derivative of w occurs
on the RHS explicitly as divergence. -/
lemma c_div {k w t : TenF} (hw : CAt 1 w x) (ht : CAt 1 t x)
    (hk : k =ᶠ[𝓝 x] fun y => accel (g y) (w y) + t y) :
    s.linC g k x =
      s.linC g (fun _ => k x) x +
      (-2 * N) • (s.div g w x - Raw.div U (Raw.gamma U P) (w x) 0) +
      Raw.lorenz U (fun i => Raw.dStressToF (g x) U N (grad4 g x i) (w x) + grad4 t x i) := by
  have da := r.pd_accel hw
  have dk (i : Fin 4) := ((pd_congr i hk).trans (pd_add i da.1 ht.diff1))
  simp only [da.2] at dk
  have div : s.div g w x = Raw.div U (Raw.gamma U P) (w x) (grad4 w x) := rfl
  rw [div, c_freeze s g k]
  ein_tensor [Raw.lorenz, grad4, dk, accel, Raw.stressToF, Raw.rev, Raw.tr, Raw.div] with [r.u]

end At
end

/-! ## Estimates -/

variable {G : Gauge} {x : ℋ (X 4)} {k : ℕ∞} {a b c d : ℋ ℝ}

/-- To estimate f(x,p(x)), linear in p, test on a fixed basis.
Handles the two sizes separately for single-weight `polyest`. -/
lemma sym_linear {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℋ (X 4 → E → F)) (lin : ∀ [Cur] y, IsLinearMap ℝ (f y))
    (hf : ∀ z, G.Sym k (fun y => f y z) x 1 a)
    {p : ℋ (X 4 → E)} (hp : G.Sym k p x 1 b) :
    G.Sym k (fun y => f y (p y)) x 1 (a*b) := by
  let d := Module.finBasis ℝ E
  have h := Gauge.Sym.sum Finset.univ
    (f := fun i y => d.coord i (p y) • f y (d i))
    (fun i _ => (hp.clm (d.coord i).toContinuousLinearMap).smul (hf _))
  refine (h.mono (by dominance)).congr (Ev.all (Eventually.of_forall fun y => ?_))
  let L := (lin y).mk' _
  change L (p y) = ∑ i, d.coord i (p y) • L (d i)
  simp_rw [← map_smul, ← map_sum]
  exact congrArg L (d.sum_repr _).symm

/-- Approximate background. Errors are of size a. -/
structure Near (G : Gauge) (s : ℋ Frozen) (g : ℋ TenF) (ell : ℋ ScalF)
    (x : ℋ (X 4)) (a : ℋ ℝ) : Prop where
  metric : G.Sym 3 g x 1 1
  aux : G.Sym 2 s.a x 1 1
  temp : G.Adm (tensor g x)
  reg : Ev (At s g ell x)
  tension : G.Sym 2 (s.C g) x 1 a
  equation : G.Sym 1 (s.F g) x 1 a

lemma Near.packaged {s : ℋ Frozen} {g : ℋ TenF} {ell : ℋ ScalF}
    (hg : G.Sym 3 g x 1 1) (ha : G.Sym 2 s.a x 1 1)
    (ht : Ev (Temporal (tensor g x))) (hs : G.Dom (temporalSize (tensor g x)) 1)
    (he : Ev (CAt 3 ell x)) (hz : Ev (Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell))
    (hl : Ev (s.lam =ᶠ[𝓝 x] 0)) (hf : Ev (s.f =ᶠ[𝓝 x] 0))
    (hC : G.Sym 2 (s.C g) x 1 a) (hF : G.Sym 1 (s.F g) x 1 a) :
    Near G s g ell x a := by
  refine ⟨hg, ha, ⟨ht, hs⟩, ?_, hC, hF⟩
  evt [hg.uc 3 le_rfl, ha.uc 2 le_rfl, ht, he, hz, hl, hf] with g a t e z l f
  exact ⟨g, a, t, e, z, l, f⟩

namespace Near
open scoped PolyEst
variable {s : ℋ Frozen} {g : ℋ TenF} {ell : ℋ ScalF}
    (r : Near G s g ell x a)
include r

lemma u : G.Sym 3 (fun y => invTen (g y)) x 1 1 := inv_sym r.metric r.temp

lemma norm : G.Sym 3 (fun y => normalizer (g y)) x 1 1 := normalizer_sym r.metric r.temp

lemma gain {w : ℋ VecF} (hw : G.Sym (k+1) w x 1 c) (hk : k ≤ 2) :
    G.Sym k (s.B g w) x 1 c := by
  have hk' : k ≤ 3 := le_trans hk (by decide)
  have hw' := hw.lower (l := k) le_self_add
  unfold B
  polyest [r.metric.lower hk', r.u.lower hk', r.aux.lower hk, hw', sym_grad hw]

lemma norm_gain {w : ℋ TenF} (hw : G.Sym k w x 1 c) (hk : k ≤ 3) :
    G.Sym k (fun y => accel (g y) (w y)) x 1 c := by
  unfold accel
  polyest [r.metric.lower hk, r.u.lower hk, r.norm.lower hk, hw]

lemma stress : G.Sym 1 (s.stress g) x 1 a := by
  have hk : (1 : ℕ∞) ≤ 3 := by decide
  have h : G.Sym 1 (fun y => unaccel (g y) (s.F g y)) x 1 a := by
    unfold unaccel
    polyest [r.metric.lower hk, r.u.lower hk, r.equation]
  exact h.congr (r.reg.mono fun t => t.ev.mono fun _ q => q.stress)

lemma ein : G.Sym 1 (einPhys ell g) x 1 a :=
  (r.stress.sub (r.gain (k := 1) r.tension (by decide))).congr
    (r.reg.mono fun t => t.ev.mono fun _ q => q.ein)

lemma error {h : ℋ TenF} (hh : G.Sym k h x 1 b)
    (hc : G.Sym (k+1) (s.linC g h) x 1 c)
    (hk : k ≤ 1) :
    G.Sym k (At.error s g h) x 1 (|a*b| + |c|) := by
  have k2 : k ≤ 2 := le_trans hk (by decide)
  have k3 : k ≤ 3 := le_trans hk (by decide)
  have hb : G.Sym k (fun y => At.base s g y (h y)) x 1 (a*b) := by
    refine sym_linear (At.base s g) (fun _ => At.base_linear) (fun z => ?_) hh
    unfold At.base accel
    polyest [r.metric.lower k3, r.u.lower k3, r.norm.lower k3, r.aux.lower k2,
      r.tension.lower k2, (sym_grad (k := 1) r.tension).lower hk, r.stress.lower hk]
  exact (hb.mono (by dominance)).add ((r.norm_gain (r.gain hc k2) k3).mono (by dominance))

/-- Einstein error and its gradient. -/
lemma einJet : G.Sym 0 (fun y => (einPhys ell g y, grad4 (einPhys ell g) y)) x 1 a :=
  (r.ein.lower (by decide)).prodMk (sym_grad r.ein)

lemma gauge {v : ℋ VecF} (hv : G.Sym 3 v x 1 b)
    (hc : G.Sym 1 (s.linC g (s.J g v)) x 1 c) :
    G.Dom (s.linF g (s.J g v) x) (|a*b| + |c|) := by
  have vv : Ev (CAt 3 v x) := hv.uc 3 le_rfl
  have j : G.Sym 2 (s.J g v) x 1 b := by
    have k2 : (2 : ℕ∞) ≤ 3 := by decide
    unfold J
    polyest [r.metric.lower k2, sym_grad (k := 2) r.metric, r.aux, hv.lower k2, sym_grad (k := 2) hv]
  have jj : Ev (CAt 2 (s.J g v) x) := j.uc 2 le_rfl
  have h := r.error (j.lower (l := 0) (by decide)) hc (by decide)
  have e := sym_linear (a := b)
    (fun y (w : Ten ℝ × Four (Ten ℝ)) => Raw.J w.1 w.2 0 (v y) (grad4 v y))
    (by intros; polylinear)
    (fun w => by
      polyest [hv.lower (l := 0) (by decide),
        (sym_grad (k := 2) hv).lower (l := 0) (by decide)])
    r.einJet
  refine (((r.norm_gain e (by decide)).mono (by dominance)).add h).val.congr ?_
  evt [r.reg, jj, vv] with ht hj hv
  dsimp only
  rw [ht.lin hj, ht.gauge hv]

lemma bianchi {h : ℋ TenF} (hh : G.Sym 3 h x 1 b) :
    G.Dom (s.div g (linEinPhys ell g h) x) (a*b) := by
  have z3 : (0 : ℕ∞) ≤ 3 := by decide
  have z2 : (0 : ℕ∞) ≤ 2 := by decide
  have e := sym_linear (a := b) (fun y (w : Ten ℝ × Four (Ten ℝ)) =>
    let u := invTen (g y)
    let z := Raw.z (s.a y)
    let p := Raw.physD (g y) (grad4 g y) z
    Raw.div (Raw.raiseBoth u (h y)) (Raw.gamma u p) w.1 w.2 -
      Raw.div u (Raw.deltaGamma u p (h y) (Raw.physD (h y) (grad4 h y) z)) w.1 0)
    (by intros; polylinear) (fun w => by
      dsimp only
      polyest [r.metric.lower z3, r.u.lower z3, r.aux.lower z2, hh.lower z3,
        (sym_grad (k := 2) r.metric).lower z2, (sym_grad (k := 2) hh).lower z2]) r.einJet
  have h3 : Ev (CAt 3 h x) := hh.uc 3 le_rfl
  refine (e.val.trans (by dominance)).congr ?_
  evt [r.reg, h3] with ht hh
  exact (ht.bianchi hh).symm

local notation "U" => (invTen (g x))
local notation "N" => (normalizer (g x))
local notation "P" => (Raw.physD (g x) (grad4 g x) (Raw.z (s.a x)))

lemma c_div {k w t : ℋ TenF} (hw : Ev (CAt 1 w x))
    (ht : G.Sym 1 t x 1 d)
    (he : Ev (k =ᶠ[𝓝 x] fun y => accel (g y) (w y) + t y))
    (hdiv : G.Dom (s.div g w x) d) (hk : G.Dom (k x) d) :
    G.Dom (s.linC g k x) d := by
  have ec : G.Dom (s.linC g (fun _ => k x) x) d :=
    varC_dom (s := @s) (s' := 0) (r.metric.lower (by decide)) r.temp r.aux.val .zero (.const hk)
  have h : G.Dom (unaccel (g x) (k x - t x)) d := by
    unfold unaccel
    polyest [r.metric.val, r.u.val, hk, ht.val]
  have w0 : G.Dom (w x) d := by
    refine h.congr ?_
    evt [r.temp.temporal, he] with ht he
    rw [he.self_of_nhds, add_sub_cancel_right, unaccel_accel ht]
  have e : G.Dom (s.linC g (fun _ => k x) x +
      (-2 * N) • (s.div g w x - Raw.div U (Raw.gamma U P) (w x) 0) +
      Raw.lorenz U (fun i => Raw.dStressToF (g x) U N (grad4 g x i) (w x) + grad4 t x i)) d := by
    polyest [r.metric.val, r.u.val, (sym_grad (k := 2) r.metric).val, r.aux.val,
      r.norm.val, w0, hdiv, ec, (sym_grad (k := 0) ht).val]
  refine e.congr ?_
  evt [r.reg, hw, ht.uc 1 le_rfl, he] with r hw ht he
  exact (r.c_div hw ht he).symm

lemma constraint {h : ℋ TenF} (hh : G.Sym 3 h x 1 b)
    (hc : G.Sym 2 (s.linC g h) x 1 c) (hd : G.Dom (s.linF g h x) d) :
    G.Dom (s.linC g (s.linF g h) x) (|a*b| + |c| + |d|) := by
  have h3 : Ev (CAt 3 h x) := hh.uc 3 le_rfl
  refine r.c_div (w := linEinPhys ell g h) ?_
    ((r.error (hh.lower (l := 1) (by decide)) hc le_rfl).mono (by dominance)) ?_
    ((r.bianchi hh).trans (by dominance)) (hd.trans (by dominance))
  · evt [r.reg, h3] with ht hh
    exact linEinPhys_cAt (k := 1) ht.metric ht.det ht.scale hh
  · evt [r.reg, h3] with ht hh
    filter_upwards [ht.ev, hh.ev (by simp)] with y ht hh
    exact ht.lin (hh.lower (by decide))

end Near

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.Intertwine
