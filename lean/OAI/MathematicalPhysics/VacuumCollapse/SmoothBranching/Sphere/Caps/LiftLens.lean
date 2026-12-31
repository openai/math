module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.LiftBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.PulseProps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Off-axis lift

Show that a double-null solution in the sense of `DN.Good` describes an
effective solution around any off-axis point, up through Scri. This
uses the spherical panel realization result (`DisplayAPI`). The radial
solution gives product coordinates locally (in some cases with orientation
flipped); we build and compute the metric and gas in this panel. The
area-radius boundary condition makes the smooth conformal gauge from
`Lift.Base` compatible.

For use also in identifying the cap with the cylinder, we have `Lens.Chart`
which records the panel presentation and its interpretation in terms of
radial labels and angle. `Lens.Chart.view` and `Lens.Chart.arc` identify
the metric and gas here.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set DeckStat Bichar Cartan
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise

sb_fix_matrix

variable {x : V 4} {n k : ℕ} {b : Bool}

namespace Lens
open SmoothBranching.Extensions
open scoped RealArith

/-! ## Orientation and labels

`b = true` means we flip the double-null coordinates. -/

def switch : Bool → ℝ × ℝ → ℝ × ℝ
  | false => id
  | true => flip

def sign : Bool → ℝ
  | false => -1
  | true => 1

def labels (b : Bool) := switch b ∘ uv

lemma switch_switch (b z) : switch b (switch b z) = z := by
  cases b; exact rfl; exact flip_flip z

lemma switch_labels (b x) : switch b (labels b x) = uv x :=
  switch_switch _ _

lemma cd_switch {k} (b) : ContDiff ℝ k (switch b) := by
  cases b
  · exact contDiff_id
  · exact cd_flip

lemma cd_labels {k} (b) (hx : sp x ≠ 0) : ContDiffAt ℝ k (labels b) x :=
  (cd_switch b).contDiffAt.comp x (cd_uv hx)

lemma d_labels (hx : sp x ≠ 0) (b v) :
    fderiv ℝ (labels b) x v = switch b (uCov x ⬝ᵥ v,vCov x ⬝ᵥ v) := by
  cases b
  · exact d_uv hx v
  · have d := (cd_uv hx).differentiableAt_one.hasFDerivAt
    rw [← d_uv hx]
    refine (DFunLike.congr_fun (d.snd.neg.prodMk d.fst.neg).fderiv v).trans ?_
    rfl

lemma bil (b : Bool) {G h a} (f : Form G x h a) (v w) :
    let D := fderiv ℝ (labels b) x
    SmoothBranching.bil G v w = a * (-h * ((D v).1 * (D w).2 + (D v).2 * (D w).1) +
      (fderiv ℝ angle x v ⬝ᵥ fderiv ℝ angle x w)) := by
  dsimp only
  rw [f.bil_eq, d_labels f.ne, d_labels f.ne]
  cases b
  · rfl
  · simp [switch,flip, add_comm]

lemma time (hx : sp x ≠ 0) (b v) :
    let D := fderiv ℝ (labels b) x v
    D.1 + D.2 = -sign b * (2 * v 0) := by
  dsimp only
  rw [d_labels hx,u_dot,v_dot]
  cases b <;> simp [switch,flip,sign] <;> rarith

/-! ## Polar panel -/

def polar (z : ℝ × ℝ) (θ : V 3) := tx ((z.1 + z.2)/2) (((z.2 - z.1)/2) • θ)

lemma recover (x : V 4) : polar (uv x) (angle x) = x := by
  rw [polar,time_mid,time_diff,amp,tx_sp]

lemma polar_ok {z : ℝ × ℝ} {θ : V 3} (lt : z.1 < z.2) (h : rad θ = 1) :
    sp (polar z θ) ≠ 0 ∧ uv (polar z θ) = z ∧ angle (polar z θ) = θ := by
  have p : 0 < (z.2-z.1)/2 := by rarith [lt]
  have r : rad (sp (polar z θ)) = (z.2-z.1)/2 := by
    rw [polar,sp_tx,rad_smul,abs_of_pos p,h,mul_one]
  refine ⟨rad_pos_iff.mp (r.symm ▸ p), ?_, ?_⟩
  · rw [uv,r,polar,tx_zero]
    exact Prod.ext (by dsimp; rarith) (by dsimp; rarith)
  · rw [angle,dir,r,polar,sp_tx,inv_smul_smul₀ p.ne']

def loc (W : Lens) (b : Bool) (x : V 4) := W.coords (labels b x)

lemma cd_loc {W : Lens} (hx : sp x ≠ 0) (h : W.Good n (labels b x)) :
    ContDiffAt ℝ n (W.loc b) x :=
  h.cd.comp x (cd_labels b hx)

/-- Polar panel presenting (lens coordinates, angle). -/
structure Chart (W : Lens) (b : Bool) (n : ℕ) (P : Panel) (t : ℝ × ℝ) : Prop where
  order : n ≠ 0
  presents : ∀ᶠ t' in 𝓝 t, ∀ g,
    ContDiffAt ℝ n (Function.uncurry P.point) (t',SO.ang g) ∧
      sp (P.atFrame t' g) ≠ 0 ∧ W.Good n (labels b (P.atFrame t' g)) ∧
      W.loc b (P.atFrame t' g) = t' ∧ angle (P.atFrame t' g) = SO.ang g

variable {W : Lens} {P : Panel} {t : ℝ × ℝ}

lemma chart (hx : sp x ≠ 0) (hn : n ≠ 0)
    (hw : ∀ᶠ z in 𝓝 (labels b x), W.Good n z) :
    ∃ P g, W.Chart b n P (W.loc b x) ∧ P.atFrame (W.loc b x) g = x := by
  obtain ⟨J,cd,l,r⟩ := hw.self_of_nhds.inverse hn
  have base : J (W.loc b x) = labels b x := l.self_of_nhds
  obtain ⟨g,eq⟩ := SO.exists_ang (radius_angle hx)
  refine ⟨⟨fun t => polar (switch b (J t))⟩, g, ⟨hn,?_⟩,?_⟩
  · have cj : Tendsto J (𝓝 (W.loc b x)) (𝓝 (labels b x)) := by
      rw [← base]; exact cd.continuousAt
    have e : Tendsto (switch b ∘ J) (𝓝 (W.loc b x)) (𝓝 (uv x)) := by
      simpa only [switch_labels] using ((cd_switch b (k := 1)).continuous.tendsto _).comp cj
    filter_upwards [cd.eventually (by simp), r, cj.eventually hw,
      e.eventually (isOpen_lt continuous_fst continuous_snd |>.mem_nhds (times_lt hx))]
      with t cd rt w lt
    intro u
    change (switch b (J t)).1 < (switch b (J t)).2 at lt
    dsimp only [Panel.atFrame,loc]
    obtain ⟨a,y,h⟩ := polar_ok lt (SO.rad_ang u)
    rw [labels, Function.comp_apply,y,switch_switch]
    have d := (((cd_switch b).contDiffAt.comp t cd).comp (t,SO.ang u) contDiffAt_fst)
    exact ⟨((d.fst.add d.snd).div_const _).tx
      (((d.snd.sub d.fst).div_const _).smul contDiffAt_snd),a,w,rt,h⟩
  · dsimp only [Panel.atFrame]
    rw [base,switch_labels,eq,recover]

namespace Chart

variable (h : W.Chart b n P t)
include h

lemma nn : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast h.order

lemma eventually : ∀ᶠ r in 𝓝 t, W.Chart b n P r :=
  (eventually_eventually_nhds.mpr h.presents).mono fun _ e => ⟨h.order,e⟩

variable (g : SO)

local notation "X" => P.atFrame t g
local notation "z" => labels b X
local notation "A" => P.frame t g

lemma cd : ContDiffAt ℝ n (Function.uncurry P.point) (t,SO.ang g) :=
  (h.presents.self_of_nhds g).1

lemma ne : sp X ≠ 0 := (h.presents.self_of_nhds g).2.1

lemma good : W.Good n z := (h.presents.self_of_nhds g).2.2.1

lemma at_loc : W.coords z = t := (h.presents.self_of_nhds g).2.2.2.1

lemma at_angle : angle X = SO.ang g := (h.presents.self_of_nhds g).2.2.2.2

lemma pulse : SmoothPulse W.p n W.mass t := by
  rw [← h.at_loc 1]
  exact (h.good 1).smooth

/-! ### The chart frame -/

lemma diff : DifferentiableAt ℝ (P.map g) (center4 t) :=
  (Panel.contDiffAt_map_center (h.cd g)).differentiableAt h.nn

omit h in
lemma head : Tendsto head2 (𝓝 (center4 t)) (𝓝 t) :=
  (contDiff_head2 (k := 1)).continuous.continuousAt

local notation "D" => fderiv ℝ (labels b) X

lemma frame (s y w) :
    fderiv ℝ W.coords z (D (A *ᵥ pack4 s y w)) = (s,y) := by
  have eq : W.coords ∘ ((labels b) ∘ P.map g) =ᶠ[𝓝 (center4 t)] head2 := by
    filter_upwards [head.eventually h.eventually] with a k
    exact k.at_loc _
  have m := h.diff g
  have l : DifferentiableAt ℝ (labels b) (P.map g (center4 t)) := by
    rw [Panel.map_center4]
    exact (cd_labels b (h.ne g)).differentiableAt_one
  have c : DifferentiableAt ℝ W.coords ((labels b ∘ P.map g) (center4 t)) := by
    rw [Function.comp_apply, P.map_center4]
    exact (h.good g).cd.differentiableAt h.nn
  have e := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ c (l.comp _ m), fderiv_comp _ l m, Function.comp_apply, P.map_center4,
    show head2 = head2L from rfl, ContinuousLinearMap.fderiv] at e
  rw [Panel.frame, jacmat_mulVec]
  exact DFunLike.congr_fun e _

lemma angular (s y w) :
    fderiv ℝ angle X (A *ᵥ pack4 s y w) = (SO.up g) *ᵥ w := by
  have eq : angle ∘ P.map g =ᶠ[𝓝 (center4 t)] (SO.param g ∘ tail2L) := by
    filter_upwards [head.eventually h.eventually] with a k
    exact k.at_angle _
  have m : DifferentiableAt ℝ angle (P.map g (center4 t)) := by
    rw [Panel.map_center4]
    exact (cd_angle (h.ne g)).differentiableAt_one
  have e := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) (pack4 s y w)
  rw [fderiv_comp _ m (h.diff g), P.map_center4,
    fderiv_comp _ ((SO.contDiff_param g).contDiffAt.differentiableAt_one)
      tail2L.differentiableAt, tail2L.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, SO.fderiv_param,
    show tail2L (pack4 s y w) = w from tail2_pack4 s y w,
    show tail2L (center4 t) = 0 from tail2_center4 t, SO.c_zero, SO.r_zero,
    one_smul, mul_one] at e
  rw [Panel.frame, jacmat_mulVec]
  exact e

local notation "Y" => du W.y z
local notation "S" => deriv W.s z.2
local notation "q" => W.p.q t

lemma components (s y w) :
    let d := D (A *ᵥ pack4 s y w)
    d.2 * S = s ∧ d.1 * Y + d.2 * (q * S) = y := by
  let d := D (A *ᵥ pack4 s y w)
  have e : fderiv ℝ W.coords z (d.1,d.2) = (s,y) := h.frame g s y w
  rwa [(h.good g).jac h.order,h.at_loc g, Prod.mk.injEq] at e

lemma orient : 0 < sign b * A 0 1 := by
  let v := pack4 0 1 (0 : V 2)
  let d := D (A *ᵥ v)
  obtain ⟨r,u⟩ : d.2 * S = 0 ∧ d.1 * Y + d.2 * (q*S) = 1 := h.components g 0 1 0
  have e := (mul_eq_zero.mp r).resolve_right (h.good g).neg.ne
  rw [e,zero_mul,add_zero] at u
  have p : d.1 < 0 :=
    neg_of_mul_pos_left (u.symm ▸ zero_lt_one) (h.good g).du_neg.le
  have a : d.1 + d.2 = -sign b * (2 * (A *ᵥ v) 0) := time (h.ne g) b _
  have col : (A *ᵥ v) 0 = A 0 1 := by
    rw [show v = Pi.single 1 1 from (single_pack4_one 1).symm, Matrix.mulVec_single_one]; rfl
  rw [col] at a
  rarith [p,e,a]

omit h in
private lemma algebra (a b c s y s' y' : ℝ) (d d' : ℝ × ℝ)
    (e : d.2*a=s ∧ d.1*b + d.2*(c*a)=y)
    (e' : d'.2*a=s' ∧ d'.1*b + d'.2*(c*a)=y') :
    -(a*b) * (d.1*d'.2 + d.2*d'.1) = 2*c*s*s' - s*y' - y*s' := by
  rw [← e.1,← e.2,← e'.1,← e'.2]; rarith

lemma view {G a} (f : Form G X (W.dn.h z) a) : View G A q a (sign b) where
  pos := f.scale
  sliced := f.sliced
  orient := h.orient g
  sign := by cases b <;> simp [sign]
  eqn := by
    refine bil_ext (pack4_cases fun s y w => pack4_cases fun s' y' w' => ?_)
    rw [bil_pull,bil b f, h.angular, h.angular, SO.dot_up,smul_bil,bil_baseMat,
      show W.dn.h z = S * Y from rfl,
      algebra S Y q s y s' y' _ _ (h.components g s y w) (h.components g s' y' w')]

lemma regular : P.RegularAt n t g :=
  ⟨h.cd g, (h.view g (G := (1:ℝ) • block X _) ⟨h.ne g,(h.good g).pos,zero_lt_one,rfl⟩).det⟩

lemma radial_U (hb : b = false) : A *ᵥ pack4 0 Y 0 = U X := by
  obtain ⟨r,s,u⟩ := Caps.radial_U (h.ne g)
  refine polar_ext (h.ne g) ?_ (by rw [h.angular, Matrix.mulVec_zero,u])
  rw [d_uv (h.ne g) (U X),r,s]
  subst b
  refine (h.good g).injective h.order ((h.frame g _ _ _).trans ?_)
  rw [(h.good g).jac h.order,zero_mul,one_mul,zero_mul,add_zero]

lemma radial_V (hb : b = false) : A *ᵥ pack4 S (q * S) 0 = Vv X := by
  obtain ⟨r,s,u⟩ := Caps.radial_Vv (h.ne g)
  refine polar_ext (h.ne g) ?_ (by rw [h.angular, Matrix.mulVec_zero,u])
  rw [d_uv (h.ne g) (Vv X),r,s]
  subst b
  refine (h.good g).injective h.order ((h.frame g _ _ _).trans ?_)
  rw [(h.good g).jac h.order,h.at_loc g,one_mul,zero_mul,one_mul,zero_add]

/-! ### Gas rule -/

omit h in
private lemma raw_arc (a b c r : ℝ) (ha : a < 0) (hb : b < 0)
    (hc : 0 < c) (hr : 0 ≤ r) (p : Pixel) (f : ℝ → ℝ)
    (eh : p.h = a * b) (ef : p.φ = (fun w => f (-2 * w / a))) :
    raw p |-b*c| |-a*c*r^2/2| = f r / (c*r)^2 / Real.sqrt Real.pi := by
  have an := ha.ne
  have bn := hb.ne
  have u := mul_pos (neg_pos.mpr hb) hc
  have v := mul_pos (neg_pos.mpr ha) hc
  have j : 2 * (-b*c) * (-a*c*r^2/2) / (a*b) = (c*r)^2 := by
    field_simp
  rw [raw, abs_of_pos u, abs_of_nonneg (div_nonneg (mul_nonneg v.le (sq_nonneg _))
      zero_lt_two.le), eh,j,Real.sqrt_sq (mul_nonneg hc.le hr), ef]
  rcases hr.eq_or_lt with e|rpos
  · simp [← e]
  beta_reduce
  rw [show -2 * (-a*c*r^2/2 / (c*r)) / a = r by field_simp]

variable {s : CanvasCap} {a : ℝ}

lemma arc (e : s.F (uv X) = W.dn z)
    (v : View (s.g X) A q a (sign b)) (dark : b = true → s.F.φ (uv X) = 0) :
    ArcRoot A q (sign b) (s.root X) (W.p.f t) := by
  by_cases hb : b = true
  · have d := dark hb
    have dz : W.dn.φ z = 0 := by rw [DN.φ,← e]; exact d
    have j := ((h.good g).dark_iff.mp dz).f_eq
    rw [h.at_loc g] at j
    rw [s.root_dark d,j]
    exact ⟨fun _ _ => by simp, fun _ => rfl⟩
  have hb : b = false := by simpa using hb
  have wav_dot (p v) :
      wav (s.g X) p ⬝ᵥ A *ᵥ v = into (s.g X) A (sign b) p ⬝ᵥ v := by
    rw [into,hb,sign,neg_neg,one_smul,transpose_mulVec_dot]
  constructor
  · intro c hc w
    let p := c • momentum A q (sign b) w
    have j : into (s.g X) A (sign b) p = c • arcCov q w := v.into_momentum hc.le w
    have u₁ : wav (s.g X) p ⬝ᵥ U X = -Y*c := by
      rw [← h.radial_U g hb,wav_dot,j,smul_dotProduct,arcCov,dot_pack4,dotProduct_zero,
        smul_eq_mul]
      rarith
    have u₂ : wav (s.g X) p ⬝ᵥ Vv X = -S*c*rad w^2/2 := by
      rw [← h.radial_V g hb,wav_dot,j,smul_dotProduct,arcCov,dot_pack4,dotProduct_zero,
        smul_eq_mul,rad_sq]
      rarith
    simp only [CanvasCap.root, ite_eq_right (h.ne g)]
    rw [u₁,u₂,e]
    apply raw_arc S Y c (rad w) (h.good g).neg (h.good g).du_neg hc (rad_nonneg _)
      _ (W.p.f t) rfl
    unfold dn; rw [h.at_loc g]
  · intro c hc
    have u : wav (s.g X) (c • pole A (sign b)) ⬝ᵥ U X = 0 := by
      rw [← h.radial_U g hb,wav_dot,v.into_pole hc.le,smul_dotProduct,poleCov,dot_pack4]
      simp
    simp [CanvasCap.root,h.ne g,u,raw]

end Chart
end Lens

/-! ## Regularizing at the conformal boundary -/

/-- Divide at simple zero, with value determined there. -/
lemma factor_simple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {f g : E → ℝ}
    (cf : ContDiffAt ℝ ((k : ℕ∞ω)+1) f x) (cg : ContDiffAt ℝ ((k : ℕ∞ω)+1) g x)
    (eq : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) (z : f x = 0)
    {v} (ne : fderiv ℝ f x v ≠ 0) :
    ∃ q, ContDiffAt ℝ k q x ∧ (∀ᶠ y in 𝓝 x, q y * f y = g y) ∧
      q x = fderiv ℝ g x v / fderiv ℝ f x v := by
  have nn : fderiv ℝ f x ≠ 0 := fun e => ne (by rw [e]; rfl)
  refine ⟨_, Division.contDiffAt_quot (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞)))) cf cg nn eq,
    eq.mono (fun _ => Division.quot_mul), (eq_div_iff ne).mpr ?_⟩
  rw [Division.fderiv_eq_quot_smul (cf.of_le le_add_self) z nn
    (cg.differentiableAt (by simp)) eq]
  rfl

/-- The reciprocal area radius is also a defining function off-axis. -/
lemma DN.Good.factor {F : DN} {T : ℝ} {z : ℝ × ℝ} (h : F.Good n T z)
    (hv : z.2 ≤ T) (le : k+1 ≤ n) :
    ∃ q, ContDiffAt ℝ k q z ∧ 0 < q z ∧ ∀ᶠ w in 𝓝 z, q w * F.ρ w = T - w.2 := by
  let f (w : ℝ × ℝ) := T - w.2
  have cf : ContDiffAt ℝ ((k : ℕ∞ω)+1) f z := contDiffAt_const.sub contDiffAt_snd
  have cg := h.regular.cd_ρ.of_le (show (k:ℕ∞ω)+1 ≤ n by exact_mod_cast le)
  rcases hv.lt_or_eq with lt|eq
  · have p := h.pos lt
    refine ⟨f / F.ρ, (cf.div cg p.ne').of_le le_self_add, div_pos (sub_pos.mpr lt) p, ?_⟩
    exact (cg.continuousAt.eventually_ne p.ne').mono fun _ ny => div_mul_cancel₀ _ ny
  have e : ∀ᶠ y in 𝓝 z, f y = 0 → F.ρ y = 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually h.scri]
    rintro ⟨a,b⟩ r hz
    have ee : T = b := sub_eq_zero.mp hz
    rw [← ee]
    exact r eq
  have d : fderiv ℝ f z (0,1) = -1 := by
    unfold f
    rw [fderiv_const_sub, fderiv_snd]; rfl
  obtain ⟨q,cq,r,e⟩ := factor_simple cf cg e (sub_eq_zero.mpr eq.symm) (v := (0,1))
    (by rw [d]; simp)
  have p : 0 < q z := by
    rw [e,d]
    exact div_pos_of_neg_of_neg h.regular.neg (by simp)
  refine ⟨q⁻¹,cq.inv p.ne',inv_pos.mpr p,?_⟩
  filter_upwards [r,cq.continuousAt.eventually_ne p.ne'] with y r ny
  rw [Pi.inv_apply,← r, inv_mul_cancel_left₀ ny]

namespace CanvasCap

variable {s : CanvasCap} {F : V 4 → ℝ}

/-- Regularity off-axis is open given an area scale `F`. -/
structure Round (s : CanvasCap) (k n : ℕ) (F : V 4 → ℝ) (x : V 4) : Prop where
  order : 2 ≤ k
  le : k+1 ≤ n
  ne : sp x ≠ 0
  reg : s.F.Regular n (uv x)
  cd : ContDiffAt ℝ k F x
  pos : 0 < F x
  area : ∀ᶠ y in 𝓝 x, s.Ω y = F y * s.F.ρ (uv y)

lemma round (hk : 2 ≤ k) (le : k+1 ≤ n) (hx : sp x ≠ 0)
    (c : ContDiffAt ℝ k s.ψ x)
    (hv : (uv x).2 ≤ s.T) (h : s.F.Good n s.T (uv x)) : ∃ F, s.Round k n F x := by
  obtain ⟨q,cq,p,e⟩ := h.factor hv le
  have lt : (uv x).1 < s.T := (times_lt hx).trans_le hv
  refine ⟨fun y => s.ψ y * (s.T - (uv y).1) * q (uv y), hk,le,hx,h.regular,
    (c.mul (contDiffAt_const.sub (cd_uv hx).fst)).mul (cq.comp x (cd_uv hx)),
    mul_pos (mul_pos (s.pos x) (sub_pos.mpr lt)) p, ?_⟩
  filter_upwards [continuous_uv.continuousAt.eventually e] with y hy
  rw [CapGauge.Ω,quad,mul_assoc (_ * _) (q _),hy,mul_assoc]

namespace Round
variable (h : s.Round k n F x)
include h

lemma order' : 2 ≤ n := h.order.trans ((Nat.le_succ k).trans h.le)

lemma eventually : ∀ᶠ y in 𝓝 x, s.Round k n F y := by
  filter_upwards [off_axis h.ne, continuous_uv.continuousAt.eventually
      (h.reg.eventually ((by decide : 1 ≤ 2).trans h.order')),
    h.cd.eventually (by simp), h.cd.continuousAt.eventually (lt_mem_nhds h.pos),
    eventually_eventually_nhds.mpr h.area] with y a b c d e
  exact ⟨h.order,h.le,a,b,c,d,e⟩

lemma area_eq : s.Ω x = F x * s.F.ρ (uv x) := h.area.self_of_nhds

lemma target (hx : x ∈ s.region) :
    s.target x = F x ^ 2 • block x (s.F.h (uv x)) := by
  have nx := hx.2
  rw [h.area_eq] at nx
  rw [CanvasCap.target,DN.metric,h.area_eq,mul_pow,smul_smul,
    mul_inv_cancel_right₀ (pow_ne_zero _ (right_ne_zero_of_mul nx))]

lemma form : Form (s.g x) x (s.F.h (uv x)) (F x ^ 2) := by
  have cd := (h.cd.pow 2).smul (cd_block contDiffAt_id
    ((h.reg.cd_h h.le).comp x (cd_uv h.ne)) h.ne)
  exact ⟨h.ne,h.reg.pos,pow_pos h.pos _,
    realize s.dense_region cd.continuousAt (h.eventually.mono fun _ hy => hy.target)⟩

/-! ## Application of Display -/

open Lens

lemma orient : ∃ b, ∃ W : Lens,
    (∀ᶠ z in 𝓝 (labels b x), W.Good n z) ∧
    ∀ᶠ y in 𝓝 x, s.F (uv y) = W.dn (labels b y) ∧ (b = true → s.F.φ (uv y) = 0) := by
  rcases h.reg.2 with ⟨W,w⟩|⟨m,r⟩
  · exact ⟨false,W,w.2,(continuous_uv.continuousAt.eventually w.eq).mono
      fun _ e => ⟨e, by simp⟩⟩
  obtain ⟨W,w⟩ := DN.presents_flip h.order' r
  refine ⟨true,W,w.2,?_⟩
  have l := (cd_labels true h.ne (k := 1)).continuousAt
  filter_upwards [l.eventually w.eq,continuous_uv.continuousAt.eventually r] with y e v
  exact ⟨(congrArg s.F (switch_labels true y)).symm.trans e, fun _ => v.dark⟩

variable {W : Lens} {P : Panel} {t : ℝ × ℝ} {g : SO}

omit h in
lemma chart_entry (c : W.Chart b n P t)
    (r : s.Round k n F (P.atFrame t g))
    (e : let y := P.atFrame t g; s.F (uv y) = W.dn (labels b y) ∧
      (b = true → s.F.φ (uv y) = 0)) :
    let y := P.atFrame t g
    let A := P.frame t g
    s.Ω y = F y * W.p.R t ∧
      View (s.g y) A (W.p.q t) (F y ^ 2) (sign b) ∧
      ArcRoot A (W.p.q t) (sign b) (s.root y) (W.p.f t) := by
  have u := r.form
  rw [DN.h, e.1] at u
  have v := c.view g u
  refine ⟨?_, v, c.arc g e.1 v e.2⟩
  rw [r.area_eq, DN.ρ, e.1, Lens.dn, c.at_loc g]

lemma display : ∃ b, ∃ W : Lens, ∃ P t g, W.Chart b n P t ∧ P.atFrame t g = x ∧
    Display k P W.p s.g s.Ω s.root t g := by
  obtain ⟨b,W,w,e⟩ := h.orient
  have nn := h.order'
  obtain ⟨P,g,c,e₀⟩ := Lens.chart h.ne (by omega) w
  generalize W.loc b x = t at c e₀
  subst x
  have le := h.le
  have m := (c.regular g).map
  refine ⟨b,W,P,t,g,c,rfl,h.order,(c.regular g).of_le (by exact_mod_cast le),
    c.pulse.base.mono (by omega), sign b, F ∘ (P.map g), ?_, ?_⟩
  · refine ContDiffAt.comp _ ?_ (m.of_le (by exact_mod_cast (show k ≤ n by omega)))
    rw [Panel.map_center4]; exact h.cd
  · have l := m.continuousAt.tendsto
    rw [Panel.map_center4] at l
    filter_upwards [Chart.head.eventually c.eventually,l.eventually h.eventually,
      l.eventually e] with y a r eq
    exact chart_entry (g := g * SO.r (tail2 y)) a r eq

variable [DisplayAPI]

lemma isLocal : s.Local k x := by
  obtain ⟨b,W,P,t,g,c,e,d⟩ := h.display
  subst x
  have f := DisplayAPI.facts d
  have le := h.le
  have kn : (k : ℕ∞ω) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  exact {
    cd_g := f.metric
    cd_Ω := f.factor
    sliced := f.sliced
    cd := f.gas _
    homo := f.homo
    transport := f.transport c.pulse.law _
    ein hx := by
      have nz := mt f.factor_zero.mpr hx
      refine (DisplayAPI.physical d nz ?_).einstein
      filter_upwards [c.eventually, c.pulse.base.cd_R.continuousAt.eventually_ne nz] with _ cy ny
      exact (cy.pulse.signed ny).2.1
    extend := by
      have cd : ContDiffAt ℝ k (fun y => 2 * W.mass y) t :=
        contDiffAt_const.mul (c.pulse.cd_mass.of_le kn)
      refine DisplayAPI.extension d cd ?_
      filter_upwards [c.eventually] with _ cy ny
      obtain ⟨_,s,e⟩ := cy.pulse.signed ny
      exact ⟨s,e.symm⟩
    polar := fun _ => ⟨_, h.form⟩
    target hx := h.form.eq.trans (h.target hx).symm
    axis hz := (h.ne hz).elim
  }

lemma good : s.Good k x :=
  CanvasCap.good ((by decide : 1 ≤ 2).trans h.order) (h.eventually.mono fun _ r => r.isLocal)

end Round

lemma offAxis [DisplayAPI] (hk : 2 ≤ k) (le : k+1 ≤ n) (hx : sp x ≠ 0)
    (c : ContDiffAt ℝ k s.ψ x)
    (hv : (uv x).2 ≤ s.T) (h : s.F.Good n s.T (uv x)) : s.Good k x := by
  obtain ⟨_,r⟩ := round hk le hx c hv h
  exact r.good

end CanvasCap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
