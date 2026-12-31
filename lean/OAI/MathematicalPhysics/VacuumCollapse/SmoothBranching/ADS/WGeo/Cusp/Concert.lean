module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Orbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MacroDash
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

/-! # All carriers

ADS hgeo. Assembly in the primary chart, meridional test for blue
shift. At labels free in the shadow the readings and derivatives have
phase-independent shadows; at infinity the log growth survives but
the spatial force goes to zero. The axial torque estimate also holds
at labels that are *not* free, by the interference estimate and the
exact symmetry of diagonal terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Pack Wave.Mem ZoomCalc

open Wave Light
open scoped ComplexConjugate Matrix

/-! ## Free labels -/

namespace Room

variable {b n : V 3} {T R : ℝ}

theorem of_free (hn : rad n = 1)
    (d : ¬(rad b = Real.sqrt (T^2+R^2) ∧ |cross3 b n 2| = |R|)) :
    Room T R b n := by
  suffices ∀ R' : ℝ, |R'| = |R| → 0 < Route.B T R' b n from
    ⟨this _ rfl, this _ (abs_neg _)⟩
  intro R' e
  rw [Route.B, ← rad_sq]
  by_contra! z
  have a := sq_nonneg (Route.u T b n)
  have c := sq_nonneg (rad (Route.k R' b n))
  have u : Route.u T b n ^ 2 = 0 := by linarith only [a,c,z]
  rw [sq_eq_zero_iff,Route.u,sub_eq_zero] at u
  have k : rad (Route.k R' b n) ^ 2 = 0 := by linarith only [a,c,z]
  rw [rad_sq,dotProduct_self_eq_zero,Route.k, sub_eq_zero] at k
  have i : cross3 b n ⬝ᵥ cross3 b n = R^2 := by
    rw [← k, smul_dotProduct,dotProduct_smul,single_dotProduct,
      Route.ax,Pi.single_eq_same, smul_eq_mul, smul_eq_mul, one_mul,mul_one,
      ← pow_two, ← sq_abs R', e, sq_abs]
  rw [cross3_dot,cross3_cross3,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    dotProduct_comm n b,← u,← rad_sq n,hn,smul_eq_mul,smul_eq_mul] at i
  apply d
  constructor
  · rw [rad,show b ⬝ᵥ b = T^2+R^2 by linarith only [i]]
  rw [← k,Pi.smul_apply,Route.ax,Pi.single_eq_same,smul_eq_mul,mul_one,e]

theorem radial (hn : rad n = 1) (hr : R ≠ 0) : Room T R 0 n :=
  of_free hn (fun h => (abs_pos.mpr hr).ne (by simpa [cross3] using h.2))

theorem infinity (hn : rad n = 1) (hb : rad b = 1) :
    Room (0*T) (0*R) b n :=
  of_free hn (fun h => (zero_ne_one' ℝ) (by simpa only [zero_mul, hb, sq, add_zero, Real.sqrt_zero] using h.1.symm))

theorem threshold {ι : Type} [Fintype ι] (T R : ι → ℝ) (hr : ∀ i, R i ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ b n : V 3, rad n = 1 →
      (r ≤ rad b ∨ |cross3 b n 2| ≤ r⁻¹) → ∀ i, Room (1*T i) (1*R i) b n := by
  let f i := max (Real.sqrt (T i^2+R i^2)) |R i|⁻¹
  obtain ⟨s,h⟩ := (Set.finite_range f).bddAbove
  obtain ⟨r,h'⟩ := exists_gt (max s 0)
  obtain ⟨hs,hp⟩ := max_lt_iff.mp h'
  refine ⟨r,hp, fun b n hn free i => ?_⟩
  rw [one_mul,one_mul]
  refine of_free hn fun z => ?_
  obtain ⟨u,v⟩ := max_lt_iff.mp ((h (Set.mem_range_self i)).trans_lt hs)
  rw [z.1,z.2] at free
  exact free.elim u.not_ge ((inv_lt_comm₀ hp (abs_pos.mpr (hr i))).mpr v).not_ge

end Room

/-! ## Force at infinity -/

section

variable [Zoom]

def loaded (f : Chart → K) (w α : K) (x : Chart) :=
  f (α⁻¹ • x.1,x.2) - krad x.2 * w * K.log α

theorem loaded_one (f : Chart → K) (w : K) : loaded f w 1 = f := by
  funext x; simp only [loaded, inv_one, one_smul, K.log_one, mul_zero, sub_zero]

theorem unit_limited {p : Sky} (hp : krad p = 1) : Limited p := by
  let q : KS2 := ⟨p, by rw [← krad_sq,hp,one_pow]⟩
  exact limited_pi_iff.mpr fun i =>
    Limited.one.of_abs_le ((KSph.abs_le_one q i).trans (abs_one.symm.le))

theorem blowup {y : Sky} (hy : ¬Limited y) :
    ∃ α : K, 0 < α ∧ Shadows α 0 ∧ ∃ b, Shadows (α • y) b ∧ rad b = 1 := by
  have ne : y ≠ 0 := fun e => hy (e ▸ Limited.zero)
  let p := krad y
  have pos : 0 < p := lt_of_le_of_ne (krad_nonneg _) (fun e => ne (by
    rw [← dotProduct_self_eq_zero, ← krad_sq, ← show 0 = krad y from e, zero_pow (by decide)]))
  have h : krad (p⁻¹ • y) = 1 := by rw [← KSph.val_toSph ne, KSph.krad_val]
  have q := unit_limited h
  have m : ¬Limited p := fun g => hy (by simpa only [smul_inv_smul₀ pos.ne'] using g.smul q)
  have lo : 1 ≤ p := le_of_not_gt fun e => m (Limited.one.of_le pos.le e.le)
  obtain ⟨a,ha⟩ := Limited.one.of_le (inv_nonneg.mpr pos.le) (inv_le_one_of_one_le₀ lo)
  have : a = 0 := by
    by_contra e; exact m (by rw [← inv_inv p]; exact (ha.inv e).limited)
  obtain ⟨_,hs⟩ := q
  exact ⟨_,inv_pos.mpr pos,this ▸ ha,_,hs,(shadow_rad hs).uniq (by rw [h]; exact .one)⟩

theorem far_force (f : Chart → K) {w : K} {W : ℝ}
    (h : ∀ α : K, 0 < α → Shadows α 0 → ∀ x b, Landfall x b → rad b.1 = 1 →
      ∃ F, Trend x b (loaded f w α) F) (m : Shadows w W) (n : W ≠ 0)
    {y p : Sky} (hy : ¬Limited y) (hp : krad p = 1) :
    ¬Limited (f (y,p)) ∧ Shadows (fun i => difZ f (y,p) (Pi.single i 1,0)) 0 := by
  obtain ⟨α,ha,az,b,sy,rb⟩ := blowup hy
  obtain ⟨_,sp⟩ := unit_limited hp
  obtain ⟨_,k⟩ := h α ha az _ _ ⟨sy.pair sp,hp⟩ rb
  constructor
  · have u := k.val.limited
    simp only [loaded, inv_smul_smul₀ ha.ne', hp,one_mul] at u
    intro g
    have t := (m.inv n).limited.mul (g.sub u)
    rw [sub_sub_cancel, inv_mul_cancel_left₀ (m.ne_zero n)] at t
    obtain ⟨s,hs⟩ := t
    have e := hs.exp
    rw [K.exp_log ha] at e
    exact Real.exp_ne_zero s (e.uniq az)
  apply Shadows.pi
  intro i
  have d : Shadows (α • (Pi.single i 1 : Sky)) 0 := by
    simpa only [zero_smul] using az.smul (shadow_single i)
  obtain ⟨v,j,e⟩ := k.test (e:=0) (d.pair .zero)
  rw [map_zero] at e
  have t : HasDifZ f (y,p) (Pi.single i 1,0) v := by
    rw [← hasDifZ_line_iff] at j ⊢
    have a := j.add (.const (krad p * w * K.log α))
    simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,loaded,sub_add_cancel] at a ⊢
    simpa only [smul_add, smul_comm _ α, smul_inv_smul₀ ha.ne'] using a
  rw [t.difZ]; exact e

end

/-! ## Torque -/

theorem linear_pair {R : Type} [Field R]
    (L : ((Fin 3 → R) × (Fin 3 → R)) →ₗ[R] R) (v w : Fin 3 → R) :
    L (v,w) = (fun i => L (Pi.single i 1,0)) ⬝ᵥ v + (fun i => L (0,Pi.single i 1)) ⬝ᵥ w := by
  have d : (v,w) = ∑ i, v i • (Pi.single i (1:R),0) + ∑ i, w i • (0,Pi.single i (1:R)) := by
    apply Prod.ext <;>
      simp [Prod.fst_sum,Prod.snd_sum,← Pi.single_smul, Finset.univ_sum_single]
  rw [dotProduct_comm _ v,dotProduct_comm _ w,d,map_add,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,dotProduct]

section
variable [Zoom]

def az (t : K) (v : Sky) := (KS3.az t).rotate *ᵥ v
def yaw (v : Sky) := arr3 (-v 1) (v 0) 0

theorem az_eq (v : Sky) :
    (fun t => az t v) = fun t =>
      v + K.sin t • yaw v - (K.cos t - 1) • yaw (yaw v) := by
  funext t i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl|rfl|rfl <;>
    simp only [az, KS3.az_mulVec, yaw, arr3_0, arr3_1, arr3_2, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> karith

theorem az_zero (v : Sky) : az 0 v = v := by
  simpa using congrFun (az_eq v) 0

theorem yaw_eq (x v : Sky) : cross3 v x 2 = x ⬝ᵥ yaw v := by
  simp only [cross3, dotProduct, Fin.sum_univ_three, yaw, arr3_2, arr3_0, arr3_1]; karith

variable [ElemTheory]

theorem hasYaw (v : Sky) : HasDifZ (fun t => az t v) 0 1 (yaw v) := by
  rw [az_eq]
  refine (((HasDifZ.const v).add (HasDifZ.id.sin.smul (.const _))).sub
    ((HasDifZ.id.cos.sub (.const 1)).smul (.const _))).congr_value ?_
  simp

variable [ArcTheory]

theorem torque {f g : Chart → K} {x : Chart} {b : PhaseSpace}
    (hf : HolAt f x) (hg : HolAt g x)
    (sym : ∀ t, g (az t x.1, az t x.2) = g x)
    (sx : Shadows x b)
    (tiny : Trend x b (fun y => f y - g y) (fun _ => 0)) :
    Shadows (cross3 x.1 (fun i => difZ f x (Pi.single i 1,0)) 2 +
      cross3 x.2 (fun i => difZ f x (0,Pi.single i 1)) 2) 0 := by
  rw [yaw_eq,yaw_eq]
  have w := (hasYaw x.1).pair (hasYaw x.2)
  have k := w.comp (g:=g) (by rw [az_zero,az_zero]; exact hg)
  simp only [sym,az_zero,Prod.mk.eta] at k
  have spin {v : Sky} {V' : V 3} (h : Shadows v V') :
      Shadows (yaw v) (arr3 (-V' 1) (V' 0) 0) := by
    apply Shadows.pi
    intro i
    rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl|rfl|rfl
    · exact (h.apply 1).neg
    · exact h.apply 0
    · exact .zero
  have s := tiny.test_dif ((spin sx.fst).pair (spin sx.snd))
  rw [hf.difZ_sub hg,k.uniq (.const _),sub_zero,fderiv_fun_const] at s
  have eq := linear_pair hf.difZLinear (yaw x.1) (yaw x.2)
  change Shadows (hf.difZLinear _) 0 at s
  rw [eq] at s
  exact s

end

/-! ## Cross terms in superposition -/

section

variable [Zoom] {ι : Type}

theorem soft_sum {v : ι → Rad} (h : ∀ i, SoftZ (v i)) (s : Finset ι) :
    SoftZ (∑ i ∈ s, v i) := by
  simpa only [← Finset.sum_apply] using SoftZ.sum (fun i (_ : i ∈ s) => h i)

theorem map_soft_sum (f : Rad → KC) (e : f 0 = 0)
    (a : ∀ {x y}, SoftZ x → SoftZ y → f (x+y) = f x + f y)
    {v : ι → Rad} (h : ∀ i, SoftZ (v i)) (s : Finset ι) :
    f (∑ i ∈ s, v i) = ∑ i ∈ s, f (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, a (h _) (soft_sum h s), ih]

variable [Fintype ι] [OpticTheory]

theorem blend_af {v : ι → Rad} (h : ∀ i, SoftZ (v i)) (s : ι → KC)
    (Z : Zond) :
    let f := ∑ i, s i • v i
    afOpt 0 f f Z = ∑ i, ∑ j, (s i * conj (s j)) * afOpt 0 (v i) (v j) Z := by
  have g (i) : SoftZ (s i • v i) := (h i).const_smul (s i)
  have l := afOpt_lin (soft_sum g Finset.univ) 0 Z
  refine (map_soft_sum (fun x => afOpt 0 x (∑ i, s i • v i) Z) l.zero l.add g _).trans (Finset.sum_congr rfl fun i _ => ?_)
  have r := afOpt_anti (h i) 0 Z
  rw [l.smul (h i), map_soft_sum (fun y => afOpt 0 _ y Z) r.zero r.add g,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [r.smul (h j),smul_smul,smul_eq_mul]

theorem blend_net [DecidableEq ι] {v : ι → Rad} (h : ∀ i, SoftZ (v i))
    (s : ι → KC) (hs : ∀ i, (s i).normSq = 1)
    (α : K) (x : Chart) :
    let f := ∑ i, s i • v i
    (net f f α x).re - (∑ i, (net (v i) (v i) α x).re) =
      ∑ i, ∑ j, if j = i then 0 else
        ((s i * conj (s j)) * net (v i) (v j) α x).re := by
  simp only [net, call, blend_af h, ← Finset.sum_sub_distrib, ← mul_sub, KC.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply (sub_eq_iff_eq_add').mpr
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, sub_zero, KC.mul_conj, hs, KC.ofK_one,one_mul]
  · intro _ _ ne; rw [ite_eq_right ne, sub_self]
  · simp

end

/-! ## The primary -/

-- Shared assembly context

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Book] [Loom] [PoseTheory]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory] [KmanTheory]
  [KIPTheory] [PhaseTheory] [QuadTheory] [SobTheory] [Kinematics]
  [TubeTheory] [MomentTheory] [OpticTheory] [Pack.PolarTheory] [Jensen]
  [ShutterTheory] [Through] [ThroughTheory] [RotateTheory] [TransferTheory]
  [UniformPair] [Preset] [PresetOK]
variable [LinChangeTheory] [Prime] [PrimeOK] [PrimeLaws]

namespace Concert

open WGeo.Prime (pose stem)

abbrev beam (e : Side) := lamp pose e
abbrev part (e : Side) := packet stem.X e
abbrev image (e : Side) := slide pose stem.X e

def T (e : Side) := book.T e.1

def R (e : Side) := if e.2 then -book.R e.1 else book.R e.1

theorem abs_R (e : Side) : |R e| = book.R e.1 := by
  unfold R; split <;> simp [abs_of_pos (book_good.R_pos _)]

theorem R_ne (e : Side) : R e ≠ 0 :=
  abs_pos.mp (by rw [abs_R]; exact book_good.R_pos _)

theorem R_inj : Function.Injective R := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have ij : i = j := book_good.R_inj (by
    simpa only [abs_R] using congrArg abs h)
  subst j
  cases u <;> cases v <;> try rfl
  all_goals
    simp [R] at h
    linarith only [h, book_good.R_pos i]

theorem time (e : Side) : Shadows (beam e).τ (T e) := display.valid.time_sh e.1

theorem radius (e : Side) : Shadows (beam e).β (R e) := by
  simpa only [beam,lamp,Pose.beta,Pose.R,R,apply_ite (K.real), map_neg] using Shadows.real (R e)

theorem gap {e j : Side} (h : j ≠ e) : (beam e).gap (beam j) :=
  fun g => ((radius e).sub (radius j)).low (sub_ne_zero.mpr fun k => h (R_inj k.symm)) g.snd

theorem soft (e : Side) : SoftZ (part e) := display.focus.lit.soft _

theorem wave (e) : (beam e).wave plume (image e) = part e := display.focus.wave e

theorem soft_wave (e : Side) : SoftZ ((beam e).wave plume (image e)) :=
  wave e ▸ soft e

theorem run (e : Side) : Run scale 0 plume (beam e) (image e) (image e) :=
  display.focus.run e

abbrev dues (e : Side) := (beam e).credit (image e)

theorem dues_shadow (e) : Shadows (dues e) (allot e) := by
  rw [dues,Beacon.credit,KC.smul_re]
  exact vanish (((display.focus.load_err e).high scale_pos).sub_symm) (display.mass_sh e)

def debt := (∑ e, dues e) / K.real book.factor

theorem debt_shadow : Shadows debt book.total := by
  have e := sum_allot (fun _ => 1)
  simp only [mul_one,one_mul] at e
  rw [show book.total = (∑ j, allot j) / book.factor from
    (by rw [e,mul_div_cancel_left₀ _ factor_pos.ne']; rfl)]
  exact (Shadows.sum (fun _ _ => dues_shadow _)).div (.real _) factor_pos.ne'

def weight (x : Chart) := krad x.2 / K.real book.factor

def stage (α : K) (e : Side) (x : Chart) :=
  (net (part e) (part e) α x).re

def note (φ : Word) (e : Side) := KC.phase (φ ⬝ᵥ poseLabel e)

theorem choir (φ : Word) : Dash.choir φ = ∑ e, note φ e • part e := by
  funext z
  rw [Dash.choir,display.focus.sum,Finset.sum_apply]; rfl
  intro v h; rw [h, Pi.zero_apply, smul_zero]

theorem soft_choir (φ) : SoftZ (Dash.choir φ) := by
  rw [choir]
  exact soft_sum (fun e => (soft e).const_smul (note φ e)) _

theorem dash_eq (φ : Word) (α : K) (x : Chart) :
    Dash.f φ (α⁻¹ • x.1,x.2) =
      weight x * (net (Dash.choir φ) (Dash.choir φ) α x).re := by
  simp only [net, call, smul_zero, KC.sub_re]; rfl

theorem dash_one (φ : Word) :
    Dash.f φ = (fun x => weight x * (net (Dash.choir φ) (Dash.choir φ) 1 x).re) := by
  funext x
  simpa only [inv_one, one_smul] using dash_eq φ 1 x

def diag (α : K) (x : Chart) := weight x * ∑ e, stage α e x

variable {x : Chart} {b : PhaseSpace} {α : K}

theorem hol_weight (l : Level x) : HolAt weight x :=
  (show HolAt (fun y => krad y.2) x from
    ⟨0,fun _ a h => a.snd.krad (fun _ m => (l.move (h m)).snd)⟩).div
    (.const _) ((Shadows.real _).ne_zero factor_pos.ne')

theorem hol_f (l : Level x) (φ) : HolAt (Dash.f φ) x := by
  rw [dash_one]
  exact (hol_weight l).mul ((hol_net (soft_choir φ) (soft_choir φ) l 1).linear KC.reₗ)

theorem hol_diag (l : Level x) : HolAt (diag 1) x :=
  (hol_weight l).mul (HolAt.sum fun i _ =>
    (hol_net (soft i) (soft i) l 1).linear KC.reₗ)

theorem lead_weight (m : Landfall x b) :
    Trend x b weight (fun z => rad z.2 / book.factor) :=
  m.speed.div (.const (.real _)) factor_pos.ne'

theorem void_sum {ι : Type} [Fintype ι] {f : ι → Chart → K}
    (h : ∀ i, Trend x b (f i) (fun _ => 0)) :
    Trend x b (fun z => ∑ i, f i z) (fun _ => 0) := by
  simpa only [Finset.sum_const_zero] using Trend.sum _ h

theorem noise (m : Landfall x b) (g : Alarm α x) (φ : Word) :
    Trend x b (fun y => Dash.f φ (α⁻¹ • y.1,y.2) - diag α y) (fun _ => 0) := by
  simp only [dash_eq,choir,diag,stage, ← mul_sub,blend_net soft (note φ) (fun _ => KC.normSq_phase _)]
  rw [show (fun _ : PhaseSpace => (0:ℝ)) = fun z => (rad z.2/book.factor) * 0 from
    funext fun _ => (mul_zero _).symm]
  apply (lead_weight m).mul
  apply void_sum
  intro i
  apply void_sum
  intro j
  by_cases e : j = i
  · simp only [ite_eq_left e]; exact .const .zero
  simp only [ite_eq_right e, ← wave]
  exact (run i).shadow_interference (run j) (soft_wave i) (soft_wave j) (gap e)
    g (pml (.phase _) (Price.phase _).conj) _

theorem diag_eq (y : Sky) (n : KS2) :
    diag 1 (y,n.1) = 1 / K.real book.factor *
      (afRead stem.X n y - afRead stem.X n 0) := by
  simp only [diag,weight,KSph.krad_val,stage,net,call,normal,KSph.toSph_val_self,
    inv_one,one_smul,KC.sub_re,display.focus.read,Finset.sum_sub_distrib]
  rfl

theorem sym (hp : krad x.2 = 1) (t : K) :
    diag 1 (az t x.1, az t x.2) = diag 1 x := by
  let n : KS2 := ⟨x.2,by rw [← krad_sq,hp,one_pow]⟩
  change diag 1 ((KS3.az t).rotate *ᵥ x.1,(KS2.rotate (KS3.az t) n).1) =
    diag 1 (x.1,n.1)
  have r := display.focus.lit.rot display.focus.axial t n
  have e := r 0
  rw [Matrix.mulVec_zero] at e
  rw [diag_eq, diag_eq, r,e]

theorem axial {y p : Sky} (hp : krad p = 1) (ly : Limited y) (φ : Word) :
    Shadows (cross3 y (Dash.fx φ (y,p)) 2 + cross3 p (Dash.fp φ (y,p)) 2) 0 := by
  obtain ⟨b,s⟩ : Limited (y,p) := limited_prod_iff.mpr ⟨ly,unit_limited hp⟩
  have m : Landfall (y,p) b := ⟨s,hp⟩
  apply torque (hol_f m.level φ) (hol_diag m.level) (sym hp) s
  simpa only [inv_one,one_smul] using noise m m.level.alarm φ

/-! ## Diagonal leading formula -/

variable {A : ℝ}

def full (A : ℝ) (s a : Side → ℝ) (b : PhaseSpace) :=
  rad b.2 / book.factor * ∑ e, allot e * toll (T e) (R e) A (s e) (a e) b

theorem score (ha : 0 < α) (hs : Shadows α A)
    (m : Landfall x b) (f : ∀ e, Room (A*T e) (A*R e) b.1 b.2) :
    ∃ s a : Side → ℝ, (∀ e, Active (T e) (R e) A (s e) (a e) b) ∧
      ∀ φ, Trend x b (loaded (Dash.f φ) debt α) (full A s a) := by
  have k (e) := (run e).track (soft_wave e) m ha hs (time e) (radius e)
    (dues_shadow e) (f e) (Room.radial m.rad_eq (R_ne e))
  have g := (k (Pose.major 0)).1
  choose s a h t using fun e => (k e).2
  refine ⟨_,_,h,fun φ => ?_⟩
  have d : Trend x b
      (fun z => weight z * ∑ e, (stage α e z - dues e * K.log α))
      (full A s a) := by
    simp only [Beacon.read,wave] at t
    exact (lead_weight m).mul (Trend.sum Finset.univ t)
  have e := (noise m g φ).add d
  simp only [zero_add,Finset.sum_sub_distrib, ← Finset.sum_mul] at e
  apply e.congr
  filter_upwards with z
  rw [diag,weight,loaded,debt]
  karith

theorem far {y p : Sky} (hp : krad p = 1) (ly : ¬Limited y) (φ : Word) :
    ¬Limited (Dash.f φ (y,p)) ∧ Shadows (Dash.fx φ (y,p)) 0 := by
  apply far_force _ _ debt_shadow total_pos.ne' ly hp
  intro α ha hs x b m rb
  obtain ⟨_,_,_,h⟩ := score ha hs m (fun _ => Room.infinity m.rad_eq rb)
  exact ⟨_,h φ⟩

theorem near (m : Landfall x b)
    (f : ∀ e, Room (1*T e) (1*R e) b.1 b.2) :
    ∃ s a, Route.Active book.toPattern s b.1 b.2 ∧
      Route.Active book.toPattern a 0 b.2 ∧
      ∀ φ, Trend x b (Dash.f φ) (Route.ham book.toPattern s a) := by
  obtain ⟨s,a,h,k⟩ := score zero_lt_one .one m f
  refine ⟨s ∘ Pose.major,a ∘ Pose.major, fun i => ?_, fun i => (h (Pose.major i)).2,
    fun φ => ?_⟩
  · have g := (h (Pose.major i)).1
    rw [one_mul,one_mul] at g
    exact g
  have t := k φ
  rw [loaded_one] at t
  have e : full 1 s a = Route.ham book.toPattern (s ∘ Pose.major) (a ∘ Pose.major) := by
    funext z
    simp only [full,toll,one_mul]
    simp only [show ∀ e (v : ℝ), allot e * v = v * allot e from fun _ _ => mul_comm ..]
    rw [sum_allot, ← mul_assoc,div_mul_cancel₀ _ factor_pos.ne']
    rfl
  rwa [← e]

theorem dashProvider [Blue] [BookBlue] [BlueTest] : DashTheory := by
  obtain ⟨r,hp,hf⟩ := Room.threshold T R R_ne
  obtain ⟨G,s,d,k⟩ := (BlueTest.ok_iff (c 9) book.toPattern).mp (BookBlue.ok _)
  refine ⟨r,G,hp,s,d,fun h _ => axial h, fun h _ => far h,
    fun {y p u n} h _ sy sp free => ?_⟩
  have m : Landfall (y,p) (u,n) := ⟨sy.pair sp,h⟩
  obtain ⟨s,a,x,z,t⟩ := near m (hf u n m.rad_eq free)
  let H := Route.ham book.toPattern s a
  let L := fderiv ℝ H (u,n)
  refine ⟨H (u,n), fun i => L (Pi.single i 1,0), fun i => L (0,Pi.single i 1),
    fun φ => ⟨(t φ).val, Shadows.pi (fun i => (t φ).test_dif ((shadow_single i).pair .zero)),
      Shadows.pi (fun i => (t φ).test_dif (Shadows.zero.pair (shadow_single i)))⟩,
    fun j v => k u n _ _ m.rad_eq j
      ⟨s,a,x,z,v, linear_pair L.toLinearMap⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Cusp.Concert.dashProvider

end Concert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
