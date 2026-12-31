module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Stripe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Quadratic top and horizontal datum

The centered spring sheet has a spatial quadratic jet at its axis. The
time-time electric signal required in the stationary response is minus
twice the off-diagonal electric component from the axis lamp.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix
open Cal KCanvas Ext.EE.Spot Filter

open Ext.G

/-! ## Quadratic jets -/

section
variable [Zoom]

/-- Homogeneous Taylor term. -/
def twin (g : Field4) (x : KV 4) :=
  (2⁻¹:K) • iterZ 2 g 0 (fun _ => x)

lemma dm_has {g : Field4} {x i A} (h : HasDifZ g x (Pi.single i 1) A) :
    dm g x i = A := by
  ext i j
  exact (HasDifZ.apply (HasDifZ.apply h i) j).difZ

lemma resolve (x : KV 4) : x = ∑ i, x i • Pi.single i (1:K) := by
  ext
  simp [Finset.sum_apply, Pi.single_apply]

lemma resolve_linear {F} [AddCommGroup F] [Module K F] (L : KV 4 →ₗ[K] F) (x) :
    L x = ∑ i, x i • L (Pi.single i 1) := by
  conv => lhs; rw [resolve x]
  simp

namespace Twin
variable [ArcTheory] [Cal.ZoomTheory] [AxK.Theory] {g : Field4} (h : HolAt g 0)

def panel : KV 4 →ₗ[K] KV 4 →ₗ[K] KMat 4 4 where
  toFun v := (h.holAt_difZ_const v).difZLinear
  map_add' v w := by
    apply LinearMap.ext; intro z
    change difZ (fun y => difZ g y _) 0 z = difZ (fun y => difZ g y _) 0 z + difZ (fun y => difZ g y _) 0 z
    rw [h.difZ_comm z, h.difZ_comm z, h.difZ_comm z]
    exact (h.holAt_difZ_const z).difZ_dir_add ..
  map_smul' c v := by
    apply LinearMap.ext; intro z
    change difZ (fun y => difZ g y _) 0 z = c • difZ (fun y => difZ g y _) 0 z
    rw [h.difZ_comm z, h.difZ_comm z]
    exact map_smul (h.holAt_difZ_const z).difZLinear c v

lemma swap (x y) : panel h x y = panel h y x := h.difZ_comm ..

lemma eq (x) : twin g x = (2⁻¹:K) • panel h x x := by
  rw [twin, iterZ_succ]
  simp only [iterZ_one]; rfl

lemma coord (i j) :
    panel h (Pi.single i 1) (Pi.single j 1) = ddm g 0 i j := by
  have n := niceM_zoom.mpr h
  rw [swap,ddm,dm_dif (niceM_zoom.mp (nice_dm n j))]
  exact difZ_congr (n.eventually.mono fun _ n => (dm_dif (niceM_zoom.mp n) j).symm) _

lemma first (x i) : dm (twin g) x i = panel h (Pi.single i 1) x := by
  rw [funext (eq h)]
  apply dm_has
  have m := (HasDifZ.id (x:=x) (v:=Pi.single i 1)).bilinear .id (panel h)
  rw [swap h x (Pi.single i 1), ← two_smul K] at m
  simpa [smul_smul] using (HasDifZ.const (2⁻¹:K)).smul m

include h

lemma second (x) : ddm (twin g) x = ddm g 0 := by
  funext i j
  simp only [ddm,first h]
  rw [dm_has (HasDifZ.id.linear _), swap, coord]
  rfl

lemma poly (x) :
    twin g x = ∑ i, ∑ j, (x i * x j) • (2⁻¹:K) • ddm g 0 i j := by
  rw [eq h, resolve_linear (panel h)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [resolve_linear _ x]
  simp only [Finset.smul_sum, coord, smul_smul]
  apply Finset.sum_congr rfl; intro j _
  rw [mul_comm 2⁻¹]

lemma scale (a : K) (x) : twin g (a • x) = a^2 • twin g x := by
  rw [twin, twin, h.iterZ_dir_const_smul]
  exact smul_comm ..
end Twin

lemma christ_null (u : KMat 4 4) : EE.christ u 0 = 0 := by
  funext; simp [EE.christ]

lemma lin_null (g u : KMat 4 4) (Λ h dh ddh) :
    EE.linEinstein 0 g u 0 0 h dh ddh = EE.einstein Λ g u 0 ddh - Λ • g := by
  have r0 : EE.ricci u 0 0 = 0 := by
    simpa using EE.ricci_rescale (one_mul 1) 0 u 0 0
  have c : EE.christ (EE.linInv u 0) dh = 0 := by
    funext; simp [EE.linInv,EE.raise_zero,EE.christ]
  have d : EE.linDChrist u 0 0 h dh ddh = EE.dChrist u 0 ddh := by
    funext i
    simp [EE.linDChrist,EE.linChrist,EE.dChrist,christ_null,c]
  have e : EE.linRicci u 0 0 h dh ddh = EE.ricci u 0 ddh := by
    rw [EE.linRicci,EE.ricci,EE.linRiemannUp,EE.riemannUp,d,christ_null]
    congr 1
    funext
    simp [EE.wedge]
  simp [EE.linEinstein,EE.einstein,EE.linScalar, EE.scalar, r0,e,EE.pair_zero, sub_smul]
  abel

lemma twin_relate [ArcTheory] {g f : Field4} (h : HolAt f 0)
    (P : KV 4 →ₗ[K] KV 4) (L : KMat 4 4 →ₗ[K] KMat 4 4)
    (e : ∀ᶠ x in nhdsZ 0, g (P x) = L (f x)) (x) :
    twin g (P x) = L (twin f x) := by
  simpa [twin, iterZ_linear,h.iterZ_linear] using
    congrArg ((2⁻¹:K) • ·) (iterZ_congr e 2 (fun _ => x))

def dyeLinear (M : KMat 4 4) : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun := dye M
  map_add' := by simp [dye,mul_add,add_mul]
  map_smul' _ _ := dye_smul ..

lemma axis_single (t : K) : axis t = t • Pi.single (0 : Fin 4) (1:K) := by
  ext i
  cases i using Fin.cases <;> simp [axis]

/-- Minus twice the horizontal cross term. -/
def twigs (M : KMat 3 3) : KV 3 := fun i => if i = 2 then 0 else (-2) * M 2 i

lemma twigs_zero (M) : twigs M 2 = 0 := ite_eq_left rfl

abbrev flicker (g : Field4) := twigs (flash g 0).1

structure Poise (g : Field4) : Prop where
  air : Air (-3) g 0
  mirror : ∀ᶠ x in nhdsZ 0, g (parity x) = dye parityM (g x)
  center : g 0 = keta 4
  calm (s) : dm g (axis s) = 0

namespace Poise
variable [ArcTheory] [Cal.ZoomTheory] [AxK.Theory] {g : Field4} (p : Poise g)
include p

lemma nice : HolAt g 0 := niceM_zoom.mp p.air.metric.nice

lemma serene : dm g 0 = 0 := axis_zero ▸ p.calm 0

lemma jet : EE.IsMetricJet (g 0) (dm g 0) (ddm g 0) := p.air.metric.jet

lemma eqn (x) : linEinstein 0 (fun _ => keta 4) (twin g) x = (3:K) • keta 4 := by
  rw [linEinstein, dm_const, ddm_const, Twin.second p.nice, lin_null _ _ (-3),
    ←p.center, ←p.serene]
  change einstein (-3) g 0 - _ = _
  rw [p.air.eqn]
  simp

lemma even (x) : EvenAt (twin g) x := by
  rw [EvenAt, ← parityM_mulVec]
  trans dye parityM (twin g x)
  · refine twin_relate p.nice parityM.mulVecLin (dyeLinear _) (p.mirror.mono fun y e => ?_) x
    change g (parityM *ᵥ y) = _
    rw [parityM_mulVec,e]
    rfl
  · rw [dye_parity,mir]

lemma symm (x) : (twin g x).IsSymm := by
  refine (twin_relate p.nice LinearMap.id
    (Matrix.transposeLinearEquiv _ _ K K).toLinearMap ?_ x).symm
  exact p.air.metric.eventually_isSymm.mono fun _ h => h.symm

lemma zero_left (j) : ddm g 0 0 j = 0 := by
  apply dm_has
  exact (HasDifZ.const 0 (x:=(0:K)) (v:=0)).congr_line (.of_forall fun s => by
    rw [zero_add,← axis_single,p.calm]; rfl)

lemma zero_right (j) : ddm g 0 j 0 = 0 := by rw [p.jet.comm, p.zero_left]

lemma poly (x) :
    twin g x = ∑ i, ∑ j, (ksp x i * ksp x j) • (2⁻¹:K) • ddm g 0 i.succ j.succ := by
  rw [Twin.poly p.nice]
  simp only [Fin.sum_univ_succ (n:=3),p.zero_left,p.zero_right,smul_zero,
    Finset.sum_const_zero,zero_add]
  rfl

lemma cross (i : Fin 3) (h : i ≠ 2) : flicker g i = ddm g 0 (Fin.succ 2) i.succ 0 0 := by
  rw [flicker,twigs,ite_eq_right h]
  change -2 * Optic.curv 1 g 0 (Fin.succ 2) 0 i.succ 0 = _
  rw [Optic.curv,riemann,p.jet.riemann_eq,p.center,eta_head,p.serene,EE.riemannLow,
    head_xx,head_tx, Matrix.one_apply, ite_eq_right (Ne.symm h),christ_null]
  simp [p.zero_left,p.zero_right,p.jet.comm i.succ 3,EE.half]

end Poise

lemma swirl_time (z f x) : Tide.swirl z f x 0 0 = f (rot z x) 0 0 := by
  have c (i) : rotM z i 0 = if i = 0 then 1 else 0 := by fin_cases i <;> rfl
  simp [Tide.swirl,Matrix.mul_apply,c]

lemma orbit_space [AxK.Theory] (x i) :
    ksp (rot K.pi x) i = if i = 2 then ksp x i else -ksp x i := by
  rw [ksp_rot]
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,turntable,Fin.sum_univ_three]

private lemma signal_formula (D : Fin 3 → Fin 3 → K) (h : ∀ i j, D i j = D j i)
    (v A : KV 3) (z : A 2 = 0) (e : ∀ i, i ≠ 2 → A i = D 2 i) :
    let w := fun i => if i = 2 then v i else -v i
    let q := fun y : KV 3 => ∑ i, ∑ j, (y i * y j) * (2⁻¹ * D i j)
    2⁻¹ * (q v - q w) = Tide.signal A v := by
  simp [Tide.signal,dotProduct,Fin.sum_univ_three,z,e,h 0 2,h 1 2]
  ring

namespace Poise
variable [ArcTheory] [Cal.ZoomTheory] [AxK.Theory] {g : Field4} (p : Poise g)
include p

lemma signal (x) :
    Tide.minus (twin g) x 0 0 = Tide.signal (flicker g) (ksp x) := by
  simp only [Tide.minus, Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply,smul_eq_mul,
    Matrix.sub_apply,swirl_time,p.poly, Matrix.sum_apply,orbit_space]
  exact signal_formula _ (fun i j => by rw [p.jet.comm]) _ _ (twigs_zero _) p.cross

lemma quadratic {L} (h : ∀ n : KS2, Price L ((twin g - Tide.sea) (ktx 0 n.1))) :
    Tide.Quadratic L (flicker g) (twin g) where
  poly := ⟨_,p.poly⟩
  symm := p.symm
  even := p.even
  eqn := p.eqn
  close := h
  electric _ := by rw [p.signal, ksp_ktx]

lemma gentle (x) : difZ g 0 x = 0 := by
  change p.nice.difZLinear x = _
  rw [resolve_linear]
  change ∑ i, x i • difZ g 0 (Pi.single i 1) = _
  simp [← dm_dif p.nice, p.serene]

variable {a b : ℝ} (h : Hol g (disc a 0)) (cheap : ∀ x ∈ disc a 0, Price 0 (g x))
include h cheap

lemma taylor (e : a < b) {x} (hx : Price b x) :
    Price (3*(b-a)) (g x - keta 4 - twin g x) := by
  have u : x ∈ disc a 0 := by
    change High _ (_ - _); rw [sub_zero]; exact hx.high e
  have v := h.price_taylor_disc cheap u (show Price b _ by simpa) 3
  simpa [Finset.sum_range_succ,Nat.factorial, iterZ_one,p.gentle,p.center,
    ←sub_sub,twin] using v

lemma near (e : a < b) {x} (hx : Price b x) : Price (2*(b-a)) (g x - keta 4) := by
  have u : x ∈ disc a 0 := by
    change High _ (_ - _); rw [sub_zero]; exact hx.high e
  have v := h.price_taylor_disc cheap u (show Price b _ by simpa) 2
  simpa [Finset.sum_range_succ, iterZ_one,p.gentle,p.center] using v

end Poise
end

/-! ## Sea comparison -/

section
variable [Zoom] [ArcTheory] [ElemTheory]

lemma sine (a : ℝ) (ha : 0 < a) {x : K} (hx : Price a x) :
    Price (4*a) (x.sin - (x - x^3/6)) := by
  have p1 (y) : iterZ 1 K.sin y (fun _ => x) = y.cos * x := by
    rw [iterZ_one]; exact HasDifZ.id.sin.difZ
  have p2 (y) : iterZ 2 K.sin y (fun _ => x) = - y.sin * x * x := by
    rw [iterZ_succ]
    simp only [p1]
    simpa using ((HasDifZ.id (x:=y) (v:=x)).cos.mul (.const x)).difZ
  have p3 : iterZ 3 K.sin 0 (fun _ => x) = -x*x*x := by
    rw [iterZ_succ]
    simp only [p2]
    simpa using ((((HasDifZ.id (x:=0) (v:=x)).sin.neg.mul (.const x)).mul (.const x))).difZ
  have r := (hol_sin 0).price_taylor_disc (fun _ _ => Price.sin _)
    (show x ∈ disc 0 0 from show High _ _ by rw [sub_zero]; exact hx.high ha)
    (show Price a _ by simpa) 4
  norm_num [Finset.sum_range_succ, Nat.factorial, p1,p2,p3] at r
  convert r using 1
  ring

lemma sine_sq {a : ℝ} (ha : 0 < a) {x : K} (hx : Price a x) :
    Price (5*a) (x.sin^2 - (x^2 - x^4/3)) := by
  have s : Price a x.sin := by simpa using Price.sin_sub (b:=0) (a:=x) (by simpa)
  rw [show _ - (x^2 - x^4/3) = (x.sin-(x-x^3/6))*(x.sin+x-x^3/6)+x^6/36 by ring]
  zprice [hx,s,sine a ha hx, ha]

lemma sine_ratio {a : ℝ} (ha : 0 < a) {x : K} (hx : ExactPrice a x) :
    Price (3*a) ((x.sin/x)^2 - 1 + x^2/3) := by
  rw [show (x.sin/x)^2 - 1 + x^2/3 = (x.sin^2 - (x^2 - x^4/3))/x^2 by
    have := hx.ne_zero; field_simp; ring]
  zprice [hx, sine_sq ha hx.price]

lemma sine_ratio' {a : ℝ} (ha : 0 < a) {x : K} (hx : Price a x) :
    Price (4*a) (x.sin^2 - x^2) := by
  rw [show x.sin^2 - x^2 = (x.sin^2 - (x^2-x^4/3)) - x^4/3 by ring]
  zprice [hx, sine_sq ha hx, ha]

variable [AxK.Theory]
open KerrK (square)

def floatV (n : KS2) : KV 4 := ktx 0 n.1

def raftM (n) := (1 - square dt - square (floatV n))

lemma eta_dt : keta 4 = 1 - (2:K) • square dt := by
  rw [eta_head]
  have d (i) : dt (Fin.succ i) = 0 := by fin_cases i <;> rfl
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    norm_num [KerrK.square,Matrix.vecMulVec,dt_zero,d,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]

lemma sea (n) : Tide.sea (floatV n) = keta 4 - (3⁻¹:K) • raftM n := by
  simp only [Tide.sea, floatV,ksp_ktx,n.2,eta_dt,raftM]
  module

lemma eta_price : Price 0 (keta 4) := by
  rw [eta_head]; exact head_price (.neg .one) .one

lemma float_price (n) : Price 0 (floatV n) := .ktx .zero (KSph.price_zero n)

lemma square_price {x} (h : Price 0 x) : Price 0 (square x) :=
  fun i j => pmull (h i) (h j)

lemma raft_price (n) : Price 0 (raftM n) := by
  have d : Price 0 dt := by
    intro i; fin_cases i; exact Price.one
    all_goals exact Price.zero
  exact (.sub (.sub .one (square_price d)) (square_price (float_price n)))

lemma sea_price (n) : Price 0 (Tide.sea (floatV n)) := by
  rw [sea]
  exact eta_price.sub (psmull (by zprice []) (raft_price n))

lemma float_rad (n) : srad (floatV n) = 1 := by
  rw [srad,floatV,ksp_ktx,n.2,K.sqrt_one]

lemma marine_formula (x : K) (n) :
    keta 4 + ((x.sin/x)^2 - 1) • raftM n -
        x.cos^2 • (keta 4 + x^2 • Tide.sea (floatV n)) =
      (x.sin^2 - x^2) • keta 4 + ((x.sin/x)^2 - 1 + x^2/3) • raftM n +
      (x.sin^2*x^2) • Tide.sea (floatV n) := by
  rw [show x.cos^2 = 1 - x.sin^2 from eq_sub_of_add_eq' (K.sin_sq_add_cos_sq x), sea]
  module

lemma marine [Transit] (n) {a : ℝ} (ha : 0 < a) {x : K} (hx : ExactPrice a x) (pos : 0 < x) :
    Price (3*a) (emptyMetric (x • floatV n) -
      factor (x • floatV n)^2 • (keta 4 + x^2 • Tide.sea (floatV n))) := by
  have r : srad (x • floatV n) = x := by rw [rad_smul, abs_of_pos pos,float_rad,mul_one]
  have b : x • floatV n ∈ hall 0 := hall_of_high (r.symm ▸ hx.price.high ha)
  have d : dr (x • floatV n) = floatV n := by
    rw [dr,r,ksp_smul,inv_smul_smul₀ hx.ne_zero,floatV,ksp_ktx]
  rw [Transit.formula b (by rw [r]; exact hx.ne_zero),factor,r,d,← raftM,marine_formula]
  have s : Price a x.sin := by simpa using Price.sin_sub (b:=0) (a:=x) (by simpa using hx.price)
  exact ((psmull (sine_ratio' ha hx.price) eta_price).mono (by linarith) |>.add
    (psmull (sine_ratio ha hx) (raft_price n))).add
      (psmull (by zprice [ha,hx,s]) (sea_price n))
end

/-! ## Application to the spring -/

namespace Shuttle
variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]
variable [KmanTheory] [PaletteTheory] [Transit]
variable [SecNorm] [SolverOps] [SolverTheory]
variable [WAction.Theory] [Collar.Theory] [EE.Theory]
variable [PictureTheory] [Kin.CovTheory]
variable [Hyp.API] [Hyp.ZoomAPI] [Collar.ShiftAPI]
variable [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory]
variable [SS.EarOpsTheory]
variable (R : Shuttle)

abbrev horn (i) := twin (R.refPane i)
abbrev twig (i) := flicker (R.refPane i)

lemma glow_zero : 0 ∈ glow := axis_zero ▸ axis_glow _

lemma near_glow : ∀ᶠ x in nhdsZ 0, x ∈ glow :=
  ⟨0, fun _ h => thick_glow ⟨_, glow_zero,h⟩⟩

lemma poise (i) : Poise (R.refPane i) where
  air := (R.good_spring i).air (glow_lt glow_zero)
  mirror := near_glow.mono fun _ h => R.ref_mirror i h
  center := axis_zero ▸ R.ref_axis _ _
  calm := R.ref_flat _

lemma stage_hol (i) : Hol (R.refPane i) (disc (2*R.k) 0) :=
  (R.good_spring i).raw_regular.hol _ glow_zero

lemma stage_price (i) : ∀ x ∈ disc (2*R.k) 0, Price 0 (R.refPane i x) :=
  fun _ h => (R.good_spring i).raw_cost
    (thick_glow ⟨_, glow_zero,High.mono h (by fare)⟩)

lemma horn_scale (i) (a : K) (x) : R.horn i (a • x) = a^2 • R.horn i x :=
  Twin.scale (R.poise i).nice ..

lemma horn_space (i) {x y} (h : ksp x = ksp y) : R.horn i x = R.horn i y := by
  rw [horn,(R.poise i).poly,(R.poise i).poly,h]

lemma horn_approx {p : ℝ} (e : 2*R.k < p) (i) {x} (hx : Price p x) :
    Price (3*(p-2*R.k)) (R.refPane i x - keta 4 - R.horn i x) :=
  (R.poise i).taylor (R.stage_hol _) (R.stage_price _) e hx

lemma spring_near {p : ℝ} (e : 2*R.k < p) (i) {x} (hx : Price p x) :
    Price (2*(p-2*R.k)) (R.refPane i x - keta 4) :=
  (R.poise i).near (R.stage_hol _) (R.stage_price _) e hx

lemma horn_close (i n) :
    Price (lumen/10) (R.horn i (floatV n) - Tide.sea (floatV n)) := by
  let d := lumen/8
  have ed : 0 < d := by unfold d; fare
  let z := mon d
  have vz : ExactPrice d z := .mon _
  let x := z • floatV n
  have hx : Price d x := psmull vz.price (float_price n)
  have g : x ∈ glow := thick_glow ⟨_,glow_zero, show High _ _ by
    rw [sub_zero]; exact hx.high ed⟩
  have a := phys_price g (marine n ed vz (mon_pos _))
  rw [smul_sub,inv_smul_smul₀ (pow_ne_zero _ (factor_high g).ne_zero)] at a
  have b := (R.good_spring i).raw_gap g
  have j := Price.sub_trans (b.mono (by unfold d; fare)) a
  rw [← sub_sub] at j
  have c := R.horn_approx (by unfold d; fare) i hx
  have k := Price.sub_trans c.sub_symm (j.mono (by fare))
  rw [show x = z • floatV n from rfl, R.horn_scale, ←smul_sub] at k
  have p := (vz.inv.pow 2).price.smul k
  rw [inv_pow,inv_smul_smul₀ (pow_ne_zero _ vz.ne_zero)] at p
  exact p.mono (by unfold d; norm_num; fare)

lemma horn_top {L} (h : L ≤ lumen/10) (i) : Tide.Quadratic L (R.twig i) (R.horn i) :=
  (R.poise i).quadratic (fun _ => (R.horn_close i _).mono h)

lemma horn_unit (i n) : Price 0 (R.horn i (floatV n)) :=
  recover ((R.horn_close i n).mono (by fare)) (sea_price n)

lemma horn_lifts : LiftsOn (Function.uncurry R.horn) Set.univ := by
  apply (LiftsOn.const _).smul
  apply LiftsOn.iterZ_family _ (fun i _ => R.stage_hol i.1) (.const _) (.pi fun _ => LiftsOn.id.snd)
  change LiftsOn (fun z : (Mark × KV 4) × KV 4 => Function.uncurry R.refPane (z.1.1,z.2)) _
  exact R.ref_joint.liftsOn.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
    (fun _ h => ⟨Set.mem_univ _, thick_glow ⟨_, glow_zero, High.mono h.2 (by fare)⟩⟩)

lemma horn_hol (i) :
    Hol (Function.uncurry R.horn) (disc (2*R.k) i ×ˢ Set.univ) := by
  apply (Hol.const _).smul
  let U := disc (2*R.k) i ×ˢ (Set.univ : Set (KV 4))
  have h := (R.ref_joint.hol (i,0) ⟨Set.mem_univ _, glow_zero⟩).hol_iterZ
    (.disc ..) 2
  have v : Hol (fun p => (fun _ : Fin 2 => ((0 : Mark),p.2))) U :=
    fun _ s _ _ => (Arc.const _).pair s.snd
  refine (h.comp ((Hol.id.fst.pair (.const 0)).pair v)
    (fun _ e => ⟨mem_kBall_prod.mpr ⟨e.1, mem_disc_self⟩, Set.mem_univ _⟩)).congr ?_
  rintro ⟨j,x⟩ -
  exact (iterZ_change (P:=fun y => (j,y)) (fun _ _ _ => by simp)
    (Function.uncurry R.refPane) 0).symm

lemma horn_cycle {z} (hz : IntK z) (i) : R.horn (i+R.cycle z) = R.horn i := by
  have e : R.refPane (i+R.cycle z) =ᶠ[nhdsZ 0] R.refPane i :=
    ⟨R.k, fun _ h => R.ref_cycle hz (axis_disc ((axis_zero.symm ▸ h))) i⟩
  funext
  rw [horn,horn,twin,twin, iterZ_congr e]

lemma horn_angle (i β x) :
    R.horn (i+(0,β)) x = dye (rotM β) (R.horn i (rot β x)) := by
  let P := (rotM β).mulVecLin
  have e : R.refPane (i+(0,β)) =ᶠ[nhdsZ 0] (fun y => dyeLinear (rotM β) (R.refPane i (P y))) :=
    near_glow.mono fun y h => (R.ref_angle i β h).trans (by rw [←rotM_mulVec]; rfl)
  have n : HolAt (fun y => R.refPane i (P y)) 0 :=
    (show HolAt (R.refPane i) (P 0) by rw [map_zero]; exact (R.poise i).nice).comp
      ⟨0,Hol.id.linear P⟩
  rw [horn,twin,iterZ_congr e, n.iterZ_linear,iterZ_linear,map_zero,
    ← map_smul, ←rotM_mulVec]
  rfl

lemma twig_zero (i) : R.twig i 2 = 0 := twigs_zero _

def mast (j : Fin 3) : KV 4 := ktx 0 (Pi.single 2 1 + Pi.single j 1)

lemma twig_read (i j) :
    R.twig i j = 2⁻¹ * (R.horn i (mast j) 0 0 - R.horn i (rot K.pi (mast j)) 0 0) := by
  have h : Tide.minus (R.horn i) (mast j) 0 0 = Tide.signal (R.twig i) _ :=
    (R.poise i).signal (mast j)
  rw [Tide.minus,Pi.smul_apply,Pi.sub_apply,Matrix.smul_apply,Matrix.sub_apply,swirl_time] at h
  rw [← smul_eq_mul,h,Tide.signal,mast,ksp_ktx]
  by_cases e : 2 = j
  · subst j; simp [R.twig_zero]
  · simp [e,R.twig_zero]

lemma twig_regular : RegularZ (2*R.k) R.twig Set.univ := by
  have h (x) : RegularZ (2*R.k) (fun i => R.horn i x) Set.univ :=
    let f := Function.uncurry R.horn
    show RegularZ _ (fun i => f (i,x)) _ from
    ⟨R.horn_lifts.comp (LiftsOn.id.pair (.const x)) (fun _ _ => Set.mem_univ _),
     fun i _ => (R.horn_hol i).comp (Hol.id.pair (.const x)) (fun _ e => ⟨e,Set.mem_univ _⟩)⟩
  have m (x) : RegularZ (2*R.k) (fun i => R.horn i x 0 0) Set.univ :=
    RegularZ.apply (RegularZ.apply (h x) 0) 0
  refine .pi fun j => ?_
  simp only [R.twig_read]
  exact (RegularZ.const _).mul ((m _).sub (m _))

lemma twig_cycle {z} (hz : IntK z) (i) :
    R.twig (i+R.cycle z) = R.twig i := by
  funext; rw [R.twig_read,R.twig_read,R.horn_cycle hz]

lemma twig_price (i) : Price (lumen - c 121 * R.k) (R.twig i) := by
  have h := observe_price (R.rose_cost i) (R.response.lamp_price (R.hand i))
  rw [← R.ref_flash] at h
  have g := (Price.mon lumen).smul h
  rw [mon_neg, smul_inv_smul₀ (mon_pos _).ne', neg_mul, ←sub_eq_add_neg] at g
  intro j
  rw [twig,flicker,twigs]
  split
  · exact Price.zero
  exact pmulr (.neg (.ofNat _)) (g.fst 2 j)

def nest (t : K) := (Spectrum.observe R.Q (optic R.g₀ t)).1

lemma twigs_turn (z : K) (M) :
    twigs ((turntable z)ᵀ * M * turntable z) = (turntable z)ᵀ *ᵥ twigs M := by
  have e (i) : ((turntable z)ᵀ * M) 2 i = M 2 i := by
    simp [Matrix.mul_apply,Fin.sum_univ_three,turntable]
  ext i
  rw [twigs,Matrix.mul_apply]
  simp only [twigs,e,Matrix.mulVec,dotProduct,
    Fin.sum_univ_three,Matrix.transpose_apply]
  fin_cases i <;> simp [turntable] <;> ring

lemma twig_nest (i) :
    R.twig i = (turntable (R.bearing i))ᵀ *ᵥ twigs (R.nest (R.hand i)) := by
  rw [twig,flicker,←axis_zero,R.ref_flash_axis]
  simp only [spring,axis_time,zero_div,add_zero,mul_zero,neg_zero,turn_zero,mul_one]
  rw [rose,←observe_mul,← twigs_turn]; rfl

lemma twig_dot (i) :
    R.twig i ⬝ᵥ R.twig i =
      twigs (R.nest (R.hand i)) ⬝ᵥ twigs (R.nest (R.hand i)) := by
  rw [R.twig_nest, Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec,mul_eq_one_comm.mp (turn_orth _), Matrix.one_mulVec]

lemma twig_repeat {z} (hz : IntK z) {i j : Mark} (h : j.1 = i.1 + (R.cycle z).1) :
    R.twig j ⬝ᵥ R.twig j = R.twig i ⬝ᵥ R.twig i := by
  rw [← R.twig_cycle hz i, R.twig_dot, R.twig_dot]
  have : R.hand j = R.hand (i+R.cycle z) := by rw [hand,h]; rfl
  rw [this]

lemma twigs_ge (M : KMat 3 3) {j} (hj : j ≠ 2) : |M 2 j| ≤ K.sqrt (twigs M ⬝ᵥ twigs M) := by
  let v := twigs M
  have p : (v j)^2 ≤ v ⬝ᵥ v := by
    rw [sq]
    exact Finset.single_le_sum (f:=fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  rw [show v j = (-2)*M 2 j by exact ite_eq_right hj] at p
  apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
  change _ ≤ (v ⬝ᵥ v).sqrt ^ 2
  rw [sq_abs, K.sq_sqrt ((sq_nonneg _).trans p)]
  exact le_trans (by nlinarith) p

lemma twig_low {p q : ℝ} (e : p < q)
    (h : ∃ t j, j ≠ 2 ∧ ¬ High p (R.nest t 2 j)) :
    ∃ s, mon q ≤ K.sqrt (R.twig (s,0) ⬝ᵥ R.twig (s,0)) := by
  obtain ⟨t,j,j2,h⟩ := h
  refine ⟨R.clock 1 t, ?_⟩
  rw [R.twig_dot, show R.hand (R.clock 1 t,0) = t from R.lab_clock .one _]
  apply le_trans _ (twigs_ge _ j2)
  exact le_of_not_gt fun ht => h (((Price.mon q).high e).of_abs_le
    (ht.le.trans (le_abs_self _)))

end Shuttle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
