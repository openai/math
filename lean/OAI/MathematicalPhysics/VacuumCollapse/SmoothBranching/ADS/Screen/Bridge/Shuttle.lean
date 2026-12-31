module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Drift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SweepBrace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Time
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Checking the second-order equations

Vacuum, and both variational screen conditions, for the
coefficient extracted in `Drift`. Each calculation works on compact
parts of the pilot end; for the field equations we then propagate
down the end by stationarity and the sentry principle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Shuttle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RealArith
open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix
open Cal KCanvas Ext.EE.Spot Neck Ext.G

/-! ## Vacuum condition -/

namespace Ghost
open scoped DualNumber
variable [Request] [Design] [Block] [ArcTheory]

abbrev cheap := -100*lumen
abbrev sharp := 3*life-100*lumen

section
variable {A : Type} [Ring A] [Algebra K A] [Prices A] [PriceGroup A] [PriceMul A]
variable [PriceSMul K A]
variable {a b x c d y : A}

structure Fit (a b x : A) : Prop where
  base : Price 0 a
  dot : Price cheap b
  cut : Price sharp (x - (a + ftn^2 • b))

lemma fit_exact (h : Price 0 a) (k : Price cheap b) : Fit a b (a + ftn^2 • b) :=
  ⟨h,k,by rw [sub_self]; exact Price.zero⟩

lemma Fit.model (h : Fit a b x) : Price 0 (a + ftn^2 • b) :=
  h.base.add ((((Price.mon life).pow 2).smul h.dot).mono (by push_cast; price []))

lemma Fit.price (h : Fit a b x) : Price 0 x :=
  recover (h.cut.mono (by price [])) h.model

lemma Fit.mul (h : Fit a b x) (k : Fit c d y) : Fit (a*c) (a*d+b*c) (x*y) := by
  refine ⟨pmulr h.base k.base,(pmulr h.base k.dot).add (pmull h.dot k.base),?_⟩
  have u := pmull h.cut k.price
  have v := pmulr h.model k.cut
  rw [sub_mul] at u
  rw [mul_sub] at v
  refine (u.sub_trans v).sub_trans ?_
  rw [add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,smul_add,
    ← add_assoc,← add_assoc, add_sub_cancel_left]
  exact ((((Price.mon life).pow 2).smul h.dot).mul
    (((Price.mon life).pow 2).smul k.dot)).mono (by push_cast; price [])

end

lemma scalar_const {a : K} (h : Price 0 a) : Fit a 0 a := by
  simpa using fit_exact h Price.zero

lemma scalar_add {a b x c d y : K} (h : Fit a b x) (k : Fit c d y) :
    Fit (a+c) (b+d) (x+y) :=
  ⟨h.base.add k.base,h.dot.add k.dot,by
    rw [smul_add,add_add_add_comm,add_sub_add_comm]
    exact h.cut.add k.cut⟩

lemma scalar_neg {a b x : K} (h : Fit a b x) :
    Fit (-a) (-b) (-x) :=
  ⟨h.base.neg,h.dot.neg,by simpa only [smul_neg,sub_eq_add_neg,neg_add] using h.cut.neg⟩

def ghost : EE.Rel K[ε] K where
  r _ z x := Fit z.fst z.snd x
  mono h _ := h
  add h k := scalar_add h k
  mul h k := Fit.mul h k
  neg h := scalar_neg h
  zero := scalar_const .zero
  one := scalar_const .one
  half := by
    rw [EE.half_duo]
    apply scalar_const
    change Price 0 (EE.half : K)
    rw [EE.half,map_inv₀,map_ofNat]
    zprice []

variable {a b x : KMat 4 4}

lemma matrix_iff {n} : ghost.mat n (EE.duoM a b) x ↔ Fit a b x :=
  ⟨fun h => ⟨fun i j => (h i j).base,fun i j => (h i j).dot,fun i j => (h i j).cut⟩,
    fun h i j => ⟨h.base i j,h.dot i j,h.cut i j⟩⟩

lemma Fit.inv (h : Fit a b x) (ha : ExactPrice 0 a.det) (hx : ExactPrice 0 x.det) :
    Fit a⁻¹ (EE.linInv a⁻¹ b) x⁻¹ := by
  have p : Price 0 a⁻¹ := by simpa using h.base.matrix_invZ ha.low
  have q : Price 0 x⁻¹ := by simpa using h.price.matrix_invZ hx.low
  have d : Price cheap (EE.linInv a⁻¹ b) := (pmull (pmulr p h.dot) p).neg
  have n : a⁻¹ * a = 1 := Matrix.nonsing_inv_mul _ ha.ne_zero.isUnit
  have z : a⁻¹ * b + EE.linInv a⁻¹ b * a = 0 := by
    rw [EE.linInv,EE.raise,neg_mul,mul_assoc _ _ a,n,mul_one,add_neg_cancel]
  have g := pmull ((fit_exact p d).mul h).cut.sub_symm q
  rw [z,n,smul_zero,add_zero,sub_mul,one_mul,mul_assoc,
    Matrix.mul_nonsing_inv _ hx.ne_zero.isUnit,mul_one] at g
  exact ⟨p,d,g⟩

lemma ghost_Λ : ghost.r 0 (EE.duo 0 (-3)) (-3*ftn^2) := by
  have d : Price cheap (-3:K) := by zprice []
  rw [mul_comm]
  change Fit 0 (-3:K) (ftn^2 • _)
  simpa only [zero_add] using fit_exact Price.zero d

lemma peel (h : Fit 0 b 0) : Price (0.4 * life) b := by
  have q := (show Price (-(2*life)) ((ftn^2)⁻¹) by zprice []).smul h.cut.sub_symm
  rw [zero_add,sub_zero,inv_smul_smul₀ (pow_ne_zero _ (mon_pos _).ne')] at q
  exact q.mono (by price [])

end Ghost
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

open Ghost

section
variable {g h k : Field4} {x : KV 4}

def sun (i : Fin 4) : KV 4 := Pi.single i 1

lemma sun_price (i : Fin 4) : Price 0 (sun i) := by
  intro j
  rw [sun,Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

lemma dm_iter (ng : HolAt g x) (i) : dm g x i = iterZ 1 g x (fun _ => sun i) := by
  rw [dm_dif ng,iterZ_one]; rfl

lemma ddm_iter (ng : HolAt g x) (i j) :
    ddm g x i j = iterZ 2 g x (Fin.cases (sun i) (fun _ => sun j)) := by
  have n := niceM_zoom.mpr ng
  rw [ddm,dm_dif (niceM_zoom.mp (nice_dm n j)),iterZ_succ,Fin.cases_zero]
  exact difZ_congr (n.eventually.mono fun _ m => dm_iter (niceM_zoom.mp m) j) _

structure Letters (x : KV 4) (g h k : Field4) : Prop where
  gn : HolAt g x
  hn : HolAt h x
  kn : HolAt k x
  fit : ∀ n ≤ 2, ∀ v, Price 0 v →
    Fit (iterZ n g x v) (iterZ n h x v) (iterZ n k x v)

lemma extract (l : Letters x g h k)
    (D : ExactPrice 0 (g x).det) (D' : ExactPrice 0 (k x).det)
    (e : einstein 0 g x = 0) (e' : einstein (-3*ftn^2) k x = 0) :
    Price (0.4*life) (linEinstein 0 g h x - (3:K) • g x) := by
  have m : Fit (g x) (h x) (k x) := l.fit 0 (by decide) Fin.elim0 (fun i => i.elim0)
  have t (i) : Fit (dm g x i) (dm h x i) (dm k x i) := by
    rw [dm_iter l.gn,dm_iter l.hn,dm_iter l.kn]
    exact l.fit _ (by decide) _ (fun _ => sun_price _)
  have u (i j) : Fit (ddm g x i j) (ddm h x i j) (ddm k x i j) := by
    rw [ddm_iter l.gn,ddm_iter l.hn,ddm_iter l.kn]
    refine l.fit _ (by decide) _ (Fin.cases (sun_price _) (fun _ => sun_price _))
  have z := ghost.einstein ghost_Λ (matrix_iff.mpr m) (matrix_iff.mpr (m.inv D D'))
    (fun i => matrix_iff.mpr (t i)) (fun i j => matrix_iff.mpr (u i j))
  unfold einstein at e e'
  rw [EE.einstein_duo',e,e',matrix_iff,neg_smul,← sub_eq_add_neg] at z
  exact peel z

end

variable {R : Shuttle} {x : KV 4} {d : ℝ}

lemma letters (H : R.Hoop d x) (hx : x ∈ R.yard) (hd : d ≤ lumen) (ht : x 0 = 0) (i) :
    Letters x R.q.g (R.fog i) (R.reading i) := by
  have s : disc R.w x ⊆ discAF R.w x :=
    by rw [discAF_eq H.rad]; exact disc_anti (by rarith [H.nonneg])
  have a := (R.pilot_hol hx.1).mono s
  have b := ((R.fog_reg i).hol x hx.1).mono s
  have c := (reading_analytic hx i).mono s
  refine ⟨⟨_,a⟩,⟨_,b⟩,⟨_,c⟩,?_⟩
  have Y (y) (hy : y ∈ disc R.w x) :=
    H.box_hoop (H.box0 (disc_anti (by rarith [H.nonneg,R.wpos]) hy))
  have g (y) (hy : y ∈ disc R.w x) :
      Price (3*life-10*lumen) (R.reading i y - (R.q.g y + ftn^2 • R.fog i y)) := by
    rw [←sub_sub]
    refine (Y y hy).fit (yard_disc hx hy) hd ?_ i
    have h := (mem_disc.mp hy).price.apply 0
    rw [Pi.sub_apply,ht,sub_zero] at h
    exact h.mono (by fare)
  intro n hn v hv
  have f : -(2*R.w) ≤ (n:ℝ)*(0-R.w) := by
    rw [zero_sub,mul_neg]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) R.wpos.le)
  constructor
  · exact (R.facts.g.jet hx.1 H.rad n hn v hv).mono
      (by simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) n) H.nonneg)
  · exact (b.price_iterZ_disc' (fun y h => fog_price (yard_disc hx h).1 (Y y h).rad i)
      mem_disc_self n hv).mono (by unfold cheap; rarith [R.size,f,hd])
  · have t := (Hol.const (ftn^2)).smul b
    have z := (c.sub (a.add t)).price_iterZ_disc' g mem_disc_self n hv
    rw [HolAt.iterZ_sub ⟨_,c⟩ ⟨_,a.add t⟩,HolAt.iterZ_add ⟨_,a⟩ ⟨_,t⟩,
      HolAt.iterZ_const_smul ⟨_,b⟩] at z
    exact z.mono (by unfold sharp; rarith [R.size,f])

variable (R)
def fault (i) (x : KV 4) :=
  linEinstein 0 R.q.g (R.fog i) x - (3:K) • R.q.g x
variable {R}

lemma fault_local (H : R.Hoop d x) (hx : x ∈ extAF R.w)
    (hd : d ≤ lumen) (ht : x 0 = 0) (i) :
    Price (0.4*life) (R.fault i x) := by
  have y : x ∈ R.yard := ⟨hx,H.high⟩
  refine extract (letters H y hd ht i) (R.facts.det hx).2 (reading_det y i) ?_ (reading_air y i).eqn
  have r := R.worthy.ricci x hx
  unfold ricci at r
  rw [einstein,EE.einstein,EE.scalar,r]
  simp [EE.pair]

variable (R)

lemma ear_ops : SS.EarOps R.q R.w R.w 1 :=
  SS.EarOpsTheory.ops ⟨R.worthy.toGood,le_rfl⟩ R.wpos.le le_rfl le_rfl

lemma load_ear (i) : Ear R.w R.w 1 0 (linEinstein 0 R.q.g (R.fog i)) :=
  (R.ear_ops.A_ear (R.fog_ear i)).1

lemma fault_rest (hx : x ∈ extAF R.w) (i) : R.fault i (rest x) = R.fault i x := by
  rw [fault,fault,show rest x = shiftT (-(x 0)) x by rw [shiftT,add_neg_cancel]; rfl,
    (R.load_ear i).sta x hx,(R.worthy.toric x hx).time]

lemma pilot_end (n) : End (fun z => R.q.g (chord 0 n z)) := by
  refine (((Both.id Gap.zero).smul (R.ear_ops.metric.neck n)).add (Both.const Gap.zero (keta 4)))
    |>.congr (fun z h => ?_)
  dsimp only
  rw [Ear.ray,neg_neg,zpow_one,one_div,smul_smul,mul_inv_cancel₀ h.1.ne',one_smul]
  exact sub_add_cancel _ _

lemma fault_end (i n) : End (fun z => R.fault i (chord 0 n z)) := by
  refine Both.sub ?_ ((R.pilot_end n).const_smul 3)
  refine ((R.load_ear i).neck n).congr (fun z h => ?_)
  rw [Ear.ray,neg_zero,zpow_zero,one_smul,one_div]; rfl

lemma fault_price (hx : x ∈ extAF R.w) (i) : Price (0.4*life) (R.fault i x) := by
  obtain ⟨d,hd,e⟩ := exists_cost R.wpos.le hx
  rw [←R.fault_rest hx]
  rcases hd.eq_or_lt with rfl | p
  · have H : R.Hoop 0 x := ⟨le_rfl,by fare,e⟩
    exact fault_local (H.same (rest_rad _))
      (yard_same ⟨hx,H.high⟩ (rest_rad _)).1 (by fare) rfl i
  · rw [← chord_zero]
    refine (R.fault_end i _).sentinel_end ?_ _ ⟨back_pos hx,(back_price e).price.high p,
      by rw [zero_div]; exact High.zero⟩
    intro q hq
    refine ⟨lumen,by fare,fun z h c => ?_⟩
    obtain ⟨v,a⟩ := exists_exact h.1.ne'
    have l := not_le.mp (a.price_iff.not.mp c)
    have b : R.Bead v z := ⟨h.1,a,h.2.1.lt a.low,by rarith [R.size,l]⟩
    exact (fault_local (b.hoop ..) (chord_yard b.mem ..).1 l.le rfl i).mono hq.le

/-! ## Variational screen conditions -/

variable [BraceTheory]
open Kin Kiosk

section
variable {w : ℝ} {P : K} {a b : Pair}

lemma wide_sub (h : Wide P w a) (k : Wide P w b) : Wide P w (a-b) where
  bulk := {
    reg := h.bulk.reg.sub k.bulk.reg
    per := fun _ x _ y => congrArg₂ (· - ·) (h.bulk.per _ x _ y) (k.bulk.per _ x _ y)
    scan := fun _ _ x => (h.bulk.scan _ _ x).sub (k.bulk.scan _ _ x) }
  screen := {
    reg := h.screen.reg.sub k.screen.reg
    per := fun t j y => congrArg₂ (· - ·) (h.screen.per t j y) (k.screen.per t j y)
    scan := fun t n => (h.screen.scan t n).sub (k.screen.scan t n) }
  sym _ x := (h.sym _ x).sub (k.sym _ x)

lemma wide_smul (h : Wide P w a) (z : K) : Wide P w (z • a) where
  bulk := {
    reg := (RegularZ.const z).smul h.bulk.reg
    per := fun _ x _ y => congrArg (z • ·) (h.bulk.per _ x _ y)
    scan := fun _ _ x => (Hol.const z).smul (h.bulk.scan _ _ x) }
  screen := {
    reg := (RegularZ.const z).smul h.screen.reg
    per := fun _ _ y => congrArg (z • ·) (h.screen.per _ _ y)
    scan := fun _ _ => (Hol.const z).smul (h.screen.scan ..) }
  sym _ x := (h.sym _ x).smul z

lemma short_add {T u v} (h : Kin.Short T u a) (k : Kin.Short T v b) (p : v ≤ u) :
    Kin.Short T v (a+b) :=
  ⟨fun _ x y => ((h.bulk _ x y).mono p).add (k.bulk _ x y),
   fun t x n => ((h.screen t x n).mono p).add (k.screen t x n)⟩

lemma brace_linear {p : Pilot} {u v} (ops : BraceOps p P)
    (ok : Reliable p P a) (zero : brace p a = 0)
    (w : Wide P p.width b)
    (s : Kin.Short 0 u (a-restPair p))
    (h : Kin.Short 0 v (a-restPair p-ftn^2 • b))
    (hu : 0 ≤ u) (hv : v ≤ 2*u) :
    Kin.Short 0 (v-braceFee p) (-(ftn^2 • dBrace p (restPair p) b)) := by
  have t := (ops.base ops.rest).quad ok hu s
  rw [zero,ops.zero,sub_self,zero_sub] at t
  have m := wide_smul w (ftn^2)
  have l := ops.lin ops.rest (wide_sub (wide_sub ok.wide ops.rest.wide) m)
  have f := (l.add m).symm
  rw [sub_add_cancel,(ops.lin ops.rest w).smul] at f
  have z := short_add t (l.cost h).1 (by rarith [hv])
  rwa [← f,neg_add_rev,neg_add_cancel_right] at z

lemma unscale {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceSMul K A]
    [PriceGroup A] {u} {x : A} (h : Price (2*life + u) (ftn^2 • x)) : Price u x := by
  have z := inv_mass_price.smul h
  rwa [inv_smul_smul₀ (pow_ne_zero _ (mon_pos _).ne'),neg_add_cancel_left] at z

end

/-! ### Reliable reading and period -/

lemma tick_reg : Bell R.P 0 R.tick :=
  (R.picture.knows.bell (KSph.toSph 0)).snd.fst

def jog (i : Mark) := -R.offset*ftn/R.tick (R.hand i)

lemma jog_price (i) : Price (6*life) (R.jog i) :=
  ((R.tiny.neg.mul (Price.mon life)).div (R.tick_price _).low).mono (by rarith)

lemma jog_lifts : Lifts R.jog :=
  ((LiftsOn.const (-R.offset*ftn)).mul
    ((R.tick_reg.lifts.comp R.hand_lifts (fun _ _ => Set.mem_univ _)).inv
      (fun _ _ => (R.tick_price _).ne_zero))).congr (fun _ _ => (div_eq_mul_inv ..).symm)

lemma jog_hol (i) : Hol R.jog (disc (2*R.k) i) := by
  intro j a m
  simp only [jog,div_eq_mul_inv]
  have t := (R.tick_reg.regularZ R.valid).hol (R.hand i) (Set.mem_univ _)
  exact (Arc.const _).mul
    ((t (R.hand_hol i a m) (fun _ h => R.hand_disc (m h))).inv
      (fun _ _ => (R.tick_price _).price) (R.tick_price _).low)

lemma bezel_eq (i T) : R.bezel i T = (R.shape (slid i T),1,R.jog (slid i T)) :=
  Prod.ext rfl (R.bezel_rates ..)

lemma bezel_read (i) :
    readK (R.bezel i) = fun z => (R.shape (slid i z.1) z.2,1,R.jog (slid i z.1)) :=
  funext fun z => by rw [readK,Knob.point,R.bezel_eq]

lemma bezel_lifts (i) : Lifts (readK (R.bezel i)) := by
  rw [R.bezel_read]
  have s : Lifts (fun z : K × KS2 => slid i z.1) :=
    (slid_lifts i).comp LiftsOn.id.fst (fun _ _ => Set.mem_univ _)
  exact (R.shape_lifts.comp (s.pair LiftsOn.id.snd) (fun _ _ => Set.mem_univ _)).pair
    ((LiftsOn.const _).pair (R.jog_lifts.comp s (fun _ _ => Set.mem_univ _)))

lemma bezel_scan (i T) : ScanK T 0 (R.bezel i) := by
  rw [ScanK,R.bezel_read]
  intro n
  exact (((R.shape_hol _ n).pair ((Hol.const _).pair (R.jog_hol _))).comp (slid_hol i)
    (R.slid_disc i T))

lemma bezel_shape_reg (i T n) :
    Hol (fun v => readK (R.bezel i) (T,v)) (kBall R.w n) := by
  rw [R.bezel_read]
  exact ((R.shape_reg (slid i T)).hol n (Set.mem_univ _)).pair (.const ((1:K),R.jog (slid i T)))

lemma bezel_reg (i) : RegularZ R.w (readK (R.bezel i)) Set.univ :=
  ⟨(R.bezel_lifts i).mono (Set.subset_univ _), fun z _ v a m =>
    arc_diag (fun x y => readK (R.bezel i) ((v x).1,(v y).2))
      (fun _ _ => R.bezel_shape_reg i _ z.2 a.snd (fun _ h => (mem_kBall_prod.mp (m h)).2))
      (fun _ _ => R.bezel_scan i z.1 _ a.fst
        (fun _ h => disc_anti R.wpos.le (mem_kBall_prod.mp (m h)).1))⟩

lemma reading_scan (i T) : ScanF T 0 (R.reading i) := by
  intro y hy v a m
  refine R.reading_motion (R.cabin_yard hy) (R.cabin_hoop hy) i (.const _)
    (fun _ _ => mem_disc_self) (a.ktx (.const _)) (fun _ h => ⟨?_,?_⟩)
  · exact (mem_disc.mp (m h)).mono (by fare)
  · rw [ksp_ktx,ksp_ktx,sub_self]
    exact High.zero

def spool (i : Mark) : Pair := (R.reading i,R.bezel i)

/-- Closure over `z` macro periods. -/
structure Loop (z : K) : Prop where
  pos : 0 < z
  int : IntK z
  yaw : IntK (R.yaw * z / 2)

def winding (z) := (R.cycle z).1 / ftn

lemma rotM_full {j} (h : IntK j) : rotM (j * (2*K.pi)) = 1 := by
  rw [← rotM_zero,rotM,rotM,K.sin_int_mul_two_pi h,K.cos_int_mul_two_pi h,K.sin_zero,K.cos_zero]

namespace Loop
variable {R} {z : K} (l : R.Loop z)
include l

lemma wind_pos : 0 < R.winding z :=
  div_pos (mul_pos (positive (R.lam_one.high (by fare))) (mul_pos K.pi_pos l.pos)) (mon_pos _)

lemma full {j} (h : IntK j) : rotM (R.cycle (z*j)).2 = 1 := by
  dsimp only [cycle]
  rw [show R.yaw * (K.pi * (z*j)) = (R.yaw*z/2*j) * (2*K.pi) by ring,
    rotM_full (l.yaw.mul h)]

lemma stamp (j) : ftn * (R.winding z * j) = (R.cycle (z*j)).1 := by
  rw [← mul_assoc,winding,mul_div_cancel₀ _ (mon_pos _).ne']
  dsimp only [cycle]
  ring

lemma reading_per (i) : PerF (R.winding z) (R.reading i) := by
  intro x hx j h
  have a := R.reading_aim (R.cabin_yard hx) i (R.winding z * j) (R.cycle (z*j)).2
  rw [l.stamp,Prod.mk.eta,R.reading_cycle (R.cabin_yard hx) (l.int.mul h),
    aim,← rotM_mulVec,l.full h,Matrix.one_mulVec,dye,Matrix.transpose_one,one_mul,mul_one] at a
  exact a.symm

lemma bezel_per (i) : PerK (R.winding z) (R.bezel i) := by
  intro T j h
  rw [R.bezel_eq,R.bezel_eq]
  have s : slid i (T + R.winding z * j) + (0,(R.cycle (z*j)).2) = slid i T + R.cycle (z*j) := by
    refine Prod.ext ?_ rfl
    dsimp only [slid,Prod.fst_add]
    rw [add_zero,mul_add,l.stamp,add_assoc]
  have a := l.int.mul h
  apply Prod.ext
  · funext n
    have t := R.shape_cycle a (slid i T) n
    rw [← s,R.shape_turn] at t
    have u : AxK.turn (R.cycle (z*j)).2 n = n := by
      apply Subtype.ext
      change ksp (rot _ _) = _
      rw [←rotM_mulVec,l.full h,Matrix.one_mulVec,ksp_ktx]
    rwa [u] at t
  · refine Prod.ext rfl ?_
    have t := congrArg R.hand s
    rw [R.hand_cycle a,hand,Prod.fst_add,add_zero,← hand] at t
    dsimp only
    rw [jog,jog,t,R.tick_reg.period _ _ a]

lemma reliable (i) : Reliable R.q (R.winding z) (R.spool i) where
  wide := {
    bulk := ⟨R.reading_reg i,l.reading_per i,R.reading_scan i⟩
    screen := ⟨R.bezel_reg i,l.bezel_per i,R.bezel_scan i⟩
    sym := fun _ hx => (reading_air (R.cabin_yard hx) i).metric.isSymm }
  cost := {
    bulk := fun _ hx => recover ((close (R.cabin_yard hx) i).mono R.kpos.le)
      (R.pilot_price (R.cabin_yard hx).1)
    screen := fun v => by
      rw [spool]
      dsimp only
      rw [R.bezel_read]
      exact ⟨(R.shape_price ..).mono (by fare),.one,(R.jog_price _).mono (by fare)⟩ }
  close _ hx := (close (R.cabin_yard hx) i).high R.kpos

end Loop

lemma brace_zero (i) : brace R.q (R.spool i) = 0 := by
  apply Prod.ext
  · funext x
    dsimp only [spool,brace,wing,Pi.neg_apply]
    rw [(R.screen_laws ..).1,Pi.zero_apply,smul_zero,neg_zero]
    rfl
  · exact funext fun T => (R.screen_laws ..).2

def peg (i : Mark) : Knob := ((ftn^2)⁻¹ • R.shape i,0)

def model (i : Mark) : Pair := (R.fog i, fun _ => R.peg i)

lemma peg_regular (i) : RegularZ R.w (R.peg i).1 Set.univ :=
  (RegularZ.const _).smul (R.shape_reg i)

lemma model_wide (i P) : Wide P R.w (R.model i) :=
  BraceTheory.wide_station P R.wpos.le (R.fog_reg i) (R.fog_ear i).sta
    (fun _ h => R.fog_symm h i) (R.peg_regular i)

lemma read_gap (i t n) :
    readK (R.spool i - restPair R.q).2 (t,n) = (R.shape (slid i t) n,0,R.jog (slid i t)) := by
  change readK (R.bezel i) _ - (0,1,0) = _
  rw [R.bezel_read,Prod.mk_sub_mk,Prod.mk_sub_mk,sub_zero,sub_self,sub_zero]

lemma read_model (i t n) :
    readK (ftn^2 • R.model i).2 (t,n) = (R.shape i n,0,0) := by
  change (ftn^2 • (ftn^2)⁻¹ • R.shape i n,ftn^2 • (0 : K × K)) = _
  rw [smul_inv_smul₀ (pow_ne_zero _ (mon_pos _).ne'),smul_zero]; rfl

lemma small_gap (i) : Kin.Short 0 (2*life-4*R.fee) (R.spool i - restPair R.q) where
  bulk _ hx _ := (R.cabin_hoop hx).gap (by fare) (R.cabin_yard hx).1 i
  screen t _ n := by
    rw [R.read_gap]
    exact ⟨(R.shape_price ..).mono (by fare),.zero,(R.jog_price _).mono (by fare)⟩

lemma small_err (i) : Kin.Short 0 (3*life-10*lumen)
    (R.spool i - restPair R.q - ftn^2 • R.model i) where
  bulk _ hx t := (R.cabin_hoop hx).fit (R.cabin_yard hx) (by fare)
    (by rw [sub_zero] at t; exact t.mono (by fare)) i
  screen t h n := by
    change Price _ (readK (R.spool i - restPair R.q).2 _ - readK (ftn^2 • R.model i).2 _)
    rw [R.read_gap,R.read_model,Prod.mk_sub_mk,Prod.mk_sub_mk,sub_self,sub_zero]
    refine ⟨?_,.zero,(R.jog_price _).mono (by fare)⟩
    rw [sub_zero] at h
    have p : Price life (slid i t - i) :=
      ⟨by rw [Prod.fst_sub,slid,add_sub_cancel_left]; exact pmull (Price.mon life) h,
        by rw [Prod.snd_sub,slid,sub_self]; exact Price.zero⟩
    exact ((R.shape_hol i n).price_sub_disc (fun _ _ => R.shape_price ..)
      (p.high (by fare)) mem_disc_self p).mono (by fare)

variable {R}

lemma tests {z} (l : R.Loop z) (i n) :
    Price (0.4*life) (clin R.q (R.fog i) (R.peg i) 0 n) ∧
    Price (0.4*life) (Knob.point n (reply R.q (R.fog i) (R.peg i) 0)) := by
  have t := brace_linear (BraceTheory.ops R.worthy.toShape l.wind_pos)
    (l.reliable i) (R.brace_zero i) (R.model_wide i _) (R.small_gap i)
    (R.small_err i) (by fare) (by fare)
  have p : 2*life + 0.4*life ≤ 3*life-10*lumen-braceFee R.q := by
    change _ ≤ _ - 100 * R.w
    rw [show (0.4:ℝ)=4/10 by norm_num]
    fare
  have h : Price 0 ((0:K)-0) := by rw [sub_zero]; exact Price.zero
  constructor
  · have g := (t.bulk _ (face_cabin 0 n) h).mono p
    change Price _ (-(ftn^2 • -(wing (fun T => clin R.q (R.fog i) (R.peg i) T) (face 0 n)))) at g
    rw [BraceTheory.wing_face,smul_neg,neg_neg] at g
    exact unscale g
  · have g := (t.screen 0 h n).mono p
    change Price _ (-(ftn^2 • Knob.point n (reply R.q (R.fog i) (R.peg i) 0))) at g
    exact unscale (by simpa only [neg_neg] using g.neg)

/-! ## Full input to the photon response calculation -/

theorem winter {z} (l : R.Loop z) {L e cost}
    (lead : L ≤ lumen/10) (datum : e ≤ lumen - c 121 * R.k) (fee : 4*R.fee ≤ cost)
    (i) : Tide.Foggy R.q L e (0.4*life) cost (R.fog i) (R.twig i) where
  ear := R.fog_ear i
  symm _ hx := R.fog_symm hx i
  even _ hx := R.fog_even hx i
  bound := R.fog_bound (by rarith [fee]) i
  eqn _ hx := R.fault_price hx i
  screen :=
    ⟨R.peg i,rfl,R.peg_regular i,fun n => congrArg ((ftn^2)⁻¹ • ·) (R.shape_neg i n),
      fun n => (tests l i n).1,fun n => (tests l i n).2⟩
  horiz := R.twig_zero i
  price := (R.twig_price i).mono datum
  top := ⟨R.horn i,R.horn_top lead i,by rw [fog,add_sub_cancel_left]; exact R.wisp_ear i⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Shuttle
