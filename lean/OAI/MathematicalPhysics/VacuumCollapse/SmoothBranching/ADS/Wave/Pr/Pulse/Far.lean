module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse.Cell

/-!
# Crosswise pulses

Away in time from the packet tip we meet only a crossed wavefront.
Pull back to coordinates adapted to this front and prove a weak integral
estimate stable under differentiation, exploiting conormality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI]
  [Collar.Theory] [KmanTheory] [KBridgeTheory] [ZoomTheory] [Zoom]

variable [FluxTheory] [TT.KTheory] [Diamond.ZoomAPI] [InstallTheory] [WallMotionTheory]
  [DiracTheory] [WAction.Theory] [Ward.KStripTheory]
variable [EE.Theory] [Ward.CurlbackTheory] [FG.Theory]
variable [TubeTheory] [LinChangeTheory] [KPolarAPI] [PlumeTheory]

structure Cross (P : Port) where
  t : K
  far : Low P.p (K.sin (t-P.q))
  s : K
  slope : s = 1 ∨ s = -1
  n : KS2

namespace Cross
variable {P : Port} (c : Cross P)

def lo (_ : Cross P) := mon (2*P.p)
def hi := wall - c.lo
def J := stretch c.lo c.hi

theorem toll : ExactPrice (2*P.p) c.lo := by unfold lo; zprice []
theorem lo_pos : 0 < c.lo := mon_pos _
theorem ordered : c.lo ≤ c.hi := by
  apply le_sub_iff_add_le.mpr
  have a : High 0 (c.lo+c.lo) := by zprice [c.toll,P.pos]
  have b : Low 0 wall := by unfold wall; zprice []
  have h := a.abs_lt b
  rw [abs_of_pos wall_pos] at h
  exact (le_abs_self _).trans h.le
theorem hi_le : c.hi ≤ wall := sub_le_self _ c.lo_pos.le

abbrev μ := boxZ c.lo c.hi
theorem zone : c.μ.set = c.J := band c.ordered

abbrev Line := K × KV 4
def e (_ : Cross P) := 10^8 * P.p
def B := disc c.e (0 : KV 4)
def lane := c.J ×ˢ c.B
def wide := kThick c.e c.lane

theorem tolls : 2*P.p < c.e := by unfold e; linarith [P.pos]
theorem pays : 0 ≤ c.e := by linarith [c.tolls, P.pos]
theorem paid : c.e ≤ P.cost := by unfold e Port.cost pulseCost; linarith [P.pos,P.gap]

variable {p q : ℝ}

/-! ## Weak transverse estimates -/

structure Roll (p : ℝ) (f : KV 4 → KC) : Prop where
  hol : Hol f c.B
  price : ∀ y ∈ c.B, Price p (f y)

namespace Roll
variable {c} {f g : KV 4 → KC}

theorem mono (a : c.Roll p f) (b : q ≤ p) : c.Roll q f :=
  ⟨a.hol,fun x m => (a.price x m).mono b⟩

theorem congr (a : c.Roll p f) (h : Set.EqOn f g c.B) : c.Roll p g :=
  ⟨a.hol.congr h,fun x m => by rw [← h m]; exact a.price x m⟩

theorem add (a : c.Roll p f) (b : c.Roll p g) : c.Roll p (fun x => f x + g x) :=
  ⟨a.hol.add b.hol,fun x m => (a.price x m).add (b.price x m)⟩

theorem sub (a : c.Roll p f) (b : c.Roll p g) : c.Roll p (fun x => f x - g x) :=
  ⟨a.hol.sub b.hol,fun x m => (a.price x m).sub (b.price x m)⟩

theorem d (a : c.Roll p f) {v} (h : Price 0 v) : c.Roll (p-c.e) (fun x => difZ f x v) :=
  ⟨a.hol.hol_difZ_const (.disc ..) _,fun x m =>
    (a.hol.price_difZ_disc a.price m h).mono (by linarith)⟩

end Roll

variable {f g : Line → KC}

structure Weight (p : ℝ) (w : Line → KC) : Prop where
  reg : RegularZ c.e w c.lane
  price : ∀ y ∈ c.wide, Price p (w y)

namespace Weight
variable {c}

theorem mul (a : c.Weight p f) (b : c.Weight q g) :
    c.Weight (p+q) (fun x => f x * g x) :=
  ⟨a.reg.mul b.reg,fun x m => (a.price x m).mul (b.price x m)⟩

theorem d (a : c.Weight p f) {v} (h : Price 0 v) :
    c.Weight (p-c.e) (fun x => difZ f x v) := by
  refine ⟨a.reg.difZ_self (.const _),?_⟩
  rintro x ⟨z,m,k⟩
  exact ((a.reg.hol z m).price_difZ_disc (fun _ e => a.price _ ⟨_,m,e⟩) k h).mono (by linarith)

end Weight

def Weak (p : ℝ) (f : Line → KC) : Prop :=
  ∀ ⦃r w⦄, c.Weight r w → c.Roll (r+p) (fun b => ∫ᶻ a, w (a,b) * f (a,b) ∂c.μ)

namespace Weak
variable {c}

theorem mono (a : c.Weak p f) (h : q ≤ p) : c.Weak q f :=
  fun _ _ w => (a w).mono (by linarith)

theorem congr (a : c.Weak p f) (h : Set.EqOn f g c.lane) : c.Weak p g :=
  fun _ _ w => (a w).congr fun _ m =>
    integralZ_congr fun _ e => congrArg (_ * ·) (h ⟨c.zone.subset e,m⟩)

theorem add (a : c.Weak p f) (b : c.Weak p g) : c.Weak p (fun x => f x + g x) :=
  fun _ _ w => by simpa only [mul_add,integralZ_add] using (a w).add (b w)

theorem sum {ι : Type} [Fintype ι] {f : ι → Line → KC}
    (a : ∀ i, c.Weak p (f i)) : c.Weak p (fun x => ∑ i, f i x) := by
  classical
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction with
  | empty =>
    intro r w _
    simp only [Finset.sum_empty,mul_zero,integralZ_zero]
    exact ⟨.const _,fun _ _ => .zero⟩
  | insert i u m ih => simp only [Finset.sum_insert m]; exact (a i).add ih

theorem mul (a : c.Weak p f) (b : c.Weight q g) :
    c.Weak (q+p) (fun x => g x * f x) :=
  fun _ _ w => by simpa only [mul_assoc,add_assoc] using a (w.mul b)

end Weak

variable {c}

theorem slide_mean (r : RegularZ p f c.lane) {b} (m : b ∈ c.B)
    (endpoints : f (c.lo,b) = f (c.hi,b)) (v : Line) :
    difZ (fun y => ∫ᶻ a, f (a,y) ∂c.μ) b v.2 = ∫ᶻ a, difZ f (a,b) v ∂c.μ := by
  have h {a} (n : a ∈ c.J) : HolAt f (a,b) := ⟨_,r.hol _ ⟨n,m⟩⟩
  have d : (∫ᶻ a, difZ f (a,b) (1,0) ∂c.μ) = 0 := by
    rw [μ, integralZ_eq_sub (f:=fun a => f (a,b)),endpoints,sub_self]
    · rw [Set.uIcc_of_le c.ordered]
      exact r.liftsOn.comp (.pair .id (.const _)) fun _ e => ⟨e,m⟩
    · rw [Set.uIcc_of_le c.ordered]
      exact (r.difZ_self (.const _)).liftsOn.comp (.pair .id (.const _)) fun _ e => ⟨e,m⟩
    · rw [Set.uIoo_of_le c.ordered]
      exact fun _ e => (HasDifZ.id.pair (.const _)).comp (h (Set.Ioo_subset_Icc_self e))
  have k : HasDifZ (fun y => ∫ᶻ a, f (a,y) ∂c.μ) b v.2
      (∫ᶻ a, difZ (fun y => f (a,y)) b v.2 ∂c.μ) := by
    refine hasDifZ_integralZ_finite_hol ?_ ?_ (.disc p b) _
    · intro a n
      exact (r.hol (a,b) ⟨c.zone.subset n,m⟩).comp (.pair (.const _) .id)
        fun _ e => mem_kBall_prod.mpr ⟨mem_kBall,e⟩
    · intro y u
      exact r.lifts.comp (.pair .id (.const _))
        fun a n => ⟨(a,b),⟨c.zone.subset n,m⟩,mem_kBall_prod.mpr ⟨mem_kBall,u⟩⟩
  rw [k.difZ,← zero_add (∫ᶻ a, difZ (fun y => f (a,y)) b v.2 ∂c.μ),
    ← smul_zero v.1,← d,← integralZ_smul,← integralZ_add]
  refine integralZ_congr fun a n => ?_
  have b := h (c.zone.subset n)
  rw [(((HasDifZ.const a).pair .id).comp b).difZ,← b.difZ_dir_smul,← b.difZ_dir_add]
  simp

def Ends (c : Cross P) (f : Line → KC) : Prop :=
  ∀ b ∈ c.B, f (c.lo,b) = 0 ∧ f (c.hi,b) = 0

theorem Weak.d (h : c.Weak p f) (r : RegularZ P.cost f c.lane) (ends : c.Ends f)
    {v : Line} (hv : Price 0 v) : c.Weak (p-c.e) (fun x => difZ f x v) := by
  intro q w u
  refine (((h u).d hv.snd).mono (by linarith : q+(p-c.e) ≤ _)).sub
    ((h (u.d hv)).mono (by linarith)) |>.congr ?_
  intro b m
  have l := u.reg.weaken c.paid
  dsimp only
  rw [slide_mean (l.mul r) m _ v,← integralZ_sub]
  · refine integralZ_congr fun a n => ?_
    have k : (a,b) ∈ c.lane := ⟨c.zone.subset n,m⟩
    have sw : HolAt w (a,b) := ⟨_,l.hol _ k⟩
    have sf : HolAt f (a,b) := ⟨_,r.hol _ k⟩
    rw [sw.difZ_mul sf]
    ring
  · rw [(ends b m).1,(ends b m).2,mul_zero,mul_zero]

theorem Weak.move (h : c.Weak p f) (r : RegularZ P.cost f c.lane) (ends : c.Ends f)
    {v : Line → Line} (rv : RegularZ c.e v c.lane)
    (hv : ∀ x ∈ c.wide, Price q (v x)) :
    c.Weak (q+(p-c.e)) (fun x => difZ f x (v x)) := by
  let := Fintype.ofFinite (Cart.Index Line)
  have w (i) : c.Weight q (fun x => ↑(Cart.coord (v x) i)) :=
    ⟨(rv.coord.apply i).ofK,fun x m => (Cart.price_iff.mp (hv x m) i).ofK⟩
  refine (Weak.sum fun i => (h.d r ends (Cart.price_unit i)).mul (w i)).congr fun x m => ?_
  have a : HolAt f x := ⟨_,r.hol _ m⟩
  simpa [Algebra.smul_def] using (a.difZ_eq_sum (v x)).symm

theorem hub (c : Cross P) : 0 ∈ c.B := mem_kBall (x := (0:KV 4)) (r:=c.e)

theorem slice {A R : Type} [Reps A R] [Arcs A] {f : Line → A}
    (r : RegularZ c.e f c.lane) {a} (m : a ∈ c.J) :
    Hol (fun b => f (a,b)) c.B :=
  (r.hol (a,0) ⟨m,c.hub⟩).comp (.pair (.const _) .id)
    fun _ e => mem_kBall_prod.mpr ⟨mem_kBall,e⟩

theorem weak_of_span (l : LiftsOn f c.lane) (h : ∀ a ∈ c.J, Hol (fun b => f (a,b)) c.B)
    (v : ∀ x ∈ c.lane, Price p (f x))
    (d : ∀ b ∈ c.B, ∀ x ∈ c.J, ∀ y ∈ c.J, f (x,b) ≠ 0 → f (y,b) ≠ 0 → Price q (x-y)) :
    c.Weak (q+p) f := by
  intro t w u
  have lift {b} (m : b ∈ c.B) :=
    (u.reg.liftsOn.mul l).comp (.pair .id (.const b)) fun _ (e : _ ∈ c.J) => ⟨e,m⟩
  refine ⟨hol_integralZ ?_ ?_,fun b m => ?_⟩
  · intro a k
    have e := c.zone.subset k
    exact (slice u.reg e).mul (h _ e)
  · intro b m
    exact ((lift m).mono c.zone.subset).integrableZ
  · rw [add_left_comm]
    exact span_price c.ordered (lift m) (fun x e =>
      (u.price (x,b) (subset_kThick ⟨e,m⟩)).mul (v (x,b) ⟨e,m⟩))
      fun x n y k a b => d _ m x n y k (right_ne_zero_of_mul a) (right_ne_zero_of_mul b)

/-! ## Polar route -/

variable {x y : Line}

def T (c : Cross P) (x : Line) := c.t + c.s * (x.1-x.2 0)
def R (x : Line) := x.1 + x.2 0
def ρ (x : Line) := radius (R x)
def vec (c : Cross P) (x : Line) := c.n.val + ksp x.2
def len (c : Cross P) (x : Line) := krad (c.vec x)
def N (c : Cross P) (x : Line) := (c.len x)⁻¹ • c.vec x
def ω (c : Cross P) (x : Line) : KS2 := KSph.toSph (c.vec x)

def F (c : Cross P) (x : Line) := ktx (c.T x) (ρ x • c.N x)

theorem signal (c : Cross P) : Price 0 c.s := by
  rcases c.slope with h|h <;> rw [h] <;> zprice []

theorem shift {b} (m : b ∈ c.B) : High c.e b := by
  rw [← sub_zero b]; exact m

theorem R_diff (d : High q (x-y)) : High q (R x-R y) := by
  rw [R,R,add_sub_add_comm]
  exact d.fst.add (d.snd.apply _)

theorem R_close {x} (m : x ∈ c.lane) : High c.e (R x-x.1) := by
  rw [R,add_sub_cancel_left]; exact (shift m.2).apply _

theorem safe {a r : K} (m : c.lo ≤ a) (d : High c.e (r-a)) :
    0 ≤ r ∧ Low (2*P.p) r := by
  have q := floor_up c.lo_pos.le m c.toll.low
  refine ⟨?_,by zprice [q,d,c.tolls]⟩
  have := (d.mono c.tolls.le).abs_lt q
  grind [c.lo_pos]

theorem room (m : x ∈ c.wide) :
    R x ∈ latitudes ∧ Low (2*P.p) (R x) ∧ Low (2*P.p) (wall-R x) := by
  obtain ⟨y,h,d⟩ := m
  have a : High c.e (R x-y.1) := by
    rw [← sub_add_sub_cancel _ (R y)]
    exact (R_diff d).add (R_close h)
  obtain ⟨u,v⟩ := safe h.1.1 a
  have b : c.lo ≤ wall-y.1 := le_sub_comm.mp h.1.2
  obtain ⟨k,w⟩ := safe (r := wall-R x) b (by rw [sub_sub_sub_cancel_left]; zprice [a])
  exact ⟨⟨u,sub_nonneg.mp k⟩,v,w⟩

theorem lat (m : x ∈ c.lane) : R x ∈ latitudes := (room (subset_kThick m)).1

theorem low_sin {r} (m : r ∈ latitudes) (a : Low p r) : Low p (K.sin r) :=
  fun ⟨_,e,v⟩ => a ⟨_,e,v.of_sin (lat_abs m)⟩

theorem low_cos {r} (m : r ∈ latitudes) (a : Low p (wall-r)) : Low p (K.cos r) := by
  simpa [wall,K.sin_pi_div_two_sub] using low_sin ⟨sub_nonneg.mpr m.2,sub_le_self _ m.1⟩ a

theorem low_radius (m : x ∈ c.wide) : Low (2*P.p) (ρ x) :=
  fun ⟨_,e,v⟩ => (room m).2.1 ⟨_,e,(arc_price (room m).1).mp v⟩

abbrev ocean (c : Cross P) := kThick 0 c.lane

theorem deep : c.wide ⊆ c.ocean := kThick_anti c.pays

theorem round (m : x ∈ c.ocean) : ExactPrice 0 (c.vec x) := by
  obtain ⟨y,h,d⟩ := m
  change High 0 (x-y) at d
  have v : High 0 x.2 := by zprice [shift h.2,c.pays,show High 0 (x.2-y.2) from d.snd]
  unfold vec
  zprice [exactPrice_ksph_val c.n,v.ksp]

theorem length (m : x ∈ c.ocean) : ExactPrice 0 (c.len x) := (round m).krad

theorem angle (m : x ∈ c.lane) : (c.ω x).val = c.N x :=
  KSph.val_toSph (round (subset_kThick m)).ne_zero

theorem N_price (m : x ∈ c.ocean) : Price 0 (c.N x) := by
  unfold N; zprice [length m,round m]

variable (c)
theorem T_reg : RegularZ 0 c.T c.lane :=
  .add (.const _) (.mul (.const _) (RegularZ.id'.fst.sub (RegularZ.id'.snd.apply _)))

theorem R_reg : RegularZ 0 R c.lane :=
  RegularZ.id'.fst.add (RegularZ.id'.snd.apply _)

theorem vec_reg : RegularZ 0 c.vec c.lane :=
  .add (.const _) (.pi fun _ => RegularZ.id'.snd.apply _)

theorem len_reg : RegularZ 0 c.len c.lane := by
  refine (regularZ_krad _ 0).comp c.vec_reg (fun _ m => (round (subset_kThick m)).low) ?_
  intro x m y e
  change High 0 (y-x) at e
  change High 0 (_ - _)
  rw [vec,vec,add_sub_add_left_eq_sub]
  exact e.snd.ksp

theorem N_reg : RegularZ 0 c.N c.lane :=
  (c.len_reg.inv (fun _ m => length m)).smul c.vec_reg

theorem ρ_reg : RegularZ 0 ρ c.lane :=
  reg_rad.comp c.R_reg (fun _ m => lat m) (fun _ _ _ e => R_diff e)

theorem F_reg : RegularZ 0 c.F c.lane :=
  reg_ktx c.T_reg (c.ρ_reg.smul c.N_reg)

variable {c}

theorem N_diff (pos : 0 ≤ p) (m : x ∈ c.lane) (d : High p (y-x)) :
    High p (c.N y - c.N x) :=
  ((c.N_reg.hol _ m).high_sub_disc (fun _ e => N_price ⟨x,m,e⟩)
    (d.mono pos) mem_kBall d).mono (by simp)

theorem ρ_diff (pos : 0 ≤ p) (m : x ∈ c.lane) (d : High p (y-x)) :
    High p (ρ y - ρ x) :=
  radius_diff pos (lat m) (R_diff d)

theorem F_diff (pos : 0 ≤ p) (m : x ∈ c.lane) (d : High p (y-x)) :
    High p (c.F y - c.F x) := by
  rw [F,F,← ktx_sub]
  apply High.ktx
  · rw [T,T,add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_comm]
    have t : High p (y.1-x.1-(y.2 0-x.2 0)) := d.fst.sub (d.snd.apply 0)
    zprice [c.signal,t]
  · rw [← sub_add_sub_cancel _ (ρ x • c.N y),← sub_smul,← smul_sub]
    have t : Price 0 (ρ x) := p_r (region (lat m))
    zprice [ρ_diff pos m d,N_diff pos m d,N_price (x:=y) ⟨_,m,d.mono pos⟩,t]

theorem polar (m : x ∈ c.lane) : c.F x = polarTip (c.T x) (R x) (c.ω x) := by
  rw [polar_point,point,angle m]; rfl

theorem passes (m : x ∈ c.lane) : c.F x ∈ kTube := by
  rw [polar m,polar_point]
  exact point_mem (region (lat m)) _ _

theorem deck_pass (m : x ∈ c.wide) : c.F x ∈ deck := by
  obtain ⟨y,h,d⟩ := deep m
  exact ⟨_,passes h,F_diff le_rfl h d⟩

theorem track (c : Cross P) {A S : Type} [Reps A S] [Arcs A]
    {w : KV 4 → A} (h : RegularZ p w kTube) (hp : 0 ≤ p) :
    RegularZ p (fun x => w (c.F x)) c.lane :=
  h.comp (c.F_reg.weaken hp) (fun _ m => passes m) fun _ m _ e => F_diff hp m e

theorem center (c : Cross P) (a) :
    c.F (a,0) = path c.t c.s a c.n := by
  simp [F,path,polar_point,point,T,ρ,R,N,len,vec,KSph.krad_val]

/-- A right inverse in polar coordinates; the angular parameter
is deliberately redundant. -/
def steering (c : Cross P) (x : Line) (v : KV 4) : Line :=
  let r := (1 + K.cos (R x)) * (c.N x ⬝ᵥ ksp v)
  ((r + c.s * v 0) * 2⁻¹,
   ktx ((r - c.s * v 0) * 2⁻¹) ((c.len x * (ρ x)⁻¹) • ksp v))

theorem steer_reg {v : Line → KV 4} (h : RegularZ 0 v c.lane) :
    RegularZ c.e (fun x => c.steering x (v x)) c.lane := by
  have k := regularZ_cos.comp c.R_reg (fun _ _ => trivial) fun _ _ _ d => R_diff d
  have a : RegularZ 0 (fun x => ksp (v x)) c.lane := .pi fun _ => h.apply _
  have n : RegularZ 0 (fun x => c.N x ⬝ᵥ ksp (v x)) c.lane :=
    .sum fun i _ => (c.N_reg.apply i).mul (a.apply i)
  have r := ((RegularZ.const 1).add k).mul n
  have t := (RegularZ.const c.s).mul (h.apply 0)
  have j := (regularZ_inv_low c.e).comp (c.ρ_reg.weaken c.pays)
    (fun _ m => (low_radius (subset_kThick m)).mono c.tolls.le)
    fun _ m _ d => ρ_diff c.pays m d
  exact .pair (((r.add t).mul (.const _)).weaken c.pays)
    (reg_ktx (((r.sub t).mul (.const _)).weaken c.pays)
      (((c.len_reg.weaken c.pays).mul j).smul (a.weaken c.pays)))

theorem steer_price (m : x ∈ c.wide) {v : KV 4} (h : Price 0 v) :
    Price (-c.e) (c.steering x v) := by
  have a : Price 0 (c.N x ⬝ᵥ ksp v) := by zprice [N_price (deep m), h.ksp]
  constructor
  · dsimp only [steering]; zprice [a,h 0,c.signal,c.pays]
  · dsimp only [steering]
    apply Price.ktx
    · zprice [a,h 0,c.signal,c.pays]
    · zprice [low_radius m,length (deep m),h.ksp,c.tolls]

theorem steer_len (m : x ∈ c.lane) {v δ}
    (h : HasDifZ c.vec x v δ) :
    HasDifZ c.len x v (c.N x ⬝ᵥ δ) := by
  have d : HasDifZ (fun x => c.vec x ⬝ᵥ c.vec x) x v (δ ⬝ᵥ c.vec x + c.vec x ⬝ᵥ δ) := by
    rw [dotProduct,dotProduct,← Finset.sum_add_distrib]
    exact HasDifZ.sum fun i _ => (h.apply i).mul (h.apply i)
  have z : krad (c.vec x) ≠ 0 := (length (subset_kThick m)).ne_zero
  have p : 0 < c.vec x ⬝ᵥ c.vec x := by rw [← krad_sq]; positivity
  rw [N,smul_dotProduct,smul_eq_mul,
    show (c.len x)⁻¹ * _ = (δ ⬝ᵥ c.vec x + c.vec x ⬝ᵥ δ)/(2*c.len x) by
      rw [dotProduct_comm δ,div_eq_mul_inv,mul_inv]; ring]
  simpa only [← krad_sq,K.sqrt_sq (krad_nonneg _)] using! d.sqrt p

theorem steer (m : x ∈ c.lane) (v) :
    HasDifZ c.F x (c.steering x v) v := by
  let w := c.steering x v
  have i : HasDifZ (fun x => x) x w w := .id
  have j := i.snd.apply 0
  have t : HasDifZ c.T x w (v 0) := by
    have u := (HasDifZ.const c.t).add ((HasDifZ.const c.s).mul (i.fst.sub j))
    convert! u using 1
    dsimp [w,steering]
    rcases c.slope with h|h <;> rw [h] <;> ring
  have b : HasDifZ c.vec x w ((c.len x * (ρ x)⁻¹) • ksp v) := by
    let L : KV 4 →ₗ[K] KV 3 := ⟨⟨ksp,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    have b : HasDifZ (fun x => ksp x.2) x w (ksp w.2) := i.snd.linear L
    simpa [w,steering] using! (HasDifZ.const c.n.val).add b
  have r : HasDifZ ρ x w (c.N x ⬝ᵥ ksp v) := by
    have a : HolAt radius (R x) := ⟨_,reg_rad.hol _ (lat m)⟩
    have k : HasDifZ R x w ((1+(R x).cos) * (c.N x ⬝ᵥ ksp v)) := by
      convert! i.fst.add j using 1
      dsimp [w,steering]; ring
    convert! k.comp a using 1
    rw [a.difZ_eq_smul,(d_rad (lat m)).difZ,smul_eq_mul]
    field_simp [(den_pos (lat m)).ne']
  have e := (length (subset_kThick m)).ne_zero
  have f := (low_radius (subset_kThick m)).ne_zero
  have h : HasDifZ (fun x => ρ x • c.N x) x w (ksp v) := by
    convert! r.smul (((steer_len m b).inv e).smul b) using 1
    rw [dotProduct_smul,N]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp; ring
  simpa only [ktx_ksp] using! d_ktx t h

def aboard (c : Cross P) (f : Scalar) := fun x => f (c.F x)

theorem weak_Q {f : Scalar} (r : RegularZ P.cost f kTube) (ends : c.Ends (c.aboard f))
    (h : c.Weak p (c.aboard f)) (i) :
    c.Weak (p-2*c.e) (c.aboard (Q i f)) := by
  let v := fun x => (Hyp.frame (c.F x)).col i
  have a : RegularZ 0 v c.lane :=
    .pi fun j => (c.track (reg_frame le_rfl) le_rfl).entry j i
  have b x (m : x ∈ c.wide) : Price 0 (v x) :=
    fun j => (p_frame (deck_price (deck_pass m))).entry j i
  have k := h.move (c.track r (c.pays.trans c.paid)) ends (steer_reg a)
    fun x m => steer_price m (b x m)
  refine (k.mono (by linarith)).congr ?_
  intro x m
  exact ((steer m _).comp (show HolAt f _ from ⟨_,r.hol _ (passes m)⟩)).difZ

/-! ## The crossed front -/

def phase (c : Cross P) (a : K) := c.t-P.q + 2*c.s*a
def gap (_ : Cross P) := P.U - 10^6*P.p
def Front (c : Cross P) (a : K) := Price c.gap (K.sin (c.phase a))

theorem budget (c : Cross P) : 2*P.p < c.gap := by
  unfold gap; linarith [P.pos,P.gap]

theorem other (m : x ∈ c.lane) :
    Low P.p (K.sin (c.T x-P.q-c.s*R x)) := by
  have e : Price c.e ((c.T x-P.q-c.s*R x)-(c.t-P.q)) := by
    rw [show _ - (c.t-P.q) = -(2*c.s*x.2 0) from by unfold T R; ring]
    zprice [c.signal,(shift m.2).apply 0]
  zprice [e.sin_sub,c.far,c.tolls,P.pos]

variable {a : K} {k : ℕ} {g : Command}

theorem blackout {t r} (m : r ∈ latitudes) (n) (e : t-P.q+c.s*r = c.phase a)
    (other : Low P.p (K.sin (t-P.q-c.s*r))) (side : ¬ c.Front a)
    (h : License k g) : g P.color c.t (polarTip t r n) = 0 := by
  have u : ¬ Price c.gap (K.sin (t-P.q+c.s*r)) := by rw [e]; exact side
  have v : ¬ Price c.gap (K.sin (t-P.q-c.s*r)) := by zprice [other,c.budget,P.pos]
  have i : P.H =ᶠ[hood (polarTip t r n)] 0 := by
    rcases c.slope with j|j
    · rw [j,one_mul] at u v
      exact P.plume.support m n u v
    · rw [j,neg_one_mul] at u v
      rw [sub_neg_eq_add] at v
      rw [← sub_eq_add_neg] at u
      exact P.plume.support m n v u
  have w : P.color =ᶠ[hood (polarTip t r n)] 0 := by
    refine i.mono fun x ix => ?_
    apply Matrix.ext
    intro u v
    simp [Port.color,colorize,ix]
  exact (hood_self (h.congr w c.t)).trans (by rw [h.zero_field]; rfl)

theorem in_lane (m : x ∈ c.lane) (side : ¬ c.Front x.1) (h : License k g) :
    g P.color c.t (c.F x) = 0 := by
  rw [polar m]
  exact blackout (lat m) _ (by unfold T R phase; ring) (other m) side h

theorem on_path (m : a ∈ latitudes) (side : ¬ c.Front a) (h : License k g) :
    g P.color c.t (path c.t c.s a c.n) = 0 :=
  blackout m _ (by unfold phase; ring) (by
    rw [show c.t+c.s*a-P.q-c.s*a = c.t-P.q by ring]; exact c.far) side h

theorem endcap {b} (m : Price (2*P.p) (a-b)) (d : Low P.p (K.sin (c.phase b))) :
    ¬ c.Front a := by
  have e : Price (2*P.p) (c.phase a-c.phase b) := by
    rw [phase,phase,add_sub_add_left_eq_sub,← mul_sub]
    zprice [c.signal,m]
  unfold Front
  zprice [d,e.sin_sub,c.budget,P.pos]

theorem early (m : a ∈ stretch 0 c.lo) : ¬ c.Front a :=
  endcap (b := 0) (by rw [sub_zero]; exact c.toll.price.of_le m.1 m.2) (by simpa [phase] using c.far)

theorem late (m : a ∈ stretch c.hi wall) : ¬ c.Front a := by
  refine endcap (b := wall) ?_ ?_
  · have u := c.toll.price.of_le (sub_nonneg.mpr m.2) (sub_le_comm.mp m.1)
    simpa using u.neg
  · rw [phase,show 2*c.s*wall = c.s*K.pi by unfold wall; ring]
    rcases c.slope with h|h
    · rw [h,one_mul,K.sin_add_pi]
      zprice [c.far]
    · rw [h,neg_one_mul,← sub_eq_add_neg,K.sin_sub_pi]
      zprice [c.far]

theorem ends (c : Cross P) (h : License k g) :
    c.Ends (c.aboard (g P.color c.t)) := fun _ m =>
  ⟨in_lane ⟨⟨le_rfl,c.ordered⟩,m⟩ (early ⟨c.lo_pos.le,le_rfl⟩) h,
   in_lane ⟨⟨c.ordered,le_rfl⟩,m⟩ (late ⟨le_rfl,c.hi_le⟩) h⟩

def span (c : Cross P) := c.gap-2*P.p

theorem width_le {b} (u : a ∈ c.J) (v : b ∈ c.J)
    (m : c.Front a) (n : c.Front b) (k : b ≤ a) :
    Price c.span (a-b) := by
  have d : Price c.gap (K.sin (2*(a-b))) := by
    unfold Front at m n
    have p : Price c.gap (K.sin (2*c.s*(a-b))) := by
      rw [show 2*c.s*(a-b) = c.phase a-c.phase b from by unfold phase; ring,K.sin_sub]
      zprice [m,n]
    rcases c.slope with h|h
    · rwa [h,mul_one] at p
    · rw [h,mul_neg_one,neg_mul,K.sin_neg] at p
      simpa using p.neg
  have i := u.2.trans c.hi_le
  have e : c.lo ≤ wall-(a-b) := by linarith [v.1]
  have t : a-b ∈ latitudes := ⟨sub_nonneg.mpr k,sub_nonneg.mp (c.lo_pos.le.trans e)⟩
  have l := low_cos t (floor_up c.lo_pos.le e c.toll.low)
  rw [K.sin_two_mul] at d
  apply Price.of_sin (lat_abs t)
  unfold span
  zprice [l,d]

theorem width {b} (u : a ∈ c.J) (v : b ∈ c.J) (m : c.Front a) (n : c.Front b) :
    Price c.span (a-b) := by
  rcases le_total b a with k|k
  · exact width_le u v m n k
  · simpa using (width_le v u n m k).neg

/-! ### Conormality and the initial estimate -/

theorem naval (m : a ∈ c.J) : Hol (fun b => P.H (c.F (a,b))) c.B := by
  intro b arc path
  let x := fun t => (a,b t)
  have h {t} (i : t ∈ delta) : x t ∈ c.lane := ⟨m,path i⟩
  have k := h zero_mem_delta
  have d {t} (i : t ∈ delta) : High c.e (x t - x 0) := by
    exact High.pair (by simp [x])
      ((shift (path i)).sub (shift k.2))
  have u : 10^6*P.p ≤ c.e := by unfold e; linarith [P.pos]
  obtain ⟨z,l,w⟩ := room (subset_kThick k)
  have o : Arc (fun t => (c.ω (x t)).val) :=
    (slice (c.N_reg.weaken c.pays) m arc path).congr fun _ i => (angle (h i)).symm
  refine (P.plume.conormal c.slope
    (slice (c.T_reg.weaken c.pays) m arc path) (slice (c.R_reg.weaken c.pays) m arc path)
    o (fun _ i => lat (h i)) ?_ (fun _ i => (R_diff (d i)).mono u) ?_
    ((low_sin z l).mono (by linarith [P.pos])) ((low_cos z w).mono (by linarith [P.pos]))
    ((other k).mono (by linarith [P.pos]))).congr ?_
  · intro t i
    rw [angle (h i), angle k]
    exact (N_diff c.pays k (d i)).mono u
  · intro t i
    dsimp [T,R]
    ring_nf
    exact High.zero
  · exact fun _ i => congrArg P.H (polar (h i)).symm

def base (_ : Cross P) := -P.U - 4*P.p - P.tax

def allowance (c : Cross P) (k : ℕ) := c.span + c.base - 2*k*c.e

theorem local_cost (m : x ∈ c.lane) : Price c.base (P.H (c.F x)) := by
  obtain ⟨E,Z,b⟩ := P.post (passes m)
  have d := b.disk_price
  rw [polar m,tip_range _ (lat m)] at d
  have t : E ≤ 2*P.p := by
    change Price E (ρ x) at d
    zprice [d,low_radius (subset_kThick m)]
  exact b.forecast.source.mono (by unfold base; linarith)

theorem loaded (c : Cross P) (k i j) :
    c.Weak (c.allowance k) (fun x => P.color (c.F x) i j) := by
  refine (weak_of_span ((c.track P.color_reg P.cost_nonneg).entry i j).liftsOn
    (by intro a m b u v; exact ((naval m u v).entry i j).ofK)
    (fun _ m => ((local_cost m).entry i j).ofK)
    (q := c.span) ?_).mono ?_
  · intro b n x m y h r s
    exact width (c:=c) m h
      (not_not.mp fun e => r (in_lane (x:=(x,b)) ⟨m,n⟩ e (.entry k i j)))
      (not_not.mp fun e => s (in_lane (x:=(y,b)) ⟨h,n⟩ e (.entry k i j)))
  · unfold allowance
    have := c.pays
    exact sub_le_self _ (by positivity)

theorem wax (c : Cross P) {w} (h : Wax w) :
    c.Weight 0 (c.aboard (w c.t)) :=
  ⟨(c.track (h.reg c.t) le_rfl).weaken c.pays,
   fun _ m => h.price _ _ (deck_pass m)⟩

theorem licensed (c : Cross P) (h : License k g) :
    c.Weak (c.allowance k) (c.aboard (g P.color c.t)) := by
  induction h with
  | entry => exact c.loaded ..
  | add _ _ a b => exact a.add b
  | scale _ w a =>
    exact (a.mul (c.wax w)).mono (by linarith)
  | step t i a =>
    exact (weak_Q (t.licensed P _) (c.ends t) a i).mono (by unfold allowance; push_cast; linarith)

theorem cut (c : Cross P) (i : Sensor) :
    Price (c.allowance i.order)
      (∫ᶻ a, K.sin a * i.body P.color c.t (path c.t c.s a c.n) ∂c.μ) := by
  have w : c.Weight 0 (fun x => ↑(K.sin x.1)) :=
    ⟨((regularZ_sin.weaken c.pays).comp RegularZ.id'.fst (fun _ _ => trivial)
      fun _ _ _ d => (mem_kBall_prod.mp d).1).ofK,
     fun _ _ => (Price.sin _).ofK⟩
  have h := ((c.licensed i.permit w).price 0 c.hub).re
  simpa [aboard,center,re_integralZ,Sensor.body] using h

theorem run (c : Cross P) (i : Sensor)
    (l : LiftsOn (fun a => K.sin a * i.body P.color c.t (path c.t c.s a c.n)) latitudes) :
    Price (-(10^20*P.p)) (∫ᶻ a in 0..wall, K.sin a * i.body P.color c.t (path c.t c.s a c.n)) := by
  have u := c.lo_pos.le
  rw [shave_low l u (c.ordered.trans c.hi_le),
    shave_high (l.mono (Set.Icc_subset_Icc u le_rfl)) c.ordered c.hi_le]
  · apply (c.cut i).mono
    have q : (i.order : ℝ) ≤ 4 := by exact_mod_cast i.budget
    unfold allowance base span gap Port.tax e
    linarith [mul_le_mul_of_nonneg_right q P.pos.le,P.pos]
  · intro _ a m
    rw [Sensor.body,on_path ⟨(u.trans c.ordered).trans m.1,m.2⟩ (late m) i.permit]; simp
  · intro _ a m
    rw [Sensor.body,on_path ⟨m.1,m.2.trans (c.ordered.trans c.hi_le)⟩ (early m) i.permit]; simp

theorem edge (c : Cross P) (h : License k g) :
    g P.color c.t (path c.t c.s wall c.n) = 0 :=
  on_path rim (late ⟨c.hi_le,le_rfl⟩) h

end Cross

namespace Port
variable (P : Port) {t : K}

theorem far_half (h : Low P.p (K.sin (t-P.q))) {s} (hs : Sign s) (i : Sensor) :
    Price (-(10^20*P.p)) (halfChord (i.body P.color t) t s) := by
  let f := fun a n => K.sin a * i.body P.color t (path t s a n)
  have d : LiftsOn (Function.uncurry f) bearings :=
    ((reg_bearing (regularZ_sin.mono (Set.subset_univ _)) le_rfl).liftsOn).mul
      (reg_track (i.body_regular P.color_reg P.cost_nonneg t) P.cost_nonneg hs t).liftsOn
  unfold halfChord mean
  rw [integralZ_swap_finite (f:=f)]
  · refine mean_price (LiftsOn.integralZ_finite ?_) ?_
    · exact d.comp (.pair LiftsOn.id.snd LiftsOn.id.fst)
        fun _ m => ⟨box_lat.subset m.2,trivial⟩
    · intro n
      exact Cross.run ⟨t,h,s,hs,n⟩ i (d.comp (.pair .id (.const n)) fun _ m => ⟨m,trivial⟩)
  · rw [box_lat]; exact d

theorem no_jump (h : Low P.p (K.sin (t-P.q))) {k g} (a : License k g) (n) :
    jump (g P.color t) t n = 0 := by
  rw [jump,← end_east,← end_west]
  exact sub_eq_zero.mpr ((Cross.edge ⟨t,h,1,.inl rfl,n⟩ a).trans
    (Cross.edge ⟨t,h,-1,.inr rfl,-n⟩ a).symm)

theorem bare (h : Low P.p (K.sin (t-P.q))) (i : Sensor) :
    i.rim P.color t = 0 := by
  cases i with
  | eye => rfl
  | hooded r s i j =>
    funext n
    have a : jump (S r (S s (ink P.color t j))) t n = 0 :=
      P.no_jump h (((License.ink_pass 0 j).step _).step _) n
    have b l : jump (S r (S s (ink₂ P.color t j l))) t n = 0 :=
      P.no_jump h (((License.ink₂_pass 0 j l).step _).step _) n
    simp [Sensor.rim,rimTone,a,b,pull]

theorem far (h : Low P.p (K.sin (t-P.q))) :
    Price (-(10^20*P.p)) (tide P.q P.u P.x t) := by
  refine Sensor.chime_price (H:=P.color) t fun i => ?_
  rw [Sensor.catchTone,chord,P.bare h,
    show mean 0 = 0 from integralZ_zero _,add_zero]
  zprice [P.far_half h (.inl rfl) i,P.far_half h (.inr rfl) i]

end Port

/-! ## Assembly of the pulse laws -/

def waterline : Waterline where
  tide := tide
  near g q T h := by
    have a := Port.near (T:=T) ⟨_,_,q,_,_,g⟩ h
    dsimp only [Port.time] at a
    exact a
  far g q t h := Port.far (t:=t) ⟨_,_,q,_,_,g⟩ h
  lifts g := tide_lifts g

omit [Zoom]

theorem responseTheory : ResponseTheory where
  pole h := Pole.precession h
  cone := ⟨waterline,cone,wash _ fun _ _ _ => rfl⟩

theorem pulseLaw : PulseLaw where
  pp_price g := Port.pole_price ⟨_,_,0,_,_,g⟩ rfl
  pp_flat g := Port.spin_near ⟨_,_,0,_,_,g⟩ rfl
  pp_rot_phase g := pp_roll g
  pp_lifts g := pp_lifts g
  pp_arc g := pp_arc g

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Pr.Pulse.responseTheory SmoothBranching.ADS.Wave.Pr.Pulse.pulseLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse
