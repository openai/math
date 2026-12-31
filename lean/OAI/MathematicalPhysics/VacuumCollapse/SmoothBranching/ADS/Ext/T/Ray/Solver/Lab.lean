module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# The scale regime and cylinder model

Removing the opposite carrier and non-parallel charges. The homological
transport is a Doppler multiplier plus lower cost radial terms. The gain
for the parallel divisor uses a local weight comparable with a softened
squared pitch miss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.FPrice ZoomCalc.KRing ZoomCalc.ZMove

section
open ZoomCalc

-- We use the Zoom theories as a package throughout the solver.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

variable [Zoom] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [GenericTheory]

class Label where
  m : Model
  ms : m.Sound

export Label (m ms)
variable [Label]

abbrev α := m.α
abbrev cost := m.cost
abbrev s := m.rig
abbrev τ := s.τ

theorem ap : 0 < α := ms.α

def Warm (x : K) : Prop := Model.Strong x

namespace Warm
variable {x y : K}

theorem lim (h : Warm x) : Limited x :=
  let ⟨_,_,e⟩ := h; e.limited

theorem pos (h : Warm x) : 0 < x :=
  let ⟨_,p,e⟩ := h; e.pos p

theorem unit (h : Warm x) : ExactPrice 0 x :=
  let ⟨_,p,e⟩ := h; e.exactPrice p.ne'

theorem nz (h : Warm x) : x ≠ 0 := h.pos.ne'

theorem add (h : Warm x) (k : Warm y) : Warm (x+y) :=
  let ⟨_,p,e⟩ := h
  let ⟨_,q,d⟩ := k
  ⟨_,add_pos p q,e.add d⟩

theorem mul (h : Warm x) (k : Warm y) : Warm (x*y) :=
  let ⟨_,p,e⟩ := h
  let ⟨_,q,d⟩ := k
  ⟨_,mul_pos p q,e.mul d⟩

theorem pow (h : Warm x) (n : ℕ) : Warm (x^n) :=
  let ⟨_,p,e⟩ := h
  ⟨_,pow_pos p _,e.pow _⟩

theorem inv (h : Warm x) : Warm x⁻¹ :=
  let ⟨_,p,e⟩ := h
  ⟨_,inv_pos_of_pos p,e.inv p.ne'⟩

theorem div (h : Warm x) (k : Warm y) : Warm (x/y) :=
  div_eq_mul_inv x y ▸ h.mul k.inv

theorem mono (h : Warm x) (l : x ≤ y) (k : Limited y) : Warm y :=
  let ⟨_,p,e⟩ := h
  let ⟨_,d⟩ := k
  ⟨_,p.trans_le (e.le d l),d⟩

theorem one : Warm 1 := ⟨_,one_pos,Shadows.one⟩
theorem two : Warm 2 := ⟨_,two_pos,Shadows.ofNat 2⟩

end Warm

theorem qw : Warm s.q := by
  obtain ⟨_,_,l⟩ := ms.limits
  exact ⟨_,l.q_pos,l.q⟩

theorem aw : Warm m.a := ms.a
theorem sw : Warm m.S := ms.S
theorem cw : Warm m.c := ms.c
theorem ew : Warm (m.h*s.edge) := ms.edge

theorem tp : 0 < s.t := ms.bounds.t_pos
theorem τp : 0 < τ := pow_pos tp _
theorem unz : s.u ≠ 0 := (tp.trans_le ms.bounds.u.1).ne'

theorem tval : ExactPrice α s.t := ms.t
theorem τval : ExactPrice (100*α) τ := by unfold τ Rig.τ; zprice [tval]
theorem hval : ExactPrice cost m.h := ms.h
theorem lval : Price (-(301*α)) s.L ∧ Low (-(299*α)) s.L := by
  zprice +sign [show (s.t^299)⁻¹ ≤ |s.L| ∧ |s.L| ≤ (s.t^301)⁻¹ from ms.bounds.L, tp, tval]

theorem regime : 0 < α ∧ 10^200 * α ≤ cost := ⟨ap,ms.cost⟩

variable {x y : K}

theorem Wprice {p : ℝ} (hx : x ∈ m.wellDomain) (hp : Price p x) (l : p ≤ 0) :
    Price p (m.W x) := by
  obtain ⟨_,_,k⟩ := ms.limits
  have w₀ := (k.reads Shadows.zero).1.price.mono l
  obtain ⟨_,_,t⟩ := ms.tails
  have mv {a b : K} (e : a < b) (h : Set.Icc a b ⊆ m.wellDomain)
      (d : Price p (b-a)) : Price p (m.W b - m.W a) := by
    obtain ⟨z,hz,r⟩ := mean_valueZ (f':=m.W') e (ms.lifts.mono h)
      (fun y hy => (show HolAt m.W y from
        ⟨_, ms.hol _ (h (Set.Ioo_subset_Icc_self hy))⟩).hasDifZ _)
    rw [r]
    exact ((Limited.of_bound (t _ (h (Set.Ioo_subset_Icc_self hz))).1).price.mul d).mono (by simp)
  change Price (-(70*α)) x at hx
  rw [← sub_add_cancel (m.W x) (m.W 0)]
  refine Price.add ?_ w₀
  rcases lt_trichotomy 0 x with e|e|e
  · exact mv e (fun z hz => by
      change Price (-(70*α)) z; zprice +sign [hx,hz.1,hz.2]) (by simpa)
  · rw [← e,sub_self]; exact .zero
  · exact (mv e (fun z hz => by
      change Price (-(70*α)) z; zprice +sign [hx,hz.1,hz.2]) (by zprice [hp])).sub_symm

def coeff (x : K) := m.a / m.R x ^ 2
def vert (x : K) := τ ^ 2 * m.W x
def gain := m.h ^ 2 * m.S
def B (z : E) := τ * s.k z
def dlt (z : E) := j z - 1
def gapSq (z : E) := B z ^ 2 + coeff (pos z) * dlt z ^ 2
def fence := s.t ^ 198
def span (z : E) := fence + gapSq z

def rad (e : K) := 1 + 4 * (gain*e)
def root (e : K) := ((rad e).sqrt - 1) / 2

theorem y_eq (z) : m.y z = root (m.e z) := rfl

theorem e_eq (z) : m.e z =
    vert (pos z) + (B z^2 + coeff (pos z) * (j z^2-1))/2 := by
  unfold Model.e vert B coeff τ s; kring

theorem fence_pos : 0 < fence := pow_pos tp _
theorem fenceVal : ExactPrice (198*α) fence := by unfold fence; zprice [tval]

theorem gpos : 0 < gain := mul_pos (sq_pos_of_pos ms.h_pos) sw.pos
theorem gval : ExactPrice (2*cost) gain := by unfold gain; zprice [hval, sw.unit]

theorem Rsh (hx : x ∈ m.wellDomain) : Shadows (m.R x) 1 := by
  change Price (-(70*α)) x at hx
  have d : High 0 (τ ^ 2 * x) := by zprice [τval,hx,ap]
  change Shadows (m.mid + τ^2*x) 1
  simpa using ms.mid.add d.shadows

theorem Rw (hx : x ∈ m.wellDomain) : Warm (m.R x) := ⟨_,one_pos,Rsh hx⟩

theorem coeffW (hx : x ∈ m.wellDomain) : Warm (coeff x) := aw.div ((Rw hx).pow _)

def Here (z : E) : Prop := z ∈ m.domain

variable {z y' : E}

namespace Here
variable (h : Here z)
include h

theorem xpos : pos z ∈ m.wellDomain := h.2.1
theorem Ppos : 0 < P z := h.1.1
theorem Pval : ExactPrice 0 (P z) := h.1.2
theorem jlim : Limited (m.h * j z) := h.2.2.1
theorem Blim : Limited (m.h * B z) := h.2.2.2

theorem coeffWarm : Warm (coeff (pos z)) := coeffW h.xpos

theorem vertP : Price (130*α) (vert (pos z)) :=
  ((τval.price.pow 2).mul (Wprice h.xpos (p:=-(70*α)) h.xpos (by linarith [ap]))).mono
    (by push_cast; linarith)

theorem radical : Warm (rad (m.e z)) := by
  let x := pos z
  let A := gain * (vert x - coeff x / 2)
  have v : Price (130*α) (vert x) := h.vertP
  have c : Warm (coeff x) := h.coeffWarm
  have err : High 0 (4*A) := by unfold A; zprice [gval,regime,v,c.unit]
  let R := (m.h*B z)^2 + coeff x * (m.h*j z)^2
  have lr : Limited R := (h.Blim.pow _).add (c.lim.mul (h.jlim.pow _))
  have rn : 0 ≤ R := add_nonneg (sq_nonneg _) (mul_nonneg c.pos.le (sq_nonneg _))
  have wn : Warm (1+4*A) := ⟨_,by norm_num, Shadows.one.add err.shadows⟩
  rw [show rad (m.e z) = 1+4*A + 2*m.S*R by
    rw [e_eq]; unfold rad A R gain x; kring]
  exact wn.mono (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two sw.pos.le) rn))
    (wn.lim.add ((Warm.two.mul sw).lim.mul lr))

end Here

theorem Warm.sqrt (h : Warm x) : Warm x.sqrt :=
  let ⟨_,p,e⟩ := h
  ⟨_,Real.sqrt_pos.2 p,e.sqrt⟩

theorem root_poly (h : Warm (rad x)) : root x * (1 + root x) = gain*x := by
  have g := K.sq_sqrt h.pos.le
  unfold root rad at *
  kring [g]

theorem root_warm (h : Warm (rad x)) : Warm (1+root x) := by
  rw [show 1+root x = (1 + (rad x).sqrt)/2 by unfold root; kring]
  exact (Warm.one.add h.sqrt).div Warm.two

namespace Here
variable (h : Here z)
include h

theorem ypoly : m.y z * (1 + m.y z) = gain * m.e z := root_poly h.radical

theorem yplus : Warm (1+m.y z) := root_warm h.radical

theorem ramp : Warm (1+2*m.y z) := by
  rw [show 1+2*m.y z = (rad (m.e z)).sqrt by rw [y_eq]; unfold root; kring]
  exact h.radical.sqrt

theorem gap_nonneg : 0 ≤ gapSq z := add_nonneg (sq_nonneg _)
  (mul_nonneg h.coeffWarm.pos.le (sq_nonneg _))

theorem span_pos : 0 < span z := add_pos_of_pos_of_nonneg fence_pos h.gap_nonneg

end Here

/-- Valuation of the softened pitch miss. -/
def g (z : E) := Classical.epsilon fun u : ℝ => ExactPrice (2*u) (span z)

namespace Here
variable (h : Here z)
include h

theorem span_val : ExactPrice (2*g z) (span z) := by
  obtain ⟨p,b⟩ := exists_exact h.span_pos.ne'
  refine Classical.epsilon_spec (p:=fun u => ExactPrice (2*u) (span z))
    ⟨p/2,by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact b⟩

theorem g_hi : g z ≤ 99*α := by
  have l : fence ≤ span z := le_add_of_nonneg_right h.gap_nonneg
  zprice +sign [fence_pos,l,h.span_val,fenceVal]

theorem gap_price : Price (2*g z) (gapSq z) := by
  have b := h.span_val
  unfold span at b
  zprice [b,h.g_hi,fenceVal]

theorem miss_prices : Price (g z) (B z) ∧ Price (g z) (dlt z) := by
  have b := h.gap_price
  unfold gapSq at b
  zprice +sign [b,h.coeffWarm.unit,h.coeffWarm.pos]

theorem g_lo : -cost ≤ g z := by
  have b₁ : Price (-cost) (B z) := by zprice [h.Blim.price,hval]
  have b₂ : Price (-cost) (dlt z) := by unfold dlt; zprice [h.jlim.price,hval,regime]
  have b : Price (2*(-cost)) (span z) := by
    unfold span gapSq
    fprice [b₁,b₂,h.coeffWarm.unit,fenceVal] with [regime]
  zprice [b,h.span_val]

theorem gj : Price (min 0 (g z)) (j z) := by
  have t := h.miss_prices.2
  unfold dlt at t
  zprice [t]

theorem ev : Price (2*min 0 (g z)) (m.e z) := by
  rw [e_eq]
  fprice [h.vertP, h.miss_prices.1, h.coeffWarm.unit, h.gj] with [ap]

theorem yv : Price (2*cost + 2*min 0 (g z)) (m.y z) := by
  zprice [h.ev,gval,h.ypoly,h.yplus.unit]

end Here

def weight (z : E) := 2*cost + 2*g z

theorem Here.Hprice (h : Here z) : Price (weight z - 198*α) (m.H₀ z) := by
  unfold weight Model.H₀
  fprice [h.Pval,cw.unit,h.yv] with [h.g_hi,ap]

structure Close (z y : E) : Prop where
  all : High 0 (y-z)
  Pdiff : High (1000*α) (P y - P z)
  Jdiff : High (1000*α) (J y - J z)

theorem Close.disc {z y} (h : y ∈ disc (1000*α) z) : Close z y :=
  ⟨(mem_disc.mp h).mono (by linarith [ap]),(mem_disc.mp h).snd.apply 0,
    (mem_disc.mp h).snd.apply 1⟩

namespace Close
variable {y w : E} (k : Close z y)
include k

theorem symm : Close y z := ⟨k.all.sub_symm,k.Pdiff.sub_symm,k.Jdiff.sub_symm⟩
theorem trans (l : Close y w) : Close z w :=
  ⟨l.all.sub_trans k.all,l.Pdiff.sub_trans k.Pdiff,l.Jdiff.sub_trans k.Jdiff⟩

theorem xpos : High 0 (pos y-pos z) := k.all.fst.apply 3

variable (h : Here z)
include h

theorem strip : y ∈ Ray.strip := by
  change 0 < P y ∧ ExactPrice 0 (P y)
  zprice +sign [k.Pdiff,h.Pval,h.Ppos,ap]

theorem jdiff : High (g z) (j y - j z) := by
  rw [show j y - j z = (J y - J z - j z * (P y-P z))/P y by
    unfold j; kring [h.Ppos.ne',(k.strip h).1.ne']]
  zprice [k.Jdiff,h.gj,k.Pdiff,(k.strip h).2,h.g_hi,ap]

theorem Bdiff : High (g z) (B y - B z) := by
  have d : High 0 (b y-b z) := k.all.snd.apply 2
  rw [show B y-B z = (τ*(b y-b z)/s.q-B z*(P y-P z))/P y by
    unfold B Rig.k; kring [h.Ppos.ne',(k.strip h).1.ne',qw.nz]]
  zprice [k.Pdiff,d,τval,qw.unit,h.miss_prices.1,h.g_hi,(k.strip h).2,ap]

theorem here : Here y := by
  have x : Price (-(70*α)) (pos z) := h.xpos
  have t {a b : K} (d : High (g z) (a-b)) (l : Limited (m.h*b)) : Limited (m.h*a) := by
    have i : High 0 (m.h*(a-b)) := by zprice [d,hval,h.g_lo]
    simpa only [mul_sub,sub_add_cancel] using i.shadows.limited.add l
  refine ⟨k.strip h, ?_, t (k.jdiff h) h.jlim, t (k.Bdiff h) h.Blim⟩
  change Price (-(70*α)) (pos y)
  zprice [k.xpos,x,ap]

theorem coeffdiff : High 0 (coeff (pos y)-coeff (pos z)) := by
  let Y := m.R (pos y)
  let Z := m.R (pos z)
  have a : ExactPrice 0 Y := (Rw (k.here h).xpos).unit
  have b : ExactPrice 0 Z := (Rw h.xpos).unit
  have t : High 0 (Y-Z) := by
    rw [show Y-Z = τ^2*(pos y-pos z) by unfold Y Z Model.R τ s; kring]
    zprice [k.xpos,τval,ap]
  change High 0 (m.a/Y^2-m.a/Z^2)
  rw [show m.a/Y^2-m.a/Z^2 = -m.a*(Y-Z)*(Y+Z)/(Y*Z)^2 by kring [a.low.ne_zero,b.low.ne_zero]]
  zprice [t,a,b,aw.unit]

theorem ddiff : High (g z) (dlt y-dlt z) := by simpa [dlt] using k.jdiff h

theorem gapdiff : High (2*g z) (gapSq y - gapSq z) := by
  have sq {x y} (p : Price (g z) x) (d : High (g z) (y-x)) :
      High (2*g z) ((y : K)^2-x^2) := by
    rw [show y^2-x^2 = (y-x)*(y+x) by kring]
    zprice [p,d]
  have a := sq h.miss_prices.1 (k.Bdiff h)
  have c := sq h.miss_prices.2 (k.ddiff h)
  rw [show gapSq y-gapSq z =
    (B y^2-B z^2) + coeff (pos y) * (dlt y^2-dlt z^2) +
      (coeff (pos y)-coeff (pos z))*dlt z^2 by unfold gapSq; kring]
  zprice [a,c,(k.here h).coeffWarm.unit,k.coeffdiff h,h.miss_prices.2]

theorem g_eq : g y = g z := by
  have d : High (2*g z) (span y-span z) := by simpa [span] using k.gapdiff h
  zprice [d,h.span_val,(k.here h).span_val]

theorem ediff : High (-(2*cost)) (m.e y-m.e z) := by
  rw [show m.e y-m.e z = vert (pos y)-vert (pos z) + (gapSq y-gapSq z)/2 +
    coeff (pos y)*dlt y - coeff (pos z)*dlt z by rw [e_eq,e_eq]; unfold gapSq dlt; kring]
  zprice [h.vertP,(k.here h).vertP,k.gapdiff h,h.coeffWarm.unit,(k.here h).coeffWarm.unit,
    h.miss_prices.2,k.ddiff h,h.g_lo,regime]

theorem ydiff : High 0 (m.y y-m.y z) := by
  have a := (h.ramp.add (k.here h).ramp).unit
  rw [show m.y y-m.y z = 2*gain*(m.e y-m.e z)/(1+2*m.y z + (1+2*m.y y)) by
    kring [h.ypoly,(k.here h).ypoly,a.low.ne_zero]]
  zprice [a,k.ediff h,gval]

theorem hot (u : m.Hot z) : m.Hot y := by
  have d := (k.ydiff h).shadows
  have e {r} (l : Shadows (m.y z) r) : Shadows (m.y y) r := by simpa using d.add l
  exact ⟨by zprice [u.1,k.xpos], u.2.imp e e⟩

theorem hot_iff : m.Hot y ↔ m.Hot z := ⟨k.symm.hot (k.here h),k.hot h⟩

end Close

structure Same (z y : E) : Prop where
  pos_eq : pos y = pos z
  j_eq : j y = j z
  k_eq : s.k y = s.k z

variable {y0 : E} {r : K}

theorem move_pos (z : E) (t ζ φ) : pos (move t ζ φ z) = pos z := add_zero _
theorem act_same (z a) : Same z (s.act a z) := ⟨move_pos .., rfl, rfl⟩
theorem zoom_same (z : E) (hr : r ≠ 0) : Same z (Plate.zoom r z) := by
  refine ⟨rfl, ?_, ?_⟩
  · change (r * J z)/(r * P z) = J z/P z; kring [hr]
  · change (r * b z)/(s.q*(r*P z)) = b z/(s.q*P z); kring [hr]

theorem strip_zoom (h : z ∈ strip) (l : Scale r) : Plate.zoom r z ∈ strip :=
  ⟨mul_pos l.1 h.1,(add_zero (0:ℝ)) ▸ l.2.mul h.2⟩

namespace Same
variable (k : Same z y0)
include k

theorem here (h : Here z) (t : y0 ∈ strip) : Here y0 := by
  refine ⟨t, ?_⟩
  rw [k.pos_eq,k.j_eq,k.k_eq]
  exact h.2

theorem gap_eq : gapSq y0 = gapSq z := by simp [gapSq,B,dlt,k.pos_eq,k.j_eq,k.k_eq]
theorem span_eq : span y0 = span z := by rw [span,span,k.gap_eq]
theorem g_eq : g y0 = g z := by rw [g,g,k.span_eq]
theorem y_eq : m.y y0 = m.y z := by rw [Solver.y_eq,Solver.y_eq,e_eq,e_eq,B,B,k.pos_eq,k.j_eq,k.k_eq]
theorem hot_iff : m.Hot y0 ↔ m.Hot z := by rw [Model.Hot,Model.Hot,k.pos_eq,k.y_eq]
end Same

theorem Hconic (z : E) (hr : r ≠ 0) : m.H₀ (Plate.zoom r z) = r * m.H₀ z := by
  rw [Model.H₀,Model.H₀,(zoom_same z hr).y_eq]
  change r * P z * _ * _ = _
  kring

theorem Hact (z a) : m.H₀ (s.act a z) = m.H₀ z := by
  rw [Model.H₀,Model.H₀,(act_same z a).y_eq]
  rfl

structure Band (n : Ang) : Prop where
  charge : Limited (n 0)
  offset : Price 0 (n 1)
  time : Limited (n 2)

variable {n n' : Ang}

theorem Band.zero : Band 0 := ⟨Limited.zero,Price.zero,Limited.zero⟩

theorem Band.add (h : Band n) (k : Band n') : Band (n+n') :=
  ⟨h.charge.add k.charge,h.offset.add k.offset,h.time.add k.time⟩

theorem Band.price (h : Band n) : Price 0 n :=
  price_pi_iff.mpr (by intro i; fin_cases i; exact h.charge.price; exact h.offset; exact h.time.price)

def primary : Arena where
  s := s
  U := {z | Here z}
  B := 1000*α
  w := weight
  near z := {y | Close z y}
  allow z := {n | Band n ∧ (¬ m.Hot z → n 0 = 0 ∧ n 2 = 0)}
  ann := by linarith [ap]
  wnn z h := by unfold weight; linarith [Here.g_lo h]
  wide _ _ := fun _ => Close.disc
  sub _ h := fun _ k => Close.here k h
  trans _ _ _ k := Set.ext fun _ => ⟨Close.trans k, Close.trans (Close.symm k)⟩
  wn _ _ h k := by rw [weight,weight,Close.g_eq k h]
  allow_near _ _ h k := by rw [Close.hot_iff k h]
  act z h a := (act_same z a).here h h.1
  zoom z _ h l := (zoom_same z l.1.ne').here h (strip_zoom h.1 l)
  zero _ _ := ⟨Band.zero,fun _ => ⟨rfl,rfl⟩⟩
  plus _ _ _ _ i j := ⟨i.1.add j.1, fun c => by simp [(i.2 c),(j.2 c)]⟩
  cheap _ _ _ i := i.1.price

theorem primary_rot : Rotation primary s.act 0 where
  nn := le_rfl
  small := primary.ann.le
  mem _ h := primary.act h
  cost z _ a := by change weight _ = weight _; rw [weight,weight,(act_same z a).g_eq]
  allow z _ a := by simp only [primary,(act_same z a).hot_iff]
  zero z _ := act_zero ..
  add z _ a b := act_add ..
  commute z _ a b := by change s.act _ (s.act _ _) = s.act _ _; simp only [←act_add, add_comm a]
  zoom _ _ _ _ _ := rfl
  lifts := by
    rw [show Function.uncurry s.act = fun p => p.2 + hop s p.1 from funext fun _ => act_eq ..]
    exact .add (.snd .id) (.linear (.fst .id) _)
  near z _ a y k := by
    refine ⟨?_,k.Pdiff,k.Jdiff⟩
    rw [act_eq,act_eq,add_sub_add_right_eq_sub]; exact k.all
  hol z _ a := by simp only [funext (act_eq s a)]; exact .add .id (.const _)
  periodic _ h _ := h.periodic
  spec _ h _ hz _ hn l := by rw [neg_zero]; exact primary.cheap hz (h.allow hz hn l)

/-- Scalar regularity on an arena. -/
structure Clear (A : Arena) (f : Fn) : Prop where
  lifts : LiftsOn f A.U
  hol : ∀ ⦃z⦄, z ∈ A.U → Hol f (A.near z)

namespace Clear
variable {A : Arena} {f g : Fn}

theorem holAt (h : Clear A f) (hz : z ∈ A.U) : HolAt f z :=
  ⟨_,(h.hol hz).mono (A.wide hz)⟩

theorem const : Clear A (fun _ => x) := ⟨.const _,fun _ _ => .const _⟩

theorem add (h : Clear A f) (k : Clear A g) : Clear A (fun z => f z + g z) :=
  ⟨h.lifts.add k.lifts,fun _ t => (h.hol t).add (k.hol t)⟩

theorem sub (h : Clear A f) (k : Clear A g) : Clear A (fun z => f z - g z) :=
  ⟨h.lifts.sub k.lifts,fun _ t => (h.hol t).sub (k.hol t)⟩

theorem mul (h : Clear A f) (k : Clear A g) : Clear A (fun z => f z * g z) :=
  ⟨h.lifts.mul k.lifts,fun _ t => (h.hol t).mul (k.hol t)⟩

theorem pow (h : Clear A f) : Clear A (fun z => f z ^ (2:ℕ)) :=
  ⟨h.lifts.pow _,fun _ t => (h.hol t).pow _⟩

theorem div_const (h : Clear A f) : Clear A (fun z => f z / x) := by
  simp only [div_eq_mul_inv]; exact h.mul const

theorem div (h : Clear A f) (k : Clear A g) {p : ℝ}
    (c : ∀ z ∈ A.U, ExactPrice p (g z)) : Clear A (fun z => f z / g z) :=
  ⟨h.lifts.div k.lifts (fun z t => (c z t).low.ne_zero),
    fun _ t => (h.hol t).div (k.hol t) (fun _ hy => c _ (A.sub t hy))⟩

theorem sqrt (h : Clear A f) {p : ℝ} (c : ∀ z ∈ A.U, ExactPrice p (f z)) :
    Clear A (fun z => (f z).sqrt) := by
  refine ⟨h.lifts.sqrt, fun _ t _ a m => ?_⟩
  have b := c _ (A.sub t (m zero_mem_delta))
  exact (h.hol t a m).sqrt b.low (fun _ ht => (c _ (A.sub t (m ht))).price.sub b.price)

end Clear

theorem pos_clear : Clear primary pos := by constructor <;> unfold pos <;> zmove
theorem P_clear : Clear primary P := by constructor <;> unfold P <;> zmove

theorem j_clear : Clear primary j :=
  (show Clear primary J from by constructor <;> unfold J <;> zmove).div P_clear
    (fun _ => Here.Pval)

theorem B_clear : Clear primary B :=
  .mul .const ((show Clear primary b from by constructor <;> unfold b <;> zmove).div
    (.mul .const P_clear) (fun _ t => qw.unit.mul (Here.Pval t)))

theorem R_clear : Clear primary (fun z => m.R (pos z)) :=
  .add .const (.mul .const pos_clear)

theorem coeff_clear : Clear primary (fun z => coeff (pos z)) :=
  .div .const R_clear.pow (fun _ t => (Rw (Here.xpos t)).unit.pow 2)

theorem W_clear : Clear primary (fun z => m.W (pos z)) :=
  ⟨ms.lifts.comp pos_clear.lifts (fun _ => Here.xpos),
    fun _ t => (ms.hol _ (Here.xpos t)).comp (pos_clear.hol t)
      (fun _ hy => mem_disc.mpr (Close.xpos hy))⟩

theorem e_clear : Clear primary m.e := by
  rw [funext e_eq]
  exact .add (.mul .const W_clear)
    ((B_clear.pow.add (coeff_clear.mul (j_clear.pow.sub .const))).div_const)

theorem y_clear : Clear primary m.y :=
  .div_const (.sub (.sqrt (.add .const (.mul .const (.mul .const e_clear)))
    (fun _ h => (Here.radical h).unit)) .const)

theorem base_bill : Bill primary (-primary.B) m.H₀ := by
  have c : Clear primary m.H₀ := (P_clear.mul .const).mul y_clear
  have p : Paid primary (-primary.B) m.H₀ :=
    fun z h => (Here.Hprice h).mono (by change weight z + -(1000*α) ≤ _; linarith [ap])
  refine ⟨⟨⟨c.lifts,c.hol, ⟨-primary.B,
    fun z h => (p z h).mono (le_add_of_nonneg_left (primary.wnn h))⟩,
    fun _ _ _ _ => Hact .., fun _ h _ i bad => ?_⟩,
    fun _ _ _ l => Hconic _ l.1.ne'⟩, p⟩
  exact constant_mode i (fun e => bad (e ▸ primary.zero h)) (fun _ => Hact ..)

def premium := 10^190 * α

variable {H : Fn}

theorem premium_room : 100*primary.B ≤ premium := by
  change 100*(1000*α) ≤ 10^190*α
  price [ap]

theorem offered (l : m.Admits H) : Paid primary premium (H-m.H₀) := by
  intro z t
  have h : Here z := t
  have nz : m.weight z ≠ 0 := by
    unfold Model.weight; have := ms.h_pos; positivity
  have w : Price (weight z - 198*α) (m.weight z) := by
    change Price _ (m.h^2 * (1+j z^2+B z^2))
    unfold weight
    fprice [hval,h.gj,h.miss_prices.1] with [ap,h.g_hi]
  have c := (l.price z h).mul w
  rw [div_mul_cancel₀ _ nz] at c
  exact c.mono (by change weight z + (10^190*α) ≤ 10^200*α + _; price [ap])

theorem admitted (l : m.Admits H) : Gold primary H := by
  have o := offered l
  refine ⟨⟨l.lifts, fun _ t => (l.hol _ t).mono (fun _ k => mem_disc.mpr (Close.all k)),
    ⟨-primary.B, ?_⟩, fun _ t => l.deck _ t, ?_⟩, fun _ _ t hr => l.conic t.1.1 hr.1⟩
  · intro z t
    rw [← sub_add_cancel (H z) (m.H₀ z)]
    exact ((o z t).mono (by linarith [primary.wnn t,premium_room,primary.ann])).add
      ((base_bill.paid _ t).mono (by linarith [primary.wnn t]))
  · intro z t n i bad
    by_contra live
    obtain ⟨a,b,c⟩ := l.spectrum z t i live
    refine bad ⟨⟨a,b,c⟩, fun u => toric_frequency s (primary_rot.lifted l.lifts t) ?_
      (fun v => l.cold _ (primary.act t v) (mt (act_same z v).hot_iff.mp u)) i live⟩
    intro v w iw
    rw [orbit,orbit,add_comm,act_add]
    exact congrArg _ (l.deck _ (primary.act t v) iw)

/-! ## Differential -/

variable {X : Type} [Add X] [SMul K X] {u v : X} {f : X → K} {d : K}

theorem dW (h : HasDifZ f u v d) (hx : f u ∈ m.wellDomain) :
    HasDifZ (fun s => m.W (f s)) u v (m.W' (f u) * d) := by
  have c : HolAt m.W (f u) := ⟨_,ms.hol _ hx⟩
  refine (h.comp c).congr_value ?_
  simpa [smul_eq_mul, Model.W', mul_comm] using c.difZ_dir_smul d 1

theorem dR (h : HasDifZ f u v d) :
    HasDifZ (fun s => m.R (f s)) u v (τ^2 * d) :=
  ((HasDifZ.const m.mid).add ((HasDifZ.const (τ^2)).mul h)).congr_value (by simp)

theorem dcoeff (h : HasDifZ f u v d) (hx : f u ∈ m.wellDomain) :
    HasDifZ (fun s => coeff (f s)) u v (-2*m.a*τ^2*d / m.R (f u)^3) := by
  have nz := (Rw hx).nz
  refine ((HasDifZ.const _).div ((dR h).pow 2) (pow_ne_zero _ nz)).congr_value ?_
  norm_num
  kring [nz]

theorem dP (z d : E) : HasDifZ P z d (P d) := HasDifZ.id.snd.apply _
theorem dJ (z d : E) : HasDifZ J z d (J d) := HasDifZ.id.snd.apply _
theorem db (z d : E) : HasDifZ b z d (b d) := HasDifZ.id.snd.apply _
theorem dx (z d : E) : HasDifZ pos z d (pos d) := HasDifZ.id.fst.apply _

def slope (j x : K) := m.W' x - m.a*(j^2-1) / m.R x^3
def baseP (z : E) := B z ^ 2 + coeff (pos z)*j z ^ 2
def head (z : E) := m.c * gain / (1+2*m.y z)

def VP (z : E) := m.c*m.y z - head z * baseP z
def VJ (z : E) := head z * coeff (pos z) * j z
def Vb (z : E) := head z * B z * τ / s.q
def Ux (z : E) := P z * head z * τ^2 * slope (j z) (pos z)

namespace Here
variable (h : Here z) (d : E)
include h

theorem dj : HasDifZ j z d ((J d - j z * P d) / P z) :=
  ((dJ z d).div (dP z d) h.Ppos.ne').congr_value (by unfold j; kring [h.Ppos.ne'])

theorem dB : HasDifZ B z d ((τ*b d / s.q - B z * P d)/P z) := by
  refine ((HasDifZ.const τ).mul ((db z d).div ((HasDifZ.const s.q).mul (dP z d))
    (mul_ne_zero qw.nz h.Ppos.ne'))).congr_value ?_
  unfold B Rig.k; kring [h.Ppos.ne',qw.nz]

theorem de : HasDifZ m.e z d
    (τ^2 * slope (j z) (pos z) * pos d +
      (-(baseP z) * P d + coeff (pos z)*j z*J d + B z * τ * b d / s.q) / P z) := by
  rw [funext e_eq]
  refine (((HasDifZ.const (τ^2)).mul (dW (dx z d) h.xpos)).add
    ((((h.dB d).pow 2).add ((dcoeff (dx z d) h.xpos).mul
      (((h.dj d).pow 2).sub (HasDifZ.const 1)))).div (HasDifZ.const 2) (by norm_num))).congr_value ?_
  norm_num
  unfold slope baseP
  kring

/-- Differential in terms of that of the scaled energy, for reuse on the rotor. -/
theorem dH {u} (k : HasDifZ m.e z d u) :
    difZ m.H₀ z d = m.c*m.y z * P d + P z * head z * u := by
  have y := (y_clear.holAt h).hasDifZ d
  have l := y.mul ((HasDifZ.const 1).add y)
  have e := l.uniq (((HasDifZ.const gain).mul k).congr
    ⟨_,fun _ hy => (ypoly (primary.around h hy)).symm⟩)
  refine (((dP z d).mul (HasDifZ.const m.c)).mul y).difZ.trans ?_
  unfold head; kring [e,h.ramp.nz]

theorem push : difZ m.H₀ z d = VP z * P d + VJ z * J d + Vb z * b d + Ux z * pos d := by
  rw [h.dH d (h.de d)]
  unfold VP VJ Vb Ux; kring [h.Ppos.ne']

theorem charVec : Plate.charVec m.H₀ z =
    (basept 1 (VP z) (VJ z) (Vb z), triple 0 0 (-Ux z)) := by
  have p : Plate.dp m.H₀ z = triple (VP z) (VJ z) (Vb z) := by
    funext i
    rw [Plate.dp,h.push]
    fin_cases i <;> simp [P,J,b,pos]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [Plate.charVec,p]; rfl
  · change -Plate.dx m.H₀ z i = _
    rw [Plate.dx,h.push]
    fin_cases i <;> simp [P,J,b,pos]

theorem headVal : ExactPrice (2*cost) (head z) := by
  unfold head; fprice [cw.unit,gval,h.ramp.unit]
  exact h.ramp.nz

theorem VbVal : Price (weight z + α) (Vb z) := by
  unfold weight Vb
  fprice [h.headVal,h.miss_prices.1,τval,qw.unit] with [h.g_hi]

theorem slopeVal : Price (2*min 0 (g z)) (slope (j z) (pos z)) := by
  obtain ⟨_,_,t⟩ := ms.tails
  unfold slope
  fprice [(Limited.of_bound (t _ h.xpos).1).price,h.gj,aw.unit,(Rw h.xpos).unit]

theorem UxVal : Price (weight z + α) (Ux z) := by
  unfold weight Ux
  fprice [h.Pval,h.headVal,τval,h.slopeVal] with [ap,h.g_hi]

end Here

def rate (z : E) : Ang := triple (VP z + VJ z) (VJ z / s.L) (s.u + s.r*VP z + s.v*VJ z)

theorem hop_rate (z) : hop s (cycle (rate z)) = (basept 1 (VP z) (VJ z) 0, 0) := by
  change s.act _ 0 = _
  rw [Rig.act,cycle,smul_inv_smul₀ circle_pos.ne']
  simp [Rig.translate,move,rate,mul_div_cancel₀ _ lval.2.ne_zero]
  congr 1
  kring [unz]

theorem primary_detune : Detunes primary s.act 0 α m.H₀ rate := by
  intro S l p c z hz
  have e : difZ (fun a => S (s.act a z)) 0 (cycle (rate z)) =
      difZ S z (hop s (cycle (rate z))) :=
    difZ_congr_line (Filter.Eventually.of_forall fun t => by simp [act_eq])
  rw [Plate.drift,e,hop_rate,(Here.charVec hz),
    ← (l.holAt hz).difZ_dir_sub]
  have d : (basept 1 (VP z) (VJ z) (Vb z), triple 0 0 (-Ux z)) -
      (basept 1 (VP z) (VJ z) 0, 0) = (basept 0 0 0 (Vb z), triple 0 0 (-Ux z)) := by
    refine Prod.ext (funext fun i => ?_) (sub_zero _)
    fin_cases i <;> simp
  rw [d,show primary.w z+p+4*0+α = p+(weight z+α) by change weight z+_+_+_ = _; ring]
  refine (l.hol hz).price_difZ_scaled (fun _ hy => c _ (primary.sub hz hy)) fun t ht => ?_
  have v : Price (weight z+α) (basept 0 0 0 (Vb z), triple 0 0 (-Ux z)) := by
    refine price_prod_iff.mpr ⟨price_pi_iff.mpr (fun i => ?_), price_pi_iff.mpr (fun i => ?_)⟩
    · fin_cases i <;> first | exact Price.zero | exact Here.VbVal hz
    · fin_cases i <;> first | exact Price.zero | exact (Here.UxVal hz).neg
  refine ⟨?_,?_,?_⟩
  · rw [add_sub_cancel_left]; zprice [v,ht]
  · simp [P]
  · simp [J]

end

/-! ## Doppler gap and first reduction -/

open ZoomCalc

-- We use the Zoom theories as a package throughout the solver.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

variable [Zoom] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [GenericTheory]
variable [Label]

variable {z y : E} {n : Ang}

theorem ang_int (h : CartInt n) (i) : IntK (n i) := cartInt_k.mp (cartInt_pi.mp h i)

theorem int_low {x : K} (h : IntK x) (nz : x ≠ 0) : Low 0 x := by
  have i := IntK.zero.add_one_le (h.mul h) (mul_self_pos.mpr nz)
  zprice +sign [i]

def dop (z : E) (n : Ang) := n ⬝ᵥ rate z

theorem dop_eq (z n) : dop z n =
    n 0 * (VP z+VJ z) + n 1 * (VJ z/s.L) +
      n 2 * (s.u + s.r*VP z + s.v*VJ z) := by
  simp [dop,dotProduct,rate,Fin.sum_univ_three]

namespace Here
variable (h : Here z)
include h

theorem VJ_price : Price (2*cost + min 0 (g z)) (VJ z) := by
  unfold VJ; fprice [h.headVal,h.coeffWarm.unit,h.gj]

theorem VP_eq : VP z =
    (m.c * -m.y z)/(1+2*m.y z) + head z*(2*vert (pos z) - coeff (pos z)) := by
  have e := h.ypoly
  rw [e_eq] at e
  unfold VP head baseP
  kring [e,h.ramp.nz]

theorem pair_eq : VP z + VJ z =
    head z * (-gapSq z / 2 + m.y z * coeff (pos z)*dlt z +
      (1+2*m.y z)*vert (pos z)) / (1+m.y z) := by
  have e := h.ypoly
  rw [e_eq] at e
  unfold VP VJ head baseP gapSq dlt
  kring [e,h.ramp.nz,h.yplus.nz]

theorem par_dop (hot : m.Hot z) (band : Band n) (i : CartInt n)
    (p : n 0 ≠ 0) (a : n 2 = 0) (e : ExactPrice (2*g z) (gapSq z)) :
    ExactPrice (weight z) (dop z n) := by
  have b : Price (200*α) (vert (pos z)) := by
    unfold vert; fprice [τval,Wprice h.xpos hot.1 le_rfl]
  have c : High (2*g z) (m.y z * coeff (pos z)*dlt z) := by
    fprice [h.yv,h.coeffWarm.unit,h.miss_prices.2] with [regime,h.g_hi,h.g_lo]
  have d : ExactPrice (weight z) (VP z + VJ z) := by
    rw [h.pair_eq]
    unfold weight
    zprice [h.headVal,e,c,h.ramp.unit,b,h.g_hi,h.yplus.unit,ap]
  have t : High (weight z) (n 1 * (VJ z/s.L)) := by
    unfold weight
    fprice [band.offset,h.VJ_price,lval.2] with [h.g_hi,ap]
  rw [dop_eq,a,zero_mul,add_zero]
  zprice [d,t,int_low (ang_int i 0) p,band.charge.price]

theorem opp_dop (hot : m.Hot z) (band : Band n) (i : CartInt n) (p : n 2 ≠ 0) :
    ExactPrice 0 (dop z n) := by
  obtain ⟨r,rp,rs,irr⟩ := ms.r
  obtain ⟨c,cp,cs⟩ := cw
  obtain ⟨a,ha⟩ := band.charge.exists_int (ang_int i 0)
  obtain ⟨b,hb⟩ := band.time.exists_int (ang_int i 2)
  have bn : (b:ℝ) ≠ 0 := by
    rw [hb] at p
    exact_mod_cast (by exact_mod_cast p : b ≠ 0)
  obtain ⟨u,y,alt⟩ : ∃ u, Shadows (m.y z) u ∧ (u=0 ∨ u=199/2) :=
    hot.2.elim (fun l => ⟨_,l,.inl rfl⟩) (fun l => ⟨_,l,.inr rfl⟩)
  have nz : (1+2*u) ≠ 0 := by rcases alt with rfl|rfl <;> norm_num
  have us : Shadows s.u (c*r) := by
    have j := ms.u.add (cs.mul rs)
    rw [sub_add_cancel,zero_add] at j
    exact j
  have ps : Shadows (VP z) (c * -u/(1+2*u)) := by
    have l : High 0 (head z*(2*vert (pos z) - coeff (pos z))) := by
      fprice [h.headVal,h.vertP,h.coeffWarm.unit] with [regime]
    rw [h.VP_eq]
    simpa using ((cs.mul y.neg).div (Shadows.one.add ((Shadows.ofNat 2).mul y)) nz).add l.shadows
  have j := h.VJ_price.high (show 0 < _ by price [regime,h.g_lo])
  have v : High 0 (s.v * VJ z) := by
    have l : Price 0 s.v := ms.v.price
    zprice [j,l]
  have t : High 0 (n 1 * (VJ z/s.L)) := by zprice [j,band.offset,lval,ap]
  rw [dop_eq,ha,hb]
  refine ((((Shadows.intCast a).mul (ps.add j.shadows)).add t.shadows).add
    ((Shadows.intCast b).mul ((us.add (rs.mul ps)).add v.shadows))).exactPrice ?_
  rcases alt with rfl|rfl
  · simp [bn,rp.ne',cp.ne']
  · intro e
    apply irr.ne_rational (a*199) (b*201)
    push_cast
    rw [eq_div_iff (mul_ne_zero bn (by norm_num))]
    apply mul_left_cancel₀ cp.ne'
    linear_combination 400*e

end Here

theorem baseP_clear : Clear primary baseP :=
  B_clear.pow.add (coeff_clear.mul j_clear.pow)

theorem head_clear : Clear primary head :=
  .div .const (.add .const (.mul .const y_clear)) (fun _ h => (Here.ramp h).unit)

theorem VP_clear : Clear primary VP := .sub (.mul .const y_clear) (head_clear.mul baseP_clear)
theorem VJ_clear : Clear primary VJ := (head_clear.mul coeff_clear).mul j_clear

theorem dop_clear (n) : Clear primary (fun z => dop z n) := by
  simp only [dop_eq]
  exact .add (.add (.mul .const (VP_clear.add VJ_clear)) (.mul .const VJ_clear.div_const))
    (.mul .const (.add (.add .const (.mul .const VP_clear)) (.mul .const VJ_clear)))

/-- Pull a lift to an orbit/grid product in the first coordinate. -/
theorem leftLift {U : Set E} {f : Fn} (l : LiftsOn f U) :
    LiftsOn (fun p : E × Ang => f p.1) (U ×ˢ gridZ.set) :=
  l.comp (.fst .id) fun _ h => h.1

theorem dop_lifts : LiftsOn (Function.uncurry dop) (primary.U ×ˢ gridZ.set) := by
  have l := leftLift VP_clear.lifts
  have k := leftLift VJ_clear.lifts
  change LiftsOn (fun p : E × Ang => dop p.1 p.2) _
  simp only [dop_eq, div_eq_mul_inv]
  zmove [l,k]

theorem Same.dop_eq (h : Same z y) (n) : dop y n = dop z n := by
  simp only [Solver.dop_eq,VP,VJ,head,baseP,B,h.y_eq,h.k_eq,h.j_eq,h.pos_eq]

def fraction (z : E) := gapSq z / span z
def fractionOn (z : E) := (fraction z).smoothTransition

/-- Detect a nonzero integer. -/
def lit (x : K) := (x^2).smoothTransition

def mask (z : E) (n : Ang) := (1-lit (n 2)) * (1 - lit (n 0)*fractionOn z)

/-- Continuous reciprocal off a tiny threshold, odd everywhere. -/
def tiny := mon (2*cost + 199*α)
def capInv (x : K) := x / max (tiny^2) (x^2)

def first : Weights where
  pull z n := (1 - mask z n)*capInv (dop z n)
  keep := mask

theorem Same.first_eq (h : Same z y) (n) : first.both y n = first.both z n := by
  simp only [Weights.both,first,h.dop_eq,mask,fractionOn,fraction,h.span_eq,h.gap_eq]

theorem lit_zero : lit 0 = 0 := by simp [lit]

theorem lit_one {x : K} (i : IntK x) (nz : x ≠ 0) : lit x = 1 := by
  apply K.smoothTransition.one_of_one_le
  simpa [sq] using IntK.zero.add_one_le (i.mul i) (mul_self_pos.mpr nz)

theorem mask_price (z n) : Price 0 (mask z n) := by
  unfold mask lit fractionOn
  fprice [Price.smoothTransition]

theorem gap_clear : Clear primary gapSq :=
  B_clear.pow.add (coeff_clear.mul (j_clear.sub .const).pow)

theorem span_clear : Clear primary span := .add .const gap_clear

theorem frac_clear : Clear primary fraction where
  lifts := gap_clear.lifts.div span_clear.lifts (fun _ h => (Here.span_pos h).ne')
  hol _ h := (gap_clear.hol h).div (span_clear.hol h)
    (fun _ k => (Close.g_eq k h) ▸ Here.span_val (primary.sub h k))

theorem Here.frac_price (h : Here z) : Price 0 (fraction z) := by
  unfold fraction; zprice [h.span_val,h.gap_price]

theorem on_clear : Clear primary fractionOn where
  lifts := frac_clear.lifts.smoothTransition
  hol _ h _ a u := (frac_clear.hol h a u).smoothTransition (fun _ t =>
    (Here.frac_price (primary.sub h (u t))).sub (Here.frac_price (primary.sub h (u zero_mem_delta))))

theorem mask_clear (n) : Clear primary (fun z => mask z n) :=
  .mul .const (.sub .const (.mul .const on_clear))

theorem cap_lift : Lifts capInv :=
  LiftsOn.id.div ((LiftsOn.const _).max (LiftsOn.id.pow _))
    (fun _ _ => ((sq_pos_of_pos (mon_pos _)).trans_le (le_max_left _ _)).ne')

theorem first_lift : LiftsOn (Function.uncurry first.both) (primary.U ×ˢ gridZ.set) := by
  have j : LiftsOn (fun p : E × Ang => mask p.1 p.2) (primary.U ×ˢ gridZ.set) := by
    unfold mask lit
    zmove [leftLift on_clear.lifts]
  exact .pair (((LiftsOn.const _).sub j).mul (cap_lift.comp dop_lifts (fun _ _ => trivial))) j

theorem mask_center (z) (o : n 0 = 0) (t : n 2 = 0) : mask z n = 1 := by simp [mask,o,t,lit_zero]

theorem Here.cases_dop (h : Here z) (a : n ∈ primary.allow z) (i : CartInt n) :
    (∀ y ∈ primary.near z, mask y n = 1) ∨
      ∃ p ≤ weight z, ∀ y ∈ primary.near z, ExactPrice p (dop y n) := by
  by_cases hot : m.Hot z
  swap
  · obtain ⟨o,t⟩ := a.2 hot
    exact .inl fun _ _ => mask_center _ o t
  by_cases t : n 2 = 0
  swap
  · exact .inr ⟨0,primary.wnn h,fun _ k =>
      (Close.here k h).opp_dop (Close.hot k h hot) a.1 i t⟩
  by_cases o : n 0 = 0
  · exact .inl fun _ _ => mask_center _ o t
  by_cases e : ExactPrice (2*g z) (gapSq z)
  · refine .inr ⟨weight z,le_rfl,fun y k => ?_⟩
    rw [weight,← Close.g_eq k h]
    exact (Close.here k h).par_dop (Close.hot k h hot) a.1 i o t
      (by rw [Close.g_eq k h]; zprice [Close.gapdiff k h,e])
  · refine .inl fun y k => ?_
    have b := (Close.here k h).span_val
    rw [Close.g_eq k h] at b
    have u : High 0 (fraction y) := by
      unfold fraction; zprice [Close.gapdiff k h,e,h.gap_price,b]
    have r : fractionOn y = 0 := K.smoothTransition.zero_of_small u
    simp [mask,r,t,lit_zero]

theorem cap_eq {x : K} {p : ℝ} (v : ExactPrice p x) (l : p < 2*cost + 199*α) :
    capInv x = x⁻¹ := by
  have a : tiny^2 ≤ x^2 := by unfold tiny; zprice +sign [v,l]
  rw [capInv,max_eq_right a]; kring

theorem pull_one (h : mask z n = 1) : first.pull z n = 0 := by simp [first,h]

theorem first_safe : first.Safe primary s.act rate 0 where
  act z _ a := (act_same z a).first_eq
  spin z _ a := (act_same z a).first_eq
  zoom z _ _ hr := (zoom_same z hr.1.ne').first_eq
  symm z _ n := by simp [first,dop,mask,lit,capInv,neg_div]
  lifts := first_lift
  pass _ l z hz n i live := by
    have h : Here z := hz
    have j := primary.wide hz mem_disc_self
    have m := (mask_clear n).hol hz
    have c := mask_price z n
    simp only [neg_zero,sub_zero]
    rcases h.cases_dop (l.allow hz i live) i with w|⟨p,b,d⟩
    · refine ⟨.pair ((Hol.const _).congr (fun _ k => (pull_one (w _ k)).symm)) m, ?_,c,?_⟩
      · rw [pull_one (w _ j)]; exact Price.zero
      · rw [pull_one (w _ j), mul_zero, sub_zero]; exact w _ j
    · have t : p < 2*cost + 199*α := by unfold weight at b; linarith [ap,h.g_hi]
      have e y (k : y ∈ primary.near z) :
          first.pull y n = (1-mask y n)/dop y n := by
        simp only [first,cap_eq (d y k) t,div_eq_mul_inv]
      refine ⟨.pair ((((Hol.const _).sub m).div ((dop_clear n).hol hz) d).congr
        (fun _ k => (e _ k).symm)) m, ?_, c, ?_⟩
      · rw [e _ j]; change Price (-(weight z)) _; zprice [d z j,c,b]
      · rw [e _ j]; change mask z n = 1 - dop z n * _
        kring [(d z j).low.ne_zero]

structure PhaseOne where
  H : Fn
  S : Fn
  H₁ : Fn
  r : Result primary s.act first (premium - 10*primary.B) m.H₀ H S H₁

theorem first_reduction {H} (l : m.Admits H) : ∃ k : PhaseOne, k.H = H := by
  obtain ⟨S,T,r⟩ := reduce premium_room ap (show α ≤ 1000*α by linarith [ap])
    base_bill (fun z _ => Hact z) (admitted l) (offered l)
    primary_rot first_safe primary_detune
  exact ⟨⟨H,S,T,r⟩,rfl⟩

namespace PhaseOne
variable (k : PhaseOne) (h : Here z)
include h

theorem hot (nz : k.S z ≠ 0) : m.Hot z := by
  obtain ⟨n,i,l⟩ := primary_rot.find k.r.gen.toGood h nz
  by_contra u
  obtain ⟨o,t⟩ := (k.r.gen.allow h i l).2 u
  exact k.r.pull h i l (pull_one (mask_center z o t))

theorem support (nz : k.S z ≠ 0) : s.Table (1/4) z := ms.room _ h (k.hot h nz)

theorem static_mode (i : CartInt n) (l : mode s.act k.H₁ n z ≠ 0) : n 2 = 0 := by
  by_contra t
  apply k.r.keep h i (fun e => t (by rw [e];rfl)) l
  simp [first,mask,lit_one (ang_int i 2) t]

theorem static : ∀ t, k.H₁ (move t 0 0 z) = k.H₁ z :=
  k.r.target.auto h unz fun _ => k.static_mode h

theorem charged (i : CartInt n) (l : mode s.act k.H₁ n z ≠ 0) (o : n 0 ≠ 0) :
    Price 0 (pos z) ∧ Price (99*α) (dlt z) ∧ Price (-α) (s.k z) := by
  have hot : m.Hot z := by
    by_contra u
    exact o ((k.r.target.allow h i l).2 u).1
  have lwp : 99*α ≤ g z := by
    by_contra! d
    have e : fractionOn z = 1 := by
      apply K.smoothTransition.one_of_small
      rw [show 1-fraction z = fence/span z by
        have nz := h.span_pos.ne'
        unfold fraction span at *
        kring [nz]]
      zprice [d,fenceVal,h.span_val]
    apply k.r.keep h i (fun a => o (by rw [a];rfl)) l
    simp [first,mask,e,lit_one (ang_int i 0) o]
  have b := h.miss_prices
  refine ⟨hot.1,b.2.mono lwp,?_⟩
  have v := b.1
  unfold B at v; zprice [v,τval,lwp]

end PhaseOne

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver
