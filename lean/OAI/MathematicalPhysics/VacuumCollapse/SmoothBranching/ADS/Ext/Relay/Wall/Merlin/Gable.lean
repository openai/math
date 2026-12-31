module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin.Sound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TrigBox

/-!
# Coverage and roof

We finish our estimates on single wedges, especially coverage. We
don't need to determine a full footprint: we want some fairly simple
regions in state space that are definitely reached. We relate one such
region tightly to a roof that both wedges can't significantly overstep.
The other region is a trench across which one can switch between wedges.

Then we provide the `Table` assembly contract for our wedge geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped ZoomCalc.Cloud.RFast KArith TrigBox

open Ultra ZoomCalc
open ZoomCalc.Cloud ZoomCalc.Cart
open Wall Wall.Course
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast
open Wall.Copy (plus minus)
open Set

/-! ## The small branch of arccos -/

section
variable [Zoom]

def acos (x : K) := K.of (Real.arccos (rep x))

abbrev acRange : Set K := Ico 0.39 1

structure Branch (x y : K) : Prop where
  nonneg : 0 ≤ y
  time : Time y
  eq : y.cos = x

variable {x y : K}

private theorem ac_lift (hx : x ∈ acRange) {X : Hy ℝ} (r : Reads x X) :
    Branch x (K.of (Real.arccos X)) ∧ Reads (K.of (Real.arccos X)) (Real.arccos X) := by
  have m : Moderate (Real.arccos X) := (Moderate.const Real.pi).of_bound
    (.of_abs_le (.of_forall (by
      intro
      rw [abs_of_nonneg (Real.arccos_nonneg _),abs_of_pos Real.pi_pos]
      exact Real.arccos_le_pi _)))
  have v := m.reads
  have n := Reads.zero.le v (.of_forall (Real.arccos_nonneg _))
  have ev : Ev (Real.cos 1.18 < X ∧ X < 1) := by
    have lo : 0.385 < x := (show (0.385 : K) < 0.39 from by karith).trans_le hx.1
    filter_upwards [(decimal_read ..).ev_lt r lo,r.ev_lt .one hx.2] with i l h
    exact ⟨(show Real.cos 1.18 < 0.385 from by trigbox []).trans l,h⟩
  refine ⟨⟨n,?_,?_⟩,v⟩
  · rw [Time, abs_of_nonneg n]
    apply v.le (decimal_read ..)
    filter_upwards [ev] with i e
    exact (Real.arccos_le_arccos e.1.le).trans (Real.arccos_cos (by norm_num)
      ((by norm_num : (1.18 : ℝ) ≤ 2).trans Real.two_le_pi)).le
  · apply v.cos.eq r
    filter_upwards [ev] with i e
    exact Real.cos_arccos ((Real.neg_one_le_cos _).trans e.1.le) e.2.le

theorem branch (hx : x ∈ acRange) : Branch x (acos x) := (ac_lift hx (.rep x)).1

variable [IntegrationTheory] [ElemTheory]

theorem acos_le (ny : 0 ≤ y) (hx : x ∈ acRange) (l : y.cos ≤ x) :
    acos x ≤ y := by
  by_contra! hy
  have b := branch hx
  exact ((cos_decrease ny hy b.time).trans_le l).ne b.eq

theorem le_acos (hy : Time y) (hx : x ∈ acRange) (l : x ≤ y.cos) :
    y ≤ acos x := by
  by_contra! h
  have b := branch hx
  exact ((cos_decrease b.nonneg h hy).trans_le b.eq.le).not_ge l

theorem acos_read (hx : x ∈ acRange) {X : Hy ℝ} (r : Reads x X) :
    Reads (acos x) (Real.arccos X) := by
  obtain ⟨b,v⟩ := ac_lift hx r
  rwa [le_antisymm (acos_le b.nonneg hx b.eq.le) (le_acos b.time hx b.eq.ge)]

theorem acos_lifts : LiftsOn acos acRange :=
  ⟨Real.arccos, by intro x hx _ r; exact acos_read hx r⟩

end

/-! ## From approximate leading hits to coverage -/

section
variable [Zoom] [IntegrationTheory]

theorem circle_param {x y : K} (h : x^2+y^2=1) : ∃ z : K, z.cos = x ∧ z.sin = y := by
  have l : x ∈ Set.uIcc K.pi.cos (K.cos 0) := by
    rw [K.cos_pi, K.cos_zero]
    exact mem_uIcc_of_le (by karith [h,sq_nonneg y,sq_nonneg (x+1)])
      (by karith [h,sq_nonneg y,sq_nonneg (x-1)])
  obtain ⟨z,-,e⟩ := intermediate_valueZ LiftsOn.id.cos l
  have s : z.sin^2 = y^2 := by rw [← e] at h; karith [h,z.sin_sq_add_cos_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with g|g
  · exact ⟨z,e,g⟩
  · exact ⟨-z,by simp [e],by simp [g]⟩

private theorem rotate {a b x y : K} (h : a^2+b^2 = x^2+y^2) :
    ∃ z, turn z a b = (x,y) := by
  by_cases n : a^2+b^2=0
  · have f {u v : K} (g : u^2+v^2=0) : u = 0 ∧ v = 0 := by
      rw [add_eq_zero_iff_of_nonneg (sq_nonneg u) (sq_nonneg v)] at g
      simpa using g
    obtain ⟨rfl,rfl⟩ := f n
    obtain ⟨rfl,rfl⟩ := f (h.symm.trans n)
    exact ⟨0, by simp [turn]⟩
  have eq : ((a*x+b*y)/(a^2+b^2))^2+((a*y-b*x)/(a^2+b^2))^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ n)]
    karith [congrArg ((a^2+b^2)* ·) h]
  obtain ⟨z,c,s⟩ := circle_param eq
  refine ⟨z,?_⟩
  rw [turn,c,s]
  congr 1
  · rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff n]
    karith
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff n]
    karith

theorem unit_lon (w : Copy) {a t : K} {x : Vec K} (h : x ⬝ᵥ x = 1)
    (v : a.cos*t.cos = x 2) : ∃ z, unit w z a t = x := by
  let n := unit w 0 a t
  have norm : n ⬝ᵥ n = 1 := unit_unit ..
  have last : n 2 = x 2 := (unit_last ..).trans v
  simp only [dotProduct,Fin.sum_univ_three,last] at norm h
  have pair : (n 0,n 1) = (a.sin*t.cos,-(w.sign*t.sin)) := by
    unfold n; rw [← turn_unit]; simp [turn]
  have diff : (n 0)^2+(n 1)^2=(x 0)^2+(x 1)^2 := by karith [norm,h]
  rw [Prod.mk.injEq] at pair
  rw [pair.1,pair.2] at diff
  obtain ⟨z,e⟩ := rotate diff
  rw [turn_unit,Prod.mk.injEq] at e
  use z
  funext i
  fin_cases i
  exacts [e.1,e.2,(unit_last ..).trans v]

/-- Approximate leading hit, in comfortable bounds. -/
structure Stone (p : K) (w : Copy) (x : State K) (a t : K) : Prop where
  aperture : a ∈ Icc (0.1*p) (0.9*p)
  time : |t| ≤ 1.07
  vertical : a.cos*t.cos = x.2.1 2
  radial : |x.2.2 - Wall.radial p w a t| ≤ 3*p^30

variable [GenericTheory]
variable {p a t : K} {x : State K} {w : Copy}

theorem Stone.near (s : Stone p w x a t) (un : x.2.1 ⬝ᵥ x.2.1 = 1) (h : 0 < p) :
    ∃ z ∈ sheet p, z.1 1 = a ∧ z.2 = t ∧ size (x-orbit p w z) ≤ 3*p^30 := by
  obtain ⟨f,e⟩ := unit_lon w un s.vertical
  let z : Param K := (![f,a,x.1-K.sqrt 27*t],t)
  refine ⟨z,⟨?_,s.time.trans (by karith)⟩,rfl,rfl,?_⟩
  · change a ∈ _
    exact ⟨by karith [h,s.aperture.1],by karith [h,s.aperture.2]⟩
  · rw [Cost.state_sub]
    change max |x.1 - (x.1-K.sqrt 27*t+K.sqrt 27*t)|
      (max (size (x.2.1-unit w f a t)) _) ≤ _
    rw [e,sub_self,size_zero,sub_add_cancel,sub_self,abs_zero]
    have l : 0 ≤ 3*p^30 := by positivity
    exact max_le l (max_le l s.radial)

end

section
variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}
variable [GenericTheory] [ElemTheory] [IntegrationTheory] [ArcTheory]

theorem Weave.land (v : Weave p d w c) :
    Fell (∀ (x : State K) a t, x.2.1 ⬝ᵥ x.2.1 = 1 → Stone p w x a t →
      ∃ y ∈ sheet p, c y = x ∧ |y.2| ≤ 1.10 ∧ |y.2-t| ≤ ep p ∧ y.1 1 ≤ 0.95*p) := by
  have n : Fell (3*p^30+p^500*d ≤ p^25 ∧ p^25/p^6 ≤ ep p ∧
      ep p ≤ 0.01 ∧ ep p ≤ 0.01*p) := by rfast [v.scale,ep_eq p]
  filter_upwards [v.scale.1.1,n,v.fit,v.inverse] with i hp g fit inv
  intro x a t un s
  obtain ⟨z,hz,rfl,rfl,r⟩ := s.near un hp
  have l := fit.pos (band_of_sheet hp hz)
  have m : size (x - c z) ≤ p^25 := by
    have tri := (size_add_le (x-orbit p w z) (-(c z-orbit p w z)))
    rw [size_neg, neg_sub, sub_add_sub_cancel] at tri
    exact tri.trans ((add_le_add r l).trans g.1)
  obtain ⟨y,-,e,b⟩ := inv z hz x un m
  obtain ⟨⟨-,ap,-⟩,dt⟩ := Cost.par_le.mp
    (b.trans ((div_le_div_of_nonneg_right m (pow_nonneg hp.le _)).trans g.2.1))
  change |y.1 1 - z.1 1| ≤ ep p at ap
  change |y.2-z.2| ≤ ep p at dt
  have ty : |y.2| ≤ 1.10 := by
    have add := abs_add_le (y.2-z.2) z.2
    rw [sub_add_cancel] at add
    exact add.trans (by karith [dt,g.2.2.1,s.time])
  obtain ⟨L,R⟩ := abs_le.mp ap
  have hi : y.1 1 ≤ 0.95*p := by karith [hp,R,s.aperture.2,g.2.2.2]
  exact ⟨y, ⟨⟨by karith [hp,L,s.aperture.1,g.2.2.2],by karith [hp,hi]⟩,
    ty.trans (by karith)⟩,e,ty,dt,hi⟩

end

/-! ## Roof formula -/

section
variable [Zoom]

/-- Aperture at the roof. -/
def lip (p : K) := low p minus

def raw (p v : K) := v / (lip p).cos
def cap (p v : K) := min (1-p^3) (max 0.39 (raw p v))
def span (p v : K) := acos (cap p v)

def profile (p v : K) := radial p minus (lip p) (span p v)

variable [ElemTheory] [IntegrationTheory]

theorem roof_eq {p : ℝ} (h : 0 < K.real p) (l : (lip (K.real p)).cos ≠ 0) {v : K}
    (b : cap (K.real p) v ∈ acRange) :
    roofK p v = min 0.24 (profile (K.real p) v) := by
  have rd := Reads.real p
  have a := low_read minus rd
  have hp : 0 < p := K.real_strictMono.lt_iff_lt.mp (by simpa)
  have k := roofK_models hp (mem_univ v) (Reads.rep v)
  apply k.uniq
  refine (decimal_read ..).min (radial_read rd h minus a (acos_read b ?_)
    (branch b).time.ok (branch b).time.neg.ok)
  exact (Reads.one.sub (rd.pow 3)).min
    ((decimal_read ..).max ((Reads.rep v).div a.cos l))

end

section
variable [Overcast] {p v : HK}

theorem lip_eq (p : HK) : Fell (lip p = 0.25*p+p^18) := .of_forall rfl

namespace Width

theorem lip_mag (h : Width p) : lip p ≃ₛ p := by rfast [h,lip_eq p]

theorem lip_mo (h : Width p) : Moment (lip p) := moment (by rfast [h,h.lip_mag])

theorem ac (h : Width p) (v : HK) : Fell (cap p v ∈ acRange) := by
  have g : Fell (p^3 ≤ 0.5 ∧ 0 < p^3) := by rfast [h]
  exact g.mono fun ⟨l,r⟩ =>
    ⟨le_min (by karith [l]) (le_max_left ..), (min_le_left ..).trans_lt (by karith [r])⟩

theorem branch (h : Width p) (v : HK) : Fell (Branch (cap p v) (span p v)) :=
  (h.ac v).mono Merlin.branch

theorem span_nonneg (h : Width p) (v : HK) : Fell (0 ≤ span p v) :=
  (h.branch v).mono Branch.nonneg

theorem span_mo (h : Width p) (v : HK) : Moment (span p v) :=
  (h.branch v).mono Branch.time

theorem ridge (h : Width p) (v : HK) : Strip p (lip p) (span p v) :=
  ⟨h,h.lip_mag,h.span_mo v⟩

variable [ElemTheory] [IntegrationTheory]

theorem profile_range (h : Width p) (v : HK) : Fell (profile p v ∈ Icc 0.10 0.22) :=
  ((h.ridge v).range minus).mono fun ⟨l,r⟩ =>
    ⟨le_trans (by karith) l,le_trans r (by karith)⟩

theorem roof {p : [Drop] → ℝ} (h : Width (K.real p)) :
    Fell (∀ v, roofK p v = profile (K.real p) v) := by
  drip v
  have l : Fell ((lip (K.real p)).cos ≠ 0) := by rfast [h.lip_mo.cos]
  filter_upwards [h.1,l,h.ac v,h.profile_range v] with i hp hl b r
  exact (roof_eq hp hl b).trans (min_eq_right (r.2.trans (by karith)))

end Width

end

/-! ## Recognizing high points

A height assumption puts travel time far enough from the turn. This
also helps check that the clamps in the roof formula are inactive.
-/

section
variable [Zoom]

theorem ep_pos {p : K} (h : 0 < p) : 0 < ep p := mul_pos (K.sqrt_pos.mpr h) h

variable [ElemTheory] [IntegrationTheory]

theorem high_cos {p t : K} (h : 0 < p) (m : Time t) (l : 20*ep p ≤ |t|) :
    t.cos ≤ 1-10*p^3 := by
  have n := ep_pos h
  have e : (ep p)^2 = p^3 := by
    unfold ep
    rw [mul_pow,K.sq_sqrt h.le]
    karith
  have u := (sc_range m.half).1
  have v := mul_le_mul u l (by positivity) (by karith [u])
  have r := pow_le_pow_left₀ (by positivity) v 2
  rw [mul_pow (sc _),sq_abs] at r
  karith [e,r,one_cos t,pow_pos h 3]

end

section
variable [Overcast]

/-- Approximation at the turn. -/
structure Launch (p t R : HK) : Prop where
  width : Width p
  at_turn : R - 0.116 - 0.0001*t ≲ᶜ p^10+p.sqrt*|t|+t^2

variable {p a t R : HK}

namespace Launch

theorem close (s : Launch p t R) (h : t ≲ᶜ ep p) :
    Fell (|R - 0.116 - 0.0001*t| ≤ 0.001*ep p) := by
  rfast [s.at_turn,h,ep_eq p,s.width]

theorem away (s : Launch p t R) :
    Fell ((0.116+0.01*ep p ≤ R → 20*ep p ≤ |t|) ∧
      (0.116+0.1*ep p ≤ R → 100*ep p ≤ |t|)) := by
  by_cases h : t ≲ᶜ ep p
  · filter_upwards [s.close h,s.width.1] with i b g
    have r := (abs_le.mp b).2
    constructor <;> intro l <;> karith [l,r,ep_pos g,le_abs_self t]
  · have k : Fell (20*ep p ≤ |t| ∧ 100*ep p ≤ |t|) := by rfast [h]
    exact k.mono fun b => ⟨fun _ => b.1, fun _ => b.2⟩

end Launch

variable [ElemTheory] [IntegrationTheory]

theorem Strip.launch (s : Strip p a t) (w : Wing) :
    Launch p t (radial p w a t) := ⟨s.width,s.at_turn w⟩

theorem Width.launch (h : Width p) (v : HK) :
    Launch p (span p v) (profile p v) := (h.ridge v).launch minus

theorem Visit.launch [GenericTheory] {d : HK} {w : Wing} {c : Sheet} {z : HP}
    (v : Visit p d w c z) : Launch p z.2 (c z).2.2 := ⟨v.scale.1,v.at_turn⟩

end

section
variable [Zoom]

/-- Vertical target equation in the roof formula. -/
abbrev Full (p v : K) := (lip p).cos * (span p v).cos = v

variable {p v : K}

theorem raw_lower (l : 0 < (lip p).cos) (h : 0 ≤ v) : v ≤ raw p v := by
  have u := (le_abs_self _).trans (lip p).abs_cos_le_one
  exact (le_div_iff₀ l).mpr (by karith [mul_le_mul_of_nonneg_left u h])

theorem full_of_raw (l : 0 < (lip p).cos) (b : Branch (cap p v) (span p v))
    (h : 0.39 ≤ v) (u : raw p v ≤ 1-p^3) : Full p v := by
  have lo := h.trans (raw_lower l (by karith [h]))
  rw [Full,b.eq,cap,max_eq_right lo,min_eq_right u,raw,mul_div_cancel₀ _ l.ne']

variable [ElemTheory] [IntegrationTheory]

theorem full_of_span (g : 0 < p) (l : 0 < (lip p).cos) (b : Branch (cap p v) (span p v))
    (h : 0.39 ≤ v) (m : 20*ep p ≤ |span p v|) : Full p v := by
  apply full_of_raw l b h
  by_contra! u
  have e := b.eq
  rw [cap,min_eq_left (u.le.trans (le_max_right ..))] at e
  karith [e,high_cos g b.time m,pow_pos g 3]

theorem span_upper (b : Branch (cap p v) (span p v))
    (h : 0.50 ≤ v) (f : Full p v) : span p v ≤ 1.07 := by
  have r : v ≤ (span p v).cos := by
    have u := (le_abs_self _).trans (lip p).abs_cos_le_one
    have n := cos_low b.time
    unfold Full at f
    karith [f,mul_le_mul_of_nonneg_right u (by karith [n] : 0 ≤ (span p v).cos)]
  have x : K.cos 1.07 ≤ 0.50 := by
    apply (decimal_read ..).cos.le (decimal_read ..)
    apply Ev.of_forall
    intro
    trigbox []
  by_contra! h'
  exact (cos_decrease (by karith) h' b.time).not_ge (x.trans (h.trans r))

theorem full_of_outer (g : 0 < p) (l : 0.38 ≤ (lip p).cos)
    (b : Branch (cap p v) (span p v)) (h : 0.39 ≤ v)
    {a t : K} (m : Time t) (high : 20*ep p ≤ |t|)
    (outer : a.cos - (lip p).cos ≤ p^3)
    (err : v - a.cos*t.cos ≤ p^3) : Full p v := by
  have lp : 0 < (lip p).cos := by karith [l]
  apply full_of_raw lp b h
  apply (div_le_iff₀ lp).mpr
  have cp : 0 ≤ t.cos := by karith [cos_low m]
  have hi := high_cos g m high
  have top : t.cos ≤ 1 := by karith [hi,pow_pos g 3]
  karith [err,
    mul_le_mul_of_nonneg_right outer cp, mul_le_mul_of_nonneg_left hi lp.le,
    mul_le_mul_of_nonneg_left top (pow_pos g 3).le,
    mul_le_mul_of_nonneg_left l (pow_pos g 3).le,pow_pos g 3]

end

/-! ## Roof secant -/

section
variable [Overcast]

/-- Comparison from the roof. Here `D` is distance below the roof,
`A` the difference in aperture, `X` an excess (how much we would gain
by going to the minus wedge and making the time positive). -/
abbrev Lane (p d A X D : HK) :=
  ∃ j b : HK, Fell (0 < j) ∧ p ≲ᶜ j ∧ j ≲ᶜ 1/p.sqrt ∧
    Fell (0 < b) ∧ p*p.sqrt ≲ᶜ b ∧ b ≲ᶜ 1 ∧
    j*A + b*(X-D) ≲ᶜ p^500*d

namespace Lane
variable {p d A X D : HK}

/-- Approaching the roof without going below the aperture fence
leaves almost no room for excess. -/
theorem press (s : Scale p d) (l : Lane p d A X D) (nn : Fell (0 ≤ X))
    (near : Fell (D ≤ p^29)) (outer : Fell (-(p^17) ≤ A)) :
    X ≺ᶜ p^10 ∧ Fell (A ≤ p^2) := by
  obtain ⟨j,b,h,i,k,r,t,u,e⟩ := l
  rfast [s,h,i,k,r,t,u,e,nn,near,outer]

theorem below (s : Scale p d) (l : Lane p d A X D) (nn : Fell (0 ≤ X))
    (outer : Fell (-(p^100*d) ≤ A)) : Fell (-d < D) := by
  obtain ⟨j,b,h,-,k,r,t,-,e⟩ := l
  rfast [s,h,k,r,t,e,nn,outer]

theorem margin (s : Scale p d) (l : Lane p d A X D) (z : Fell (X = 0))
    (inner : Fell (d ≤ D)) : Fell (p^50*d ≤ A) := by
  obtain ⟨j,b,h,-,k,r,t,-,e⟩ := l
  rfast [s,h,k,r,t,e,z,inner]

end Lane

end

section
variable [Zoom]

def excess (p : K) (w : Copy) (a t : K) :=
  radial p minus a |t| - radial p w a t

private theorem compare_eq {p a t v : K} (R : K) (w : Copy) {m : Box}
    (f : Full p v) (s : m.Secant p minus (lip p) (span p v) a |t|) :
    m.det*(a-lip p) + m.B*(excess p w a t - (profile p v - R)) =
      m.D*(v-a.cos*t.cos) + m.B*(R-radial p w a t) := by
  have c : K.cos |t| = t.cos := by rcases abs_choice t with h|h <;> simp [h]
  have e := Box.Maps.first s
  unfold dropZ at e
  rw [c,f] at e
  unfold excess profile
  karith [e]

end

section
variable [Overcast] [IntegrationTheory] [ElemTheory]
variable {p d a t v R : HK}

omit [IntegrationTheory] [ElemTheory] in
theorem Strip.absTime (s : Strip p a t) : Strip p a |t| :=
  ⟨s.width,s.aperture,s.t.mono fun h => by simpa only [Time,abs_abs]⟩

theorem Strip.lane (s : Strip p a t) (f : Fell (Full p v)) (w : Wing)
    (hi : p*p.sqrt ≲ᶜ t) (vert : v-a.cos*t.cos ≲ᶜ p^500*d)
    (err : R-radial p w a t ≲ᶜ p^500*d) :
    Lane p d (a-lip p) (excess p w a t) (profile p v-R) := by
  have h := s.width
  obtain ⟨m,e,r⟩ := secant minus (h.ridge v) s.absTime
  have a₁ := r.lower h
  have a₂ := r.upper h (h.span_mo v) s.absTime.t
  have b₁ : Fell (0 < m.B) ∧ p*p.sqrt ≲ᶜ m.B := by
    rfast [r.b,h.span_nonneg v,h,hi]
  have b₂ : m.B ≲ᶜ 1 := by rfast [r.b,(h.span_mo v).bd,s.t.bd]
  refine ⟨m.det,m.B,a₁.1,a₁.2,a₂,b₁.1,b₁.2,b₂,?_⟩
  have id : Fell (m.det*(a-lip p) + m.B*(excess p w a t - (profile p v - R)) =
      m.D*(v-a.cos*t.cos) + m.B*(R-radial p w a t)) :=
    (f.and e).mono fun ⟨ff,g⟩ => compare_eq _ _ ff g
  rfast [id,vert,err,b₂,r.d]

open Wall.Ops (sh ch)

theorem Strip.reflection (s : Strip p a t) :
    radial p minus a |t|-radial p minus a t ≃ₛ |t|-t := by
  have e : Fell (radial p minus a |t|-radial p minus a t =
      vel p a*(sh |t|-sh t)) := by
    apply Fell.of_forall
    intro
    have c : ch |t| = ch t := by
      rcases abs_choice t with h|h
      · rw [h]
      · rw [h,ch_eq,ch_eq,neg_neg,add_comm]
    unfold radial
    rw [c]
    karith
  rfast [e,s.vel_mag,s.t.sh_diff s.absTime.t]

theorem Strip.loss (s : Strip p a t) (hi : p*p.sqrt ≲ᶜ t) (w : Wing) :
    Fell (0 ≤ excess p w a t) ∧
    (excess p w a t ≺ᶜ p^10 → Fell (w = minus ∧ 0 ≤ t)) := by
  have refl₀ : Fell (0 ≤ |t|-t) := .of_forall (sub_nonneg.mpr (le_abs_self _))
  have alt : Fell (w = minus) ∨ Fell (w = plus) :=
    fell_or.mp (.of_forall (by intro; cases w <;> simp))
  rcases alt with k|k
  · have e : Fell (excess p w a t = radial p minus a |t|-radial p minus a t) :=
      k.mono fun h => by rw [h]; rfl
    constructor
    · rfast [e,refl₀,s.reflection]
    · intro tiny
      exact k.and (by rfast [e,s.reflection,s.width,tiny,hi])
  · have e : Fell (excess p w a t = (radial p minus a |t|-radial p minus a t) +
        (radial p minus a t-radial p plus a t)) :=
      k.mono fun h => by rw [h]; unfold excess; karith
    have big : Fell (0 ≤ excess p w a t) ∧ p^10 ≲ᶜ excess p w a t := by
      rfast [e,s.offset,s.width,refl₀,s.reflection]
    exact ⟨big.1, fun tiny => (tiny big.2).elim⟩

end

/-! ## Roof bound and face identification -/

section
variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}

private theorem outer {a : HK} (h : Scale p d) (l : Fell (low p w-p^100*d ≤ a)) :
    Fell (-(p^17) ≤ a-lip p) := by
  have k : Fell (p^18+p^100*d ≤ p^17) := by rfast [h]
  filter_upwards [l,k,h.1.1] with i b k hp
  unfold lip
  cases g : w <;> rw [g] at b <;> simp [low] at b ⊢ <;>
    karith [b,k,pow_pos hp 18]

local notation "a" => Prod.fst z 1
local notation "t" => Prod.snd z
local notation "R" => Prod.snd (Prod.snd (c z))
local notation "V" => Prod.fst (Prod.snd (c z)) 2
local notation "H" => profile p (Prod.fst (Prod.snd (c z)) 2)

variable [GenericTheory] [ElemTheory] [IntegrationTheory]

theorem Visit.full (v : Visit p d w c z) (b : Fell (-(p^17) ≤ a-lip p))
    (hi : Fell (20*ep p ≤ |t|)) : Fell (Full p V) := by
  have h := v.scale.1
  have outerCos : Fell (K.cos a - (lip p).cos ≤ p^3) := by
    rfast [h.lip_mo.cos_diff v.strip.mo,b,h.lip_mag,h,v.strip.aperture]
  have err : Fell (V-K.cos a*K.cos t ≤ p^3) := by rfast [v.vertical,v.scale]
  filter_upwards [h.1,h.lip_mo,h.branch V,v.north,v.strip.t,hi,outerCos,err]
    with i hp mo br no tm high cs e
  exact full_of_outer hp (cos_low mo) br no tm high cs e

/-- Coming close to the roof, or passing. -/
theorem Visit.press (v : Visit p d w c z)
    (l : Fell (low p w-p^100*d ≤ a))
    (hi : Fell (20*ep p ≤ |t|))
    (near : Fell (H-R ≤ p^29)) :
    Fell (w = minus ∧ 0 ≤ t ∧ gap p w z ≤ p^2 ∧ R < H+d) := by
  have b := outer v.scale l
  have high : p*p.sqrt ≲ᶜ t := by rfast [hi,ep_eq p,v.scale]
  have lane := v.strip.lane (v.full b hi) w high v.vertical v.radial_err
  obtain ⟨nn,k⟩ := v.strip.loss high w
  obtain ⟨tiny,g⟩ := lane.press v.scale nn near b
  have id := k tiny
  have below := lane.below v.scale nn ((id.and l).mono fun ⟨⟨eq,_⟩,h⟩ => by
    rw [eq] at h; unfold lip; karith [h])
  filter_upwards [id,g,below] with i hit ap bound
  exact ⟨hit.1,hit.2,by rw [hit.1]; exact ap,by karith [bound]⟩

theorem Visit.roof (v : Visit p d w c z) :
    Fell (low p w-p^100*d ≤ a → 0.116+0.01*ep p ≤ R → R < H+d) := by
  drip l h
  by_cases cse : Fell (H-R ≤ p^29)
  · have high := (v.launch.away.and h).mono (fun g => g.1.1 g.2)
    exact (v.press l high cse).mono fun k => k.2.2.2
  · filter_upwards [fell_not.mpr cse,v.scale.1.1,v.scale.2.1] with i far hp hd
    karith [not_le.mp far,pow_pos hp 29,hd]

theorem Visit.face (v : Visit p d w c z) :
    Fell (low p w-p^100*d ≤ a → 0.116+0.1*ep p ≤ R → H-p^29 ≤ R →
      w = minus ∧ gap p w z ≤ p^2 ∧ 100*ep p ≤ t) := by
  drip l h near
  have hi := (v.launch.away.and h).mono (fun g => g.1.2 g.2)
  have lo : Fell (20*ep p ≤ |t|) :=
    (hi.and v.scale.1.1).mono fun ⟨e,g⟩ => by karith [e,ep_pos g]
  have hit := v.press l lo (near.mono fun g => by karith [g])
  filter_upwards [hit,hi] with i g k
  exact ⟨g.1,g.2.2.1, by rwa [abs_of_nonneg g.2.1] at k⟩

end

/-! ## Polar paths

At fixed vertical target, a path in the leading meridian chart.
We use endpoint conditions for aperture, then monotonicity along
each side of the path.
-/

section
variable [Zoom]

def arc (v t : K) := acos (v / t.cos)

def path (p : K) (w : Copy) (v t : K) := radial p w (arc v t) t

/-- Data for a path on `[-u,u]` with target vertical `v`. -/
structure Track (p v u : K) : Prop where
  bound : u ≤ 1.07
  north : 0.39 ≤ v
  endpt : v < u.cos
  aperture : 0.1*p ≤ arc v u
  center : arc v 0 ≤ 0.9*p

variable {p v t u : K}

theorem Time.pos (h : Time t) : 0 < t.cos := by karith [cos_low h]

theorem self_div_cos (h : Time t) (n : 0 ≤ v) : v ≤ v/t.cos := by
  have r := (le_abs_self _).trans t.abs_cos_le_one
  exact (le_div_iff₀ h.pos).mpr (by karith [mul_le_mul_of_nonneg_left r n])

theorem arc_domain (h : Time t) (n : 0.39 ≤ v) (l : v < t.cos) :
    v/t.cos ∈ acRange :=
  ⟨n.trans (self_div_cos h (by karith [n])),(div_lt_one h.pos).mpr l⟩

theorem arc_eq (h : Time t) (r : v/t.cos ∈ acRange) :
    (arc v t).cos*t.cos = v := by rw [arc,(branch r).eq,div_mul_cancel₀ _ h.pos.ne']

namespace Track

theorem time (s : Track p v u) (h : |t| ≤ u) : Time t :=
  h.trans (s.bound.trans (by karith))

variable [ElemTheory] [IntegrationTheory]

omit [ElemTheory] [IntegrationTheory] in
private theorem endpoint_abs (h : |t| ≤ u) : |u| ≤ u :=
  (abs_of_nonneg ((abs_nonneg t).trans h)).le

theorem cos_bound (s : Track p v u) (h : |t| ≤ u) : u.cos ≤ t.cos := by
  have e : K.cos |t| = t.cos := by rcases abs_choice t with g|g <;> simp [g]
  rw [← e]
  rcases h.eq_or_lt with h'|h'
  · rw [h']
  · exact (cos_decrease (abs_nonneg _) h' (s.time (endpoint_abs h))).le

theorem domain (s : Track p v u) (h : |t| ≤ u) : v/t.cos ∈ acRange :=
  arc_domain (s.time h) s.north (s.endpt.trans_le (s.cos_bound h))

theorem fence (s : Track p v u) (h : |t| ≤ u) :
    arc v t ∈ Icc (0.1*p) (0.9*p) := by
  have n : 0 ≤ v := by karith [s.north]
  have k : |(0 : K)| ≤ u := by simpa using (abs_nonneg t).trans h
  constructor
  · have b := branch (s.domain (endpoint_abs h))
    refine s.aperture.trans (le_acos b.time (s.domain h) ?_)
    rw [arc,b.eq]
    exact div_le_div_of_nonneg_left n (s.time (endpoint_abs h)).pos (s.cos_bound h)
  · have b := branch (s.domain k)
    refine le_trans (acos_le b.nonneg (s.domain h) ?_) s.center
    rw [b.eq,K.cos_zero,div_one]
    exact self_div_cos (s.time h) n

theorem lifts (w : Copy) (g : 0 < p) (s : Track p v u)
    {J : Set K} (h : ∀ t ∈ J, |t| ≤ u) : LiftsOn (path p w v) J := by
  have m t (k : t ∈ J) := s.time (h t k)
  have a : LiftsOn (arc v) J := acos_lifts.comp
    ((LiftsOn.const v).div LiftsOn.id.cos (fun t k => (m t k).pos.ne'))
    (fun t k => s.domain (h t k))
  have c : LiftsOn (fun t => Wall.center w (arc v t)) J :=
    (LiftsOn.const _).mul a.sin
  have b : LiftsOn (fun t => vel p (arc v t)) J :=
    (LiftsOn.const _).sub (a.div (.const _) (fun _ _ => (K.sqrt_pos.mpr g).ne'))
  exact (c.add (((LiftsOn.const _).sub c).mul (ch_lifts .id m))).add
    (b.mul (sh_lifts .id m))

theorem stone {x : State K} {l : K} {w : Copy} (g : 0 < p)
    (s : Track p (x.2.1 2) u) (hl : |l| ≤ u)
    (left : path p w (x.2.1 2) l ≤ x.2.2)
    (right : x.2.2 ≤ path p w (x.2.1 2) u) :
    ∃ a t, Stone p w x a t ∧ l ≤ t := by
  have e := Set.uIcc_of_le ((le_abs_self _).trans hl)
  have m : ∀ t ∈ Set.uIcc l u, |t| ≤ u := by
    rw [e]
    exact fun _ h => abs_le.mpr ⟨(abs_le.mp hl).1.trans h.1,h.2⟩
  obtain ⟨t,h,r⟩ := intermediate_valueZ (s.lifts w g m) (mem_uIcc_of_le left right)
  have n := m t h
  rw [e] at h
  refine ⟨_,t,⟨s.fence n,n.trans s.bound,arc_eq (s.time n) (s.domain n),?_⟩,h.1⟩
  unfold path at r
  rw [r,sub_self,abs_zero]
  positivity

end Track

end

section
variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}
variable {x : HS}
local notation "V" => Prod.fst (Prod.snd x) 2
local notation "R" => Prod.snd (Prod.snd x)

theorem Arctic.north_limit (h : Arctic p x) : Fell (0.39 ≤ V) := by
  have g : Fell (1-V ≤ 0.1) := by rfast [h.height,h.width]
  exact g.mono fun k => by karith [k]

variable [IntegrationTheory] [ElemTheory]

theorem Arctic.arc_close (h : Arctic p x) {t : HK} (s : t ≺ᶜ p)
    (l : Fell (V < t.cos)) :
    Fell (|arc V t - p*ratio p x| ≤ 0.001*p) := by
  have m : Moment t := moment (by rfast [s,h.width])
  have f : Fell (V/t.cos ∈ acRange) :=
    ((m.and h.north_limit).and l).mono fun g => arc_domain g.1.1 g.1.2 g.2
  have b : Fell (Branch (V/t.cos) (arc V t)) := f.mono branch
  have eq : Fell (V-(arc V t).cos*t.cos = 0) :=
    (m.and f).mono fun g => sub_eq_zero.mpr (arc_eq g.1 g.2).symm
  have n := h.aperture (b.mono Branch.nonneg) (b.mono Branch.time) s
    (by rfast [eq,h.width])
  have e : Fell (arc V t - p*ratio p x = p*(arc V t/p-ratio p x)) :=
    h.width.1.mono fun g => by rw [mul_sub,mul_div_cancel₀ _ g.ne']
  rfast [e,n,h.width]

theorem Arctic.arc_center (h : Arctic p x) {u : HK}
    (r : Fell (ratio p x ≤ 0.8)) (l : Fell (V < u.cos)) :
    Fell (arc V 0 ≤ 0.9*p) := by
  have g : Fell (V < K.cos 0) :=
    l.mono fun b => by
      rw [K.cos_zero]
      exact b.trans_le ((le_abs_self _).trans u.abs_cos_le_one)
  filter_upwards [h.width.1,r,h.arc_close (by rfast [h.width]) g] with i hp r c
  karith [hp,mul_le_mul_of_nonneg_left r hp.le,(abs_le.mp c).2]

/-! ### Trench coverage -/

theorem Arctic.track (h : Arctic p x)
    (r : Fell (0.12 ≤ ratio p x ∧ ratio p x ≤ 0.8))
    {u : HK} (s : u ≺ᶜ p) :
    Fell (Track p V u) := by
  have e : Fell ((1-V)*(1+V) = (p*ratio p x)^2) :=
    h.relation.mono fun k => by karith [k]
  have drop' : 1-V ≃ₛ p^2 := by rfast [e,r,h.height,h.width]
  have m : Moment u := moment (by rfast [s,h.width])
  have lt' : Fell (1-u.cos < 1-V) := by rfast [m.one_cos,s,drop',h.width]
  have lt : Fell (V < u.cos) := lt'.mono fun k => by karith [k]
  have bound : Fell (u ≤ 1.07) := by rfast [s,h.width]
  filter_upwards [bound,h.north_limit,lt,h.arc_center r.right lt,
    h.width.1,r.left,h.arc_close s lt] with i b n l c hp k close
  exact ⟨b,n,l,by karith [hp,mul_le_mul_of_nonneg_left k hp.le,(abs_le.mp close).1],c⟩

private theorem path_end (w : Wing) {v t u : HK} (h : Width p)
    (f : Fell (Track p v u)) (l : Fell (|t| ≤ u)) (s : t ≲ᶜ ep p) :
    Fell (|path p w v t - 0.116 - 0.0001*t| ≤ 0.001*ep p) := by
  have a : Fell (0.1*p ≤ arc v t ∧ arc v t ≤ 0.9*p) :=
    (f.and l).mono fun ⟨g,k⟩ => g.fence k
  have strip : Strip p (arc v t) t :=
    ⟨h,by rfast [a,h],(f.and l).mono fun ⟨g,k⟩ => g.time k⟩
  exact (strip.launch w).close s

theorem Arctic.stone (h : Arctic p x)
    (r : Fell (0.12 ≤ ratio p x ∧ ratio p x ≤ 0.8))
    (k : Fell (|R-0.116| ≤ 2*ep p)) (w : Wing) :
    Fell (∃ a t, Stone p w x a t) := by
  have f := h.track r (u := 50000*ep p) (by rfast [h.width,ep_eq p])
  have l : Fell (|-(50000*ep p)| ≤ 50000*ep p) :=
    h.width.1.mono fun g => by
      rw [abs_neg, abs_of_nonneg (by karith [ep_pos g])]
  have r' : Fell (|50000*ep p| ≤ 50000*ep p) := by simpa only [abs_neg] using l
  filter_upwards [h.width.1,f,k,l,path_end w h.width f l (by rfast []),
    path_end w h.width f r' (by rfast [])] with i hp f k l L U
  obtain ⟨a,t,s,-⟩ := f.stone (x := x) (w := w) hp l
    (by karith [ep_pos hp,(abs_le.mp L).2,(abs_le.mp k).1])
    (by karith [ep_pos hp,(abs_le.mp U).1,(abs_le.mp k).2])
  exact ⟨a,t,s⟩

theorem Weave.trench [GenericTheory] [ArcTheory] (s : Weave p d w c) :
    Fell (∀ x : State K, x.2.1 ⬝ᵥ x.2.1 = 1 → 0 ≤ x.2.1 2 →
      ratio p x ∈ Icc 0.12 0.8 → |x.2.2-0.116| ≤ 2*ep p →
      ∃ z ∈ sheet p, c z = x) := by
  drip target n l r k
  change Fell (0.12 ≤ ratio p target ∧ ratio p target ≤ 0.8) at r
  have h : Arctic p target := ⟨s.scale.1,n,l,by rfast [r]⟩
  filter_upwards [s.land,n,h.stone r k w] with i land n g
  obtain ⟨a,t,g⟩ := g
  obtain ⟨y,hy,e,-⟩ := land _ _ _ n g
  exact ⟨y,hy,e⟩

end

/-! ## Infill just below the roof -/

section
variable [Zoom]

/-- Facts at a high roof. -/
structure Crown (p v : K) : Prop where
  full : Full p v
  bound : span p v ∈ Icc (100*ep p) 1.07
  lipSize : lip p ∈ Icc (0.1*p) (0.9*p)
  last : v < (span p v).cos
  endpoint : arc v (span p v) = lip p

variable {p : K} {x : State K}
local notation "V" => Prod.fst (Prod.snd x) 2
local notation "R" => Prod.snd (Prod.snd x)

theorem Crown.near (c : Crown p V) (h : 0 < p)
    (l : R ≤ profile p V) (k : profile p V-3*p^30 ≤ R) :
    ∃ a t, Stone p minus x a t ∧ 0 ≤ t := by
  have n : 0 ≤ span p V := by karith [c.bound.1,ep_pos h]
  refine ⟨_,_,⟨c.lipSize,?_,c.full,?_⟩,n⟩
  · rw [abs_of_nonneg n]; exact c.bound.2
  · change |R-profile p V| ≤ _
    exact abs_le.mpr ⟨by karith [k],by karith [l,pow_pos h 30]⟩

variable [ElemTheory] [IntegrationTheory]

theorem Crown.polar (c : Crown p V) (h : 0 < p)
    (north : 0.50 ≤ V) (center : arc V 0 ≤ 0.9*p)
    (hi : 0.116+0.1*ep p ≤ R) (l : R ≤ profile p V) :
    ∃ a t, Stone p minus x a t ∧ 0 ≤ t := by
  have tr : Track p V (span p V) :=
    ⟨c.bound.2,by karith [north],c.last,c.endpoint.symm ▸ c.lipSize.1,center⟩
  have zero : path p minus V 0 = 0.116 := by
    unfold path radial
    rw [ch_zero,sh_mul]
    simp [tip]
  exact tr.stone h
    (by rw [abs_zero]; karith [c.bound.1,ep_pos h])
    (by rw [zero]; karith [hi,ep_pos h])
    (by rw [path,c.endpoint]; exact l)

theorem crown {v : K} (hp : 0 < p)
    (size : lip p ∈ Icc (0.1*p) (0.9*p)) (m : Time (lip p))
    (b : Branch (cap p v) (span p v)) (n : 0.50 ≤ v)
    (h : 100*ep p ≤ |span p v|) :
    Crown p v := by
  have lo : 0.39 ≤ v := by karith [n]
  have f := full_of_span hp m.pos b lo (by karith [h,ep_pos hp])
  rw [abs_of_nonneg b.nonneg] at h
  have g : 0 < lip p := by karith [hp,size.1]
  have r := cos_decrease le_rfl g m
  rw [K.cos_zero] at r
  have q : v/(span p v).cos = (lip p).cos := (div_eq_iff b.time.pos.ne').mpr f.symm
  have l := (div_lt_one b.time.pos).mp (q.trans_lt r)
  have a := arc_domain b.time lo l
  exact ⟨f,⟨h,span_upper b n f⟩,size,l,
    le_antisymm (acos_le g.le a q.ge) (le_acos m a q.le)⟩

end

section
variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}
variable {x : HS}
local notation "V" => Prod.fst (Prod.snd x) 2
local notation "R" => Prod.snd (Prod.snd x)

theorem Width.lip_size (h : Width p) : Fell (lip p ∈ Icc (0.1*p) (0.9*p)) := by
  have g : Fell (|p^18| ≤ 0.01*p) := by rfast [h]
  filter_upwards [h.1,g,lip_eq p] with i hp g e
  obtain ⟨l,r⟩ := abs_le.mp g
  exact ⟨by karith [l,e,hp],by karith [r,e,hp]⟩

structure Hollow (p d : HK) (x : HS) : Prop where
  scale : Scale p d
  norm : Fell (x.2.1 ⬝ᵥ x.2.1 = 1)
  north : Fell (0.50 ≤ x.2.1 2)
  high : Fell (0.116+0.1*ep p ≤ x.2.2)
  room : Fell (x.2.2 ≤ profile p (x.2.1 2)-d)

theorem Hollow.under (h : Hollow p d x) : Fell (R ≤ profile p V) :=
  (h.room.and h.scale.2.1).mono fun ⟨l,g⟩ => by karith [l,g]

variable [IntegrationTheory] [ElemTheory]

theorem Hollow.top (h : Hollow p d x) : Fell (Crown p V) := by
  have hp := h.scale.1
  filter_upwards [hp.1,hp.lip_size,hp.lip_mo,hp.branch V,h.north,h.high,
    h.under,(hp.launch V).away] with i g s m b n l r k
  exact crown g s m b n (k.2 (l.trans r))

theorem Hollow.stone (h : Hollow p d x)
    (k : Fell (profile p V - 3*p^30 ≤ R ∨ ratio p x ≤ 0.45)) :
    Fell (∃ a t, Stone p minus x a t ∧ 0 ≤ t) := by
  rcases fell_or.mp k with near|polar
  · filter_upwards [h.top,h.scale.1.1,h.under,near] with i c g l n
    exact c.near g l n
  · have a : Arctic p x := ⟨h.scale.1,h.norm,by rfast [h.north],
      by rfast [polar,ratio_nonneg h.scale.1 x]⟩
    have u := a.arc_center (polar.mono fun g => by karith [g]) (h.top.mono Crown.last)
    filter_upwards [h.top,h.scale.1.1,h.north,u,h.high,h.under] with i c g n b l k
    exact c.polar g n b l k

variable [GenericTheory]

theorem Hollow.margin (h : Hollow p d x) (v : Visit p d minus c z)
    (hit : Fell (c z = x)) (n : Fell (-ep p ≤ z.2)) :
    Fell (p^50*d ≤ gap p minus z) := by
  have hi : Fell (100*ep p ≤ |z.2|) := by
    filter_upwards [hit,h.high,v.launch.away] with i e g l
    exact l.2 (by rwa [e])
  have high : p*p.sqrt ≲ᶜ z.2 := by rfast [hi,h.scale,ep_eq p]
  have f : Fell (Full p ((c z).2.1 2)) :=
    (hit.and h.top).mono fun ⟨e,k⟩ => by rw [e]; exact k.full
  have l := v.strip.lane f minus high v.vertical v.radial_err
  apply l.margin h.scale
  · filter_upwards [hi,n,h.scale.1.1] with i k n hp
    have a : 0 ≤ z.2 := by
      by_contra! g
      rw [abs_of_neg g] at k
      karith [n,k,ep_pos hp]
    rw [excess,abs_of_nonneg a,sub_self]
  · exact (hit.and h.room).mono fun ⟨e,g⟩ => by rw [e]; karith [g]

variable [ArcTheory]

theorem Hollow.fill (h : Hollow p d x) (s : Weave p d minus c)
    (k : Fell (profile p V - 3*p^30 ≤ R ∨ ratio p x ≤ 0.45)) :
    Fell (∃ z ∈ sheet p, c z = x ∧ |z.2| ≤ 1.10 ∧ p^50*d ≤ gap p minus z ∧
      p^50*d ≤ Wall.high p minus - z.1 1) := by
  have hit : Fell (∃ z ∈ sheet p, c z = x ∧ |z.2| ≤ 1.10 ∧
      -ep p ≤ z.2 ∧ z.1 1 ≤ 0.95*p) := by
    filter_upwards [s.land,h.norm,h.stone k] with i land n g
    obtain ⟨a,t,stone,r⟩ := g
    obtain ⟨y,hy,e,l,b,m⟩ := land _ _ _ n stone
    exact ⟨y,hy,e,l,by karith [r,(abs_le.mp b).1],m⟩
  obtain ⟨y,b⟩ := fell_exists.mp hit
  have m := h.margin (s.visit b.left) b.right.left b.right.right.right.left
  have u : Fell (p^50*d ≤ 0.01*p) := by rfast [h.scale]
  filter_upwards [b,m,u,h.scale.1.1] with i b m u hp
  obtain ⟨hy,e,l,-,r⟩ := b
  refine ⟨y,hy,e,l,m,?_⟩
  change p^50*d ≤ p+p^18-y.1 1
  karith [u,r,hp,pow_pos hp 18]

theorem Weave.cover (s : Weave p d w c) :
    Fell (∀ x : State K, w = minus → x.2.1 ⬝ᵥ x.2.1 = 1 → 0.50 ≤ x.2.1 2 →
      0.116 + 0.1*ep p ≤ x.2.2 → x.2.2 ≤ profile p (x.2.1 2) - d →
      (profile p (x.2.1 2) - 3*p^30 ≤ x.2.2 ∨ ratio p x ≤ 0.45) →
      ∃ z ∈ sheet p, c z = x ∧ |z.2| ≤ 1.10 ∧ p^50*d ≤ gap p w z ∧
        p^50*d ≤ high p w - z.1 1) := by
  drip target hw norm n h r k
  have f : Hollow p d target := ⟨s.scale,norm,n,h,r⟩
  have g : Weave p d minus c := ⟨s.scale,(hw.and s.fit).mono fun ⟨e,b⟩ => by rwa [← e]⟩
  filter_upwards [hw,f.fill g k] with i e b
  rwa [e]

end

/-! ## Gathering our geometric estimates -/

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

section
variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}

theorem Weave.read (s : Weave p d w c) (l : Fell (z ∈ sheet p)) :
    Fell (Reading p d w c z (c z) (profile p ((c z).2.1 2))) := by
  have v := s.visit l
  filter_upwards [l,s.scale.1.1,v.range,v.date,v.north,v.strip.det_finite w,
    s.dual,s.through l,v.wing,s.scan l,s.glance l,s.lips,s.inverse,v.turn,v.alignment,
    v.roof,v.face] with i l g range date north det dual t wing scan glance lips inv turn a r f
  rw [show (0.1 : K) = 0.10 by karith] at range
  exact ⟨range,date,north,det,dual z l,t.tangent,t.place,t.surj,wing,
    scan _ _,glance _ _, fun k =>
      lips z (band_of_sheet g l) _ (band_of_sheet g k), inv z l _,turn,a,r,f⟩

theorem Weave.atlas (s : Weave p d w c) :
    Fell (Atlas p d (profile p) w c) := by
  have read : Fell (∀ z ∈ sheet p, Reading p d w c z (c z) (profile p ((c z).2.1 2))) := by
    drip z l; exact s.read l
  filter_upwards [read,s.sound,s.trench,s.cover] with i r a t b
  exact ⟨r _,a _,t _,b _⟩

theorem Scale.page (s : Scale p d) : Fell (Page p d (profile p)) := by
  have a : Fell (∀ w c, FitChart p d w c → Atlas p d (profile p) w c) := by
    drip w c f
    exact Weave.atlas ⟨s,f⟩
  have t : Fell (∀ c e z y, FitChart p d plus c → FitChart p d minus e →
      z ∈ sheet p → y ∈ sheet p → size ((c z).2 - (e y).2) ≤ d → Touch p d c e z y) := by
    drip c e z y f g hz hy k
    exact Meet.touch ⟨⟨s,f⟩,⟨s,g⟩,hz,hy,k⟩
  exact (a.and t).mono fun ⟨l,r⟩ => ⟨l _ _,r _ _ _ _⟩

end

theorem table : Table := by
  constructor
  intro _ p g k
  have h : Width (K.real p) := ⟨g,k⟩
  have b : Fell (∀ d, 0 < d → d ≤ (K.real p)^500 →
      Page (K.real p) d (profile (K.real p))) := by
    drip d i l
    exact Scale.page ⟨h,i,by rfast [i,l]⟩
  have r : Fell (∀ v, profile (K.real p) v ∈ Icc 0.10 0.22) := by
    drip v
    exact h.profile_range v
  filter_upwards [h.roof,b,r] with i eq page range
  rw [← funext eq] at page range
  exact ⟨page _,range⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wall.Merlin.table

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin
