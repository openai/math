module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Rotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Edge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Rotor inputs and cost accounting

On any panel of canvases of the same width, we work in the ring of fields on
that site. Here we construct a calculus of *cuts*: integer estimates
for the cost in multiples of width, measuring how far below Price 0 a quantity
can be. In particular:

* Ground scalars cost zero. The depth (defining function) costs **minus one**.
* Differentiation and the operator rho (division after trace subtraction)
  each cost one.
* Holomorphic functions bounded at Price 0 on a width-zero disc preserve cuts
  at zero.

The calculus also respects price estimates on changes of canvases, arc
dependence and liftability. These lemmas handle multi-parameter estimates
and regularity for all the rotor formulae at once.

We also study the input metric, constructing a coframe distortion: the
self-adjoint square root of the relative metric. We check its costs,
vanishing orders and jets in preparation for the rotor construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Cal Site
open scoped Matrix Accounting

variable [Zoom] {S : Site}

/-! ## A matrix function

For a matrix `x` in the open disc about zero of width zero, we write
`Root.rise x` for the similarly small matrix `u` with
`u+u+u*u = x`. Its construction intertwines change of frame.
-/

namespace Root

local notation "M" => Sq 4 K

def rise (x : M) : M := Classical.epsilon (fun u => High 0 u ∧ u+u+u*u = x)

variable {p q : ℝ} {x y : M}

private def step (x u : M) := (2 : K)⁻¹ • (x-u*u)

private theorem half {a : M} (h : Price p a) : Price p ((2 : K)⁻¹ • a) := by
  simpa using (Ribbon.rat_price 2⁻¹).smul h

private theorem fix {u x : M} : step x u = u ↔ u+u+u*u = x := by
  rw [step, inv_smul_eq_iff₀ (by norm_num : (2 : K) ≠ 0), two_smul, sub_eq_iff_eq_add]
  exact eq_comm

private theorem basin (hx : Price q x) (hq : 0 < q) :
    BasinZ (step x) {u | Price q u} := by
  refine ⟨⟨0,by simp⟩, .price q, fun _ h _ g => ⟨_,Price.sub h g⟩, ?_, q, hq, ?_⟩
  · exact fun _ hu => half (hx.sub ((Price.mul hu hu).mono (le_add_of_nonneg_right hq.le)))
  · intro u hu v hv p h
    rw [step, step, ← smul_sub, show (x-u*u)-(x-v*v)=-(u*(u-v)+(u-v)*v) by
      rw [mul_sub, sub_mul]; abel]
    exact half ((((Price.mul hu h).mono (add_comm q p).ge).add (h.mul hv)).neg)

private theorem spec (hx : High 0 x) : High 0 (rise x) ∧ rise x + rise x + rise x * rise x = x := by
  obtain ⟨_,hq,g⟩ := hx
  apply Classical.epsilon_spec (p := (fun u => High 0 u ∧ u+u+u*u=x))
  exact ⟨_,Price.high (basin g hq).mem hq, fix.mp (basin g hq).fixed⟩

theorem high (hx : High 0 x) : High 0 (rise x) := (spec hx).1

theorem square (hx : High 0 x) : rise x + rise x + rise x * rise x = x := (spec hx).2

theorem intertwine {u v L : M} (hu : High 0 u) (hv : High 0 v)
    (h : L * (u+u+u*u) = (v+v+v*v) * L) :
    L*u = v*L := by
  apply sub_eq_zero.mp
  let D := L*u-v*L
  have e : D+D = -(D*u+v*D) := by
    simp only [D, mul_sub, sub_mul, add_mul, mul_add, mul_assoc] at h ⊢
    rw [← add_eq_zero_iff_eq_neg, ← sub_self ((L*u+L*u)+L*(u*u))]
    nth_rw 2 [h]
    abel
  by_contra hn
  obtain ⟨p,g⟩ := exists_exact hn
  have g₁ : High p (D*u) := add_zero p ▸ g.price.mul_high hu
  have g₂ : High p (v*D) := zero_add p ▸ hv.mul_price g.price
  obtain ⟨_,hq,hq'⟩ := e.symm ▸ (g₁.add g₂).neg
  apply g.low
  rw [← two_smul K] at hq'
  simpa only [inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)] using (half hq').high hq

theorem unique (hx : High 0 x) (hy : High 0 y) (e : y+y+y*y = x) : rise x = y := by
  simpa using intertwine (high hx) hy (L := 1) (by rw [e, square hx, mul_one, one_mul])

theorem zero : rise (0 : M) = 0 := unique .zero .zero (by simp)

theorem hol [ArcTheory] : Hol rise (disc 0 (0 : M)) := by
  have aux (x : M) (hx : x ∈ disc 0 (0 : M)) : ∃ q, 0 < q ∧ Price q x := by simpa [mem_disc, High] using hx
  choose! q hp h using aux
  have b := fun x hx => basin (h x hx) (hp x hx)
  apply Hol.congr (hol_fixedZ b
    ⟨_, .const 0, fun _ _ => by simp⟩
    (Hol.smul (.const _) ((Hol.fst .id).sub ((Hol.snd .id).mul (Hol.snd .id)))))
  exact fun x hx => (unique ((h x hx).high (hp x hx))
    (Price.high (b x hx).mem (hp x hx)) (fix.mp (b x hx).fixed)).symm

theorem price_one_add (hx : High 0 x) : Price 0 (1+x) := Price.one.add hx.price

variable [ArcTheory]

theorem det (hx : High 0 x) : ExactPrice 0 (1+x).det := by
  have hp (y : M) (hy : y ∈ disc 0 (0 : M)) : Price 0 (1+y).det := by
    rw [mem_disc, sub_zero] at hy
    simpa only [mul_zero] using (price_one_add hy).detZ
  have h := ((Hol.const 1).add .id).detZ.mapsTo_disc hp
    (show x ∈ disc 0 (0 : M) from by rwa [mem_disc,sub_zero])
  simp only [mem_disc, add_zero, Matrix.det_one] at h
  simpa only [add_sub_cancel] using (ExactPrice.one.add h)

theorem hol_inv : Hol (fun x : M => (1+x)⁻¹) (disc 0 0) :=
  ((Hol.const 1).add .id).matrix_invZ fun _ hx => det (by simpa only [mem_disc,sub_zero] using hx)

theorem price_inv (hx : High 0 x) : Price 0 (1+x)⁻¹ := by
  simpa only [mul_zero,neg_zero,zero_add] using (price_one_add hx).matrix_invZ (det hx).low

end Root

/-! ## Slopes -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f g : A → K} {x v y : A} {r p : ℝ} {t : K}

theorem ray_mem (hy : y ∈ disc r x) (hv : Price 0 v) (ht : High r t) :
    y + t • v ∈ disc r x :=
  disc_subset hy (mem_disc.mpr <| by rw [add_sub_cancel_left]; simpa using ht.smul_price hv)

variable [ArcTheory]

theorem slope_price (hf : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y))
    (hy : y ∈ disc r x) (hv : Price 0 v) (ht : High r t) :
    Price (p-r) (slopeZ f y v t) := by
  by_cases e : t = 0
  · rw [e,slopeZ_zero]
    simpa only [add_zero] using hf.price_difZ_disc hp hy hv
  rw [slopeZ_of_ne _ _ _ e]
  obtain ⟨q,hq⟩ := exists_exact e
  have h := hq.low.inv.smul (hf.price_sub_disc hp (ray_mem hy hv ht) hy
    (by rw [add_sub_cancel_left]; exact hq.price.smul hv))
  rwa [add_zero, ← add_sub_assoc, add_comm p, neg_add_cancel_left] at h

theorem slope_sub (hf : HolAt f y) (hg : HolAt g y) (v t) :
    slopeZ (fun x => f x - g x) y v t = slopeZ f y v t - slopeZ g y v t := by
  by_cases ht : t = 0
  · simpa only [ht,slopeZ_zero] using hf.difZ_sub hg v
  simp only [slopeZ_of_ne _ _ _ ht, smul_sub]
  abel

theorem slope_hol (hf : Hol f (disc r x))
    (hy : y ∈ disc r x) (hv : Price 0 v) : Hol (slopeZ f y v) (disc r 0) := by
  let c := mon r
  have hc : ExactPrice r c := .mon _
  have hs : Price r (c • v) := by simpa only [add_zero] using hc.price.smul hv
  have ha : Hol (fun t : K => t / c) (disc r 0) := by
    simp only [div_eq_mul_inv]
    exact Hol.id.mul (.const _)
  have hb : Hol (fun t => slopeZ f y (c • v) (t / c)) (disc r 0) := by
    refine hf.hol_slopeZ.comp
      ((Hol.const y).pair ((Hol.const (c • v)).pair ha)) ?_
    intro t ht
    rw [mem_disc,sub_zero] at ht
    exact ⟨hy, hs, show High 0 (t/c) from sub_self r ▸ ht.div hc.low⟩
  exact ((Hol.const c⁻¹).smul hb).congr fun t _ =>
    ((hf.at_disc hy).slope_scale v hc.low.ne_zero t).symm

end

def csc (t : K) := (shiftZ K.sin t)⁻¹

theorem sin_z (x : KV 4) : K.sin (z x) = omega x := by
  simp [z,omega,sub_eq_add_neg,K.sin_add]

section
variable [ArcTheory] [ElemTheory]

theorem hol_sinc : Hol (shiftZ K.sin) (disc 0 0) :=
  slope_hol (hol_sin _) mem_disc_self Price.one

theorem exact_sinc (t : K) (ht : t ∈ disc 0 (0 : K)) : ExactPrice 0 (shiftZ K.sin t) := by
  have h (u) (hu : u ∈ disc 0 (0 : K)) : Price 0 (shiftZ K.sin u) := by
    rw [mem_disc,sub_zero] at hu
    exact sub_self (0:ℝ) ▸ slope_price (hol_sin _) (fun _ _ => .sin _) mem_disc_self Price.one hu
  have g := hol_sinc.mapsTo_disc h ht
  have e : shiftZ K.sin 0 = 1 := by
    rw [ZoomCalc.shiftZ,slopeZ_zero,(hasDifZ_sin _ _).difZ]
    simp
  rw [mem_disc,e] at g
  simpa only [add_sub_cancel] using ExactPrice.one.add g

theorem hol_csc : Hol csc (disc 0 0) := hol_sinc.inv exact_sinc

theorem csc_omega {x : KV 4} (h : High 0 (z x)) : csc (z x) * omega x = z x := by
  have e := smul_shiftZ K.sin (z x)
  rw [smul_eq_mul,sin_z,K.sin_zero,sub_zero] at e
  rw [csc, ← e, mul_comm (z x), inv_mul_cancel_left₀]
  exact (exact_sinc _ (by rwa [mem_disc,sub_zero])).low.ne_zero

end

/-! ## A panel of canvases -/

structure Panel where
  Obj : Type
  r : ℝ
  d : Drum K
  g : Obj → Cloth
  center : Obj → KV 4
  valid (o : Obj) : Canvas d (g o) r (center o)

namespace Panel

variable (s : Panel)

def one {d g r x} (h : Canvas d g r x) : Panel :=
  ⟨Unit,r,d,fun _ => g,fun _ => x,fun _ => h⟩

def site : Site := ⟨s.Obj,s.center,fun _ => s.r⟩

instance : Edge s.site where
  width o := (s.valid o).width
  high o := (s.valid o).depth

def m (i j : i4) : s.site.R := s.site.lift (fun o x => s.g o x i j)
  (fun o _ h e => (s.valid o).hol h e i j)

theorem ev_m (a : s.site.Point) (i j) :
    a.ev (s.m i j) = s.g a.obj a.x i j := ev_lift ..

end Panel

/-! ### Two kinds of cuts: differentiation and division -/

namespace Site

def dir : Option i4 → KV 4 → KV 4
  | none => fun x => -dr x
  | some i => fun _ => Pi.single i 1

def run : Option i4 → KV 4 → K
  | none => fun x => -z x
  | some _ => fun _ => 0

variable [AxK.Theory]

theorem dir_price (x) : ∀ k, Price 0 (dir k x)
  | none => (price_dr x).neg
  | some i => fun j => by
    simp only [dir,Pi.single_apply]
    split
    · exact .one
    · exact .zero

theorem run_high [Edge S] (a : S.Point) : ∀ k, High (S.width a.obj) (run k a.x)
  | none => (Edge.high' a.mem).neg
  | some _ => .zero

variable [Edge S] [ArcTheory]

def chisel : Option i4 → S.R → S.R
  | none => rho
  | some i => diff i

theorem ev_chisel (a : S.Point) (u : S.R) : ∀ k, a.ev (chisel k u) =
    slopeZ (u.raw a.obj) a.x (dir k a.x) (run k a.x)
  | none => ev_rho ..
  | some i => by rw [run,slopeZ_zero]; exact ((u.rep _).diff i) a.mem

end Site

namespace Panel

variable (s : Panel) [AxK.Theory] [ArcTheory] [ElemTheory]

def b : Ground s.site where
  d _ := s.d
  round o := (around_round (s.valid o).framed.ne (s.valid o).around).mono
    (disc_anti (s.valid o).width)

/-- Closure rules for cuts `n`: costs grow with `n`. -/
inductive Cut : ℤ → s.site.R → Prop where
  | zero {n} : Cut n 0
  | add {n u v} : Cut n u → Cut n v → Cut n (u+v)
  | neg {n u} : Cut n u → Cut n (-u)
  | mono {n u m} : Cut n u → n ≤ m → Cut m u
  | mul {n u m v} : Cut n u → Cut m v → Cut (n+m) (u*v)
  | rat (q : ℚ) : Cut 0 (algebraMap ℚ _ q)
  | base {v} (h : Basic v) : Cut 0 (s.b.base h)
  | depth : Cut (-1) s.b.depth
  | metric (i j) : Cut 0 (s.m i j)
  | chip {n u} (k) : Cut n u → Cut (n+1) (chisel k u)
  | run (V : s.site.Point → Sq 4 K) (u : i4 → i4 → s.site.R)
      (f : Sq 4 K → K) {w}
      (hol : Hol f (disc 0 0)) (bound : ∀ y ∈ disc 0 0, Price 0 (f y))
      (high : ∀ a, V a ∈ disc 0 0)
      (input : ∀ i j, Cut 0 (u i j))
      (args : ∀ (a : s.site.Point) i j, a.ev (u i j) = V a i j)
      (out : ∀ a : s.site.Point, a.ev w = f (V a)) : Cut 0 w

def scale : Scale ℤ s.site.R where
  cost := s.Cut
  zero := Cut.zero
  add := Cut.add
  neg := Cut.neg
  mono := Cut.mono
  rat := Cut.rat
  mul := Cut.mul

theorem scale_depth : s.scale.cost (-1) s.b.depth := Cut.depth

theorem scale_fixed : ∀ n u, s.b.fixed.cost n u → s.scale.cost 0 u :=
  s.b.of_fixed s.scale Cut.base

theorem scale_diff (i n u) (h : s.scale.cost n u) : s.scale.cost (n+1) (∂[i] u) :=
  Cut.chip (some i) h

theorem scale_rho (n u) (h : s.scale.cost n u) : s.scale.cost (n+1) (rho u) :=
  Cut.chip none h

theorem scale_m (i j) : s.scale.cost 0 (s.m i j) := Cut.metric ..

section
omit [AxK.Theory] [ArcTheory] [ElemTheory]

def fee (p : ℝ) (n : ℤ) : ℝ := p - n*s.r

theorem fee_zero (p) : s.fee p 0 = p := by simp [fee]

theorem fee_next (p n) : s.fee p (n+1) = s.fee p n - s.r := by
  simp only [fee,Int.cast_add,Int.cast_one,add_mul,one_mul,sub_add_eq_sub_sub]

theorem fee_add (p q n m) : s.fee p n + s.fee q m = s.fee (p+q) (n+m) := by
  simp only [fee,Int.cast_add,add_mul]
  abel

theorem fee_mono (a : s.site.Point) (p) {n m} (h : n ≤ m) : s.fee p m ≤ s.fee p n :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) (s.valid a.obj).width) p

def bill (p : ℝ) : Bill ℤ s.site.R where
  cost n u := ∀ a : s.site.Point, Price (s.fee p n) (a.ev u)
  zero a := a.zero.symm ▸ .zero
  add h g a := by rw [a.add]; exact (h a).add (g a)
  neg h a := by rw [a.neg]; exact (h a).neg
  mono h le a := (h a).mono (s.fee_mono a p le)

theorem bill_mul {n u m v p} (h : (s.bill 0).cost n u)
    (g : (s.bill p).cost m v) : (s.bill p).cost (n+m) (u*v) := by
  intro a
  rw [a.mul]
  simpa only [fee_add, zero_add] using (h a).mul (g a)

theorem bill_raw {n u p} (h : (s.bill p).cost n u) (o) (y) (hy : y ∈ s.site.discAt o) :
    Price (s.fee p n) (u.raw o y) := by
  rw [← u.rep o hy]
  exact h _

end

omit [ElemTheory] in
theorem bill_chisel {n u p} (k) (h : (s.bill p).cost n u) :
    (s.bill p).cost (n+1) (chisel k u) := by
  intro a
  rw [ev_chisel,fee_next]
  exact slope_price (u.hol _) (s.bill_raw h _) a.mem (dir_price _ _) (run_high a _)

theorem bill_price {n u} (h : s.scale.cost n u) : (s.bill 0).cost n u := by
  induction h with
  | zero => exact (s.bill 0).zero
  | add _ _ h g => exact (s.bill 0).add h g
  | neg _ h => exact (s.bill 0).neg h
  | mono _ l h => exact (s.bill 0).mono h l
  | mul _ _ h g => exact s.bill_mul h g
  | rat q =>
    intro a
    rw [a.coeff, fee_zero]
    exact Ribbon.rat_price q
  | base h =>
    intro a
    rw [s.b.ev_base, fee_zero]
    exact (Ribbon.basic (s.valid a.obj).framed h).price (Edge.around a.mem)
  | depth =>
    intro a
    rw [s.b.ev_depth]
    simp only [fee, Int.cast_neg, Int.cast_one, neg_one_mul, zero_sub, neg_neg]
    exact (Edge.high' a.mem).price
  | metric i j =>
    intro a
    rw [s.ev_m, fee_zero]
    exact (s.valid _).price a.mem i j
  | chip k _ h => exact s.bill_chisel k h
  | run _ _ _ _ g hi _ _ out =>
    intro a
    rw [out, fee_zero]
    exact g _ (hi a)

def claim (p : ℝ) : Claim s.scale where
  toBill := s.bill p
  mul h g := s.bill_mul (s.bill_price h) g

theorem claim_diff (p i n u) (h : (s.claim p).cost n u) :
    (s.claim p).cost (n+1) (∂[i] u) :=
  s.bill_chisel (some i) h

theorem claim_rho (p n u) (h : (s.claim p).cost n u) :
    (s.claim p).cost (n+1) (rho u) :=
  s.bill_chisel none h

theorem claim_edge (p n u) (h : (s.claim p).cost n u) :
    (s.claim p).cost n (takeEdge u) := by
  intro a
  rw [ev_takeEdge]
  exact h _

/-! ### Division by Ω -/

def cosecant : s.site.R :=
  s.site.lift _ (fun o => hol_csc.comp (Edge.hol_z o)
    (fun _ hx => mem_disc.mpr (by rw [sub_zero]; exact Edge.around hx)))

theorem ev_cosecant (a : s.site.Point) : a.ev s.cosecant = csc (z a.x) := ev_lift ..

theorem cosecant_mul : s.cosecant * s.b.Ω = s.b.depth := by
  apply Site.ext
  intro a
  rw [a.mul, s.ev_cosecant, s.b.ev_Ω, s.b.ev_depth]
  exact csc_omega (Edge.around a.mem)

theorem scale_cosecant : s.scale.cost 0 s.cosecant := by
  have high : Set.MapsTo (fun y : Sq 4 K => y 0 0) (disc 0 0) (disc 0 0) :=
    fun _ h => mem_disc.mpr (High.entry (mem_disc.mp h) 0 0)
  apply Cut.run (fun a => Matrix.of (fun _ _ => z a.x)) (fun _ _ => s.b.depth)
    (fun y => csc (y 0 0)) (hol_csc.comp (Hol.id.entryZ 0 0) high)
  · intro y hy
    simpa only [neg_zero,csc] using (exact_sinc _ (high hy)).low.inv
  · intro a
    simp only [mem_disc, sub_zero]
    obtain ⟨p,g,h⟩ := Edge.around a.mem
    exact ⟨p,g,fun _ _ => h⟩
  · exact fun _ _ => Cut.mono s.scale_depth (by decide)
  · exact fun a _ _ => s.b.ev_depth a
  · exact s.ev_cosecant

def divide (u : s.site.R) := s.cosecant * rho u

theorem scale_divide (n u) (h : s.scale.cost n u) : s.scale.cost (n+1) (s.divide u) :=
  zero_add (n+1) ▸ s.scale.mul s.scale_cosecant (s.scale_rho n u h)

theorem claim_divide (p n u) (h : (s.claim p).cost n u) :
    (s.claim p).cost (n+1) (s.divide u) :=
  zero_add (n+1) ▸ (s.claim p).mul s.scale_cosecant (s.claim_rho p n u h)

theorem ord_divide (n u) (h : s.b.ord.cost n u) :
    s.b.ord.cost (n+1) (s.divide u) :=
  zero_add (n+1) ▸ s.b.ord.mul (s.b.ord_free _) (s.b.ord_rho n u h)

theorem mul_divide {u} (h : u =ₑ 0) : s.b.Ω * s.divide u = u := by
  rw [divide, ← mul_assoc, mul_comm _ s.cosecant, s.cosecant_mul]
  exact (s.b.rho_exact h).symm

theorem cancel_Ω {u v} (h : s.b.Ω * u = s.b.Ω * v) : u = v := by
  apply s.b.cancel_depth
  simpa only [← mul_assoc, s.cosecant_mul] using congrArg (s.cosecant * ·) h

theorem divide_mul (u) : s.divide (s.b.Ω * u) = u := by
  apply s.cancel_Ω
  exact s.mul_divide (fun a h => by rw [a.mul, s.b.wall_Ω a h, a.zero, zero_mul])

theorem ord_cancel (n u) (h : s.b.ord.cost n (s.b.Ω * u)) :
    s.b.ord.cost (n+1) u := s.divide_mul u ▸ s.ord_divide n _ h

theorem claim_cancel (p n u) (h : (s.claim p).cost n (s.b.Ω * u)) :
    (s.claim p).cost (n+1) u := s.divide_mul u ▸ s.claim_divide p n _ h

/-! ## Cost of a change -/

theorem change_cost {o o' : s.site.Obj} (e : s.center o = s.center o') {p : ℝ}
    (hp : ∀ x ∈ s.site.discAt o, Price p (s.g o x - s.g o' x))
    {n u} (h : s.scale.cost n u) :
    ∀ x hx hx', Price (s.fee p n)
      ((Point.mk o x hx).ev u - (Point.mk o' x hx').ev u) := by
  have eq : s.site.discAt o = s.site.discAt o' := congrArg (disc s.r) e
  induction h with
  | zero =>
    intros
    simp only [Point.zero, sub_self]
    exact .zero
  | add _ _ a b =>
    intro x hx hx'
    rw [Point.add, Point.add, add_sub_add_comm]
    exact (a x hx hx').add (b x hx hx')
  | neg _ a =>
    intro x hx hx'
    rw [Point.neg, Point.neg, neg_sub_neg]
    exact (a x hx hx').sub_symm
  | mono _ l a =>
    exact fun x hx hx' => (a x hx hx').mono (s.fee_mono ⟨_,_,hx⟩ p l)
  | mul h g a b =>
    intro x hx hx'
    rw [Point.mul, Point.mul]
    apply Price.sub_trans
    · rw [← mul_sub]
      simpa only [fee_add, zero_add] using (s.bill_price h ⟨_,_,hx⟩).mul (b x hx hx')
    · rw [← sub_mul]
      simpa only [fee_add, add_zero] using (a x hx hx').mul (s.bill_price g ⟨_,_,hx'⟩)
  | rat =>
    intros
    rw [Point.coeff,Point.coeff,sub_self]
    exact .zero
  | base h =>
    intros
    rw [s.b.ev_base, s.b.ev_base, sub_eq_zero.mpr (by rfl)]
    exact .zero
  | depth =>
    intros
    rw [s.b.ev_depth, s.b.ev_depth, sub_eq_zero.mpr (by rfl)]
    exact .zero
  | metric i j =>
    intro x hx hx'
    rw [fee_zero, s.ev_m, s.ev_m]
    exact hp x hx i j
  | @chip n u k _ a =>
    intro x hx hx'
    rw [fee_next, ev_chisel, ev_chisel]
    rw [← slope_sub ((u.hol _).at_disc hx) ((u.hol _).at_disc hx')]
    apply slope_price ((u.hol _).sub (eq.symm ▸ u.hol o')) _ hx
      (dir_price _ _) (run_high (Point.mk o x hx) k)
    intro y hy
    rw [← u.rep _ hy, ← u.rep o' (eq ▸ hy)]
    exact a _ _ _
  | run V _ _ hol bound high _ args out a =>
    intro x hx hx'
    rw [out,out]
    have g : Price (s.fee p 0) (V ⟨_,_,hx⟩ - V ⟨_,_,hx'⟩) := by
      intro i j
      simpa only [args, Matrix.sub_apply] using a i j x hx hx'
    simpa only [zero_add, sub_zero] using hol.price_sub_disc bound (high _) (high _) g

end Panel

/-! ## Families of canvases

We handle arcs and lifts together. `Thread` is a scalar property of a
family (with index `a` in the set `U`) closed under algebra operations,
composition into holomorphic functions, uniform approximation and passage to
diagonals in pointwise uniformly bounded holomorphic families.
-/

structure Thread {X : Type} (U : Set X) where
  ok : (X → K) → Prop
  const (c) : ok (fun _ => c)
  add {f g} : ok f → ok g → ok (fun a => f a + g a)
  neg {f} : ok f → ok (fun a => -f a)
  mul {f g} : ok f → ok g → ok (fun a => f a * g a)
  congr {f g} : ok f → U.EqOn f g → ok g
  post {v : X → Sq 4 K} {f : Sq 4 K → K}
    (hf : Hol f (disc 0 0)) (hv : ∀ i j, ok (fun a => v a i j))
    (h : Set.MapsTo v U (disc 0 0)) : ok (fun a => f (v a))
  limit {f} : (∀ p, ∃ g, ok g ∧ ∀ a ∈ U, Price p (g a - f a)) → ok f
  diag {r p : ℝ} {g : X → K → K} {t : X → K}
    (hg : ∀ a ∈ U, Hol (g a) (disc r 0))
    (hb : ∀ a ∈ U, ∀ s ∈ disc r 0, Price p (g a s))
    (h : ∀ s ∈ disc r 0, ok (fun a => g a s))
    (ht : ok t) (hd : Set.MapsTo t U (disc r 0)) : ok (fun a => g a (t a))

namespace Thread

variable [ArcTheory]

def arc : Thread delta where
  ok := Arc
  const := Arc.const
  add := Arc.add
  neg := Arc.neg
  mul := Arc.mul
  congr := Arc.congr
  post hf hv h := hf hv h
  diag {r p g t} hg _ h ht hd :=
    arc_diag (fun a b => g a (t b)) (fun a ha => hg a ha ht hd)
      (fun _ hb => h _ (hd hb))
  limit h := by
    choose g hg e using fun n : ℕ => h n
    refine arc_of_convs hg (fun a ha p => ?_)
    obtain ⟨n,hn⟩ := exists_nat_gt p
    exact Filter.eventually_atTop.mpr
      ⟨n, fun m hm => (e m a ha).mono (hn.le.trans (Nat.cast_le.mpr hm))⟩

variable {X : Type}

def lift {R : Type} [Reps X R] (U : Set X) : Thread U where
  ok f := LiftsOn f U
  const := LiftsOn.const
  add := LiftsOn.add
  neg := LiftsOn.neg
  mul := LiftsOn.mul
  congr := LiftsOn.congr
  limit := LiftsOn.limit
  post hf hv h := hf.lifts_disc.comp (.matrix hv) h
  diag hg hb h ht hd :=
    liftsOn_disc_diag hg (fun _ hs => ⟨_, fun _ ha => hb _ ha _ hs⟩) h ht hd

variable {U : Set X} (T : Thread U)

theorem puncture {r p : ℝ} {g : X → K → K} {t : X → K}
    (hg : ∀ a ∈ U, Hol (g a) (disc r 0))
    (hb : ∀ a ∈ U, ∀ s ∈ disc r 0, Price p (g a s))
    (h : ∀ s, High r s → s ≠ 0 → T.ok (fun a => g a s))
    (ht : T.ok t) (hd : ∀ a ∈ U, High r (t a)) : T.ok (fun a => g a (t a)) := by
  refine T.diag hg hb ?_ ht (fun a ha => by simpa only [mem_disc,sub_zero] using hd a ha)
  intro s hs
  by_cases e : s = 0
  · subst s
    refine T.limit (fun q => ?_)
    obtain ⟨k,hr,hq⟩ : ∃ k, r < k ∧ q ≤ p+k-r :=
      let ⟨k,hk⟩ := exists_gt (max r (q+r-p))
      ⟨k, (max_lt_iff.mp hk).1,
        le_sub_iff_add_le.mpr (by rw [add_comm p]; exact sub_le_iff_le_add.mp (max_lt_iff.mp hk).2.le)⟩
    have hk := ExactPrice.mon k
    have hs' := hk.price.high hr
    have hm : mon k ∈ disc r 0 := by rwa [mem_disc,sub_zero]
    exact ⟨_, h _ hs' hk.low.ne_zero, fun a ha =>
      ((hg a ha).price_sub_disc (hb a ha) hm hs (by rw [sub_zero]; exact hk.price)).mono hq⟩
  · exact h s (by simpa only [mem_disc,sub_zero] using hs) e

end Thread

namespace Panel

variable {X : Type} {U : Set X} (s : Panel)

structure Spot (T : Thread U) (o : X → s.Obj) where
  x : X → KV 4
  mem (a) : x a ∈ s.site.discAt (o a)
  ok (i) : T.ok (fun a => x a i)

structure Tube (T : Thread U) (o : X → s.Obj) : Prop where
  base (y : s.Spot T o) {v} (h : Basic v) : T.ok (fun a => v ⟨s.d,0,0⟩ (y.x a))
  field (y : s.Spot T o) (i j) : T.ok (fun a => s.g (o a) (y.x a) i j)

variable {s} {T : Thread U} {o : X → s.Obj}

def Spot.pt (y : s.Spot T o) (a : X) : s.site.Point := ⟨o a,y.x a,y.mem a⟩

namespace Tube

variable (e : s.Tube T o)
include e

theorem depth (y : s.Spot T o) : T.ok (fun a => z (y.x a)) :=
  T.congr (T.add (T.const (K.pi/2)) (T.neg (e.base y .srad)))
    (fun _ _ => (sub_eq_add_neg _ _).symm)

theorem duration (y : s.Spot T o) : ∀ k, T.ok (fun a => run k (y.x a))
  | none => T.neg (e.depth y)
  | some _ => T.const _

theorem direction (y : s.Spot T o) : ∀ k i, T.ok (fun a => Site.dir k (y.x a) i)
  | none => Fin.cases (T.neg (T.const 0)) (fun i => T.neg (e.base y (.sdir i)))
  | some _ => fun _ => T.const _

variable [AxK.Theory] [ArcTheory] [ElemTheory]

theorem ok {n u} (h : s.scale.cost n u) : ∀ y : s.Spot T o, T.ok (fun a => (y.pt a).ev u) := by
  induction h with
  | zero =>
    intro y
    simp only [Point.zero]
    exact T.const _
  | add _ _ h g =>
    intro y
    simp only [Point.add]
    exact T.add (h y) (g y)
  | neg _ h =>
    intro y
    simp only [Point.neg]
    exact T.neg (h y)
  | mono _ _ h => exact h
  | mul _ _ h g =>
    intro y
    simp only [Point.mul]
    exact T.mul (h y) (g y)
  | rat =>
    intro y
    simp only [Point.coeff]
    exact T.const _
  | base h =>
    intro y
    simp only [s.b.ev_base]
    exact e.base y h
  | depth =>
    intro y
    simp only [s.b.ev_depth]
    exact e.depth y
  | metric i j =>
    intro y
    simp only [s.ev_m]
    exact e.field y i j
  | run V _ _ hol _ high _ args out g =>
    intro y
    simp only [out]
    exact T.post hol (fun i j => T.congr (g i j y) (fun _ _ => args _ i j)) (fun _ _ => high _)
  | @chip n u k h g =>
    have val (y : s.Spot T o) : T.ok (fun a => u.raw (o a) (y.x a)) :=
      T.congr (g y) (fun a _ => u.rep _ (y.mem a))
    intro y
    simp only [ev_chisel]
    refine T.puncture (p := s.fee 0 n - s.r)
      (g := fun a => slopeZ (u.raw (o a)) (y.x a) (Site.dir k (y.x a)))
      (fun _ _ => slope_hol (u.hol _) (y.mem _) (dir_price _ _)) ?_ ?_
      (e.duration y k) (fun a _ => run_high (y.pt a) k)
    · intro a _ t ht
      rw [mem_disc, sub_zero] at ht
      exact slope_price (u.hol _) (s.bill_raw (s.bill_price h) _) (y.mem a) (dir_price _ _) ht
    · intro t ht nt
      simp only [slopeZ_of_ne _ _ _ nt, smul_eq_mul, sub_eq_add_neg]
      let y' : s.Spot T o :=
        { x := fun a => y.x a + t • Site.dir k (y.x a)
          mem := fun _ => ray_mem (y.mem _) (dir_price _ _) ht
          ok := fun i => T.add (y.ok i) (T.mul (T.const t) (e.direction y k i)) }
      exact T.mul (T.const _) (T.add (val y') (T.neg (val y)))

end Tube

variable [AxK.Theory] [ArcTheory] [ElemTheory]

theorem arc_base {o : K → s.Obj} (y : s.Spot Thread.arc o) {v} (h : Basic v) :
    Arc (fun t => v ⟨s.d,0,0⟩ (y.x t)) := by
  let w (t : K) : KV 4 := ktx 0 (ksp (y.x t))
  have a : Arc w := Fin.cases (Arc.const 0) (fun i => y.ok i.succ)
  have ar (t) : y.x t ∈ Around := Edge.around (y.mem t)
  have p (t) : Price 0 (w t) :=
    Fin.cases Price.zero (Ribbon.space.price (x := y.x t) (ar t))
  have b := Ribbon.basic (k := ⟨s.d,0,0⟩) (s.valid (o 0)).framed h
  have e : w 0 ∈ Around := ar 0
  have hw : Set.MapsTo w delta (disc 0 (w 0)) :=
    fun _ ht => a.high_sub (fun t _ => p t) ht zero_mem_delta
  exact (b.hol e a hw).congr (fun _ _ => by cases h <;> rfl)

theorem arc_tube {o : K → s.Obj} (hx : Arc (fun t => s.center (o t)))
    (hg : ∀ v, High s.r v → Arc (fun t => s.g (o t) (s.center (o t) + v))) :
    s.Tube Thread.arc o := by
  refine ⟨fun y _ h => arc_base y h, ?_⟩
  intro y i j
  let v (t) := y.x t - s.center (o t)
  have a : Arc y.x := y.ok
  have hv : Arc v := a.sub hx
  have p (t) : High s.r (v t) := y.mem t
  have e := arc_diag (fun t b => s.g (o t) (s.center (o t) + v b))
  suffices q : Arc (fun t => s.g (o t) (y.x t)) from q i j
  simp only [v,add_sub_cancel] at e
  refine e (fun t _ => (s.valid _).hol ((Arc.const _).add hv) ?_) (fun b _ => hg _ (p b))
  intro b _
  simpa only [mem_disc,add_sub_cancel_left] using p b

theorem lift_tube {R : Type} [Reps X R] (hd : s.d.Framed)
    (hg : ∀ x : X → KV 4, (∀ a ∈ U, x a ∈ s.site.discAt (o a)) →
      LiftsOn x U → LiftsOn (fun a => s.g (o a) (x a)) U) :
    s.Tube (Thread.lift U) o where
  base y _ h := (Ribbon.basic (k := ⟨_,0,0⟩) hd h).lift.comp
    (.pi y.ok) (fun _ _ => Edge.around (y.mem _))
  field y i j := (hg _ (fun _ _ => y.mem _) (.pi y.ok)).entry i j

end Panel

/-! ## The coframe distortion

We now form the blank-self-adjoint square root. Here and below a
mixed tensor `v i j` is written input-index first; so raising the
second index means multiplying by the inverse metric on the **right**.
-/

namespace Site

abbrev Grid (S : Site) := i4 → i4 → S.R

def Point.pix (p : S.Point) (u : Grid S) : Sq 4 K := Matrix.of (fun i j => p.ev (u i j))

def Small (u : Grid S) : Prop := ∀ p : S.Point, High 0 (p.pix u)

namespace Small

variable {u : Grid S} (h : Small u) {f : Sq 4 K → Sq 4 K} (hf : Hol f (disc 0 0))

theorem mem (p : S.Point) (h : Small u) : p.pix u ∈ disc 0 0 := by simpa [mem_disc] using h p

def total (u : Grid S) (o : S.Obj) (x : KV 4) : Sq 4 K :=
  Matrix.of (fun i j => (u i j).raw o x)

theorem total_pix (u : Grid S) (p : S.Point) : total u p.obj p.x = p.pix u := by
  ext i j
  exact ((u i j).rep _ p.mem).symm

theorem total_mem (h : Small u) (p : S.Point) : total u p.obj p.x ∈ disc 0 0 :=
  total_pix u p ▸ h.mem p

def post (h : Small u) (hf : Hol f (disc 0 0)) : Grid S :=
  fun i j => S.lift (fun o x => f (total u o x) i j)
    (fun o _ g m => hf (fun i j => (u i j).hol o g m)
      (fun _ ha => h.total_mem ⟨_,_,m ha⟩) i j)

set_option backward.isDefEq.respectTransparency.types false in
theorem pix (p : S.Point) : p.pix (h.post hf) = f (p.pix u) := by
  rw [← total_pix u]
  ext i j
  simp only [Point.pix,Matrix.of_apply,post,ev_lift]

end Small

end Site

namespace Panel
open scoped TensorLinear

variable [AxK.Theory] [ArcTheory] [ElemTheory]
variable (s : Panel)

theorem scale_post {u : Grid s.site} (h : Small u) (hu : ∀ i j, s.scale.cost 0 (u i j))
    {f : Sq 4 K → Sq 4 K} (hf : Hol f (disc 0 0)) (hp : ∀ x, High 0 x → Price 0 (f x)) (i j) :
    s.scale.cost 0 (h.post hf i j) :=
  Cut.run _ _ _ (hf.entryZ i j)
    (fun _ hx => hp _ (by simpa [mem_disc] using hx) i j)
    (fun p => h.mem p) hu (fun _ _ _ => rfl)
    (fun p => congrArg (· i j) (h.pix hf p))

omit [AxK.Theory] [ArcTheory] [ElemTheory] in
theorem m_sym (i j) : s.m i j = s.m j i := by
  apply Site.ext
  intro p
  rw [s.ev_m,s.ev_m]
  exact ((s.valid _).symm p.mem).apply j i

def h (i j) := s.m i j - s.b.blank i j

theorem h_sym (i j) : s.h i j = s.h j i := by
  rw [h,h,s.m_sym,s.b.blank_sym]

theorem h_edge (i j) : s.h i j =ₑ 0 := by
  intro p e
  have q := congrArg (fun j' => j'.1 i j) ((s.valid _).jet p.mem e)
  rw [h,p.sub,s.ev_m,s.b.ev_blank,p.zero]
  exact sub_eq_zero.mpr q

def highPart (i j) := ∑ k, s.h i k * s.b.inv j k

theorem high_edge (i j) : s.highPart i j =ₑ 0 := by
  unfold highPart
  edge_linear [s.h_edge]

theorem scale_h (i j) : s.scale.cost 0 (s.h i j) := by
  unfold h
  billing [s.scale_m, s.scale_fixed, s.b.fixed_blank]

theorem scale_high (i j) : s.scale.cost 0 (s.highPart i j) := by
  unfold highPart
  billing [s.scale_h, s.scale_fixed, s.b.fixed_inv]

theorem high_small : Small s.highPart := by
  intro p
  have a (i j) : Price (-s.r) (p.ev (rho (s.highPart i j))) := by
    simpa [fee] using s.bill_price (s.scale_rho _ _ (s.scale_high i j)) p
  obtain ⟨q,e,g⟩ : High s.r (p.ev s.b.depth) := s.b.ev_depth p ▸ Edge.high' p.mem
  refine ⟨q + -s.r, sub_pos.mpr e, fun i j => ?_⟩
  change Price _ (p.ev (s.highPart i j))
  rw [s.b.rho_exact (s.high_edge i j), p.mul]
  exact g.mul (a i j)

def rise := s.high_small.post Root.hol

theorem pix_rise (p : s.site.Point) : p.pix s.rise = Root.rise (p.pix s.highPart) :=
  s.high_small.pix Root.hol p

theorem scale_rise (i j) : s.scale.cost 0 (s.rise i j) :=
  s.scale_post _ s.scale_high Root.hol (fun _ g => (Root.high g).price) i j

theorem rise_small : Small s.rise :=
  fun p => s.pix_rise p ▸ Root.high (s.high_small p)

theorem rise_edge (i j) : s.rise i j =ₑ 0 := by
  intro p hp
  have q : p.pix s.highPart = 0 := by ext i j; exact (s.high_edge i j p hp).trans p.zero
  have e := s.pix_rise p
  rw [q,Root.zero] at e
  rw [p.zero]
  exact congrArg (· i j) e

theorem pix_square (p : s.site.Point) :
    p.pix s.rise + p.pix s.rise + p.pix s.rise * p.pix s.rise = p.pix s.highPart := by
  rw [s.pix_rise]
  exact Root.square (s.high_small p)

theorem rise_square (i j) : s.highPart i j =
    s.rise i j + s.rise i j + ∑ k, s.rise i k * s.rise k j := by
  apply Site.ext
  intro p
  simp only [p.add,p.sum,p.mul]
  exact congrArg (· i j) (s.pix_square p).symm

def low (i j) := ∑ k, s.rise i k * s.b.blank k j

theorem high_low (i j) :
    ∑ k, s.highPart i k * s.b.blank k j = s.h i j := by
  tensor_linear over ℚ unfolding [highPart] [s.b.blank_inv, s.b.blank_sym, s.b.inv_sym]

theorem low_sym (i j) : s.low i j = s.low j i := by
  apply Site.ext
  intro p
  let B := p.pix s.b.blank
  let M := p.pix s.highPart
  let R := p.pix s.rise
  have b : Bᵀ = B := by ext i j; exact congrArg p.ev (s.b.blank_sym j i)
  have e : (M * B)ᵀ = M * B := by
    have h : M * B = p.pix s.h := by
      ext i j
      have g := congrArg p.ev (s.high_low i j)
      rw [p.sum] at g
      simp only [p.mul] at g
      exact g
    rw [h]
    ext i j
    exact congrArg p.ev (s.h_sym j i)
  have hr : High 0 R := s.rise_small p
  have ht : High 0 Rᵀ := let ⟨_,g,h⟩ := hr; ⟨_,g,fun i j => h j i⟩
  have sq : R+R+R*R = M := s.pix_square p
  have t : (R * B)ᵀ = R * B := by
    rw [Matrix.transpose_mul,b]
    apply Root.intertwine ht hr
    rwa [← Matrix.transpose_mul, ← Matrix.transpose_add, ← Matrix.transpose_add,
      sq, ← b, ← Matrix.transpose_mul, b]
  simp only [low,p.sum,p.mul]
  exact congrArg (· j i) t

def face (i j) := δ[i,j] + s.rise i j
def back := s.rise_small.post Root.hol_inv

theorem scale_low (i j) : s.scale.cost 0 (s.low i j) := by
  unfold low
  billing [s.scale_rise, s.scale_fixed, s.b.fixed_blank]

theorem scale_face (i j) : s.scale.cost 0 (s.face i j) := by
  unfold face
  billing [s.scale_rise]

theorem scale_back (i j) : s.scale.cost 0 (s.back i j) :=
  s.scale_post _ s.scale_rise Root.hol_inv (fun _ g => Root.price_inv g) i j

theorem pix_face (p : s.site.Point) : p.pix s.face = 1 + p.pix s.rise := by
  ext i j
  simp [Point.pix,face,p.ev_ite,Matrix.one_apply]

theorem pix_back (p : s.site.Point) : p.pix s.back = (p.pix s.face)⁻¹ := by
  rw [s.pix_face]
  exact s.rise_small.pix Root.hol_inv _

theorem face_back (i j) : ∑ k, s.face i k * s.back k j = δ[i,j] := by
  apply Site.ext
  intro p
  have e : p.pix s.face * p.pix s.back = 1 := by
    rw [s.pix_back,s.pix_face]
    exact Matrix.mul_nonsing_inv _ (Root.det (s.rise_small p)).low.ne_zero.isUnit
  simp only [p.sum,p.mul,p.ev_ite,p.zero,p.one]
  rw [← Matrix.one_apply]
  exact congrArg (· i j) e

theorem back_face (i j) : ∑ k, s.back i k * s.face k j = δ[i,j] := by
  have e : Matrix.of s.face * Matrix.of s.back = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact s.face_back i j
  rw [← Matrix.one_apply]
  exact congrArg (· i j) (mul_eq_one_comm.mp e)

theorem low_up (i j) : s.rise i j = ∑ k, s.low i k * s.b.inv k j := by
  tensor_linear over ℚ unfolding [low] [s.b.blank_inv, s.b.inv_sym]

theorem low_square (i j) : s.h i j = 2 * s.low i j + ∑ k, s.rise i k * s.low k j := by
  tensor_linear over ℚ [s.high_low => [1], s.rise_square, formula% s.low]

theorem pull (i j) : s.m i j = ∑ k, ∑ l, s.face i k * s.face j l * s.b.blank k l := by
  tensor_linear over ℚ unfolding [face]
    [s.low_square, formula% s.h => [2], formula% s.low, s.low_sym, s.b.blank_sym]

def upper (i j) := ∑ k, ∑ l, s.back k i * s.back l j * s.b.inv k l

theorem scale_upper (i j) : s.scale.cost 0 (s.upper i j) := by
  unfold upper
  billing [s.scale_back, s.scale_fixed, s.b.fixed_inv]

theorem mul_upper (i j) : ∑ k, s.m i k * s.upper j k = δ[i,j] := by
  tensor_linear over ℚ unfolding [upper]
    [s.pull, s.back_face, s.b.blank_inv, s.face_back]

def fabric : Fabric s.site := ⟨s.m, s.upper, s.m_sym, s.mul_upper⟩

theorem shows : s.fabric.Shows s.g := s.ev_m
theorem shows_blank : s.b.fabric.Shows (fun _ => s.d.blank) := s.b.ev_blank

/-! ## Jets of the distortion -/

theorem diff_h_edge (i j k) : ∂[i] (s.h j k) =ₑ 0 := by
  rw [h, diff_sub]
  intro p e
  have q := congrArg (fun t => t.2.1 i j k) ((s.valid _).jet p.mem e)
  rw [p.sub,p.zero]
  exact sub_eq_zero.mpr ((s.shows.dm p i j k).trans (q.trans (s.shows_blank.dm ..).symm))

theorem diff2_h_edge (i j k l) : ∂[i] (∂[j] (s.h k l)) =ₑ 0 := by
  rw [h, diff_sub, diff_sub]
  intro p e
  have q := congrArg (fun t => t.2.2 i j k l) ((s.valid _).jet p.mem e)
  rw [p.sub,p.zero]
  exact sub_eq_zero.mpr ((s.shows.ddm p i j k l).trans (q.trans (s.shows_blank.ddm ..).symm))

theorem ord_h (i j) : s.b.ord.cost (-3) (s.h i j) := by
  apply (s.b.ord_jet 3 _).mpr
  rintro (_ | _ | _ | k) hk
  · rw [Ground.jet_zero]
    exact s.h_edge i j
  · rw [Ground.jet_one, Ground.Nd]
    edge_linear [s.diff_h_edge]
  · rw [Ground.jet_succ, Ground.jet_one, Ground.Nd, Ground.Nd]
    simp only [diff_sum,diff_mul]
    edge_linear [s.diff2_h_edge,s.diff_h_edge]
  · omega

theorem ord_rise (i j) : s.b.ord.cost (-3) (s.rise i j) := by
  have e (i j) : s.rise i j = ½ * (s.highPart i j - ∑ k, s.rise i k * s.rise k j) := by
    tensor_linear over ℚ [s.rise_square]
  have h (i j) : s.b.ord.cost (-3) (s.highPart i j) := by
    unfold highPart
    billing [s.ord_h,s.b.ord_free]
  have r (i j) : s.b.ord.cost (-2) (s.rise i j) := by
    rw [e]
    billing [h,fun i j => s.b.ord_edge (s.rise_edge i j)]
  rw [e]
  billing [h,r]

theorem ord_low (i j) : s.b.ord.cost (-3) (s.low i j) := by
  unfold low
  billing [s.ord_rise,s.b.ord_free]

theorem ord_low_error (i j) : s.b.ord.cost (-6) (s.h i j - 2 * s.low i j) := by
  rw [s.low_square, add_sub_cancel_left]
  billing [s.ord_rise,s.ord_low]

theorem back_eq (i j) : s.back i j = δ[i,j] - ∑ k, s.rise i k * s.back k j := by
  tensor_linear over ℚ [formula% s.face, s.face_back => [1]]

theorem jet_low (m : ℕ) (hm : m < 6) (i j) :
    s.b.jet m (s.h i j) =ₑ 2 * s.b.jet m (s.low i j) := by
  have h := (s.b.ord_jet 6 _).mp (s.ord_low_error i j) m hm
  rw [map_sub,two_mul,map_add] at h
  intro p hp
  rw [two_mul]
  simpa only [p.sub,p.zero,sub_eq_zero] using h p hp

local notation "⅙" => algebraMap ℚ _ 6⁻¹

def τ (i j) := ⅙ * s.b.jet 3 (s.h i j)

theorem ev_jet (p : s.site.Point) (m i j) :
    p.ev (s.b.jet m (s.h i j)) = inward s.d (s.g p.obj) m p.x i j :=
  s.b.ev_jet2 (fun o => s.g o - s.d.blank) (fun p i j => by
    rw [h,p.sub,s.ev_m,s.b.ev_blank]
    rfl) m p i j

theorem ev_τ (p : s.site.Point) (i j) :
    p.ev (s.τ i j) = cubic s.d (s.g p.obj) p.x i j := by
  rw [τ,p.mul,p.coeff,map_inv₀,map_ofNat,s.ev_jet]
  rfl

theorem τ_sym (i j) : s.τ i j = s.τ j i := by rw [τ,τ,s.h_sym]

theorem τ_n (i) : ∑ j, s.τ i j * s.b.n j =ₑ 0 := by
  intro p hp
  simp only [p.sum,p.mul,s.ev_τ,s.b.ev_n,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,p.zero]
  rw [neg_eq_zero]
  exact congrFun ((s.valid _).tangent p.mem hp) i

theorem jet3_low (i j) : s.b.jet 3 (s.low i j) =ₑ 3 * s.τ i j := by
  unfold τ
  edge_linear [s.jet_low 3 (by decide)]

omit [AxK.Theory] [ArcTheory] [ElemTheory] in
def FG : Prop := ∀ o, FG5 s.d (s.g o) s.r (s.center o)

theorem higher_low (h : s.FG) (m : ℕ) (e : m = 4 ∨ m = 5) (i) :
    ∑ j, s.b.n j * s.b.jet m (s.low i j) =ₑ 0 := by
  have f (i) : ∑ j, s.b.jet m (s.h i j) * s.b.n j =ₑ 0 := by
    intro p hp
    simp only [p.sum,p.mul,s.ev_jet,s.b.ev_n,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,p.zero]
    rw [neg_eq_zero]
    rcases e with rfl | rfl
    · exact congrFun ((h _).four p.mem hp) i
    · exact congrFun ((h _).five p.mem hp) i
  edge_linear [f,s.jet_low m (by omega) => [1]]

def radialLow (i) := ∑ j, s.b.n j * s.low i j

variable [ZoomTheory]

theorem radial_jet (m i) :
    s.b.jet m (s.radialLow i) = ∑ j, s.b.n j * s.b.jet m (s.low i j) := by
  rw [radialLow,map_sum]
  exact Finset.sum_congr rfl (fun j _ => s.b.jet_mul_const m _ _ (s.b.nn j))

theorem ord_radialLow (i) : s.b.ord.cost (-4) (s.radialLow i) := by
  apply (s.b.ord_jet 4 _).mpr
  intro m hm
  by_cases e : m = 3
  · rw [s.radial_jet,e]
    edge_linear [s.jet3_low,s.τ_n]
  · refine (s.b.ord_jet 3 _).mp ?_ m (by omega)
    unfold radialLow
    billing [s.ord_low,s.b.ord_free]

theorem ord_radialLow_fg (h : s.FG) (i) : s.b.ord.cost (-6) (s.radialLow i) := by
  apply (s.b.ord_jet 6 _).mpr
  intro m hm
  by_cases e : m < 4
  · exact (s.b.ord_jet 4 _).mp (s.ord_radialLow i) m e
  · rw [s.radial_jet]
    exact s.higher_low h m (by omega) i

end Panel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums
