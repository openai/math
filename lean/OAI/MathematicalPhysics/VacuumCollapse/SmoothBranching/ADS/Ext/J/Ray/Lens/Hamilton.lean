module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens.Osc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Pilot Hamiltonian and mixed balance

* Signed: Signed oscillator action
* Tune: Plane normal form and the perturbed mixed equation
* Hamilton: Reduction of the null Hamiltonian
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens

set_option autoImplicit false

@[expose] public section

noncomputable section

/-!
# Signed: Signed oscillator action

Read a rotation-invariant germ as an analytic function of the
action, including through negative actions. To do this we divide
with remainder in the variable `x` by `x²−2a`, where `a` is a
parameter. (This avoids analytically continuing the coordinate
square root.) Since `a` is sufficiently small compared to the
radius squared, this division is straightforwardly contractive.
-/

section

open ZoomCalc

namespace Osc
open scoped ZoomCalc.ZMove

variable [Zoom] {I R : Type} [Reps I R]

namespace Division

/-- Position together with two parameters. -/
abbrev Key := K × K × K

abbrev book (d : ℝ) : Tiles (fun _ : I => Unit) Key := fun _ _ => disc d 0

def dir : Key := (1, 0)

def peel (f : I → Key → K) (i) (z : Key) :=
  ∫ᶻ t, difZ (f i) (t*z.1,z.2) dir ∂unitZ

variable {d q : ℝ} {f g : I → Key → K}

theorem inside {z : Key} (hz : z ∈ disc d 0) {t : K} (ht : t ∈ unitZ.set) :
    (t*z.1,z.2) ∈ disc d (0 : Key) := by
  simp only [mem_disc, sub_zero] at hz ⊢
  refine High.pair ?_ hz.snd
  rw [unitZ_set_k] at ht
  simpa using (Price.one.of_le ht.1 ht.2).mul_high hz.fst

theorem row (hf : Good (book d) f) (i) {z : Key} (hz : z ∈ disc d 0) :
    LiftsOn (fun t => f i (t*z.1,z.2)) unitZ.set :=
  hf.lifts.comp (f := fun t => (i, t*z.1, z.2))
    (by zmove) (fun _ ht => ⟨(),inside hz ht⟩)

theorem atKey (hf : Good (book d) f) (i) {z} (hz : z ∈ disc d 0) : HolAt (f i) z :=
  (hf.hol i ()).atZ ((WideZ.disc ..).near hz)

theorem book_open : (book (I:=I) d).Open := ⟨d, fun _ _ _ h => disc_subset h⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem peel_good [GenericTheory] (hf : Good (book d) f) :
    Good (book d) (peel f) := by
  have h := hf.dif book_open dir
  constructor
  · refine LiftsOn.integralZ_finite (μ := unitZ) (f := fun z : I × Key => fun t =>
      difZ (f z.1) (t * z.2.1,z.2.2) dir) ?_
    exact h.lifts.comp (f := fun z : (I × Key) × K => (z.1.1,z.2*z.1.2.1,z.1.2.2))
      (by zmove) (fun _ ⟨⟨_,hz⟩,ht⟩ => ⟨(),inside hz ht⟩)
  · intro i _ c hc hm
    refine arc_integralZ_finite (fun t ht => h.hol i ()
      ((Arc.const t |>.mul hc.fst).pair hc.snd) (fun _ hv => inside (hm hv) ht)) ?_
    exact fun _ hv => row h i (hm hv)

theorem peel_id (hf : Good (book d) f) (i) {z : Key} (hz : z ∈ disc d 0) :
    z.1 * peel f i z = f i z - f i (0,z.2) := by
  have h := hf.dif book_open dir
  rw [peel, ← integralZ_const_mul]
  have r := row hf i hz
  have s := (LiftsOn.const z.1).mul (row h i hz)
  have eq : (unitZ : MeasureZ K).set = Set.uIcc 0 1 := boxZ_set_k _ _
  rw [eq] at r s
  refine (integralZ_eq_sub r s ?_).trans (by simp)
  intro t ht
  have ht' : t ∈ unitZ.set := eq.symm ▸ Set.uIoo_subset_uIcc_self ht
  have a := atKey hf i (inside hz ht')
  rw [← smul_eq_mul, ← a.difZ_dir_smul]
  refine HasDifZ.comp (f := fun t => (t*z.1,z.2)) ?_ a
  simpa [dir] using ((HasDifZ.id (x:=t) (v:=1)).mul (.const z.1)).pair (.const z.2)

variable [GenericTheory]

theorem peel_over (hf : Good (book d) f) (hg : Good (book d) g)
    (h : Over (book d) q f g) :
    Over (book d) (q-d) (peel f) (peel g) := by
  intro i _ z hz
  rw [peel, peel, ← integralZ_sub, show q-d = 0 + (q + 0 - d) by simp]
  refine price_integralZ_finite (by simp [Price.one])
    ((row (hf.dif book_open dir) i hz).sub (row (hg.dif book_open dir) i hz)) ?_
  intro t ht
  have m := inside hz ht
  rw [← (atKey hf i m).difZ_sub (atKey hg i m)]
  exact ((hf.sub hg).hol i ()).price_difZ_disc (h _ ()) m
    (by simp [dir,price_prod_iff,Price.one])

omit [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] in
theorem peel_zero : peel (I:=I) 0 = 0 := by
  funext i z
  change ∫ᶻ t : K, difZ (fun _ => (0 : K)) (t*z.1,z.2) dir ∂unitZ = 0
  simp [difZ_const]

/-- Division identity at the roots. `r*z.2.2` stands for twice the action. -/
theorem divide {e : ℝ} (he : 0 < e) {r : K} (hr : Price (d+e) r)
    (hf : Good (book d) f) (h : Over (book d) q f 0) :
    ∃ g, Good (book d) g ∧ Over (book d) q g 0 ∧
      ∀ i z, z ∈ disc d 0 → z.1^2 = r*z.2.2 →
        f i z = g i (0,z.2) + z.1 * peel g i (0,z.2) := by
  let P g := Over (book (I:=I) d) q g 0
  let F g i z := f i z + r*z.2.2 * peel (peel g) i z
  have z : P 0 := fun _ _ _ _ => by simp
  have z0 : Good (book (I:=I) d) (fun _ _ => (0:K)) := Good.const 0
  have z1 : P (F 0) := by simpa [P,F,peel_zero]
  have step {g k} (hg : Good (book d) g) (hk : Good (book d) k)
      {p} (h : Over (book d) p g k) : Over (book d) (p+e) (F g) (F k) := by
    intro i _ z hz
    unfold F
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    have zm : High d z := by simpa [book,mem_disc] using hz
    exact ((hr.mul zm.snd.snd.price).mul
      (peel_over (peel_good hg) (peel_good hk) (peel_over hg hk h) _ _ _ hz)).mono (by linarith)
  obtain ⟨g,hg,pg,eq⟩ := fixed (F:=F) he z z1
    (fun h c i a _ hm => (c i a _ hm).sub_price (Filter.Eventually.of_forall
      fun n => h n i a _ hm))
    (fun {_} hg pg => ⟨hf.add ((Good.id.snd.snd.const_mul r).mul (peel_good (peel_good hg))),
      fun i a y hy => ((step hg z0 pg i a y hy).mono
        (le_add_of_nonneg_right he.le)).sub_trans (z1 i a y hy)⟩)
    (fun {_ _} hg _ hk _ {_} _ => step hg hk)
  refine ⟨g,hg,pg, fun i y hy e => ?_⟩
  have h := eq i () y hy
  unfold F at h
  rw [← e] at h
  linear_combination - peel_id hg i hy - y.1 * (peel_id (peel_good hg) i hy) - h

end Division

abbrev radius (p : Setup I) := 241 * p.w

abbrev square (p : Setup I) : Tiles (fun _ : I => Unit) (K × K) :=
  fun _ _ => disc (radius p) 0

def area (z : K × K) := (z.1^2 + z.2^2)/2
def orbit (y : Loc) := (y.2.1,area y.2.2)

structure Signed (p : Setup I) (C : Wave I) (A : I → K × K → K) : Prop where
  good : Good (square p) A
  price (i z) : High (radius p) z → Price (3*width p - p.w) (A i z)
  read (i y) : In p y → High (radius p) (orbit y) → C i y = A i (orbit y)

variable {p : Setup I} {T C : Wave I} {e : I → Loc × K → K}
variable [IntegrationTheory]

theorem rotate (z : K × K) : ∃ b x, spin b z = (x,0) ∧ x^2 = 2 * area z := by
  have h : (0:K) ∈ Set.uIcc (spin 0 z).2 (spin K.pi z).2 := by
    rw [Set.mem_uIcc]
    rcases le_total 0 z.2 with h|h <;> simp [spin,K.sin_pi,K.cos_pi,h]
  obtain ⟨b,_,hb⟩ := intermediate_valueZ (f := fun b => (spin b z).2)
    (by unfold spin; zmove) h
  refine ⟨b, (spin b z).1, Prod.ext rfl hb, ?_⟩
  rw [← add_zero ((spin b z).1 ^ 2),
    show (0:K) = ((spin b z).2)^2 by simp [hb]]
  simp only [area,spin]
  linear_combination (z.1^2 + z.2^2) * K.sin_sq_add_cos_sq b

open Division

theorem Answer.signed [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory]
    (h : Answer p e T C) (hp : Ready p) : ∃ A, Signed p C A := by
  let f i (z : Key) := C i (0,z.2.1,z.1,0)
  have mem i (z : Key) (hz : z ∈ disc (width p) 0) :
      (0,z.2.1,z.1,0) ∈ tiles p i 0 := by
    simp only [mem_disc, sub_zero] at hz
    exact own_tile (hz.snd.fst.pair (hz.fst.pair .zero))
  have gf : Good (book (width p)) f :=
    h.C_good.comp
      ((Good.const 0).pair (Good.id.snd.fst.pair (Good.id.fst.pair (.const 0))))
      (fun i _ => ⟨0,fun _ hz => mem i _ hz⟩)
  have cf : Over (book (width p)) (3*width p - p.w) f 0 := by
    intro i _ z hz; simpa using h.C_cost.all (mem i z hz)
  let m := mon (width p + p.w)
  have hm : Price (width p + p.w) (2*m) := by unfold m; zprice []
  obtain ⟨g,gg,cg,id⟩ := divide hp.pos hm gf cf
  let κ (z : K × K) := (z.1,z.2/m)
  have mk {z : K × K} (hz : High (radius p) z) : High (width p) (κ z) := by
    unfold κ m; refine High.pair ?_ ?_ <;> zprice [hz.fst,hz.snd,hp.pos]
  have mx {z : K × K} {x : K} (hz : High (radius p) z) (hx : High (width p) x) :
      (x,κ z) ∈ disc (width p) (0:Key) := by
    simpa [mem_disc] using hx.pair (mk hz)
  refine ⟨fun i z => g i (0,κ z), ?_, ?_, ?_⟩
  · exact gg.bind ((Good.const 0).pair (Good.id.fst.pair (Good.id.snd.div_const m)))
      (fun _ _ _ hz => mx (by simpa [square,mem_disc] using hz) .zero)
  · intro i z hz
    simpa using cg i () _ (mx hz .zero)
  · intro i y hy hz
    obtain ⟨b,x,hb,hx⟩ := rotate y.2.2
    have e : drift (-y.1,b) y = (0,y.2.1,x,0) := by simp [drift,hb]
    rw [← h.radial i y hy (-y.1,b),e]
    have k := drift_in (-y.1,b) hy
    rw [e] at k
    have c : C i (0,y.2.1,-x,0) = C i (0,y.2.1,x,0) := by
      simpa [drift,spin,K.cos_pi,K.sin_pi] using h.radial i _ k (0,K.pi)
    let w := κ (orbit y)
    have xx : x^2 = 2*m*w.2 := by
      simp only [hx,w,κ,orbit]
      have mn : m ≠ 0 := (ExactPrice.mon _).ne_zero
      field_simp
    have cp := id i (x,w) (mx hz k.snd.fst) xx
    have cn := id i (-x,w) (mx hz k.snd.fst.neg) (by simpa)
    change f i (-x,w) = f i (x,w) at c
    change f i (x,w) = g i (0,w)
    dsimp only at cp cn
    linear_combination cp / 2 + cn / 2 - c / 2

structure Quadratic (p : Setup I) (A : I → K × K → K) (d h : I → K) : Prop where
  lifts_d : Lifts d
  lifts_h : Lifts h
  price_d (i) : Price (-123 * p.w) (d i)
  price_h (i) : Price (-123 * p.w) (h i)
  tail (i z v) : radius p < v → Price v z →
    Price (3*v - 364*p.w) (A i z - (d i * z.1 * z.2 + h i * z.2^2))

variable [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory]

theorem Signed.quadratic {A} (h : Signed p C A) (hc : Cubic p p.w C) (hp : Ready p) :
    ∃ d g, Quadratic p A d g := by
  -- Divide once more, in the action variable.
  let f i (z : Key) := A i (z.2.1,z.1)
  have sf : Good (book (radius p)) f :=
    h.good.bind (Good.id.snd.fst.pair Good.id.fst) (by
      intro _ _ z hz
      simp only [book,square,mem_disc,sub_zero] at *
      exact hz.snd.fst.pair hz.fst)
  have pf : Over (book (radius p)) (3*width p - p.w) f 0 := by
    intro i _ z hz
    simp only [book, mem_disc, sub_zero] at hz
    simpa using h.price i _ (hz.snd.fst.pair hz.fst)
  have s := peel_good sf
  have b (i) (z) (hz : z ∈ disc (radius p) 0) :
      Price (3*width p - p.w - radius p) (peel f i z) := by
    simpa [peel_zero] using peel_over (g:=0) sf (Good.const 0) pf i () z hz
  have small (i) {v} (hv : radius p < v) {t x} (ht : Price v t) (hx : Price v x) :
      Price (3*v-p.w) (A i (t,x^2 / 2)) := by
    let y : Loc := (0,t,x,0)
    have py : Price v y.2 := ht.pair (hx.pair .zero)
    have wv : width p < v := by zprice [hp.pos,hv]
    have hy := py.high wv
    have ha : orbit y = (t,x^2/2) := by simp [orbit,y,area]
    rw [← ha, ← h.read i y hy]
    · exact hc i y hy _ wv.le py
    · rw [ha]; exact (ht.high hv).pair (by zprice [hp.pos,hv,hx])
  have z (i) : peel f i 0 = 0 := by
    refine eq_of_price ?_
    intro q; rw [sub_zero]
    obtain ⟨v,hv,hq⟩ : ∃ v, radius p < v ∧ q + p.w < v :=
      let ⟨_,k⟩ := exists_gt (max (radius p) (q+p.w))
      ⟨_,max_lt_iff.mp k⟩
    let x := mon v ^ 2 / 2
    have px : ExactPrice (2*v) x := by unfold x; zprice []
    let y : Key := (x,0)
    have py : Price (2*v) (0-y) := by
      simpa only [zero_sub] using (px.price.pair (show Price (2*v) (0:K×K) from .zero)).neg
    have hy : y ∈ disc (radius p) 0 := mem_disc.mpr (py.sub_symm.high (by zprice [hv,hp.pos]))
    have h1 : Price (3*v-p.w) (x * peel f i y) := (peel_id sf i hy).symm ▸
      (small i hv Price.zero (Price.mon v)).sub (by simpa [f,y] using (small i hv Price.zero Price.zero))
    have h2 : Price q (peel f i 0 - peel f i y) :=
      ((s.hol i ()).price_sub_disc (b i) mem_disc_self hy py).mono (by zprice [hp.pos,hv,hq])
    simpa using h2.add (show Price q (peel f i y) by zprice [px,h1,hq])
  let u : Key := (0,1,0)
  let D w i := difZ (peel f i) 0 w
  have l w : Lifts (D w) :=
    (s.dif book_open w).lifts.comp (f := fun i => (i,0)) (LiftsOn.id.pair (.const _))
      (fun _ _ => ⟨(),mem_disc_self⟩)
  have j {w} (hw : Price 0 w) i : Price (-123*p.w) (D w i) :=
    ((s.hol i ()).price_difZ_disc (b i) mem_disc_self hw).mono (by zprice [])
  refine ⟨D u, D Division.dir, l _, l _, j (.pair .zero (.pair .one .zero)),
    j (.pair .one .zero), ?_⟩
  intro i x v hv hx
  let y : Key := (x.2,x.1,0)
  have py : Price v (y-0) := by simpa [y] using hx.snd.pair (hx.fst.pair
    (show Price v (0:K) from .zero))
  have hy := mem_disc.mpr (py.high hv)
  have k := (s.hol i ()).price_sub_difZ_disc (b i) hy py
  rw [sub_zero,z,sub_zero] at k
  have l := atKey s i mem_disc_self
  have e : difZ (peel f i) 0 y = x.1 * D u i + x.2 * D Division.dir i := by
    rw [show y = x.1 • u + x.2 • Division.dir from by simp [y,u,Division.dir],
      l.difZ_dir_add,l.difZ_dir_smul,l.difZ_dir_smul]
    rfl
  have c : x.2 * peel f i y = A i x - A i (x.1,0) := peel_id sf i hy
  rw [show A i x - _ = x.2 * (peel f i y - difZ (peel f i) 0 y) + A i (x.1,0)
    from by rw [mul_sub,c,e]; ring]
  refine ((hx.snd.mul k).mono (by zprice [])).add ?_
  simpa using (small i hv hx.fst Price.zero).mono (show 3*v-364*p.w ≤ _ by zprice [hp.pos])

end Osc
end

/-!
# Tune: Plane normal form and the perturbed mixed equation

In moving coordinates `(Y,U,x,a)` one obtains a reduced Hamiltonian
(after normalizing the U momentum to one and solving for the circuit
momentum). Near the axis this Hamiltonian is the one for the plane
metric plus a cubic error. Here we work out the mixed generating
function for the plane and express the effect of the cubic perturbation.
See the `Osc` solver for the resulting problem; here we apply it to
produce a new mixed phase with a corrected Hamiltonian normal form.

-/

section

open ZoomCalc

open T.Glide

variable [Zoom] [Request] [Design] [Forecast]

variable (s : Tour)

open Osc

/-- We use the glider plane data with these jointly lifted quantities. -/
structure Tuned : Prop extends s.Ready where
  plane (i) : (s.frame i).toPlane.Valid s.geo
  tiny : 1000000 * s.geo < s.gy 0.00001
  geo_pos : 0 < s.geo
  big_unit : s.gy 0.49 ≤ s.unit
  Lθ : Lifts (fun z : s.index × K => (s.frame z.1).θ z.2)
  Liθ : Lifts (fun z : s.index × K => (s.frame z.1).iθ z.2)
  LW : Lifts (fun z : s.index × K => (s.frame z.1).W z.2)
  Lc : Lifts (fun i => (s.frame i).c)
  LΦ : Lifts (fun i => (s.frame i).Φ)

abbrev oscillator : Setup s.index := ⟨s.gy 0.00001, fun i => (s.frame i).Φ⟩
abbrev fee := s.gy 0.00001
abbrev d := 120 * fee s

theorem w_fee : (oscillator s).w = fee s := rfl

abbrev inTile := In (oscillator s)
abbrev tile := tiles (oscillator s)

abbrev pl (i) := (s.frame i).toPlane

def speed (i) (a : K) := difZ (pl s i).θ a 1

/-- We use `Loc` also for pre-normalization quantities
`(a,t,x,r)`: clock, pitch, position, momentum.
Clock here is the original affine parameter. -/
abbrev reduced := Wave s.index

/-- Pitch partial. -/
def dt : Loc := (0,1,0,0)

def withX (y : Loc) (x : K) : Loc := (y.1,y.2.1,x,y.2.2.2)
def withR (y : Loc) (r : K) : Loc := (y.1,y.2.1,y.2.2.1,r)

def quadratic : reduced s :=
  fun i (a,t,x,r) =>
    let p := pl s i
    (r^2 + p.k a * x^2 - 2 * p.f a * t * x + t^2 / p.A a ^ 2) / 2

/-- Position in oscillator variables. -/
def χ : reduced s :=
  fun i y => (y.2.2.1 - (pl s i).ξ y.1 * y.2.1) / (pl s i).ρ y.1

def changeLoc (i : s.index) (y : Loc) : Loc :=
  ((pl s i).θ y.1,y.2.1,χ s i y,y.2.2.2)

/-- Mixed phase after a first, quadratic normal form. -/
def phase0 : reduced s := fun i y =>
  let p := pl s i
  let a := y.1; let t := y.2.1
  let u := χ s i y
  let h := -p.W a / 2 + p.c * p.θ a
  p.ρ a * difZ p.ρ a 1 * u^2/2 +
    t * difZ p.ξ a 1 * (y.2.2.1 - t * p.ξ a / 2) +
    t^2 * h + y.2.2.2 * u

def mom (i : s.index) (y : Loc) : K :=
  difZ (pl s i).ρ y.1 1 * χ s i y + y.2.1 * difZ (pl s i).ξ y.1 1 +
    y.2.2.2 / (pl s i).ρ y.1

def error (H : reduced s) : reduced s := H - quadratic s

structure Perturbed (H : reduced s) : Prop where
  good : Good (tile s) (error s H)
  periodic : Period (oscillator s) (error s H)
  cubic : Cubic (oscillator s) (fee s) (error s H)

/-- Phase after the second normalization. Its mixed equation
holds in a slightly smaller transverse disc than the phase itself. -/
structure Score (H F : reduced s) (p : s.Pilot) : Prop where
  pilot : p.Valid
  good : Good (tile s) F
  periodic : Period (oscillator s) F
  price (i y) : inTile s y → ∀ v, d s ≤ v → Price v y.2 → Price (2*v) (F i y)
  cubic : Cubic (oscillator s) (52*fee s) (F - phase0 s)
  eqn (i y) : High (s.gy 0.01) y.2 →
    let I := area (difZ (F i) y dr,y.2.2.2)
    difZ (F i) y da + H i (withR y (difZ (F i) y dx)) =
      speed s i y.1 * ((pl s i).Φ * I + s.scale^2 * p.W i (y.2.1/s.scale,I/s.scale))

abbrev clockTiles : Tiles (fun _ : s.index => K) K := fun _ a => disc s.geo a

variable {s}

theorem clock_good {f : s.index → K → K} (l : Lifts (Function.uncurry f))
    (h : ∀ i a, Hol (f i) (disc s.geo a)) :
    Good (clockTiles s) f := ⟨l.mono (fun _ _ => trivial), h⟩

theorem clock_open : (clockTiles s).Open := ⟨s.geo,fun _ _ _ hy => disc_subset hy⟩

omit [Request] [Design] [Forecast] in
theorem turn_shift {α} {f : K → α} (wrap : Plane.Wraps f) (a : K) {v} (hv : Turn v) :
    f (a+v) = f a := by
  simpa only [div_mul_cancel₀ _ Plane.two_kpi_pos.ne'] using wrap a _ hv

namespace Tuned

variable (h : Tuned s)
include h

theorem pos : 0 < s.g := by zprice [h.geo_pos,h.tiny]

theorem fee_pos : 0 < fee s := by zprice [h.pos]

theorem geo_le : s.geo ≤ d s := by zprice [h.geo_pos,h.tiny]

variable [PlaneTheory]

theorem bounds (i) : (pl s i).Bounds := (h.plane i).bounds

theorem calculus (i) : (pl s i).Calculus s.geo := (h.plane i).calculus

theorem ready : Ready (oscillator s) :=
  ⟨h.fee_pos, h.LΦ, fun i => (h.bounds i).Φ.price, fun hj hh ph o =>
    (h.twist hj hh ph o).mono (by zprice [w_fee s])⟩

theorem θ_turn (i) (a : K) {v} (hv : Turn v) :
    (pl s i).θ (a+v) = (pl s i).θ a + v := by
  simpa only [div_mul_cancel₀ _ Plane.two_kpi_pos.ne'] using (h.calculus i).θ_quasi a _ hv

theorem iθ_turn (i) (a : K) {v} (hv : Turn v) :
    (pl s i).iθ (a+v) = (pl s i).iθ a + v := by
  simpa only [div_mul_cancel₀ _ Plane.two_kpi_pos.ne'] using (h.calculus i).iθ_quasi a _ hv

theorem W_turn (i) (a : K) {v} (hv : Turn v) :
    (pl s i).W (a+v) = (pl s i).W a + 2*(pl s i).c*v := by
  have e := (h.calculus i).W_quasi a _ hv
  rw [div_mul_cancel₀ _ Plane.two_kpi_pos.ne'] at e
  rw [e]
  congr 1
  have hn := K.pi_pos.ne'
  field_simp
  ring

theorem speed_eq (i) (a) :
    speed s i a = 1 / ((pl s i).ρ a)^2 / (pl s i).Φ := (h.calculus i).θ_dif a

theorem speed_turn (i) (a : K) {v} (hv : Turn v) : speed s i (a+v) = speed s i a := by
  rw [h.speed_eq,h.speed_eq,turn_shift (h.plane i).ρ_reg.wraps a hv]

theorem speed_exact (i) (a) : ExactPrice 0 (speed s i a) := by
  rw [h.speed_eq]
  zprice [((h.bounds i).ρ_unit a).exactPrice,(h.bounds i).Φ.exactPrice]

theorem discθ (i) (r a x) :
    (pl s i).θ x ∈ disc r ((pl s i).θ a) ↔ x ∈ disc r a := by
  by_cases e : x = a
  · simp [e]
  rw [mem_disc,mem_disc]
  zprice [((h.bounds i).θ_secant x a e).exactPrice]

theorem disciθ (i) (r a x) :
    (pl s i).iθ x ∈ disc r ((pl s i).iθ a) ↔ x ∈ disc r a := by
  rw [← h.discθ i, (h.calculus i).θ_iθ,(h.calculus i).θ_iθ]

theorem good_θ : Good (clockTiles s) (fun i => (pl s i).θ) :=
  clock_good h.Lθ (fun i => (h.calculus i).θ_uniform.hol)

theorem good_iθ : Good (clockTiles s) (fun i => (pl s i).iθ) :=
  clock_good h.Liθ (fun i => (h.calculus i).iθ_uniform.hol)

theorem good_W : Good (clockTiles s) (fun i => (pl s i).W) :=
  clock_good h.LW (fun i => (h.calculus i).W_uniform.hol)

omit [PlaneTheory] in
theorem good_ρ : Good (clockTiles s) (fun i => (pl s i).ρ) :=
  clock_good h.lifts_ρ (fun i => (h.plane i).ρ_reg.hol)

omit [PlaneTheory] in
theorem good_ξ : Good (clockTiles s) (fun i => (pl s i).ξ) :=
  clock_good h.lifts_ξ (fun i => (h.plane i).ξ_reg.hol)

omit [PlaneTheory] in
theorem good_A : Good (clockTiles s) (fun i => (pl s i).A) :=
  clock_good h.lifts_A (fun i => (h.plane i).A_reg.hol)

omit [PlaneTheory] in
theorem good_B : Good (clockTiles s) (fun i => (pl s i).B) :=
  clock_good h.lifts_B (fun i => (h.plane i).B_reg.hol)

omit [PlaneTheory] in
theorem good_C : Good (clockTiles s) (fun i => (pl s i).C) :=
  clock_good h.lifts_C (fun i => (h.plane i).C_reg.hol)

theorem good_speed [ArcTheory] [TransferTheory] [FilterTheory] : Good (clockTiles s) (speed s) :=
  h.good_θ.dif clock_open _

omit [PlaneTheory] in
theorem base {f : s.index → K → K} (g : Good (clockTiles s) f) :
    Good (tile s) (fun i y => f i y.1) :=
  g.bind Good.id.fst (fun _ _ _ hy => mem_disc.mpr ((mem_tile.mp hy).1.mono h.geo_le))

theorem priceχ (i) {y : Loc} {v} (hy : Price v y.2) : Price v (χ s i y) := by
  unfold χ
  zprice [hy.fst,hy.snd.fst,((h.bounds i).ξ.value y.1).price,
    ((h.bounds i).ρ_unit y.1).exactPrice]

theorem price_mom (i) {y : Loc} {v} (hy : Price v y.2) : Price v (mom s i y) := by
  unfold mom
  zprice [h.priceχ i hy,hy.fst,hy.snd.snd,((h.bounds i).ρ.dif y.1).price,
    ((h.bounds i).ξ.dif y.1).price,((h.bounds i).ρ_unit y.1).exactPrice]

theorem price_changeLoc (i) {y : Loc} {v} (hy : Price v y.2) :
    Price v (changeLoc s i y).2 := hy.fst.pair ((h.priceχ i hy).pair hy.snd.snd)

theorem changeIn (i) {y : Loc} (hy : inTile s y) : inTile s (changeLoc s i y) :=
  let ⟨_,k,p⟩ := hy
  ⟨_,k,h.price_changeLoc i p⟩

theorem price_phase0 (i) {y : Loc} {v} (hy : Price v y.2) : Price (2*v) (phase0 s i y) := by
  let p := pl s i
  have hh a : Price 0 (-p.W a / 2 + p.c * p.θ a) := by
    rw [show -p.W a / 2 + p.c * p.θ a = -(p.W a - 2*p.c*a) / 2 + p.c * (p.θ a - a) by ring]
    unfold p
    zprice [((h.bounds i).W a).price,(h.bounds i).c.price,((h.bounds i).θ a).price]
  simp only [phase0]
  refine Price.add (.add (.add ?_ ?_) ?_) ?_
  · zprice [h.priceχ i hy,((h.bounds i).ρ.dif y.1).price,((h.bounds i).ρ_unit y.1).price]
  · zprice [hy.fst,hy.snd.fst,((h.bounds i).ξ.value y.1).price,((h.bounds i).ξ.dif y.1).price]
  · simpa using ((hy.fst.pow 2).mul (hh y.1))
  · zprice [hy.snd.snd,h.priceχ i hy]

omit [PlaneTheory] in
theorem χ_turn (i y) {v} (hv : Turn v) : χ s i (clock y v) = χ s i y := by
  simp only [χ, clock]
  rw [turn_shift (h.plane i).ρ_reg.wraps y.1 hv,turn_shift (h.plane i).ξ_reg.wraps y.1 hv]

theorem change_turn (i y) {v} (hv : Turn v) :
    changeLoc s i (clock y v) = clock (changeLoc s i y) v := by
  rw [changeLoc,h.χ_turn _ _ hv]
  simp [changeLoc,clock,h.θ_turn i _ hv]

omit [PlaneTheory] in
theorem mom_turn (i y) {v} (hv : Turn v) : mom s i (clock y v) = mom s i y := by
  have a := (h.plane i).ρ_reg.wraps
  have b := (h.plane i).ξ_reg.wraps
  rw [mom,h.χ_turn _ _ hv,mom]
  dsimp only [clock]
  rw [turn_shift a y.1 hv,turn_shift a.dif y.1 hv,turn_shift b.dif y.1 hv]

theorem phase_turn (i y) {v} (hv : Turn v) : phase0 s i (clock y v) = phase0 s i y := by
  have a := (h.plane i).ρ_reg.wraps
  have b := (h.plane i).ξ_reg.wraps
  simp only [phase0,h.χ_turn _ _ hv]
  dsimp only [clock]
  rw [turn_shift a y.1 hv,turn_shift a.dif y.1 hv,turn_shift b y.1 hv,turn_shift b.dif y.1 hv,
    h.W_turn _ _ hv,h.θ_turn _ _ hv]
  congr 3
  ring

variable [ArcTheory]

theorem goodχ : Good (tile s) (χ s) :=
  (Good.id.snd.snd.fst.sub ((h.base h.good_ξ).mul Good.id.snd.fst)).div (h.base h.good_ρ)
    (fun i _ => ⟨0,fun _ _ => ((h.bounds i).ρ_unit _).exactPrice⟩)

theorem good_change : Good (tile s) (changeLoc s) :=
  (h.base h.good_θ).pair (Good.id.snd.fst.pair (h.goodχ.pair Good.id.snd.snd.snd))

variable [TransferTheory] [FilterTheory]

theorem good_mom : Good (tile s) (mom s) :=
  (((h.base (h.good_ρ.dif clock_open 1)).mul h.goodχ).add
    (Good.id.snd.fst.mul (h.base (h.good_ξ.dif clock_open 1)))).add
    (Good.id.snd.snd.snd.div (h.base h.good_ρ)
      (fun i _ => ⟨0,fun _ _ => ((h.bounds i).ρ_unit _).exactPrice⟩))

theorem good_phase0 : Good (tile s) (phase0 s) := by
  have t := (Good.id (U := tile s)).snd.fst
  have u := h.goodχ
  have j := (((h.base h.good_ρ).mul (h.base (h.good_ρ.dif clock_open 1))).mul (u.pow 2)).div_const 2
  have k := (t.mul (h.base (h.good_ξ.dif clock_open 1))).mul
    (Good.id.snd.snd.fst.sub ((t.mul (h.base h.good_ξ)).div_const 2))
  have l := ((h.base h.good_W).neg.div_const 2).add ((Good.val h.Lc).mul (h.base h.good_θ))
  exact ((j.add k).add ((t.pow 2).mul l)).add (Good.id.snd.snd.snd.mul u)

end Tuned

/-! ## The plane mixed identity -/

section

omit [Request] [Design] [Forecast] in
theorem phase_alg {δ ε ζ t x r u du m σ Φ c k f A ρ v dd ξ w bb : K}
    (hn : ρ ≠ 0) (hx : x = ρ*u + t*ξ)
    (hm : m = v*u + t*w + r/ρ)
    (hp : σ*Φ = 1/ρ^2)
    (hu : du = (ε - δ*m)/ρ + δ*σ*Φ*r)
    (hd : dd + k*ρ = 1/ρ^3)
    (hb : bb + k*ξ = f) :
    (((δ*v*v + ρ*(δ*dd))*u^2 + ρ*v*(2*u*du))/2 +
     (t*(δ*bb)*(x - t*ξ/2) + t*w*(ε - t*(δ*w)/2)) +
     t^2*(-(δ*(1/A^2-f*ξ))/2 + c*(δ*σ))) + (ζ*u + r*du) =
    δ*(σ*(c*t^2 + Φ*((u^2+r^2)/2)) - (m^2+k*x^2-2*f*t*x+t^2/A^2)/2) +
      ε*m + ζ*u := by
  rw [← eq_sub_iff_add_eq] at hd hb
  subst dd bb x du m
  rw [mul_add σ,← mul_assoc σ Φ,mul_assoc δ σ Φ,hp]
  field_simp
  ring

omit [Request] [Design] [Forecast] in
theorem half {y v : Loc} {f : Loc → K} {a} (h : HasDifZ f y v a) :
    HasDifZ (fun z => f z / 2) y v (a / 2) := by
  simpa [div_eq_mul_inv] using h.mul (.const (2:K)⁻¹)

omit [Request] [Design] [Forecast] in
theorem replaceD {f : Loc → K} {x v a b} (h : HasDifZ f x v a) (hab : a = b) :
    HasDifZ f x v b := hab ▸ h

variable [ArcTheory]

omit [Request] [Design] [Forecast] in
theorem dClock (y : Loc) (δ ε ζ : K) {f : K → K} (h : HolAt f y.1) :
    HasDifZ (fun y => f y.1) y (δ,0,ε,ζ) (δ * difZ f y.1 1) := by
  rw [← smul_eq_mul, ← h.difZ_dir_smul, smul_eq_mul, mul_one]
  exact (HasDifZ.id (x:=y) (v:=(δ,0,ε,ζ))).fst.comp h

namespace Tuned

variable [PlaneTheory] (h : Tuned s)
include h

omit [ArcTheory] in
theorem speed_mul (i) (a) :
    speed s i a * (pl s i).Φ = 1 / ((pl s i).ρ a)^2 := by
  rw [h.speed_eq, div_mul_cancel₀ _ (h.bounds i).Φ.ne]

theorem χ_dif (i) (y : Loc) (δ ε ζ : K) :
    HasDifZ (χ s i) y (δ,0,ε,ζ)
      ((ε - δ * mom s i y)/(pl s i).ρ y.1 + δ * speed s i y.1 * (pl s i).Φ * y.2.2.2) := by
  have k := HasDifZ.id (x:=y) (v:=(δ,0,ε,ζ))
  have ξ := dClock y δ ε ζ ((h.plane i).ξ_reg.holAt _)
  have ρ := dClock y δ ε ζ ((h.plane i).ρ_reg.holAt _)
  have n := ((h.bounds i).ρ_unit y.1).ne
  refine replaceD ((k.snd.snd.fst.sub (ξ.mul k.snd.fst)).div ρ n) ?_
  rw [mul_assoc δ (speed ..), h.speed_mul]
  simp only [mom,χ]
  field_simp; ring

theorem θ_dif (i) (y : Loc) (δ ε ζ : K) :
    HasDifZ (fun y => (pl s i).θ y.1) y (δ,0,ε,ζ) (δ * speed s i y.1) :=
  dClock y δ ε ζ ⟨_,(h.calculus i).θ_uniform.hol _⟩

omit [ArcTheory] in
theorem χ_eq (i) (y : Loc) :
    y.2.2.1 = (pl s i).ρ y.1 * χ s i y + y.2.1 * (pl s i).ξ y.1 := by
  rw [χ,mul_div_cancel₀ _ ((h.bounds i).ρ_unit y.1).ne]
  ring

theorem phase_dif (i) (y : Loc) (δ ε ζ : K) :
    HasDifZ (phase0 s i) y (δ,0,ε,ζ)
      (δ * (speed s i y.1 * ((pl s i).c * y.2.1^2 +
        (pl s i).Φ * area (χ s i y,y.2.2.2)) -
          quadratic s i (withR y (mom s i y))) +
        ε * mom s i y + ζ * χ s i y) := by
  have k := (HasDifZ.id (x:=y) (v:=(δ,0,ε,ζ))).snd
  have t := k.fst
  have u := h.χ_dif i y δ ε ζ
  have d {f : K → K} (r : Plane.Reg f s.geo) :=
    dClock (f := fun x => difZ f x 1) y δ ε ζ
      ⟨_,(r.hol _).hol_difZ_const (.disc ..) _⟩
  have p := h.plane i
  have ρ := dClock y δ ε ζ (p.ρ_reg.holAt _)
  have ξ := dClock y δ ε ζ (p.ξ_reg.holAt _)
  have W := dClock (f := (pl s i).W) y δ ε ζ ⟨_,(h.calculus i).W_uniform.hol _⟩
  rw [(h.calculus i).W_dif] at W
  have θ := h.θ_dif i y δ ε ζ
  have a := half ((ρ.mul (d p.ρ_reg)).mul (u.pow 2))
  have b := (t.mul (d p.ξ_reg)).mul (k.snd.fst.sub (half (t.mul ξ)))
  have c := (t.pow 2).mul ((half W.neg).add ((HasDifZ.const (pl s i).c).mul θ))
  refine replaceD (((a.add b).add c).add (k.snd.snd.mul u)) ?_
  simp only [zero_mul,mul_zero,zero_add,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  exact phase_alg ((h.bounds i).ρ_unit y.1).ne (h.χ_eq i y) rfl (h.speed_mul i y.1) rfl
    (p.width y.1) (p.center y.1)

end Tuned

end

/-! ## Feeding the error to the oscillator equation -/

variable (s)

def unchange (i : s.index) (z : Loc) : Loc :=
  let p := pl s i
  let a := p.iθ z.1
  (a,z.2.1,p.ρ a * z.2.2.1 + z.2.1 * p.ξ a,z.2.2.2)

def put (i : s.index) (y : Loc) (b : K) : Loc :=
  withR y (mom s i y + b / (pl s i).ρ y.1)

def errorIn (H : reduced s) (i : s.index) (zb : Loc × K) : K :=
  let y := unchange s i zb.1
  error s H i (put s i y zb.2) / speed s i y.1

variable {s}

namespace Tuned

variable [PlaneTheory] (h : Tuned s)
include h

theorem unchanged (i y) : unchange s i (changeLoc s i y) = y := by
  simp only [unchange,changeLoc,(h.calculus i).iθ_θ,← h.χ_eq]

theorem unchange_turn (i z) {v} (hv : Turn v) :
    unchange s i (clock z v) = clock (unchange s i z) v := by
  simp only [clock,unchange,h.iθ_turn i _ hv]
  rw [turn_shift (h.plane i).ρ_reg.wraps _ hv, turn_shift (h.plane i).ξ_reg.wraps _ hv]

theorem price_unchange (i) {v} {z : Loc} (hz : Price v z.2) :
    Price v (unchange s i z).2 :=
  hz.fst.pair (Price.pair (by
    simpa using (((h.bounds i).ρ_unit ((pl s i).iθ z.1)).price.mul hz.snd.fst).add
      (by rw [add_comm]; exact hz.fst.mul ((h.bounds i).ξ.value _).price)) hz.snd.snd)

theorem unchangeIn (i) {z} (hz : inTile s z) : inTile s (unchange s i z) :=
  let ⟨_,k,p⟩ := hz
  ⟨_,k,h.price_unchange i p⟩

theorem good_unchange : Good (tile s) (unchange s) := by
  have a := h.base h.good_iθ
  have m : ∀ i z, ∃ b, Set.MapsTo (fun y => (pl s i).iθ y.1) (tile s i z) (clockTiles s i b) :=
    fun i z => ⟨_,fun _ hy => (h.disciθ i _ z _).mpr
      (mem_disc.mpr ((mem_tile.mp hy).1.mono h.geo_le))⟩
  exact a.pair (Good.id.snd.fst.pair ((((h.good_ρ.comp a m).mul Good.id.snd.snd.fst).add
    (Good.id.snd.fst.mul (h.good_ξ.comp a m))).pair Good.id.snd.snd.snd))

omit [PlaneTheory] in
theorem put_turn (i y b) {v} (hv : Turn v) :
    put s i (clock y v) b = clock (put s i y b) v := by
  rw [put,h.mom_turn _ _ hv]
  simp only [clock]
  rw [turn_shift (h.plane i).ρ_reg.wraps _ hv]
  rfl

theorem price_put (i) {v} {y : Loc} {b} (hy : Price v y.2) (hb : Price v b) :
    Price v (put s i y b).2 :=
  hy.fst.pair (hy.snd.fst.pair ((h.price_mom i hy).add
    (by simpa [div_eq_mul_inv] using hb.mul ((h.bounds i).ρ_unit y.1).inv.price)))

theorem putIn (i) {y b} (hy : inTile s y) (hb : High (d s) b) :
    inTile s (put s i y b) :=
  let ⟨_,k,p⟩ := hy.pair hb
  ⟨_,k,h.price_put i p.fst p.snd⟩

theorem mist [ArcTheory] [TransferTheory] [FilterTheory] {H} (he : Perturbed s H) :
    Mist (oscillator s) (errorIn s H) := by
  constructor
  · let U := pockets (oscillator s)
    let y i (zb : Loc × K) := unchange s i zb.1
    have gy : Good U y :=
      h.good_unchange.bind Good.id.fst (fun _ _ _ hz => (mem_pocket.mp hz).1)
    have m : ∀ i a, ∃ b, Set.MapsTo (y i) (U i a) (tile s i b) := by
      refine fun i a => ⟨(pl s i).iθ a, fun _ hz => ?_⟩
      obtain ⟨k,l⟩ := mem_tile.mp (mem_pocket.mp hz).1
      exact mem_tile.mpr
        ⟨mem_disc.mp ((h.disciθ i _ _ _).mpr (mem_disc.mpr k)),h.unchangeIn i l⟩
    have p : Good U (fun i zb => put s i (y i zb) zb.2) :=
      gy.fst.pair (gy.snd.fst.pair (gy.snd.snd.fst.pair ((h.good_mom.comp gy m).add
        (Good.id.snd.div ((h.base h.good_ρ).comp gy m)
          (fun i _ => ⟨0,fun _ _ => ((h.bounds i).ρ_unit _).exactPrice⟩)))))
    refine (he.good.comp p ?_).div ((h.base h.good_speed).comp gy m)
      (fun i _ => ⟨0,fun _ _ => h.speed_exact i _⟩)
    intro i a
    obtain ⟨b,k⟩ := m i a
    refine ⟨b, fun _ hz => ?_⟩
    obtain ⟨k,l⟩ := mem_tile.mp (k hz)
    exact mem_tile.mpr ⟨k,h.putIn i l (mem_pocket.mp hz).2⟩
  · intro i z hz b hb v hv
    simp only [errorIn,h.unchange_turn _ _ hv,h.put_turn _ _ _ hv]
    rw [he.periodic _ _ (h.putIn i (h.unchangeIn i hz) hb) _ hv,clock,h.speed_turn _ _ hv]
  · intro i z hz b hb v hv p q
    have c := he.cubic i _ (h.putIn i (h.unchangeIn i hz) hb) _ hv
      (h.price_put i (h.price_unchange i p) q)
    simp only [errorIn]
    zprice [c,h.speed_exact i (unchange s i z).1]
end Tuned

/-! ## The new pilot -/

def assemble (s : Tour) (A : s.index → K × K → K) (M N : s.index → K) : s.Pilot where
  W i z := (pl s i).c * z.1 ^ 2 + A i (s.scale • z) / s.scale^2
  A i := (M i/2,N i)

theorem scale_exact : ExactPrice s.unit s.scale := .mon _

theorem assemble_identity (A M N) (i : s.index) (t I : K) :
    s.scale^2 * (assemble s A M N).W i (t/s.scale,I/s.scale) =
      (pl s i).c * t^2 + A i (t,I) := by
  have n := (scale_exact (s:=s)).ne_zero
  simp [assemble,mul_div_cancel₀ _ n]
  field_simp

theorem Tuned.valid (h : Tuned s) {C A M N}
    (hs : Signed (oscillator s) C A) (hq : Quadratic (oscillator s) A M N) :
    (assemble s A M N).Valid := by
  let w := radius (oscillator s)
  have ws : w < s.unit + s.gy (-0.12) := by
    unfold w; zprice [h.big_unit,h.pos,w_fee s]
  have se := scale_exact (s:=s)
  let U : Tiles (fun _ : s.index => Unit) (K × K) := fun _ _ => s.square
  have g : Good U (assemble s A M N).W := by
    refine ((Good.val h.Lc).mul (Good.id.fst.pow _)).add
      ((hs.good.bind ((Good.const s.scale).smul Good.id) ?_).div_const _)
    intro _ _ z hz
    have hp : High (s.gy (-0.12)) z := by simpa using mem_disc.mp hz
    exact mem_disc.mpr (by simpa using (se.price.smul hp.price).high ws)
  constructor
  · change Lifts (fun i => (M i / 2,N i))
    simp only [div_eq_mul_inv]; exact (hq.lifts_d.mul (.const _)).pair hq.lifts_h
  · intro i
    change Price _ (M i / 2)
    zprice [hq.price_d i,w_fee s,h.pos]
  · exact fun i => (hq.price_h i).mono (by zprice [w_fee s,h.pos])
  · exact g.lifts.mono (fun _ hz => ⟨(),hz.2⟩)
  · exact fun i => g.hol i ()
  · intro i z r hz hr
    obtain ⟨v,hv,p⟩ : High (s.gy (-0.12)) z := by simpa using mem_disc.mp hz
    replace p : Price (max r v) z := by rcases max_choice r v with k|k <;> rwa [k]
    have lev : w < s.unit + max r v :=
      ws.trans (add_lt_add_right (hv.trans_le (le_max_right ..)) _)
    let D := (assemble s A M N).W i z - (assemble s A M N).quadratic i z
    have b := hq.tail i _ _ lev (se.price.smul p)
    have e : A i (s.scale • z) -
        (M i * (s.scale • z).1 * (s.scale • z).2 + N i * (s.scale • z).2^2) =
        s.scale^2 * D := by
      have n := se.ne_zero
      simp [D, assemble, Tour.Pilot.quadratic, pl]
      field_simp; ring
    rw [e] at b
    change Price _ D
    zprice [b,se,h.big_unit,h.pos,w_fee s]

/-! ## Transporting the oscillator solution -/

def shiftPhase (s : Tour) (T : reduced s) : reduced s :=
  fun i y => phase0 s i y + T i (changeLoc s i y)

section
variable [PlaneTheory] [ArcTheory]

namespace Tuned

variable (h : Tuned s)
include h

theorem derivative {T} (ht : Good (tile s) T) (i) {y} (hy : inTile s y) (δ ε ζ : K) :
    let z := changeLoc s i y
    let x := χ s i y
    let m := mom s i y
    let p := pl s i
    let σ := speed s i y.1
    difZ (shiftPhase s T i) y (δ,0,ε,ζ) =
      (δ * (σ * (p.c * y.2.1^2 + p.Φ * area (x,y.2.2.2)) - quadratic s i (withR y m)) +
        ε * m + ζ * x) +
      (δ*σ * difZ (T i) z (vec (oscillator s) i z) +
        ((ε-δ*m)/p.ρ y.1) * difZ (T i) z dx +
        (ζ + δ*σ*p.Φ*x) * difZ (T i) z dr) := by
  intro z x m p σ
  have k := (HasDifZ.id (x:=y) (v:=(δ,0,ε,ζ))).snd
  let v := (δ*σ) • vec (oscillator s) i z + ((ε-δ*m)/p.ρ y.1) • dx + (ζ + δ*σ*p.Φ*x) • dr
  have e : v = (δ*σ,0,(ε-δ*m)/p.ρ y.1 + δ*σ*p.Φ*y.2.2.2,ζ) := by
    ext <;> simp [v,z,changeLoc,p,x,vec,dx,dr,pl] <;> ring
  have j : HasDifZ (changeLoc s i) y (δ,0,ε,ζ) v :=
    e.symm ▸ (h.θ_dif i y δ ε ζ).pair
      (k.fst.pair ((h.χ_dif i y δ ε ζ).pair k.snd.snd))
  have a := at_in ht i (h.changeIn i hy)
  have b := (h.phase_dif i y δ ε ζ).add (j.comp a)
  dsimp only [v] at b
  rw [a.difZ_dir_add,a.difZ_dir_add,a.difZ_dir_smul,a.difZ_dir_smul,a.difZ_dir_smul] at b
  exact b.difZ

theorem shifted {H T C}
    (ans : Answer (oscillator s) (errorIn s H) T C) (i) {y} (hy : inTile s y) :
    let F := shiftPhase s T i
    let z := changeLoc s i y
    let σ := speed s i y.1
    let p := pl s i
    let b := difZ (T i) z dr
    difZ F y dr = χ s i y + b ∧
      difZ F y da + H i (withR y (difZ F y dx)) =
      σ * (p.c*y.2.1^2 + p.Φ*area (χ s i y + b,y.2.2.2) + C i (bump z b)) := by
  intro F z σ p b
  have D := h.derivative ans.T_good i hy
  constructor
  · simpa using! D 0 0 1
  let u := difZ (T i) z dx
  have put_eq : withR y (difZ F y dx) = put s i y u := by
    unfold put
    congr 1
    rw [div_eq_mul_inv,mul_comm u]
    simpa using! D 0 1 0
  have e : errorIn s H i (z,u) =
      (H i (put s i y u) - quadratic s i (put s i y u)) / σ := by
    simp [z,errorIn,h.unchanged,error,σ]
  have eq := ans.eqn i z (h.changeIn i hy)
  rw [e] at eq
  have m : quadratic s i (put s i y u) = quadratic s i (withR y (mom s i y)) +
      mom s i y * u / p.ρ y.1 + u^2/2 * (σ*p.Φ) := by
    simp only [p,σ,h.speed_mul,quadratic,put,withR]
    ring
  rw [put_eq,←eq]
  -- cancel the factor on the fraction
  rw [mul_add σ, mul_add σ (_+_),mul_div_cancel₀ _ (h.speed_exact i y.1).ne_zero,m]
  have dd := D 1 0 0
  change difZ F y da = _ at dd
  rw [dd]
  simp only [area,σ,p,u,b,z,oscillator,pl]
  ring

variable [TransferTheory] [FilterTheory]

theorem score {H T C A M N}
    (ans : Answer (oscillator s) (errorIn s H) T C)
    (sg : Signed (oscillator s) C A)
    (q : Quadratic (oscillator s) A M N) :
    Score s H (shiftPhase s T) (assemble s A M N) := by
  have k i y (hy : inTile s y) v (hv : d s ≤ v) (p : Price v y.2) :
      Price (3*v-52*fee s) (T i (changeLoc s i y)) :=
    ans.T_cost i _ (h.changeIn i hy) _ hv (h.price_changeLoc i p)
  constructor
  · exact h.valid sg q
  · refine h.good_phase0.add (ans.T_good.comp h.good_change (fun i a => ⟨(pl s i).θ a,?_⟩))
    intro y hy
    obtain ⟨m,t⟩ := mem_tile.mp hy
    exact mem_tile.mpr ⟨mem_disc.mp ((h.discθ i _ _ _).mpr (mem_disc.mpr m)),h.changeIn i t⟩
  · intro i y hy v hv
    rw [shiftPhase,h.phase_turn _ _ hv,h.change_turn _ _ hv,
      ans.periodic _ _ (h.changeIn i hy) _ hv]
    rfl
  · intro i y hy v hv p
    exact (h.price_phase0 i p).add ((k i y hy v hv p).mono (by zprice [hv,h.pos]))
  · intro i y hy v hv p
    simp only [Pi.sub_apply,shiftPhase,add_sub_cancel_left]
    exact k i y hy v hv p
  · intro i y hy
    have le : d s ≤ s.gy 0.01 := by zprice [h.pos]
    obtain ⟨r,g⟩ := h.shifted ans i (hy.mono le)
    let z := changeLoc s i y
    let b := difZ (T i) z dr
    let w := bump z b
    have k : High (s.gy 0.01) w.2 := by
      obtain ⟨v,hv,p⟩ := hy
      have pz := h.price_changeLoc i p
      have vb : width (oscillator s) < v := le.trans_lt hv
      have cb := ans.T_cost.dif ans.T_good i (pz.high vb) vb.le pz dr_price
      exact ⟨_,hv,bump_price pz (cb.mono (by zprice [vb,h.pos,w_fee s]))⟩
    have ow : High (radius (oscillator s)) (orbit w) := by
      unfold orbit area
      zprice [k.fst,k.snd.fst,k.snd.snd,h.pos,w_fee s]
    dsimp only
    rw [g, r, assemble_identity,sg.read i w (k.mono le) ow]
    change _ * (_ + A i (y.2.1,area (χ s i y+b,y.2.2.2))) = _
    congr 1
    dsimp only [b,z]
    abel

theorem solve [IntegrationTheory] [GenericTheory] [ElemTheory] [FourierTheory]
    {H} (he : Perturbed s H) : ∃ F p, Score s H F p := by
  obtain ⟨_,_,ans⟩ := Osc.solve h.ready (h.mist he)
  obtain ⟨_,sg⟩ := ans.signed h.ready
  obtain ⟨_,_,q⟩ := sg.quadratic ans.C_cost h.ready
  exact ⟨_,_,h.score ans sg q⟩

end Tuned
end

end

/-!
# Hamilton: Reduction of the null Hamiltonian

In moving coordinates, with second momentum normalized to one,
solve the quadratic null equation for the final momentum. The
negative of this solution is the Hamiltonian we apply the phase
construction to. We verify its quadratic part and the error estimates.
We keep track of a factor identifying the *functions* (off shell).

-/

open ZoomCalc

open T.Glide

variable [Zoom]

open Osc
open scoped Matrix

namespace Good

variable {I X R S m n : Type} {α : I → Type} [Reps I R] [Reps X S] [Arcs X]
variable {U : Tiles α X} {F : I → X → Matrix m n K}

theorem entry (h : Good U F) (j k) :
    Good U (fun i x => F i x j k) :=
  ⟨h.lifts.entry j k, fun _ _ => (h.hol _ _).entryZ j k⟩

theorem transpose (h : Good U F) : Good U (fun i x => (F i x)ᵀ) :=
  ⟨.matrix (fun j k => h.lifts.entry k j), fun _ _ => (h.hol _ _).transposeZ⟩

theorem vec4 {f g h j : I → X → K} (hf : Good U f) (hg : Good U g)
    (hh : Good U h) (hj : Good U j) :
    Good U (fun i x => ![f i x,g i x,h i x,j i x]) :=
  .pi (Plane.byFour hf hg hh hj)

variable [Fintype n] {v w : I → X → n → K}

theorem dot (hv : Good U v) (hw : Good U w) :
    Good U (fun i x => v i x ⬝ᵥ w i x) :=
  ⟨.sum (fun j _ => (hv.lifts.apply j).mul (hw.lifts.apply j)),
    fun _ _ => (hv.hol _ _).dotZ (hw.hol _ _)⟩

theorem mulVec (h : Good U F) (hv : Good U v) :
    Good U (fun i x => F i x *ᵥ v i x) :=
  ⟨h.lifts.mulVec hv.lifts, fun _ _ => (h.hol _ _).mulVecZ (hv.hol _ _)⟩

theorem minv [ArcTheory] [DecidableEq n] {G : I → X → Matrix n n K}
    (h : Good U G) (det : ∀ i a, ∃ p, ∀ x ∈ U i a, ExactPrice p (G i x).det) :
    Good U (fun i x => (G i x)⁻¹) where
  hol i a := let ⟨_,k⟩ := det i a; (h.hol i a).matrix_invZ k
  lifts := ⟨fun x => (h.lifts.model x)⁻¹, fun _ hz _ hx =>
    (h.lifts.models hz hx).inv_mat
      (let ⟨_,hz⟩ := hz; let ⟨_,k⟩ := det _ _; (k _ hz).ne_zero)⟩

end Good

def ray (x a : K) : X4 := ![0,0,x,a]
def beam (y : Loc) := ray y.2.2.1 y.1
def cov (y : Loc) (l : K) : X4 := ![y.2.1,1,y.2.2.2,l]

variable [Request] [Design] [Forecast] (s : Tour)

def movingMetric (i) := s.b.gMoving (s.p i)
def co (i) (y : Loc) := (movingMetric s i (beam y))⁻¹
def velocity (i) (y : Loc) := co s i y *ᵥ cov y 0
def energy : reduced s := fun i y => cov y 0 ⬝ᵥ velocity s i y
def discroot : reduced s :=
  fun i y => velocity s i y 3 ^ 2 - co s i y 3 3 * energy s i y
def den : reduced s := fun i y => velocity s i y 3 + K.sqrt (discroot s i y)
def ham : reduced s := fun i y => energy s i y / den s i y
def factor (i) (y : Loc) (l : K) := (den s i y + co s i y 3 3 * l) / 2

namespace Tuned

variable {s} (h : Tuned s)
include h

theorem small_near {x} (hx : High s.geo x) : |x| < s.b.near := by
  have n := h.scene.regular.near
  rw [← abs_of_pos n.pos]
  exact hx.abs_lt (by zprice [n.inv,n.pos.ne'])

theorem p_near (i) : s.b.Near (s.p i) :=
  h.scene.regular.quiet_near (h.quiet i)

theorem gdom (i) {q : X4} (hq : High s.geo (q 2)) : (s.p i,q) ∈ s.b.gdom :=
  ⟨h.p_near i,h.small_near hq⟩

theorem beam_mem (i) {y} (hy : inTile s y) : (s.p i,beam y) ∈ s.b.gdom :=
  h.gdom _ (hy.snd.fst.mono h.geo_le)

theorem mild (i) {y} (hy : inTile s y) : s.b.Mild (s.p i) (beam y) :=
  h.scene.flown.mild (h.beam_mem i hy)

theorem price_co (i) {y} (hy : inTile s y) : Price 0 (co s i y) :=
  fun j k => ((h.mild i hy).inverse j k).price

theorem price_metric (i) {q : X4} (hq : High s.geo (q 2)) :
    Price 0 (movingMetric s i q) :=
  fun j k => ((h.scene.flown.mild (h.gdom i hq)).two j k).val.price

theorem det_metric (i) {q : X4} (hq : High s.geo (q 2)) :
    ExactPrice 0 (movingMetric s i q).det := by
  have m := h.scene.flown.mild (h.gdom i hq)
  have a := (h.price_metric i hq).detZ
  have b := (show Price 0 (movingMetric s i q)⁻¹ from fun j k => (m.inverse j k).price).detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at b
  zprice [a,b,(show (movingMetric s i q).det ≠ 0 from m.det.ne)]

theorem metric_hol (i) {q : X4} (hq : High s.geo (q 2)) :
    Hol (movingMetric s i) (disc s.geo q) :=
  (h.scene.flown.metric.hol _ (h.gdom i hq)).comp (f := fun z : X4 => (s.p i,z))
    ((Hol.const (s.p i)).pair .id)
    (fun _ hz => mem_disc.mpr (High.pair (by simp) (mem_disc.mp hz)))

theorem beam_good : Good (tile s) (fun i y => movingMetric s i (beam y)) := by
  have b : Good (tile s) (fun _ y => beam y) :=
    (Good.const 0).vec4 (.const 0) Good.id.snd.snd.fst Good.id.fst
  constructor
  · exact h.scene.flown.metric.lifts.comp
      (f := fun z : s.index × Loc => (s.p z.1,beam z.2)) ((Good.val h.lifts).pair b).lifts
      (fun _ ⟨_,hy⟩ => h.beam_mem _ (mem_tile.mp hy).2)
  · intro i a
    refine (h.metric_hol i (q := ray 0 a) High.zero).comp (f := beam) (b.hol i a) ?_
    intro y hy
    obtain ⟨k,l⟩ := mem_tile.mp hy
    apply disc_anti h.geo_le
    rw [mem_disc]
    simp only [beam, ray, high_pi_iff, Pi.sub_apply]
    exact Plane.byFour (by simp) (by simp) (by simpa using l.snd.fst) k

variable [ArcTheory]

theorem co_good : Good (tile s) (co s) :=
  h.beam_good.minv (fun i _ => ⟨0,fun _ hy =>
    h.det_metric i ((mem_tile.mp hy).2.snd.fst.mono h.geo_le)⟩)

theorem velocity_good : Good (tile s) (velocity s) :=
  h.co_good.mulVec (Good.id.snd.fst.vec4 (.const 1) Good.id.snd.snd.snd (.const 0))

theorem energy_good : Good (tile s) (energy s) :=
  (Good.id.snd.fst.vec4 (.const 1) Good.id.snd.snd.snd (.const 0)).dot h.velocity_good

/-! ## Metric expansion in the normal variable -/

theorem taylor (i j k) {r} (hr : d s ≤ r) (a) {x} (hx : Price r x) :
    let f q := movingMetric s i q j k
    let y := ray 0 a
    let u : X4 := Pi.single 2 1
    let v := difZ f y u
    let w := difZ (fun q => difZ f q u) y u
    let b := f (ray x a) - f y
    Price r b ∧ Price (2*r) (b - x*v) ∧
      Price (3*r-fee s) (b - x*v - 2⁻¹*(x^2*w)) := by
  intro f y u v w b
  have hy : High s.geo (y 2) := High.zero
  have m := (h.scene.flown.mild (h.gdom i hy)).two j k
  have cv : Price 0 v := (m.first 2).price
  have cw : Price 0 w := (m.second 2 2).price
  have hf : Hol f (disc s.geo y) := (h.metric_hol i hy).entryZ ..
  have hf0 (q) (hq : q ∈ disc s.geo y) : Price 0 (f q) :=
    (h.price_metric i (q:=q)
      (by simpa using ((mem_disc.mp hq).apply 2).add hy)).entry j k
  have move : ray x a - y = x • u := by
    apply funext; apply Plane.byFour <;> simp [y,u,ray]
  have hp : Price r (ray x a - y) := by
    rw [move]
    have pu : Price 0 u := by
      intro k; simp only [u,Pi.single_apply]; split
      · exact .one
      · exact .zero
    simpa using hx.smul pu
  have ha := hf.atZ (.disc ..)
  have d2 := ha.iterZ_dir_const_smul x (fun _ : Fin 2 => u)
  simp only [iterZ_succ,iterZ_zero] at d2
  have b3 := hf.price_sub_difZ2_disc hf0
    (mem_disc.mpr (hp.high (by zprice [hr,h.tiny,h.geo_pos]))) hp
  rw [move,d2,ha.difZ_dir_smul] at b3
  have c3 : Price (3*r-fee s) (b - x*v - 2⁻¹*(x^2*w)) :=
    b3.mono (by zprice [h.tiny,h.geo_pos])
  have c2 : Price (2*r) (b - x*v) := by zprice [c3,cw,hx,hr,h.pos]
  exact ⟨by zprice [c2,hx,cv,hr,h.pos],c2,c3⟩

theorem expansion (i) {r} (hr : d s ≤ r) {y : Loc} (hy : Price r y.2) :
    let g := movingMetric s i (beam y)
    let p := pl s i
    let a := y.1
    let x := y.2.2.1
    Price r (g 0 0 - p.A a ^ 2) ∧
    Price r (g 0 3) ∧ Price r (g 1 3 - 1) ∧
    Price (2*r) (g 0 3 - x * p.B a) ∧ Price (2*r) (g 3 3) ∧
    Price (3*r-fee s) (g 3 3 - x^2*p.C a) := by
  intro g p a x
  have ax := h.scene.flown.axis (y:=ray 0 a) (h.p_near i) rfl
  have t j k := h.taylor i j k hr a hy.snd.fst
  dsimp only [movingMetric] at t
  have yy := (t 0 0).1; rw [ax.yy] at yy
  have us := (t 1 3).1; rw [ax.us] at us
  have ys := t 0 3
  rw [ax.ys,sub_zero,ax.dn_ys] at ys
  have ss := t 3 3
  rw [ax.ss,sub_zero,ax.dn_ss,mul_zero,sub_zero,ax.d2_ss] at ss
  refine ⟨yy,ys.1,us,ys.2.1,ss.2.1,?_⟩
  rw [show x^2*p.C a = 2⁻¹*(x^2*(2*p.C a)) by ring]
  exact ss.2.2

/-! ## Energy at vanishing final momentum -/

theorem velocity_close (i) {r} (hr : d s ≤ r) {y} (hy : inTile s y)
    (py : Price r y.2) :
    Price r (velocity s i y - Pi.single 3 1) := by
  let g := movingMetric s i (beam y)
  let v : X4 := Pi.single 3 1
  change Price _ (g⁻¹ *ᵥ cov y 0 - v)
  have inv : g⁻¹ * g = 1 := g.nonsing_inv_mul (h.mild i hy).det.ne.isUnit
  rw [show _ - v = g⁻¹ *ᵥ (cov y 0 - g *ᵥ v) by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]]
  rw [← zero_add r]
  refine (h.price_co i hy).mulVec ?_
  obtain ⟨_,p,q,_,t,_⟩ := h.expansion i hr py
  have row : g 2 3 = 0 := by
    rw [show g 2 = _ from h.scene.flown.row (h.beam_mem i hy)]
    simp
  rw [Matrix.mulVec_single_one]
  apply Plane.byFour
  · exact py.fst.sub p
  · exact q.sub_symm
  · change Price _ (_ - g 2 3)
    rw [row,sub_zero]; exact py.snd.snd
  · exact Price.zero.sub (t.mono (by zprice [hr,h.pos]))

end Tuned

omit [Request] [Design] [Forecast] in
theorem row_estimate {r e : ℝ} (he : 0 < e) (hr : e < r)
    {t m Y U w a b c g h j k l : K}
    (eq0 : g*Y + h*U + j*w = t)
    (eq3 : j*Y + k*U + l*w = 0)
    (pt : Price r t) (pm : Price r m)
    (pY : Price r Y) (pU : Price r U) (pw : Price r (w-1))
    (pa : ExactPrice 0 a) (pb : Price r b)
    (pg : Price r (g-a)) (ph : Price 0 h)
    (pj : Price (2*r) (j-b)) (pk : Price r (k-1)) (pl : Price (2*r) l)
    (p3 : Price (3*r-e) (l-c)) :
    Price (2*r) (t*Y+U+m^2) ∧
    Price (3*r-e) (t*Y+U+m^2 - (m^2+(t-b)^2/a-c)) := by
  have jc : Price r j := by zprice [pj,pb,hr,he]
  have wc : Price 0 w := by zprice [pw,hr,he]
  have Uc : Price (2*r) U := by
    rw [show U = -(j*Y + (k-1)*U + l*w) by linear_combination eq3]
    zprice [jc,pY,pk,pU,pl,wc]
  constructor
  · zprice [pt,pY,Uc,pm]
  have z : Price (3*r-e) (b*Y+U+c) := by
    rw [show b*Y+U+c = -((j-b)*Y+(k-1)*U+(l-c)+l*(w-1)) by linear_combination eq3]
    zprice [pj,pY,pk,Uc,p3,pl,pw,he]
  have y : Price (2*r) (a*Y-(t-b)) := by
    rw [show a*Y-(t-b) = -((g-a)*Y+h*U+(j-b)+j*(w-1)) by linear_combination eq0]
    zprice [pg,pY,ph,Uc,pj,jc,pw]
  have n := pa.ne_zero
  rw [show t*Y+U+m^2-_ = (t-b)/a*(a*Y-(t-b)) + (b*Y+U+c) from
    show t*Y+U+m^2 - (m^2+(t-b)^2/a-c) = _ by field_simp; ring]
  zprice [pt,pb,pa,y,z,he]

theorem twice_quad (i) (y : Loc) :
    let p := pl s i
    let x := y.2.2.1
    2 * quadratic s i y =
      y.2.2.2^2 + (y.2.1 - x * p.B y.1)^2 / p.A y.1 ^ 2 - x^2 * p.C y.1 := by
  rcases y with ⟨_,_,_,_⟩
  simp only [quadratic, Plane.k, Plane.f]
  ring

namespace Tuned

variable {s} [ArcTheory] [PlaneTheory] (h : Tuned s)
include h

theorem energy_price (i) {r} (hr : d s ≤ r) {y} (hy : inTile s y) (py : Price r y.2) :
    Price (2*r) (energy s i y) ∧ Price (3*r-fee s) (energy s i y - 2*quadratic s i y) := by
  let g := movingMetric s i (beam y)
  let v := velocity s i y
  have row : g 2 = Pi.single 2 1 := h.scene.flown.row (h.beam_mem i hy)
  have symm : g.IsSymm := h.scene.flown.symm (h.beam_mem i hy)
  have inv : g*g⁻¹ = 1 := g.mul_nonsing_inv (h.mild i hy).det.ne.isUnit
  have eq : g *ᵥ v = cov y 0 := by
    change g *ᵥ g⁻¹ *ᵥ _ = _
    rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  have eq0 := congrFun eq 0
  have eq3 := congrFun eq 3
  have eq2 := congrFun eq 2
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four] at eq0 eq2 eq3
  rw [symm.apply 2 0,row] at eq0
  rw [symm.apply 2 3,symm.apply 0 3,symm.apply 1 3,row] at eq3
  simp [row,cov] at eq0 eq2 eq3
  have E : energy s i y = y.2.1*v 0 + v 1 + y.2.2.2^2 := by
    change cov y 0 ⬝ᵥ v = _
    simp [dotProduct,Fin.sum_univ_four,cov,eq2,sq]
  rw [E,twice_quad]
  have pv : Price r (v - Pi.single 3 1) := h.velocity_close i hr hy py
  have b := h.bounds i
  obtain ⟨pg,_,pk,pj,pl,p3⟩ := h.expansion i hr py
  exact row_estimate h.fee_pos (by zprice [hr,h.pos]) eq0 eq3 py.fst py.snd.snd
    (by simpa using pv.apply 0) (by simpa using pv.apply 1) (by simpa using pv.apply 3)
    (by zprice [((h.bounds i).A_unit y.1).exactPrice])
    (by zprice [py.snd.fst,(b.B.value y.1).price])
    pg ((h.mild i hy).two 0 1).val.price pj pk pl p3

theorem rad_close (i) {r} (hr : d s ≤ r) {y} (hy : inTile s y) (py : Price r y.2) :
    Price r (velocity s i y 3 - 1) ∧ Price r (discroot s i y - 1) := by
  have p := (h.velocity_close i hr hy py).apply 3
  simp only [Pi.sub_apply,Pi.single_eq_same] at p
  refine ⟨p,?_⟩
  rw [discroot, sub_right_comm, ← one_pow 2 (M:=K), sq_sub_sq]
  zprice [p,(h.price_co i hy).entry 3 3,(h.energy_price i hr hy py).1,hr,h.pos]

theorem rad_ok (i) {y} (hy : inTile s y) :
    0 < discroot s i y ∧ ExactPrice 0 (discroot s i y) := by
  have p := (h.rad_close i le_rfl hy hy.price).2
  zprice +sign [p,h.pos]

theorem den_close (i) {r} (hr : d s ≤ r) {y} (hy : inTile s y) (py : Price r y.2) :
    Price r (den s i y - 2) := by
  obtain ⟨v,w⟩ := h.rad_close i hr hy py
  rw [← K.sq_sqrt (h.rad_ok i hy).1.le, ← one_pow 2 (M:=K),sq_sub_sq] at w
  rw [den,← one_add_one_eq_two,add_sub_add_comm]
  zprice +sign [v,w,K.sqrt_nonneg (discroot s i y)]

theorem den_exact (i) {y} (hy : inTile s y) : ExactPrice 0 (den s i y) := by
  zprice [h.den_close i le_rfl hy hy.price,h.pos]

theorem factor_exact (i) {y} (hy : inTile s y) {l} (hl : High 0 l) :
    ExactPrice 0 (factor s i y l) := by
  unfold factor
  zprice [h.den_exact i hy,(h.price_co i hy).entry 3 3,hl]

theorem ham_price (i) {r} (hr : d s ≤ r) {y} (hy : inTile s y) (py : Price r y.2) :
    Price (2*r) (ham s i y) := by
  unfold ham; zprice [(h.energy_price i hr hy py).1,h.den_exact i hy]

theorem ham_error (i) {r} (hr : d s ≤ r) {y} (hy : inTile s y) (py : Price r y.2) :
    Price (3*r-fee s) (ham s i y - quadratic s i y) := by
  rw [show ham s i y - quadratic s i y =
    ((energy s i y - 2*quadratic s i y) - ham s i y * (den s i y - 2))/2 from by
      have n := (h.den_exact i hy).ne_zero
      unfold ham; field_simp; ring]
  zprice [(h.energy_price i hr hy py).2,h.ham_price i hr hy py,h.den_close i hr hy py,h.pos]

theorem factored (i) {y} (hy : inTile s y) (l) :
    cov y l ⬝ᵥ (co s i y *ᵥ cov y l) / 2 =
      (l + ham s i y) * factor s i y l := by
  let g := co s i y
  have symm : g.IsSymm := (h.scene.flown.symm (h.beam_mem i hy)).inv
  have cross (p q) : p ⬝ᵥ (g *ᵥ q) = q ⬝ᵥ (g *ᵥ p) := by
    rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, symm.eq]
  have e : cov y l = cov y 0 + Pi.single 3 l := by
    funext j; revert j; apply Plane.byFour <;> simp [cov]
  rw [e, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
  rw [cross (cov y 0) (Pi.single 3 l)]
  simp only [single_dotProduct, Matrix.mulVec_single]
  change (energy s i y + l*velocity s i y 3 +
    (l*velocity s i y 3 + l*(co s i y 3 3 * l))) / 2 = _
  rw [ham, factor]
  have n := (h.den_exact i hy).ne_zero
  have k := K.sq_sqrt (h.rad_ok i hy).1.le
  field_simp
  unfold den
  unfold discroot at k ⊢
  linear_combination -l * k

theorem den_good [ElemTheory] : Good (tile s) (den s) := by
  have v := h.velocity_good.apply 3
  have g : Good (tile s) (discroot s) :=
    (v.pow 2).sub ((h.co_good.entry 3 3).mul h.energy_good)
  refine v.add (f' := fun i y => K.sqrt (discroot s i y)) ⟨g.lifts.sqrt,?_⟩
  intro i a c hc hm
  have k t (ht : t ∈ delta) := (h.rad_ok i (mem_tile.mp (hm ht)).2).2
  exact (g.hol i a hc hm).sqrt (k _ (mem_delta.mpr .zero)).low (fun _ ht =>
    (k _ ht).price.sub (k _ (mem_delta.mpr .zero)).price)

theorem ham_good [ElemTheory] : Good (tile s) (ham s) :=
  h.energy_good.div h.den_good (fun i _ => ⟨0,fun _ hy => h.den_exact i (mem_tile.mp hy).2⟩)

omit [PlaneTheory] [ArcTheory] in
theorem co_turn (i) {y} (hy : inTile s y) {v} (hv : Turn v) :
    co s i (clock y v) = co s i y := by
  have e : beam (clock y v) = beam y + Pi.single 3 v := by
    apply funext; apply Plane.byFour <;> simp [beam,ray,clock]
  rw [co,e,movingMetric,h.scene.flown.periodic (h.beam_mem i hy) hv]
  rfl

omit [PlaneTheory] [ArcTheory] in
theorem factor_turn (i) {y} (hy : inTile s y) {v} (hv : Turn v) (l) :
    factor s i (clock y v) l = factor s i y l := by
  simp only [factor,den,discroot,energy,velocity,h.co_turn _ hy hv]
  rfl

theorem quadratic_good : Good (tile s) (quadratic s) := by
  have v := Good.id (U := tile s)
  have t := v.snd.fst
  have x := v.snd.snd.fst
  have diff := t.sub (x.mul (h.base h.good_B))
  have a := (diff.pow 2).div ((h.base h.good_A).pow 2)
    (fun i _ => ⟨0,fun y _ => by zprice [((h.bounds i).A_unit y.1).exactPrice]⟩)
  refine ((((v.snd.snd.snd.pow 2).add a).sub
    ((x.pow 2).mul (h.base h.good_C))).div_const 2).congr ?_
  intro i _ y _
  dsimp only
  rw [← twice_quad s i y, mul_div_cancel_left₀ _ two_ne_zero]

theorem perturbed [ElemTheory] : Perturbed s (ham s) where
  good := h.ham_good.sub h.quadratic_good
  cubic i _ hy _ hr := h.ham_error i hr hy
  periodic := by
    intro i y hy v hv
    have q : quadratic s i (clock y v) = quadratic s i y := by
      refine mul_left_cancel₀ two_ne_zero ?_
      rw [twice_quad,twice_quad]
      simp only [clock]
      rw [turn_shift (h.plane i).A_reg.wraps _ hv,turn_shift (h.plane i).B_reg.wraps _ hv,
        turn_shift (h.plane i).C_reg.wraps _ hv]
    simp only [error,Pi.sub_apply,q,ham,den,discroot,energy,velocity,h.co_turn _ hy hv]
    rfl

end Tuned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens
