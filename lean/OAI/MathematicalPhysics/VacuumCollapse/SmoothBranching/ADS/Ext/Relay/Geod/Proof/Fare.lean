module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRGeometryGeodProofAction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Joint shooting estimates: the broad fees

Internal proof file. This bundles up analytic-width statements on
discs, for shots and patches through the strip. Interface for other
proofs: e.g. `fireLaws`, `pointClose`, `lawsAim`.

* For a point with fee h at the center (readiness hypotheses),
  launch computations on labels and restricted covectors only
  require modest multiples of h. `Step` helps compose the fees,
  including when working relative to a center with unbounded coordinates.
* Thus the travel API (including joint estimates) applies directly
  to `Guide.fire`. We get shot laws through a disc of width `castFee h`.
* Further composing with patch launching formulas gives the uniform
  width `fee h`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open Ultra Set Filter ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

attribute [local irreducible] HasDifZ HolAt High Low

variable [Zoom]

/-- Analytic and sends displacements of order > p + slack to order > slack. -/
structure Step {X Y : Type} [Sub X] [Prices X] [Arcs X] [Sub Y] [Prices Y] [Arcs Y]
    (p : ℝ) (x : X) (f : X → Y) : Prop where
  nonneg : 0 ≤ p
  hol : Hol f (disc p x)
  maps {r} : 0 ≤ r → MapsTo f (disc (p+r) x) (disc r (f x))

namespace Step
variable {X Y A : Type} {p q r : ℝ}

section
variable [Sub X] [Prices X] [Arcs X] [Sub Y] [Prices Y] [Arcs Y]
  {x : X} {f : X → Y}

theorem id : Step 0 x (fun z => z) :=
  ⟨le_rfl, .id, fun {_} _ _ h => by rwa [zero_add] at h⟩

theorem mono (hf : Step p x f) (h : p ≤ q) : Step q x f :=
  ⟨hf.nonneg.trans h, hf.hol.mono (disc_anti h),
    fun {_} hr _ he => hf.maps hr (disc_anti (by rarith [h]) he)⟩

theorem send (hf : Step p x f) (hr : 0 ≤ r) (hq : p+r ≤ q)
    {y} (hy : y ∈ disc q x) : f y ∈ disc r (f x) :=
  hf.maps hr (disc_anti hq hy)

variable [Prices A] [Arcs A]

theorem into {g : Y → A} (hf : Step p x f) (hg : FairZ q (f x) g) :
    FairZ (p+q) x (fun y => g (f y)) :=
  ⟨add_nonneg hf.nonneg hg.nonneg,
    hg.hol.comp (hf.mono (by rarith [hg.nonneg])).hol (hf.maps hg.nonneg),
    fun _ h => (hg.bound _ (hf.maps hg.nonneg h)).mono (by rarith [hf.nonneg])⟩

theorem use {g : Y → A} (hf : Step 0 x f) (hg : FairZ q (f x) g) :
    FairZ q x (fun y => g (f y)) :=
  (hf.into hg).mono (zero_add q).le

variable [Sub A]

theorem before {g : Y → A} (hf : Step 0 x f) (hg : Step p (f x) g) :
    Step p x (fun z => g (f z)) :=
  ⟨hg.nonneg, hg.hol.comp (hf.mono hg.nonneg).hol
    (fun _ => hf.send hg.nonneg (zero_add _).le),
    fun {_} hr _ hy => hg.maps hr
      (hf.send (add_nonneg hg.nonneg hr) (zero_add _).le hy)⟩

theorem pair {g : X → A} (hf : Step p x f) (hg : Step p x g) :
    Step p x (fun y => (f y,g y)) :=
  ⟨hf.nonneg, hf.hol.pair hg.hol,
   fun {_} hr _ he => mem_disc.mpr ((mem_disc.mp (hf.maps hr he)).pair
     (mem_disc.mp (hg.maps hr he)))⟩

theorem fst {f : X → Y × A} (hf : Step p x f) :
    Step p x (fun y => (f y).1) :=
  ⟨hf.nonneg, hf.hol.fst,
   fun {_} hr _ he => mem_disc.mpr (mem_disc.mp (hf.maps hr he)).fst⟩

theorem snd {f : X → Y × A} (hf : Step p x f) :
    Step p x (fun y => (f y).2) :=
  ⟨hf.nonneg, hf.hol.snd,
   fun {_} hr _ he => mem_disc.mpr (mem_disc.mp (hf.maps hr he)).snd⟩

end

variable [Prices X] [Arcs X] [Prices Y] [Arcs Y] [AddCommGroup Y]

section
variable [Sub X] {x : X}

theorem const [PriceGroup Y] (y : Y) : Step 0 x (fun _ => y) :=
  ⟨le_rfl, .const _, fun {_} _ _ _ => mem_disc_self⟩

theorem fair [PriceGroup Y] {f : X → Y} (hf : Step p x f) (hx : Price (-p) (f x)) :
    FairZ p x f :=
  ⟨hf.nonneg, hf.hol, fun y hy =>
    sub_add_cancel (f y) (f x) ▸
      ((mem_disc.mp (hf.send le_rfl (add_zero p).le hy)).price.mono
        (by rarith [hf.nonneg])).add hx⟩

theorem add [Module K Y] [Cart Y] {f g : X → Y} (hf : Step p x f) (hg : Step p x g) :
    Step p x (fun y => f y + g y) := by
  refine ⟨hf.nonneg, hf.hol.add hg.hol, fun {_} hr y hy => mem_disc.mpr ?_⟩
  rw [add_sub_add_comm]
  exact (mem_disc.mp (hf.maps hr hy)).add (mem_disc.mp (hg.maps hr hy))

end

variable [AddCommGroup X] [Module K X] [Cart X] [Module K Y] [Cart Y]
  [ArcTheory] {x : X} {f : X → Y}

theorem ofFair (hf : FairZ p x f) : Step (2*p) x f :=
  ⟨by rarith [hf.nonneg], (hf.mono (by rarith [hf.nonneg])).hol,
    fun {_} hr => hf.mapsTo (by rarith [hf.nonneg, hr])⟩

theorem ofRel (b : Y) (hf : FairZ p x (fun y => f y - b)) : Step (2*p) x f := by
  have h := (ofFair hf).add ((const b).mono (by rarith [hf.nonneg]))
  simpa only [sub_add_cancel] using h

end Step

/-- Partial derivative with relative prices. -/
theorem partialRel [ArcTheory] {A B Y : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    (f : A → B → Y) (b : Y) {p : ℝ} {x}
    (hf : FairZ p x (fun y : A × B => f y.1 y.2 - b))
    {v} (hv : Price 0 v) :
    FairZ (2*p) x (fun y => difZ (f y.1) y.2 v) := by
  refine (hf.dif (Price.zero.pair hv)).congr ?_
  intro y hy
  have a := ((HasDifZ.const y.1).pair (HasDifZ.id (x := y.2) (v := v))).comp
    ((hf.mono (by rarith [hf.nonneg])).hol.at_disc hy)
  have d := a.add (.const b)
  simp only [sub_add_cancel, add_zero] at d
  exact d.difZ.symm

theorem price_single {n : Type} [DecidableEq n] (i : n) :
    Price 0 (Pi.single i 1 : n → K) :=
  price_pi_iff.mpr fun j => by rw [Pi.single_apply]; split; exact .one; exact .zero

theorem fair_pack {A : Type} [Sub A] [Prices A] [Arcs A]
    {k : A → Launch K} {s : A → K} {p x} (hk : FairZ p x k) (hs : FairZ p x s) :
    FairZ p x (fun y => pack (k y) (s y)) := by
  refine FairZ.pi' fun i => ?_
  cases i using Fin.lastCases with
  | last => simp only [pack_last]; exact hs
  | cast i => simp only [pack_cast]; exact hk.apply i

/-! ## Socket bills -/

section
variable {A : Type} [Prices A] [Arcs A]

structure Purse [Sub A] (h : ℝ) (x : A) (d : A → Socket K) : Prop where
  det : FairZ (8*h) x (fun y => (d y).E.det)
  b : FairZ (60*h) x (fun y => (d y).b)
  delta : FairZ (120*h) x (fun y => (d y).delta)
  root : FairZ (600*h) x (fun y => (d y).root)

theorem purse [ArcTheory] [ElemTheory] [AddCommGroup A] [Module K A] [Cart A]
    {h : ℝ} {x : A} (d : A → Socket K) (m : (d x).Margin h)
    (reg : Low 0 (d x).g.det)
    (g : FairZ (3*h) x (fun y => (d y).g))
    (e : FairZ (2*h) x (fun y => (d y).E))
    (k : FairZ h x (fun y => (d y).k)) :
    Purse h x d := by
  have nn := k.nonneg
  have g' : FairZ (24*h) x (fun y => (d y).g⁻¹) :=
    (g.matrix_inv reg).mono (by norm_num; rarith)
  have e' : FairZ (17*h) x (fun y => (d y).E⁻¹ᵀ) :=
    (e.matrix_inv m.low_det).transpose.mono (by norm_num; rarith)
  have n : FairZ (17*h) x (fun y => (d y).n) :=
    (e'.mulVec (fair_pack .zero .one)).mono (add_zero _).le
  have p : FairZ (18*h) x (fun y => (d y).P) :=
    (e'.mulVec (fair_pack k (FairZ.zero.mono nn))).mono (by rarith)
  have a : FairZ (60*h) x (fun y => (d y).a) :=
    (n.dot (g'.mulVec n)).mono (by rarith [nn])
  have b : FairZ (60*h) x (fun y => (d y).b) :=
    (n.dot (g'.mulVec p)).neg.mono (by rarith [nn])
  have c : FairZ (60*h) x (fun y => (d y).c) :=
    (p.dot (g'.mulVec p)).mono (by rarith)
  have dl : FairZ (120*h) x (fun y => (d y).delta) :=
    ((b.pow 2).mono (by norm_num; rarith)).sub ((a.mul c).mono (by rarith))
  refine ⟨e.det.mono (by norm_num; rarith), b, dl, ?_⟩
  have denom : FairZ (241*h) x (fun y => (d y).b + (d y).delta.sqrt) :=
    (b.mono (by rarith [nn])).add ((dl.sqrt m.low_delta).mono (by rarith))
  have den_low : Low h ((d x).b + (d x).delta.sqrt) := by
    apply m.low_b.of_abs_le
    rw [abs_of_pos m.pos_b]
    exact (le_add_of_nonneg_right (K.sqrt_pos.mpr m.pos_delta).le).trans (le_abs_self _)
  simp only [Socket.root_def]
  exact (p.plus ((c.div denom den_low).smul n)).mono (by rarith [nn])

end

/-! ## Some price consequences of a tank -/

section
variable [GenericTheory]

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {x : A} {c : K} {p : ℝ}

theorem priceSize (h : size x ≤ c) (hc : Price p c) : Price p x := by
  apply Cart.price_size.mp
  apply hc.of_abs_le
  rw [abs_of_nonneg (Cart.size_nonneg x)]
  exact h.trans (le_abs_self _)

theorem highSize (h : High p x) (hc : Low p c) (hn : 0 ≤ c) : size x ≤ c := by
  have k := (Cart.high_size.mpr h).abs_lt hc
  rw [abs_of_nonneg hn, abs_of_nonneg (Cart.size_nonneg x)] at k
  exact k.le

end

structure Cheap (M : Mat4 K) : Prop where
  price : Price 0 M
  det : Low 0 M.det

variable {h B : ℝ} {w : Scale} {g : Background K} {z : Phase K} {s : K}

theorem cheap {x} {L} (b : Bounds w (K.real B) L g x) : Cheap (g x) := by
  refine ⟨priceSize b.val (.real _), ?_⟩
  have p := (priceSize b.inv (.real _)).detZ
  rw [mul_zero, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at p
  simpa only [inv_inv, neg_zero] using p.inv (inv_ne_zero b.det_ne)

variable (S : Safe h w g z s)
include S

theorem cheapTrack {t} (ht : t ∈ Icc (0 : K) 1) {x}
    (hx : x ∈ disc h (track g z s t).1) : Cheap (g x) := by
  obtain ⟨_,_,_,T,_,low⟩ := S.tank
  exact cheap (T.bounds ht (highSize (mem_disc.mp hx) low
    (mul_pos T.pos_r T.pos_x).le))

theorem fairTrack {t} (ht : t ∈ Icc (0 : K) 1) :
    FairZ h (track g z s t).1 g :=
  ⟨S.nonneg, S.hol t ht, fun _ hx => (cheapTrack S ht hx).price.mono
    (neg_nonpos.mpr S.nonneg)⟩

theorem jointConst :
    JointMetric h (fun _ : K => g) 0 (fun t => (track g z s t).1) := by
  constructor
  · exact fun _ ht => (Step.id (x := ((0:K),_))).snd.use (fairTrack S ht)
  · obtain ⟨_,_,_,T,_,low⟩ := S.tank
    obtain ⟨_,lift,_⟩ := T.breathes
    refine fun _ _ => lift.mono ?_
    rintro x ⟨t,ht,hx⟩
    exact ⟨x, ⟨t,ht,highSize (mem_disc.mp hx) low (mul_pos T.pos_r T.pos_x).le⟩, mem_disc_self⟩

end

/-! ## Joint Guide -/

section

def castFee (h : ℝ) := 10^6 * h

variable {h : ℝ} {a : Coord K} {w : Scale} {A : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {v : A} {d : A → Guide K}
  (R : (d v).Ready h w a) (J : Guide.Joint h d v a)

variable [ArcTheory]
include J

theorem frameJoint :
    FairZ (2*h) (v,a.1) (fun t => (d t.1).frame t.2) := by
  have nn := J.launch.nonneg
  refine FairZ.matrix (by rarith [nn]) ?_
  intro i j
  cases j using Fin.lastCases with
  | last =>
    simp only [Guide.frame, basis_last]
    exact (J.launch.snd.fst.apply i).mono (by rarith [nn])
  | cast j =>
    simp only [Guide.frame, basis_cast]
    exact (partialRel (fun t => (d t).q) ((d v).q a.1) J.launch.fst (price_single j)).apply i

include R
variable [GenericTheory] [ElemTheory]

theorem purseJoint :
    Purse h (v, ((d v).aim a).1)
      (fun t => (d t.1).socket t.2.1 t.2.2) := by
  have nn := J.launch.nonneg
  have id := Step.id (x := (v, ((d v).aim a).1))
  have lp := id.fst.pair id.snd.fst
  have q := Step.ofRel _ (lp.use J.launch.fst)
  have metric := J.metric.fair 0 (left_mem_Icc.mpr zero_le_one)
  have zero : (d v).Z (a.1,a.2*0) = (d v).q a.1 := by
    simp [Guide.Z, Guide.ride, Guide.run, Guide.start]
  rw [zero] at metric
  have cheap := cheapTrack R.safe (left_mem_Icc.mpr zero_le_one) mem_disc_self
  rw [track_zero] at cheap
  refine purse _ R.margin cheap.det ?_ (lp.use (frameJoint J)) ?_
  · exact (((id.fst.mono q.nonneg).pair q).into metric).mono (by rarith)
  · exact (id.snd.snd.mono nn).fair J.launch.snd.snd.price

theorem startJoint :
    Step (1200*h) (v, ((d v).aim a).1)
      (fun t => start (d t.1) t.2) := by
  have nn := J.launch.nonneg
  have id := Step.id (x := (v, ((d v).aim a).1))
  have lp := id.fst.pair id.snd.fst
  exact ((Step.ofRel _ (lp.use J.launch.fst)).mono (by rarith [nn])).pair
    ((Step.ofFair (purseJoint R J).root).mono (by rarith))

variable [TravelAPI]

theorem reportJoint :
    FairZ (castFee h) (v, (d v).aim a)
      (fun t => (d t.1).report ((d v).Z a) ((d t.1).fire t.2)) := by
  have nn := J.launch.nonneg
  have id := Step.id (x := (v, (d v).aim a))
  have start := (id.fst.pair id.snd.fst).before (startJoint R J)
  have y : FairZ (1200*h+100*h) (v, (d v).aim a)
      (fun t => (d t.1).fire t.2 - ((d v).Z a,0)) :=
    ((id.fst.mono start.nonneg).pair (start.pair (id.snd.snd.mono start.nonneg))).into
      (R.safe.joint (g := fun t => (d t).g) J.metric).1
  have x := (Step.ofRel _ y).fst
  have m := J.metric.fair 1 (right_mem_Icc.mpr zero_le_one)
  rw [mul_one] at m
  exact (y.mono (by unfold castFee; rarith [nn])).pair
    ((((id.fst.mono x.nonneg).pair x).into m).mono (by unfold castFee; rarith [nn]))

end

section

variable [ArcTheory] [GenericTheory] [ElemTheory]
variable {h : ℝ} {a : Coord K} {w : Scale} {d : Guide K}
  (R : d.Ready h w a)
include R

omit [ArcTheory] [ElemTheory] in
theorem jointGuide : Guide.Joint h (fun _ : K => d) 0 a :=
  ⟨(Step.id (x := ((0:K),a.1))).snd.use R.wide, jointConst R.safe⟩

theorem startStep : Step (1200*h) (d.aim a).1 (start d) :=
  ((Step.const (0:K)).pair (Step.id (x := (d.aim a).1))).before
    (startJoint (J := jointGuide R) R)

theorem purseGuide : Purse h (d.aim a).1 (fun l => d.socket l.1 l.2) := by
  have t := purseJoint (J := jointGuide R) R
  have e := (Step.const (0:K)).pair (Step.id (x := (d.aim a).1))
  exact ⟨e.use t.det, e.use t.b, e.use t.delta, e.use t.root⟩

end

section
variable {A B : Type} [Sub A] [Prices A] [Sub B] [Prices B]
  {p : ℝ} {x y : A × B}

omit [Zoom] in
theorem d1 (hy : y ∈ disc p x) : y.1 ∈ disc p x.1 :=
  mem_disc.mpr (mem_disc.mp hy).fst

omit [Zoom] in
theorem d2 (hy : y ∈ disc p x) : y.2 ∈ disc p x.2 :=
  mem_disc.mpr (mem_disc.mp hy).snd

omit [Zoom] in
theorem d12 {x y : A} {z w : B} (h : y ∈ disc p x) (k : w ∈ disc p z) :
    (y,w) ∈ disc p (x,z) :=
  mem_disc.mpr ((mem_disc.mp h).pair (mem_disc.mp k))

end

variable {h : ℝ} {w : Scale}

omit [Zoom] in
theorem hCast (hn : 0 ≤ h) : h ≤ castFee h := by unfold castFee; rarith [hn]

omit [Zoom] in
theorem castFee_le (hn : 0 ≤ h) : castFee h ≤ fee h := by
  unfold castFee fee; rarith [hn]

omit [Zoom] in
theorem hFee (hn : 0 ≤ h) : h ≤ fee h := (hCast hn).trans (castFee_le hn)

/-- Displacements of shots are very small including at prefix times. -/
theorem trackShift [TravelAPI] [ArcTheory] {g : Background K}
    {z z' : Phase K} {s s'}
    (S : Safe h w g z s)
    (shift : (z',s') ∈ disc (300*h) (z,s))
    {t} (ht : t ∈ Icc (0 : K) 1) :
    track g z' s' t ∈ disc (10*h) (track g z s t) := by
  have e : (z',s'*t) ∈ disc (300*h) (z,s*t) := by
    apply d12
    · exact d1 shift
    apply mem_disc.mpr
    simpa only [sub_mul, add_zero] using
      (mem_disc.mp (d2 shift)).mul_price (price_unit ht)
  have fair := (S.subtime ht).perturb.1
  have nn := S.nonneg
  exact (Step.ofRel _ fair).send (by rarith [nn]) (by rarith [nn]) e

section
variable {d : Guide K} {a : Coord K} (R : d.Ready h w a)
include R

theorem qHol : Hol d.q (disc h a.1) :=
  (R.wide.hol.fst.add (.const _)).congr (fun _ _ => sub_add_cancel _ _)

variable [ArcTheory] [GenericTheory] [ElemTheory]

theorem startClose {l} (hl : l ∈ disc (castFee h) (d.aim a).1) :
    start d l ∈ disc (300*h) (start d (d.aim a).1) := by
  have n := R.wide.nonneg
  exact (startStep R).send (by rarith [n]) (by unfold castFee; rarith [n]) hl

theorem socketValid {l} (hl : l ∈ disc (castFee h) (d.aim a).1) :
    (d.socket l.1 l.2).Valid := by
  have n := R.wide.nonneg
  have hx : d.q l.1 ∈ disc h (d.Z (a.1,a.2*0)) := by
    rw [mul_zero, Guide.Z, Guide.ride, Guide.run, sail_zero]
    exact d1 (disc_anti (by rarith [n]) (startClose R hl))
  have mem := left_mem_Icc.mpr (zero_le_one (α := K))
  have t := purseGuide R
  exact ⟨(t.det.low R.margin.low_det
      (disc_anti (by unfold castFee; rarith [n]) hl)).ne_zero,
    (cheapTrack R.safe mem hx).det.ne_zero, R.symm 0 mem _ hx,
    t.b.pos R.margin.pos_b.le R.margin.low_b (disc_anti (by unfold castFee; rarith [n]) hl),
    t.delta.pos R.margin.pos_delta.le R.margin.low_delta
      (disc_anti (by unfold castFee; rarith [n]) hl)⟩

variable {b : Cast} (hb : b ∈ disc (castFee h) (d.aim a))
include hb

theorem dataClose :
    (start d b.1, b.2) ∈ disc (300*h) (start d (d.aim a).1, a.2) := by
  have n := R.wide.nonneg
  exact d12 (startClose R (d1 hb)) (disc_anti (by unfold castFee; rarith [n]) (d2 hb))

variable [TravelAPI]

theorem pointClose {t} (ht : t ∈ Icc (0 : K) 1) :
    (track d.g (start d b.1) b.2 t).1 ∈ disc h (d.Z (a.1,a.2*t)) :=
  d1 (disc_anti (by rarith [R.wide.nonneg]) (trackShift R.safe (dataClose R hb) ht))

theorem fireSafe : Safe h w d.g (start d b.1) b.2 :=
  (R.safe.perturb.2 _ (disc_anti (by rarith [R.wide.nonneg]) (dataClose R hb))).1

theorem fireLaws [ActionAPI] : d.Laws h w b := by
  have n := R.wide.nonneg
  apply fire_laws
  · exact (eventually_high_nhdsZ (castFee h)).mono (fun _ hl =>
      socketValid R (disc_subset (d1 hb) (mem_disc.mpr hl)))
  · exact (qHol R).at_disc (disc_anti (hCast n) (d1 (d1 hb)))
  · exact (startStep R).hol.at_disc (disc_anti (by unfold castFee; rarith [n]) (d1 hb))
  · exact fireSafe R hb
  · exact fun t ht _ hx => R.symm t ht _ (disc_subset (pointClose R hb ht) hx)

end

/-! ## Central ride results -/

section
variable {a : Coord K}

theorem aimJoint [ArcTheory]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {v : A} {d : A → Guide K} (J : Guide.Joint h d v a) :
    Step (2*h) (v,a) (fun t => (d t.1).aim t.2) := by
  have i := Step.id (x := (v,a))
  have j := Step.ofFair ((i.fst.pair i.snd.fst).use J.launch.snd.snd)
  have u := i.snd.mono j.nonneg
  exact (u.fst.pair j).pair u.snd

variable [ArcTheory] [GenericTheory] [ElemTheory] [TravelAPI]

theorem rideJoint {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {v : A} {d : A → Guide K} (R : (d v).Ready h w a) (J : Guide.Joint h d v a) :
    FairZ (fee h) (v,a)
      (fun t => (d t.1).report ((d v).Z a) ((d t.1).ride t.2)) :=
  (((Step.id.fst.mono (aimJoint J).nonneg).pair (aimJoint J)).into
    (reportJoint R J)).mono (by unfold fee castFee; rarith [R.wide.nonneg])

variable {d : Guide K} (R : d.Ready h w a)
include R

theorem rideFair : FairZ (fee h) a (fun t => d.report (d.Z a) (d.ride t)) :=
  ((Step.const (0:K)).pair (Step.id (x := a))).use (rideJoint (J := jointGuide R) R)

omit [ElemTheory] [TravelAPI] in
theorem aimClose {b} (hb : b ∈ disc (fee h) a) :
    d.aim b ∈ disc (castFee h) (d.aim a) :=
  (((Step.const (0:K)).pair (Step.id (x := a))).before (aimJoint (jointGuide R))).send
    ((R.wide.nonneg).trans (hCast R.wide.nonneg))
    (by unfold castFee fee; rarith [R.wide.nonneg]) hb

/-- Through this time and also neighboring times. -/
theorem nearTime : ∀ᶠ t in nhdsZ a.2, d.Ready h w (a.1,t) := by
  filter_upwards [eventually_high_nhdsZ (castFee h)] with t ht
  have hb : d.aim (a.1,t) ∈ disc (castFee h) (d.aim a) :=
    d12 mem_disc_self (mem_disc.mpr ht)
  exact ⟨R.wide, R.margin, fireSafe R hb, fun u hu _ hx =>
    R.symm u hu _ (disc_subset (pointClose R hb hu) hx)⟩

end

theorem unit_prod {x y} (hx : x ∈ Icc (0 : K) 1) (hy : y ∈ Icc (0 : K) 1) :
    x*y ∈ Icc (0 : K) 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

section

variable {a : Coord K} {d : Guide K} (R : d.Ready h w a)
include R

theorem subtime [TravelAPI] {t} (ht : t ∈ Icc (0 : K) 1) :
    d.Ready h w (a.1,a.2*t) :=
  ⟨R.wide, R.margin, R.safe.subtime ht,
    fun u hu => by dsimp only; rw [mul_assoc]; exact R.symm _ (unit_prod ht hu)⟩

theorem jHol : HolAt d.j a.1 := R.wide.holAt.snd.snd

def dAim (d : Guide K) (ℓ : Launch K) (v : Coord K) : Cast :=
  ((v.1,difZ d.j ℓ v.1),v.2)

variable [ArcTheory] [ElemTheory] [GenericTheory] [TravelAPI] [ActionAPI]

theorem lawsAim : d.Laws h w (d.aim a) := fireLaws R mem_disc_self

theorem rideHol : HolAt d.ride a :=
  (lawsAim R).hol.comp (f := d.aim)
    ((HolAt.id.fst.pair ((jHol R).comp HolAt.id.fst)).pair HolAt.id.snd)

theorem zHol : HolAt d.Z a := (rideHol R).fst

theorem rideDif (v) :
    difZ d.ride a v = difZ d.fire (d.aim a) (dAim d a.1 v) := by
  have i := HasDifZ.id (x := a) (v := v)
  exact (((i.fst.pair (i.fst.comp (jHol R))).pair i.snd).comp (lawsAim R).hol).difZ

theorem ridePull (v) : (d.ride a).2 ⬝ᵥ difZ d.Z a v = d.j a.1 ⬝ᵥ v.1 := by
  unfold Guide.Z; rw [(rideHol R).difZ_fst, rideDif R]
  exact (lawsAim R).pull _

theorem rideTime : difZ d.ride a (0,1) = ham d.g (d.ride a) := by
  rw [rideDif R, dAim, difZ_dir_zero]
  exact (lawsAim R).time

end

/-! ## Joint Fringe -/

theorem Step.intoAt {X Y Z : Type} [Sub X] [Prices X] [Arcs X] [Sub Y] [Prices Y] [Arcs Y]
    [Prices Z] [Arcs Z] {p q : ℝ} {x y} {f : X → Y} {g : Y → Z}
    (hf : Step p x f) (e : f x = y) (hg : FairZ q y g) :
    FairZ (p+q) x (fun t => g (f t)) := hf.into (e.symm ▸ hg)

theorem fair_half {X : Type} [Sub X] [Prices X] [Arcs X]
    {p : ℝ} {x} {f : X → K} (hf : FairZ p x f) :
    FairZ (p+p) x (fun t => f t ^ 2 / 2) := by
  have inv : Price 0 (2⁻¹ : K) := by simpa only [map_inv₀, map_ofNat] using Price.real (2⁻¹)
  simp only [sq, div_eq_mul_inv]
  exact ((hf.mul hf).mul (FairZ.const₀ inv)).mono (add_zero _).le

theorem mZero (f : Fringe K) (ℓ) : f.m 0 ℓ = ℓ := by simp [Fringe.m]

def keys (f : Fringe K) (d : Guide K) (t : K × Launch K) : Label :=
  (f.m t.1 t.2, f.key d t.1 t.2)

def cast (f : Fringe K) (d : Guide K) (t : K × Coord K) : Cast :=
  f.cast d t.1 t.2

theorem castZero (f : Fringe K) (d : Guide K) (a) :
    cast f d (0,a) = d.aim a := by
  simp only [cast, Fringe.cast, mZero, Fringe.key_zero, Guide.aim]

section
variable [ArcTheory] {A : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {v : A} {f : A → Fringe K} {d : A → Guide K}

section
variable {ℓ : Launch K} (J : Fringe.Joint h f v ℓ)
include J

theorem mJoint :
    Step (2*h) (v,(0:K),ℓ) (fun t => (t.1,(f t.1).m t.2.1 t.2.2)) := by
  have i := Step.id (x := (v,(0:K),ℓ))
  have bias := (i.fst.pair i.snd.snd).use J.launch.snd.snd.snd.snd
  have offset := Step.ofFair (((i.snd.fst.fair .zero).smul bias).mono (zero_add _).le)
  have e := i.mono offset.nonneg
  exact e.fst.pair (e.snd.snd.add offset)

theorem nuJoint :
    FairZ (2*h+h) (v,(0:K),ℓ) (fun t => (f t.1).nu t.2.1 t.2.2) := by
  have n := J.launch.nonneg
  have i := Step.id (x := (v,(0:K),ℓ))
  have tr := (i.fst.pair i.snd.snd).use J.launch.fst
  have tm := (mJoint J).intoAt (by rw [mZero]) J.launch.fst
  refine (((i.snd.fst.fair .zero).mono tm.nonneg).add
    (tm.sub (tr.mono (by rarith [n])))).congr ?_
  intro t _
  simp only [Fringe.nu, Fringe.probe, sub_sub_sub_cancel_right]

theorem uJoint :
    FairZ (fee h) (v,(0:K),ℓ)
      (fun t => (f t.1).u t.2.1 t.2.2 - (f v).base ℓ) := by
  have n := J.launch.nonneg
  have nu := nuJoint J
  have tm := (mJoint J).intoAt (by rw [mZero]) J.launch.snd
  refine (((tm.fst.plus (nu.mul tm.snd.fst)).plus
    ((fair_half nu).mul tm.snd.snd.fst)).mono (by unfold fee; rarith [n])).congr ?_
  intro t _
  simp only [Fringe.u, Fringe.probe]
  abel

omit J in
theorem gradRel (p : A → Launch K → K) (b : K)
    (hp : FairZ h (v,ℓ) (fun t => p t.1 t.2 - b)) :
    FairZ (2*h) (v,ℓ) (fun t => grad3 (p t.1) t.2) :=
  FairZ.pi' fun i => partialRel _ _ hp (price_single i)

theorem keysJoint (j : FairZ h (v,ℓ) (fun t => (d t.1).j t.2)) :
    Step (100*h) (v,(0:K),ℓ) (fun t => keys (f t.1) (d t.1) t.2) := by
  have n := j.nonneg
  have t := gradRel (fun v => (f v).tile) ((f v).tile ℓ) J.launch.fst
  have tilt : FairZ (2*h) (v,ℓ) (fun z => grad3 (f z.1).tilt z.2) :=
    gradRel (fun v => (f v).tilt) 0 ((J.launch.snd.snd.fst).congr fun _ _ => (sub_zero _).symm)
  have focus : FairZ (2*h) (v,ℓ) (fun z => grad3 (f z.1).focus z.2) :=
    gradRel (fun v => (f v).focus) 0 ((J.launch.snd.snd.snd.fst).congr fun _ _ => (sub_zero _).symm)
  have m := mJoint J
  have e : (v,(f v).m 0 ℓ) = (v,ℓ) := by rw [mZero]
  have ν := nuJoint J
  have key := ((m.intoAt e j).plus (ν.smul
    (m.intoAt e (tilt.plus (J.launch.snd.snd.snd.fst.smul t))))).plus
      ((fair_half ν).smul (m.intoAt e focus))
  exact (m.snd.mono (by rarith [n])).pair ((Step.ofFair key).mono (by rarith [n]))

end

variable {a : Coord K}
  (J : Fringe.Joint h f v a.1) (D : Guide.Joint h d v a)
include J D

theorem castJoint : Step (100*h) (v,(0:K),a)
    (fun t => (t.1, cast (f t.1) (d t.1) t.2)) := by
  have i := Step.id (x := (v,(0:K),a))
  have k := (i.fst.pair (i.snd.fst.pair i.snd.snd.fst)).before
    (keysJoint (d := d) J D.launch.snd.snd)
  have m := i.mono k.nonneg
  exact m.fst.pair (k.pair m.snd.snd.snd)

theorem patchJoint [GenericTheory] [ElemTheory] [TravelAPI] (R : (d v).Ready h w a) :
    FairZ (fee h) (v,(0:K),a)
      (fun t => (f t.1).report (d t.1) ((f v).base a.1) ((d v).Z a) t.2) := by
  have i := Step.id (x := (v,(0:K),a))
  exact ((i.fst.pair (i.snd.fst.pair i.snd.snd.fst)).use (uJoint J)).pair
    (((castJoint J D).intoAt (by rw [castZero]) (reportJoint R D)).mono
      (by unfold fee castFee; rarith [R.wide.nonneg]))

end

variable {f : Fringe K} {d : Guide K}

theorem jointFringe {ℓ} (F : f.Ready h d ℓ) :
    Fringe.Joint h (fun _ : K => f) 0 ℓ :=
  ⟨(Step.id (x := ((0:K),ℓ))).snd.use F.wide⟩

variable [ArcTheory] [GenericTheory]
  {a : Coord K} (F : f.Ready h d a.1) (R : d.Ready h w a)
include F R

theorem patchFair [ElemTheory] [TravelAPI] :
    FairZ (fee h) ((0:K),a) (f.report d (f.base a.1) (d.Z a)) :=
  ((Step.const (0:K)).pair (Step.id (x := ((0:K),a)))).use
    (patchJoint (jointFringe F) (jointGuide R) R)

theorem keysStep : Step (100*h) ((0:K),a.1) (keys f d) :=
  ((Step.const (0:K)).pair (Step.id (x := ((0:K),a.1)))).before
    (keysJoint (d := fun _ => d) (jointFringe F) (jointGuide R).launch.snd.snd)

theorem castStep : Step (100*h) ((0:K),a) (cast f d) :=
  ((Step.const (0:K)).pair (Step.id (x := ((0:K),a)))).before
    (castJoint (jointFringe F) (jointGuide R)).snd

theorem castClose {p} (hp : p ∈ disc (fee h) ((0:K),a)) :
    cast f d p ∈ disc (castFee h) (d.aim a) := by
  have n := F.wide.nonneg
  rw [← castZero f]
  exact (castStep F R).send (n.trans (hCast n))
    (by unfold fee castFee; rarith [n]) hp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof
