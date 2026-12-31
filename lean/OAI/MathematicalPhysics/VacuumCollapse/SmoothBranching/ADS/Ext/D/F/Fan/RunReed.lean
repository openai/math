module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.RunBaton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.RunPrimer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Two scales of the ringing symbol

A pointwise specialization of the calibrated windows, in Penrose units.
Here we take the data for the flag that operates on deboosted coefficients
directly from the same scene that will test the full linearization.
We collect the sharp cost, flip and lift calculus. The operator is used
both for solving and for reading the seal.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc T.Glide E.Place
open scoped Matrix

open scoped Classical
open Pin Raw
open Pane
open E.Elastic.Taylor.Oven (Bench)

section

variable [Zoom]

namespace Pin

/-- Real geometry, volume, carrier frequency at the point. -/
structure Reed where
  sec : Bool
  bench : Bench
  vol : K
  n : K

namespace Reed
variable (r : Reed)

def u := if r.sec then r.bench.u else r.bench.g⁻¹
def m := if r.sec then r.bench.u⁻¹ else r.bench.g
def h := if r.sec then r.bench.h else 0
def sq := SW.sq r.u r.bench.p

def flag : Flag where
  sec := r.sec
  m := cm r.m
  u := cm r.u
  p := cv r.bench.p
  v := Pi.single 0 1
  iq := (↑r.sq)⁻¹
  h := r.h
  k2 := (↑r.n ^ 2 * (r.vol:KC))⁻¹
  k1 := -(KC.I / 4) * ((r.n:KC) * ↑r.vol)⁻¹

def flip : Reed := { r with n := -r.n }

/-- Real symbol hypotheses at either kind of carrier. Setup follows
separately by comparison with the Window. -/
structure Tuned (d : ℝ) : Prop where
  n : ExactPrice (-d) r.n
  vol : ExactPrice 0 r.vol
  q : r.bench.q = r.bench.p
  p : Price 0 r.bench.p
  g : Price 0 r.bench.g
  det : ExactPrice 0 r.bench.g.det
  sec : r.sec → Straight r.bench ∧ r.sq = 0
  mix : r.sec = false → ExactPrice 0 r.sq

private theorem flag_sq :
    SW.sq r.flag.u r.flag.p = (r.sq : KC) := by
  change SW.sq (cm r.u) (cv r.bench.p) = _
  unfold sq
  simp [SW.sq,cm,cv,Matrix.mulVec,dotProduct,KC.ofK_sum]

namespace Tuned
open scoped DPrice
variable {r} {d : ℝ} (t : r.Tuned d)
include t

theorem k2 : ExactPrice (2*d) r.flag.k2 := by
  convert ((t.n.ofK.pow 2).mul t.vol.ofK).inv using 1
  · ring
  · rfl

theorem k1 : ExactPrice d r.flag.k1 := by
  have z : ExactPrice 0 (-(KC.I / 4)) := by dprice []
  convert z.mul (t.n.ofK.mul t.vol.ofK).inv using 1
  · ring
  · rfl

private theorem iq : Price 0 ((r.sq : KC)⁻¹) := by
  cases e : r.sec with
  | true => rw [(t.sec e).2,KC.ofK_zero,inv_zero]; exact .zero
  | false => simpa using (t.mix e).ofK.low.inv

variable [Factory]

theorem m : Price 0 r.m := by
  unfold Reed.m
  cases e : r.sec
  · exact t.g
  · exact (Factory.bench (t.sec e).1).m

theorem u : Price 0 r.u := by
  unfold Reed.u
  cases e : r.sec
  · dsimp
    simpa using t.g.matrix_invZ t.det.2
  · exact (Factory.bench (t.sec e).1).u

theorem h : Price 0 r.h := by
  unfold Reed.h
  cases e : r.sec
  · exact Price.zero
  · exact (Factory.bench (t.sec e).1).h

theorem clear (setup : SW.Setup r.flag.m r.flag.u r.flag.p r.flag.v)
    (frame : r.flag.sec → SW.Frame r.flag.u r.flag.p r.flag.v r.flag.h) :
    r.flag.Clear d where
  setup := setup
  null := by
    intro e
    rw [r.flag_sq,(t.sec e).2,KC.ofK_zero]
  frame := frame
  virtual := by
    intro e
    rw [r.flag_sq]
    exact inv_mul_cancel₀ (t.mix e).ofK.ne_zero
  empty := fun e => ite_eq_right (by change r.sec = false at e; simp [e])
  k2 := t.k2.ne_zero
  k1 := t.k1.2
  priced := {
    bulb := by
      change Price 0 (if r.sec then _ else _)
      split
      · exact .one
      · exact .zero
    m := fun i j => (t.m i j).ofK
    u := fun i j => (t.u i j).ofK
    p := fun i => (t.p i).ofK
    v := by
      intro i
      change Price 0 ((Pi.single 0 1 : Vc) i)
      rw [Pi.single_apply]
      split
      · exact .one
      · exact .zero
    iq := t.iq
    h := fun i j k => t.h i j k
    k2 := t.k2.price
    k1 := t.k1.price
  }

end Tuned

open scoped ComplexConjugate

def FlagPair (f g : Flag) :=
  Flag.Tint (Ink.conjugate false true) 0 0 (fun b => if b then g else f)

theorem flag_pair : FlagPair r.flag r.flip.flag where
  bulb := by
    change (if r.sec then (1 : KC) else 0) = conj (if r.sec then 1 else 0)
    split <;> simp
  m := fun _ _ => (KC.conj_ofK _).symm
  u := fun _ _ => (KC.conj_ofK _).symm
  p := fun _ => (KC.conj_ofK _).symm
  v := by
    intro i
    change (Pi.single 0 1 : Vc) i = conj ((Pi.single 0 1 : Vc) i)
    rw [Pi.single_apply]; split <;> simp
  iq := by
    change (r.sq : KC)⁻¹ = conj ((r.sq : KC)⁻¹)
    simp
  h := by
    intro i j k
    change r.h i j k = conj (r.h i j k)
    unfold h
    split
    · exact (KC.conj_ofK _).symm
    · simp
  k2 := by
    change r.flip.flag.k2 = conj (r.flag.k2)
    simp [flip,flag]
  k1 := by
    change r.flip.flag.k1 = conj (r.flag.k1)
    simp [flip,flag,map_ofNat,neg_div]

variable [Factory]

theorem path [ArcTheory] {s : K → Reed} {b : Bool} (e : ∀ t, (s t).sec = b)
    {d} (g : ∀ t ∈ delta, (s t).Tuned d)
    (G : Arc (fun t => (s t).bench.g)) (P : Arc (fun t => (s t).bench.p))
    (V : Arc (fun t => (s t).vol)) (N : Arc (fun t => (s t).n)) :
    Flag.Path (fun t => (s t).flag) := by
  have main :
      Arc (fun t => (s t).u) ∧ Arc (fun t => (s t).m) ∧ Arc (fun t => (s t).h) := by
    unfold m u h
    simp only [e]
    cases b
    · exact ⟨G.matrix_invZ (fun t ht => (g t ht).det.price)
        (g 0 (by simp)).det.low, G, Arc.const _⟩
    · obtain ⟨u,m,-,h⟩ := Factory.arc_bench (fun t ht => ((g t ht).sec (e t)).1) G
        (P.congr fun t ht => (g t ht).q.symm)
      exact ⟨u,m,h⟩
  obtain ⟨u,m,h⟩ := main
  refine {
    bulb := ?_
    m := fun i j => ((m.apply i).apply j).ofK
    u := fun i j => ((u.apply i).apply j).ofK
    p := fun i => (P.apply i).ofK
    v := fun _ => Arc.const _
    iq := ?_
    h := fun i j k => ((h.apply i).apply j).apply k
    k2 := ?_
    k1 := ?_
  }
  · change Arc (fun t => if (s t).sec then (1:KC) else 0)
    simp only [e]
    exact .const _
  · change Arc (fun t => ((s t).sq:KC)⁻¹)
    cases b with
    | false =>
      have q : Arc (fun t => (s t).sq) := P.dotZ (u.mulVecZ P)
      have ne t ht := ((g t ht).mix (e t)).ofK
      exact q.ofK.inv (fun t ht => (ne t ht).price) (ne 0 (by simp)).low
    | true =>
      apply (Arc.const 0).congr
      intro t ht
      dsimp only
      rw [((g t ht).sec (e t)).2,KC.ofK_zero,inv_zero]
  · have ne t ht := ((g t ht).n.ofK.pow 2).mul (g t ht).vol.ofK
    exact ((N.ofK.pow 2).mul V.ofK).inv (fun t ht => (ne t ht).price) (ne 0 (by simp)).low
  · have ne t ht := (g t ht).n.ofK.mul (g t ht).vol.ofK
    exact (Arc.const _).mul ((N.ofK.mul V.ofK).inv (fun t ht => (ne t ht).price) (ne 0 (by simp)).low)

variable {A R : Type} [Reps A R] {U : Set A}

omit [Factory] in
private theorem lift_inv {G : A → KMat 4 4} (hG : LiftsOn G U)
    (hne : ∀ x ∈ U, (G x).det ≠ 0) :
    LiftsOn (fun x => (G x)⁻¹) U := by
  obtain ⟨g,hg⟩ := hG
  exact ⟨fun r => (g r)⁻¹, fun x hx _ hr => (hg hx hr).inv_mat (hne x hx)⟩

theorem lift {s : A → Reed} (E : LiftsOn (fun t => (s t).sec) U)
    {d : A → ℝ} (g : ∀ t ∈ U, (s t).Tuned (d t))
    (G : LiftsOn (fun t => (s t).bench.g) U) (P : LiftsOn (fun t => (s t).bench.p) U)
    (V : LiftsOn (fun t => (s t).vol) U) (N : LiftsOn (fun t => (s t).n) U) :
    Flag.Liftable (fun t => (s t).flag) U := by
  have main : LiftsOn (fun t => ((s t).u, (s t).m, (s t).h,
      ((s t).sq:KC)⁻¹, (s t).flag.bulb)) U := by
    refine LiftsOn.glue (fun b x => (s x).sec = b)
      (fun _ => (E.eq (.const _)).detect) (fun x _ => ⟨_,rfl⟩) ?_
    intro b
    have sub : {x ∈ U | (s x).sec = b} ⊆ U := fun _ => And.left
    cases b
    · let W := {x ∈ U | (s x).sec = false}
      have lu : LiftsOn (fun t => (s t).u) W :=
        ((lift_inv G (fun t ht => (g t ht).det.ne_zero)).mono sub).congr
          fun t ht => by simp [u,ht.2]
      have ls : LiftsOn (fun t => (s t).sq) W := LiftsOn.sum (s := Finset.univ)
        (fun i _ => ((P.mono sub).apply i).mul ((lu.mulVec (P.mono sub)).apply i))
      have li := ls.ofK.inv (fun t ht => ((g t ht.1).mix ht.2).ofK.ne_zero)
      exact (lu.pair ((G.mono sub).pair ((LiftsOn.const (0 : Pin.Screen)).pair
        (li.pair (.const (0:KC)))))).congr fun t ht => by simp [m,h,Flag.bulb,flag,ht.2]
    · obtain ⟨lu,lm,-,lh⟩ := Factory.lifts_bench (b := fun t => (s t).bench)
        (D := {x ∈ U | (s x).sec = true})
        (fun t ht => ((g t ht.1).sec ht.2).1) (G.mono sub)
        ((P.mono sub).congr fun t ht => (g t ht.1).q.symm)
      exact (lu.pair (lm.pair (lh.pair (.const ((0:KC),(1:KC)))))).congr fun t ht => by
        simp [u,m,h,Flag.bulb,flag,ht.2,((g t ht.1).sec ht.2).2]
  exact {
    bulb := main.snd.snd.snd.snd
    m := fun i j => ((main.snd.fst.apply i).apply j).ofK
    u := fun i j => ((main.fst.apply i).apply j).ofK
    p := fun i => (P.apply i).ofK
    v := fun _ => LiftsOn.const _
    iq := main.snd.snd.snd.fst
    h := fun i j k => ((main.snd.snd.fst.apply i).apply j).apply k
    k2 := ((N.ofK.pow 2).mul V.ofK).inv
      (fun t ht => (((g t ht).n.ofK.pow 2).mul (g t ht).vol.ofK).ne_zero)
    k1 := (LiftsOn.const _).mul ((N.ofK.mul V.ofK).inv
      (fun t ht => ((g t ht).n.ofK.mul (g t ht).vol.ofK).ne_zero))
  }

end Reed
end Pin
end

namespace SetUp

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-- Point flag everywhere on a patch. -/
def reed (c : p.S.Clause) (z : KV 4) : Reed where
  sec := p.sec c
  bench := ⟨(p.carrierPlate c).M z,p.pointer c z⟩
  vol := (p.carrierPlate c).vol z
  n := p.tuning c

abbrev spindle (c : p.S.Clause) (z : KV 4) := (p.reed c z).flag

/-- A calibrated window on any activation disc. -/
def loop (c : p.S.Clause) (D : Set (KV 4)) :=
  (p.carrierPlate c).window (p.carrierScene c D)

section
variable (c : p.S.Clause) (D : Set (KV 4)) (z : KV 4)

theorem loop_v : (p.loop c D).v z = (p.spindle c z).v := by
  change (if p.sec c then Pi.single 0 1 else cv (Pi.single 0 1)) = Pi.single 0 1
  split
  · rfl
  · funext i
    simp [cv,Pi.single_apply]; split <;> simp

theorem loop_q : (p.loop c D).q z = ((p.reed c z).sq : KC) :=
  (p.reed c z).flag_sq

theorem loop_make (f) :
    (p.loop c D).make f z = (p.spindle c z).make ((p.loop c D).F f z) := by
  let w := p.loop c D
  funext j
  change 1 * _ * 1⁻¹ * -1 * _ * _ = -(KC.I / 4) * (w.n * w.vol z)⁻¹ * EE.pair (w.h z j) (w.F f z)
  simp [w]

theorem loop_principal (f) :
    (p.loop c D).principal f z = (p.spindle c z).lead ((p.loop c D).F f z) := by
  rw [Axis.Window.principal,loop_v,loop_q, show (p.loop c D).fine z = 1 from rfl, one_mul]
  rfl

theorem loop_label (y) :
    (p.loop c D).label y z = (p.spindle c z).label ((p.loop c D).Y y z) := by
  rw [Axis.Window.label,show (p.loop c D).amp z = 1 from rfl, inv_one,one_smul]
  rfl

theorem loop_render (l) :
    (p.loop c D).render z l = (p.spindle c z).render l := by
  rw [Axis.Window.render,show (p.loop c D).amp z = 1 from rfl,one_smul]
  rfl

theorem loop_tested (f) :
    (p.loop c D).tested f z =
      SW.test (p.spindle c z).p (p.spindle c z).v ((p.loop c D).F f z) := by
  rw [Axis.Window.tested,loop_v]; rfl

theorem loop_rest (y) :
    (p.loop c D).rest y z = (p.spindle c z).rest ((p.loop c D).Y y z) := by
  rw [Axis.Window.rest,loop_render,loop_label]
  split
  · rfl
  · rename_i e
    have h : (p.spindle c z).h = 0 := ite_eq_right e
    simp [Flag.rest,Flag.render,h,SW.writeTT]

end

/-- Internal vignette before choosing pocket coordinates. -/
structure Dressed : Prop extends p.OK where
  ink (c) : (p.carrierPlate c).Ink
  metric : LiftsOn (fun a : p.S.Clause × KV 4 => (p.carrierPlate a.1).M a.2)
    {a | a.2 ∈ Glass.patch}
  volume : LiftsOn (fun a : p.S.Clause × KV 4 => (p.carrierPlate a.1).vol a.2)
    {a | a.2 ∈ Glass.patch}

omit [Request] [Design] [Forecast] in
theorem plane_price : Price 0 (Glass.plane : KMat 4 4) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Glass.plane] <;>
    exact .one

namespace Dressed
variable [Factory] {p} (dp : p.Dressed)
include dp

theorem law (c) : (p.carrierPlate c).Law := Factory.plate (dp.ink c)

theorem loop_ticket {c D} (sub : D ⊆ Glass.patch)
    (wide : ∀ z ∈ D, disc (p.rate c) z ⊆ D) :
    (p.carrierPlate c).Ticket (p.carrierScene c D) :=
  Factory.ticket (dp.ink c) (dp.leadPhase_ready sub wide)

theorem loop_patch (c) :
    (p.carrierPlate c).Ticket (p.carrierScene c Glass.patch) := by
  refine dp.loop_ticket (fun _ => id) ?_
  intro z hz z' e
  have hq := (show High (p.rate c) (z' - z) from e).price.mono (p.rate_pos c).le
  have j : Price 0 (z' 2) := by simpa using (hq 2).add hz.1
  have k : Price 0 (z' 3) := by simpa using (hq 3).add hz.2
  exact ⟨j,k⟩

theorem exact_g (c) {z} (hz : z ∈ Glass.patch) :
    ExactPrice 0 ((p.carrierPlate c).M z).det := by
  have v := ((dp.law c).price_vol hz).pow 2
  rw [(dp.law c).vol hz,mul_pow,K.sq_sqrt (neg_pos.mpr ((dp.law c).det_M hz)).le] at v
  have a : (p.carrierPlate c).sign ^ 2 = 1 := by
    unfold Pane.Plate.sign; split <;> norm_num
  simpa [a] using v.neg

omit [Factory] in
theorem close_g (c) {z} (hz : z ∈ Glass.patch) :
    Price (0.79*p.t.db) ((p.carrierPlate c).M z - Glass.plane) :=
  (dp.ink c).lit.flat hz

omit [Factory] in
theorem price_g (c) {z} (hz : z ∈ Glass.patch) :
    Price 0 ((p.carrierPlate c).M z) := by
  simpa using ((dp.close_g c hz).mono (by xpay p.t.y.pos [])).add plane_price

omit [Factory] in
private theorem q (c z) : (p.reed c z).bench.q = p.pointer c z := by
  change ((p.pointer c z) 0)⁻¹ • _ = _
  rw [dp.pointer_first,inv_one,one_smul]
  rfl

theorem straight {c} (e : p.sec c = true) {z} (hz : z ∈ Glass.patch) :
    Straight (p.reed c z).bench where
  symm := (dp.law c).symm hz
  flat := (dp.close_g c hz).high (by xpay p.t.y.pos [])
  ne := (dp.pointer_first c z).trans_ne one_ne_zero
  q := by rw [dp.q]; exact dp.price_pointer c hz
  sq := by
    rw [dp.q]
    exact (dp.sec_sq e hz).high (by xpay p.t.y.pos [dp.speed_range c])

theorem tuned (c) {z} (hz : z ∈ Glass.patch) :
    (p.reed c z).Tuned (p.speedLog c) where
  n := dp.tuning_exact c
  vol := (dp.law c).price_vol hz
  q := dp.q c z
  p := dp.price_pointer c hz
  g := dp.price_g c hz
  det := dp.exact_g c hz
  mix := by
    intro e
    rw [Reed.sq,Reed.u,e]
    exact dp.mixed_sq e hz
  sec := by
    intro e
    refine ⟨dp.straight e hz,?_⟩
    have h : (p.loop c Glass.patch).q z = 0 :=
      (dp.loop_patch c).good.null e z hz
    simpa [loop_q] using h

theorem clear (c) {z} (hz : z ∈ Glass.patch) :
    (p.spindle c z).Clear (p.speedLog c) := by
  apply (dp.tuned c hz).clear
  · rw [← p.loop_v c Glass.patch z]
    exact (dp.loop_patch c).good.setup z hz
  · intro e
    rw [← p.loop_v c Glass.patch z]
    exact (dp.loop_patch c).good.frame e z hz

theorem path [ArcTheory] (c) {z} (hz : Arc z)
    (patch : Set.MapsTo z delta Glass.patch) :
    Flag.Path (fun t => p.spindle c (z t)) :=
  Reed.path (b := p.sec c) (fun _ => rfl) (fun _ ht => dp.tuned c (patch ht))
    ((dp.ink c).lit.hol_metric hz patch)
    ((OK.pointer_hol c) hz (fun _ _ => Set.mem_univ _))
    ((dp.law c).hol_vol hz patch)
    (.const _)

theorem lift_spindle {A R : Type} [Reps A R] {U : Set A}
    {c : A → p.S.Clause} {z : A → KV 4}
    (hc : LiftsOn c U) (hz : LiftsOn z U) (patch : Set.MapsTo z U Glass.patch) :
    Flag.Liftable (fun i => p.spindle (c i) (z i)) U := by
  have s := hc.post dp.lift_sec
  have m := dp.metric.comp (hc.pair hz) patch
  have k := (hc.pair hz).post dp.lift_pointer
  have v := dp.volume.comp (hc.pair hz) patch
  have n := hc.post dp.lift_tuning
  exact Reed.lift (s := fun i => p.reed (c i) (z i)) (d := fun i => p.speedLog (c i)) s
    (fun i hi => dp.tuned (c i) (patch hi)) m k v n

theorem vol_same (c) {z z'} (hz : z ∈ Glass.patch) (hz' : z' ∈ Glass.patch)
    (eq₂ : z 2 = z' 2) (eq₃ : z 3 = z' 3) :
    (p.carrierPlate c).M z = (p.carrierPlate c).M z' ∧
    (p.carrierPlate c).vol z = (p.carrierPlate c).vol z' := by
  have e : z = slide (z 0 - z' 0) (z 1 - z' 1) z' := by
    ext i
    fin_cases i <;> simp [slide,eq₂,eq₃]
  have m : (p.carrierPlate c).M z = (p.carrierPlate c).M z' := by
    rw [e]
    exact (dp.ink c).lit.slide_metric hz' ..
  rw [(dp.law c).vol hz,(dp.law c).vol hz',m]
  exact ⟨rfl,rfl⟩

theorem same (c) {z z'} (hz : z ∈ Glass.patch) (hz' : z' ∈ Glass.patch)
    (eq₂ : z 2 = z' 2) (eq₃ : z 3 = z' 3) :
    p.spindle c z = p.spindle c z' := by
  obtain ⟨m,v⟩ := dp.vol_same c hz hz' eq₂ eq₃
  have t : p.pointer c z = p.pointer c z' := by
    simp [pointer,Phase.normalized,Phase.cov,Glass.xs,eq₂,eq₃]
  unfold spindle reed
  rw [m,v,t]

end Dressed

namespace OK
variable {p} (h : p.OK)
include h

theorem plate_flip (c) : p.carrierPlate (p.S.flip c) = p.carrierPlate c := by
  unfold carrierPlate glassAt
  rw [h.book.roster.flip_ray]

theorem reed_flip (c z) : p.reed (p.S.flip c) z = (p.reed c z).flip := by
  unfold Reed.flip reed
  rw [h.plate_flip,h.pointer_flip,h.sec_flip,h.speed_flip]

theorem spindle_flip (c z) :
    Reed.FlagPair (p.spindle c z) (p.spindle (p.S.flip c) z) := by
  rw [spindle,spindle,h.reed_flip]
  exact Reed.flag_pair _

end OK
end SetUp
/-! ## Sharp virtual price at actual chord scale -/

namespace Pin
abbrev Twin {A : Type} [Prices A] [Sub A] := @Logic.PairPay A _ _

namespace Twin

variable [Zoom] {d p : ℝ}

private abbrev two {A : Type} (x y : A) : Bool → A := fun b => if b then y else x
private abbrev swatch (d) := Ink.approx d false true

private theorem mat {q} {x y : KM} (h : Twin d (level q) x y) :
    (swatch d).M q (two x y) :=
  fun i j => ⟨h.left i j,h.right i j,h.diff i j⟩

private theorem vec {q} {x y : Vc} (h : Twin d (level q) x y) :
    (swatch d).V q (two x y) :=
  fun i => ⟨h.left i,h.right i,h.diff i⟩

theorem sq {g g' : KM} {k k' : Vc}
    (G : Twin d 0 g g') (K : Twin d 0 k k') :
    Twin d 0 (SW.sq g k) (SW.sq g' k') := by
  have j := (swatch d).sq (mat (q := 0) G) (vec K)
  exact ⟨j.lhs,j.rhs,j.diff⟩

theorem virtual {g g' : KM} {k k' v v' : Vc} {q q' : KC} {f f' : KM}
    (G : Twin d 0 g g') (K : Twin d 0 k k')
    (V : Twin d 0 v v') (Q : Twin d 0 q q')
    (F : Twin d p f f') :
    Twin d p (SW.virtual g k v q f) (SW.virtual g' k' v' q' f') := by
  have hq : (swatch d).color 0 (two q q') := ⟨Q.left,Q.right,Q.diff⟩
  have s := (swatch d).virtual (mat G) (vec K) (vec V) hq (mat (q := charge p) F)
  exact ⟨fun i j => (s i j).lhs,fun i j => (s i j).rhs,fun i j => (s i j).diff⟩

omit [Zoom] in
theorem box {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    (hd : 0 ≤ d) {x y : A} (l : Price 0 x) (h : Price d (x-y)) : Twin d 0 x y :=
  ⟨l, by simpa using l.sub (h.mono hd), by simpa⟩

theorem cm {x y : KMat 4 4} (h : Twin d p x y) :
    Twin d p (cm x) (cm y) :=
  ⟨fun i j => (h.left i j).ofK, fun i j => (h.right i j).ofK, fun i j => by
    have := (h.diff i j).ofK
    rw [Matrix.sub_apply,KC.ofK_sub] at this
    exact this⟩

theorem cv {x y : KV 4} (h : Twin d p x y) :
    Twin d p (cv x) (cv y) :=
  ⟨fun i => (h.left i).ofK, fun i => (h.right i).ofK, fun i => by
    have := (h.diff i).ofK
    rw [Pi.sub_apply,KC.ofK_sub] at this
    exact this⟩

theorem inv (hd : 0 < d) {x y : KC}
    (h : Twin d 0 x y) (hx : ExactPrice 0 x) :
    Twin d 0 x⁻¹ y⁻¹ := by
  have z : Price d (y - x) := by simpa using h.diff.sub_symm
  have hy : ExactPrice 0 y := by simpa using hx.add (z.high hd)
  have l : Price 0 x⁻¹ := by simpa using hx.low.inv
  have r : Price 0 y⁻¹ := by simpa using hy.low.inv
  refine ⟨l,r,?_⟩
  rw [inv_sub_inv' hx.ne_zero hy.ne_zero]
  simpa using (l.mul z).mul r

theorem single (i : Fin 4) {x y : KC} (h : Twin d p x y) :
    Twin d p (Pi.single i x : Vc) (Pi.single i y) := by
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
  all_goals simp only [Pi.single_apply,Pi.sub_apply]; split
  all_goals first | exact h.left | exact h.right | exact h.diff | exact .zero | simp

end Twin

namespace Reed
variable [Zoom]

private theorem proj_rescale (k v : Vc) {a : KC} (ha : a ≠ 0) :
    SW.proj (a • k) (a⁻¹ • v) = SW.proj k v := by
  simp [SW.proj,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_smul,ha]

theorem virtual_rescale (g : KM) (k v : Vc) (iq : KC) (f : KM) {a : KC} (ha : a ≠ 0) :
    SW.virtual g (a • k) (a⁻¹ • v) iq f = SW.virtual g k v iq f := by
  simp [SW.virtual,SW.virtualTop,SW.cut,SW.test,proj_rescale _ _ ha]

theorem sq_rescale (g : KM) (k : Vc) (a : KC) :
    SW.sq g (a • k) = a^2 * SW.sq g k := by
  simp [SW.sq,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,pow_two,mul_assoc]

variable (r : Reed)

/-- Change the frequency unit to Ω without changing the slice. -/
theorem lead_mixed (mix : r.sec = false) (hn : r.n ≠ 0)
    {Ω : KC} (hw : Ω ≠ 0) (f : KM) :
    let a := (r.n:KC) / Ω
    let k := a • r.flag.p
    r.flag.lead f =
      SW.virtual r.flag.m k (a⁻¹ • r.flag.v) (SW.sq r.flag.u k)⁻¹
        ((Ω^2 * ↑r.vol)⁻¹ • f) := by
  intro a k
  have n : (r.n:KC) ≠ 0 := by simpa
  rw [virtual_rescale _ _ _ _ _ (div_ne_zero n hw),(SW.lin_virtual ..).map_smul]
  change r.flag.sec = false at mix
  rw [Flag.lead, ite_eq_right (by simp [mix]), sq_rescale, r.flag_sq, SW.virtual, SW.virtual, smul_smul,smul_smul]
  suffices eq : r.flag.k2 * r.flag.iq =
      (Ω^2 * (r.vol:KC))⁻¹ * (a ^ 2 * (r.sq:KC))⁻¹ by rw [eq]
  simp [flag,a,div_pow]
  field_simp

theorem plane_vec (x : KV 4) :
    Glass.plane *ᵥ x = ![-x 3,x 1,x 2,-x 0] := by
  funext i
  fin_cases i <;> simp [Glass.plane,Matrix.mulVec,dotProduct,Fin.sum_univ_four]

theorem plane_square : (Glass.plane : KMat 4 4) * Glass.plane = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,plane_vec,plane_vec,Matrix.one_mulVec]
  funext j
  fin_cases j <;> simp

theorem plane_flat : Glass.plane = Stage.flat := by rfl

private theorem close_inv {g : KMat 4 4} {d}
    (h : Price 0 g⁻¹) (det : IsUnit g.det) (e : Price d (g - Glass.plane)) :
    Twin d 0 (cm g⁻¹) (cm Glass.plane) := by
  apply Twin.cm
  refine ⟨h,SetUp.plane_price,?_⟩
  have j := (h.matMul e.sub_symm).matMul SetUp.plane_price
  rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ det, one_mul,
    mul_assoc, plane_square, mul_one, add_zero] at j
  exact j

variable [Factory] {r} {w}

theorem Tuned.mixed {Ω : KC} {d : ℝ} {k : KV 4} (hd : 0 < d)
    (T : r.Tuned w) (mix : r.sec = false)
    (freq : ExactPrice 0 ((r.n:KC) / Ω))
    (norm : r.bench.p 0 = 1)
    (metric : Price d (r.bench.g - Glass.plane))
    (cov : Price d (((r.n:KC) / Ω) • cv r.bench.p - cv k))
    (f : KM) :
    let k' := cv k
    let g := cm Stage.flat
    let v : Vc := Pi.single 0 (k' 0)⁻¹
    let D := (Ω^2 * (r.vol : KC))⁻¹ • f
    ∀ {p}, Price p D →
      Twin d p (r.flag.lead f)
        (SW.virtual g k' v (SW.sq g k')⁻¹ D) := by
  rw [← plane_flat]
  intro k' g v D p pay
  let a := (r.n:KC) / Ω
  have fw : Ω ≠ 0 := by
    intro z; rw [z, div_zero] at freq; exact freq.ne_zero rfl
  have G : Twin d 0 r.flag.m g := by
    change Twin d 0 (cm (if r.sec then _ else _)) _
    rw [mix]
    exact Twin.cm (Twin.box hd.le T.g metric)
  have U : Twin d 0 r.flag.u g := by
    change Twin d 0 (cm (if r.sec then _ else _)) _
    have u := T.u
    rw [Reed.u,mix] at u
    rw [mix]
    exact close_inv u (isUnit_iff_ne_zero.mpr T.det.ne_zero) metric
  have K : Twin d 0 (a • r.flag.p) k' := by
    have q : Price 0 r.flag.p := fun i => (T.p i).ofK
    exact Twin.box hd.le (by simpa [a] using freq.price.smul q) cov
  have k0 : Twin d 0 a (k' 0) := by
    have h : (a • r.flag.p) 0 = a := by
      change a * (r.bench.p 0 : KC) = a
      rw [norm,KC.ofK_one,mul_one]
    rw [← h]
    exact ⟨K.left 0,K.right 0,K.diff 0⟩
  have Q : ExactPrice 0 (SW.sq r.flag.u (a • r.flag.p)) := by
    rw [sq_rescale,r.flag_sq]
    simpa [a] using (freq.pow 2).mul (T.mix mix).ofK
  have V : Twin d 0 (a⁻¹ • r.flag.v) v := by
    change Twin d 0 (a⁻¹ • (Pi.single 0 1:Vc)) _
    have a1 : a⁻¹ • (Pi.single 0 1 : Vc) = Pi.single 0 a⁻¹ := by
      funext i
      simp [Pi.single_apply]
    rw [a1]
    exact Twin.single 0 (Twin.inv hd k0 freq)
  rw [r.lead_mixed mix T.n.ne_zero fw]
  exact Twin.virtual G K V (Twin.inv hd (Twin.sq U K) Q) (.refl pay)

end Reed
end Pin

namespace SetUp.Dressed
variable [Request] [Design] [Forecast] [Zoom] [Factory]
variable {p : SetUp} (dp : p.Dressed)
include dp

/-- Principal quote for a mixed chord at common scaling. -/
theorem mixed {c t} (e : p.S.Mixed c) (t0 : p.S.atTx c = some t) {z} (hz : z ∈ Glass.patch) (f : KM) :
    let Ω : KC := p.S.scale (p.S.ray c)
    let k := cv (p.S.chord t (p.S.key c))
    let g := cm Stage.flat
    let v : Vc := Pi.single 0 (k 0)⁻¹
    let D := (Ω^2 * ((p.carrierPlate c).vol z : KC))⁻¹ • f
    ∀ {q}, Price q D →
      Twin (Stage.newFee p.t.y) q ((p.spindle c z).lead f)
        (SW.virtual g k v (SW.sq g k)⁻¹ D) := by
  intro Ω
  have s := play_mix e
  let r := p.reed c z
  have ne := dp.energy_ne c
  have p' : r.bench.p = (p.leadPhase c).normalized z := rfl
  have cov : (p.tuning c / p.S.scale (p.S.ray c)) • r.bench.p =
       (2*K.pi / p.S.scale (p.S.ray c)) • (p.leadPhase c).cov z := by
    rw [tuning,dial,p',Phase.normalized,smul_smul,
      mul_div_right_comm,mul_assoc,mul_inv_cancel₀ ne,mul_one]
  have c1 : Price (Stage.newFee p.t.y)
      ((p.tuning c / p.S.scale (p.S.ray c)) • r.bench.p - p.S.chord t (p.S.key c)) := by
    rw [cov,leadPhase_mix s]
    exact dp.ready.sound.chord t0 z hz
  intro _ _ _ _ q
  refine Reed.Tuned.mixed (Ω := Ω) (d := Stage.newFee p.t.y)
    (k := p.S.chord t (p.S.key c))
    (by unfold Stage.newFee; xpay p.t.y.pos [])
    (dp.tuned c hz) (sec_mix s) ?_ (dp.pointer_first c z) ?_ ?_ f
  · have q := (dp.mix_frequency s).ofK
    rw [KC.ofK_div] at q
    exact q
  · exact (dp.close_g c hz).mono (by unfold Stage.newFee; xpay p.t.y.pos [])
  · intro i
    have q := (c1 i).ofK
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,KC.ofK_sub,KC.ofK_mul,KC.ofK_div] at q
    exact q

end SetUp.Dressed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
