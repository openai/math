module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Price calculus for pushed graphs

Regard the expression for pushed energy as a finite-dimensional tape,
fed values and jets of the gauge. In a working disc, it's holomorphic
and Lipschitz with a small fee. Thus stability (also on slices).

The tape doesn't use the inclination derivative of gauge. In particular
we will have a precise linearization law even for a slice-price that's
much better than the global one: **normal slopes** included. See `Stage.stable`, `Stage.change_value` and
`Stage.change_slope`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
@[expose] public section

open scoped KArith RealArith

open ZoomCalc Set

variable [Zoom]

variable {X B : Type}
variable {b p q r : ℝ} {P : ScheduleZ (Label K)}
variable {x : Label K} {A C E : Gauge} {g g' : Graph}

/-! ## Schwarz estimates -/

/-- Analyticity on a disc with price. -/
structure Cash [Sub X] [Prices X] [Arcs X] [Prices B] [Arcs B]
    (r : ℝ) (z : X) (p : ℝ) (f : X → B) : Prop where
  hol : Hol f (disc r z)
  bound : ∀ y ∈ disc r z, Price p (f y)

namespace Cash

section
variable [Sub X] [Prices X] [Arcs X] {z : X} [Prices B] [Arcs B] {f f' : X → B}

theorem mono (hf : Cash r z p f) (h : q ≤ p) : Cash r z q f :=
  ⟨hf.hol,fun _ hy => (hf.bound _ hy).mono h⟩

theorem congr (hf : Cash r z p f) (e : EqOn f f' (disc r z)) : Cash r z p f' :=
  ⟨hf.hol.congr e,fun _ hy => e hy ▸ hf.bound _ hy⟩

theorem pair {D : Type} [Prices D] [Arcs D] {g : X → D}
    (hf : Cash r z p f) (hg : Cash r z p g) :
    Cash r z p (fun y => (f y,g y)) :=
  ⟨hf.hol.pair hg.hol, fun y hy => (hf.bound y hy).pair (hg.bound y hy)⟩

end

variable [AddCommGroup X] [Prices X] [Arcs X] {z : X}
variable [Prices B] [Arcs B] {f f' : X → B}

section
variable [PriceGroup X]

theorem price (hf : Cash r z p f) : Price p (f z) := hf.bound _ mem_disc_self

theorem holAt (hf : Cash r z p f) : HolAt f z := hf.hol.at_disc mem_disc_self

theorem center (hf : Cash r z p f) {y : X} (hy : y ∈ disc r z) : Cash r y p f :=
  ⟨(disc_eq hy).symm ▸ hf.hol,(disc_eq hy).symm ▸ hf.bound⟩

end

variable [ArcTheory] [Module K X] [Cart X] [AddCommGroup B] [Module K B] [Cart B]

theorem dif' (hf : Cash r z p f) {v : X} (hv : Price q v) :
    Cash r z (p+q-r) (fun y => difZ f y v) :=
  ⟨fun _ ha hd => hf.hol.arc_difZ (.disc ..) ha (.const v) hd,
   fun _ hy => hf.hol.price_difZ_disc hf.bound hy hv⟩

theorem dif (hf : Cash r z p f) {v : X} (hv : Price 0 v) :
    Cash r z (p-r) (fun y => difZ f y v) := by simpa only [add_zero] using hf.dif' hv

theorem dsub (h : Cash r z p (fun y => f y - f' y))
    (h' : Hol f' (disc r z)) {v : X} (hv : Price 0 v) :
    Cash r z (p-r) (fun y => difZ f y v - difZ f' y v) := by
  have he : Hol f (disc r z) := (h.hol.add h').congr fun _ _ => sub_add_cancel _ _
  exact (h.dif hv).congr fun y hy =>
    (he.at_disc hy).difZ_sub (h'.at_disc hy) v

/-- Two-point linearization estimate. -/
theorem secant (hf : Cash r z p f) {y y' : X} {s : ℝ}
    (hs : r < s) (hy : Price s (y-z)) (hy' : Price s (y'-z))
    (hq : Price q (y'-y)) :
    Price (p+(q-r)+(s-r)) (f y' - f y - difZ f z (y'-y)) := by
  have hd := hy.high hs
  have he := hy'.sub hy
  rw [sub_sub_sub_cancel_right] at he
  have hm : Price (max q s) (y'-y) := by zprice [he,hq]
  have h1 := hf.center hd
  have h2 := h1.hol.price_taylor₂Z h1.bound (he.high hs) hm
  rw [add_sub_cancel] at h2
  have h3 := hf.dif' hq
  have h4 := h3.hol.price_sub_disc h3.bound hd mem_disc_self hy
  exact sub_add_sub_cancel (f y' - f y) (difZ f y (y'-y)) _ ▸
    ((h2.mono (by price [])).add (h4.mono (by rarith)))

/-- A uniform-price difference-quotient approximation. -/
theorem approximation (hf : Cash r z p f) {v : X} (hv : Price 0 v)
    (hq : r < q) :
    Price (p+q-2*r) ((mon q)⁻¹ • (f (z + mon q • v)-f z) - difZ f z v) := by
  have hm := ExactPrice.mon q
  have h := hm.price.smul hv
  rw [add_zero] at h
  have ht := hm.inv.price.smul (hf.hol.price_taylor₂Z hf.bound (h.high hq) h)
  rw [hf.holAt.difZ_dir_smul,smul_sub,inv_smul_smul₀ hm.ne_zero] at ht
  exact ht.mono (by rarith)

end Cash

theorem slice_dif [ArcTheory] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : Label K → B} (hf : Hol f (disc b x))
    (hp : ∀ y ∈ disc b x, y.c = x.c → Price p (f y))
    {v : Label K} (hc : v.c = 0) (hv : Price q v) :
    Price (p+q-b) (difZ f x v) := by
  have hm : MapsTo (fun t : K => x+t•v) (disc (b-q) 0) (disc b x) := by
    intro t ht
    have ht' := mem_disc.mp ht
    rw [sub_zero] at ht'
    rw [mem_disc,add_sub_cancel_left]
    zprice [ht',hv]
  have he : Cash (b-q) 0 p (fun t : K => f (x+t•v)) := by
    refine ⟨hf.comp ((Hol.const _).add (Hol.id.smul (.const _))) hm,
      fun t ht => hp _ (hm ht) ?_⟩
    change x.c + t * v.c = _
    rw [hc,mul_zero,add_zero]
  have hd : difZ f x v = difZ (fun t : K => f (x+t•v)) 0 1 :=
    difZ_congr_line (.of_forall fun _ => by rw [zero_add,smul_eq_mul,mul_one])
  rw [hd]
  exact (he.dif Price.one).price.mono (by rarith)

/-! ## Normal fibres -/

def df [Sub B] [SMul K B] [Prices B] (F : Cylinder K → B) (v : NK) (z : Cylinder K) :=
  difZ F z (0,v)

theorem df_eq [AddCommGroup B] [SMul K B] [Prices B] [PriceGroup B]
    (F : Cylinder K → B) (v : NK) (x : Label K) (n : NK) :
    df F v (x,n) = difZ (fun m => F (x,m)) n v := by
  refine difZ_congr_line (.of_forall fun t => ?_)
  change F (x + t • 0,n+t•v) = _
  rw [smul_zero, add_zero]

abbrev e₁ : NK := (1,0)
abbrev e₂ : NK := (0,1)

theorem slope_eq (g : Graph) (x : Label K) (n : NK) :
    g.slope (x,n) = (difZ (fun m => g (x,m)) n e₁, difZ (fun m => g (x,m)) n e₂) := by
  rw [← df_eq, ← df_eq]
  rfl

/-- Throughout a fixed normal radius, analytic in normal fibres
and also a Wage at fixed normal. So differentiating in any normal
direction still gives a Wage. -/
structure Terrace {S : Type} [Prices B] [Arcs B] [Reps B S]
    (P : ScheduleZ (Label K)) (r p : ℝ) (F : Cylinder K → B) : Prop where
  trace : ∀ x ∈ P.dom, Cash r 0 p (fun n => F (x,n))
  wage {n : NK} : n ∈ disc r 0 → Wage P (fun x => F (x,n))

namespace Terrace
variable {S : Type} [Prices B] [Arcs B] [Reps B S] {F : Cylinder K → B}

theorem base (hf : Terrace P r p F) : Wage P (fun x => F (x,0)) :=
  hf.wage mem_disc_self

theorem pair {D T : Type} [Prices D] [Arcs D] [Reps D T] {G : Cylinder K → D}
    (hf : Terrace P r p F) (hg : Terrace P r p G) :
    Terrace P r p (fun z => (F z,G z)) :=
  ⟨fun _ hx => (hf.trace _ hx).pair (hg.trace _ hx),
    fun hn => (hf.wage hn).pair (hg.wage hn)⟩

variable [ArcTheory]

theorem dif [AddCommGroup B] [Module K B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (hf : Terrace P r p F) {v : NK} (hv : Price 0 v) :
    Terrace P r (p-r) (df F v) where
  trace x hx := ((hf.trace x hx).dif hv).congr fun _ _ => (df_eq ..).symm
  wage {n} hn := by
    refine Wage.limit fun q => ?_
    obtain ⟨s,hs⟩ := exists_gt (max r (q+2*r-p))
    have h := (max_lt_iff.mp hs)
    have he : n+mon s • v ∈ disc r 0 := by
      rw [← disc_eq hn, mem_disc, add_sub_cancel_left]
      zprice [h.1,hv]
    refine ⟨_,(Wage.const (mon s)⁻¹).smul ((hf.wage he).sub (hf.wage hn)),
      fun x hx => ?_⟩
    rw [df_eq]
    exact (((hf.trace x hx).center hn).approximation hv h.1).mono (by rarith [h.2])

theorem slope (hg : Terrace P r p g) : Terrace P r (p-r) g.slope :=
  (hg.dif (v:=e₁) (by zprice [])).pair (hg.dif (v:=e₂) (by zprice []))

theorem jet (hg : Terrace P r p g) : Wage P g.jet :=
  hg.base.pair hg.slope.base

theorem hess (hg : Terrace P r p g) : Wage P g.hess := by
  have hu := (hg.slope.dif (v:=e₁) (by zprice [])).base
  have hp := (hg.slope.dif (v:=e₂) (by zprice [])).base
  exact (hu.fst.pair hp.fst).pair (hu.snd.pair hp.snd)

end Terrace

theorem compare_jets [ArcTheory]
    (hg : Hol (fun n => g (x,n)) (disc r 0))
    (h : Cash r 0 p (fun n => g' (x,n)-g (x,n)))
    (hr : 0 ≤ r) (hq : q ≤ p-2*r) :
    Price q (g'.jet x-g.jet x,g'.hess x-g.hess x) := by
  have hu : Price 0 e₁ := by zprice []
  have hp : Price 0 e₂ := by zprice []
  have hs : Cash r 0 (p-r) (fun n => g'.slope (x,n)-g.slope (x,n)) :=
    ((h.dsub hg hu).pair (h.dsub hg hp)).congr fun n _ => by
      rw [slope_eq,slope_eq]
      rfl
  have ds (v : NK) : Hol (fun n => df g v (x,n)) (disc r 0) := by
    simp only [df_eq]
    exact fun _ ha => hg.arc_difZ (.disc ..) ha (.const _)
  have gs : Hol (fun n => g.slope (x,n)) (disc r 0) := (ds e₁).pair (ds e₂)
  have dd {v} (hv : Price 0 v) :
      Price q (df g'.slope v (x,0)-df g.slope v (x,0)) := by
    rw [df_eq,df_eq]
    exact (hs.dsub gs hv).price.mono (by rarith [hq])
  exact ((h.price.mono (by rarith [hr,hq])).pair (hs.price.mono (by rarith [hr,hq]))).pair
    (((dd hu).fst.pair (dd hp).fst).pair ((dd hu).snd.pair (dd hp).snd))

/-! ## Tape -/

abbrev Cell := K × NK
abbrev Param := ((K × NK) × Cell) × (Cell × Cell) × Cell

def reel (C : Gauge) (x : Label K) (n : NK) : Param :=
  (((x.c,n),C x),(difZ C x Label.dθ,difZ C x Label.dψ),difZ C x Label.dt)

namespace Param

variable (R : Param)

abbrev c := R.1.1.1
abbrev n := R.1.1.2
abbrev G := R.1.2
abbrev Yθ := R.2.1.1
abbrev Yψ := R.2.1.2
abbrev Yt := R.2.2

def u := R.n.1 - R.G.2.2

def φ (B : Cell) := Gauge.eval B R.u R.n.2

def j := 1 + R.φ R.Yθ

/-- Source (inclination and normal). -/
def short : K × NK :=
  ((R.c-R.φ R.Yψ)/R.j,R.u,(R.n.2+R.G.2.1)/R.j)

end Param

def src (x : Label K) (R : Param) : Cylinder K :=
  (x.atC R.short.1,R.short.2)

def tape (g : Graph) (x : Label K) (R : Param) :=
  R.φ R.Yt + R.j * g (src x R)

theorem tape_reel (g : Graph) (x : Label K) (C : Gauge) (n : NK) :
    tape g x (reel C x n) = (C.push g) (x,n) := rfl

private def shift (R : Param) (Y : Cell) : NK :=
  (R.φ R.G - R.c * R.φ Y - R.n.2 * R.G.2.2,R.φ Y)

/-! ## Pricing the tape disc -/

section
variable [Sub X] [Prices X] [Arcs X] {z : X}
variable {R : X → Param} {Y : X → Cell}

private theorem fair_u (h : FairZ b z R) :
    FairZ b z (fun y => (R y).u) :=
  h.fst.fst.snd.fst.sub h.fst.snd.snd.snd

private theorem fair_eval (h : FairZ b z R) (k : FairZ b z Y) :
    FairZ (b+b) z (fun y => (R y).φ (Y y)) :=
  ((k.fst.mono (by rarith [h.nonneg])).add (k.snd.fst.mul (fair_u h))).add
    (k.snd.snd.mul h.fst.fst.snd.snd)

private theorem fair_shift (h : FairZ b z R) (k : FairZ b z Y) :
    FairZ (b+(b+b)) z (fun y => shift (R y) (Y y)) := by
  have hv : b+b ≤ b+(b+b) := by rarith [h.nonneg]
  exact ((((fair_eval h h.fst.snd).mono hv).sub (h.fst.fst.fst.mul (fair_eval h k))).sub
    ((h.fst.fst.snd.snd.mul h.fst.snd.snd.snd).mono hv)).pair ((fair_eval h k).mono hv)

end

structure Focus (b : ℝ) (R : Param) : Prop where
  fee : 0 < b
  price : Price (-b) R
  j : ExactPrice 0 R.j

variable {R S : Param}

namespace Focus

theorem fair (h : Focus b R) : FairZ b R (fun y => y) :=
  FairZ.id h.fee.le h.price

theorem jac (h : Focus b R) : FairZ (b+b) R Param.j :=
  (FairZ.one.mono (by rarith [h.fee])).add (fair_eval h.fair h.fair.snd.fst.fst)

variable [ArcTheory]

theorem short (h : Focus b R) : FairZ (10*b) R Param.short := by
  have hc := h.fair.fst.fst.fst
  have hp := h.fair.fst.fst.snd.snd
  have hψ := fair_eval h.fair h.fair.snd.fst.snd
  have h1 := (hc.minus hψ).div h.jac h.j.low
  have h2 := (hp.add h.fair.fst.snd.snd.fst).div h.jac h.j.low
  exact (h1.mono (by rarith [h.fee])).pair
    (((fair_u h.fair).mono (by rarith [h.fee])).pair (h2.mono (by rarith [h.fee])))

theorem scale (h : Focus b R) (hs : S ∈ disc (100*b) R) : ExactPrice 0 S.j :=
  h.jac.exact h.j (disc_anti (by rarith [h.fee]) hs)

theorem hol_src (h : Focus b R) (x : Label K) : Hol (src x) (disc (100*b) R) :=
  ((h.short.hol.fst.pair (.const x.2)).pair h.short.hol.snd).mono
    (disc_anti (by rarith [h.fee]))

theorem src_disc (h : Focus b R) (x : Label K) :
    MapsTo (src x) (disc (100*b) R) (disc b (src x R)) := by
  intro S hs
  have hd := mem_disc.mp (h.short.mapsTo (q:=b) (by rarith [h.fee])
    (disc_anti (by rarith [h.fee]) hs))
  exact mem_disc.mpr ((hd.fst.pair (show High b (x.2-x.2) by zprice [])).pair hd.snd)

end Focus

/-! ## The tape in use at a label -/

structure Cinema (b : ℝ) (A : Gauge) (x : Label K) (g : Graph) : Prop where
  focus : Focus b (reel A x 0)
  graph : Cash b (A.source (x,0)) (-b) g

def Near (b : ℝ) (A : Gauge) (x : Label K) (C : Gauge) :=
  reel C x 0 ∈ disc (100*b) (reel A x 0)

def Close (x : Label K) (p : ℝ) (E C : Gauge) :=
  ∀ n, Price p (reel E x n-reel C x n)

theorem Near.self : Near b A x A := mem_disc_self

theorem Close.self : Close x p C C := by intro n; zprice []

theorem Close.near (h : Close x p C A) (hp : 100*b < p) : Near b A x C :=
  mem_disc.mpr ((h 0).high hp)

theorem reel_hol (C : Gauge) (x : Label K) (U : Set NK) : Hol (reel C x) U :=
  (((Hol.const _).pair .id).pair (.const _)).pair (.const _)

theorem Near.maps (h : Near b A x C) :
    MapsTo (reel C x) (disc (100*b) 0) (disc (100*b) (reel A x 0)) := by
  rw [← disc_eq h]
  intro n hn
  simp only [mem_disc,reel,Prod.mk_sub_mk,sub_self]
  exact ((High.zero.pair (mem_disc.mp hn)).pair .zero).pair .zero

namespace Cinema
variable [ArcTheory]

theorem cash (H : Cinema b A x g) :
    Cash (100*b) (reel A x 0) (-(b+b)) (tape g x) := by
  have hf := H.focus
  have hu : disc (100*b) (reel A x 0) ⊆ disc (b+b) (reel A x 0) :=
    disc_anti (by rarith [hf.fee])
  have ht := fair_eval hf.fair hf.fair.snd.snd
  exact ⟨(ht.hol.mono hu).add ((hf.jac.hol.mono hu).mul
    (H.graph.hol.comp (hf.hol_src x) (hf.src_disc x))),
    fun _ hs => (ht.bound _ (hu hs)).add
      (((hf.scale hs).price.mul (H.graph.bound _ (hf.src_disc x hs))).mono (by rarith [hf.fee]))⟩

theorem trace (H : Cinema b A x g) (hc : Near b A x C) :
    Cash (100*b) 0 (-(b+b)) (fun n => C.push g (x,n)) := by
  simp only [← tape_reel]
  exact ⟨H.cash.hol.comp (reel_hol ..) hc.maps,fun _ hn => H.cash.bound _ (hc.maps hn)⟩

/-- Stability across two graphs. -/
theorem compare (H : Cinema b A x g) (H' : Cinema b A x g')
    (he : Near b A x E) (hc : Near b A x C) (hd : Close x p E C)
    (hg : ∀ z ∈ disc b (A.source (x,0)), Price p (g' z - g z)) (hq : q ≤ p-302*b) :
    Price q ((E.push g').jet x - (C.push g).jet x,
      (E.push g').hess x - (C.push g).hess x) := by
  have hf := H.focus
  refine compare_jets (p:=p-102*b) (H.trace hc).hol
    ⟨(H'.trace he).hol.sub (H.trace hc).hol,?_⟩
    (by rarith [hf.fee]) (by rarith [hq])
  intro n hn
  have hs := he.maps hn
  have hl := H.cash.hol.price_sub_disc H.cash.bound hs (hc.maps hn) (hd n)
  rw [← tape_reel,← tape_reel,← sub_add_sub_cancel _ (tape g x (reel E x n))]
  refine Price.add ?_ (hl.mono (by rarith))
  rw [tape,tape,add_sub_add_left_eq_sub,← mul_sub]
  exact ((hf.scale hs).price.mul (hg _ (hf.src_disc _ hs))).mono (by rarith [hf.fee])

end Cinema

/-! ## The stability results -/

section
variable [ArcTheory]

private theorem mk_focus (hb : 0 < b) (hc : Price 0 x.c)
    (h : Cash b x 0 A) (hs : ExactPrice 0 (A.scale (x,0))) :
    Focus b (reel A x 0) := by
  have hv {v : Label K} (h' : Price 0 v) : Price (-b) (difZ A x v) :=
    (h.dif h').price.mono (by rarith)
  exact ⟨hb, .pair (((hc.pair .zero).pair h.price).mono (by rarith [hb]))
    (.pair (.pair (hv (by zprice [])) (hv (by zprice []))) (hv (by zprice []))), hs⟩

theorem close_of_slice (hb : 0 < b) (he : Hol E (disc b x)) (hc : Hol C (disc b x))
    (hp : ∀ y ∈ disc b x, y.c = x.c → Price p (E y-C y)) :
    Close x (p-b) E C := by
  have hd {v : Label K} (hv : v.c = 0) (hv' : Price 0 v) :
      Price (p-b) (difZ E x v-difZ C x v) := by
    rw [← (he.at_disc mem_disc_self).difZ_sub (hc.at_disc mem_disc_self)]
    exact (slice_dif (he.sub hc) hp hv hv').mono (by rarith)
  intro n
  simp only [reel,Prod.mk_sub_mk,sub_self]
  exact .pair (.pair .zero ((hp x mem_disc_self rfl).mono (by rarith [hb])))
    (.pair (.pair (hd rfl (by zprice [])) (hd rfl (by zprice []))) (hd rfl (by zprice [])))

namespace Alike

private theorem focus (H : Alike b p x A C) : Focus b (reel A x 0) :=
  mk_focus H.fee H.small ⟨H.hol,H.price⟩ H.scale

private theorem close (H : Alike b p x A C) : Close x (p-b) C A :=
  close_of_slice H.fee H.hol' H.hol fun y hy _ => H.diff y hy

private theorem shift_compare (H : Alike b p x A C) :
    Price (p-1e6*b)
      (shift (reel C x 0) (difZ C x Label.dc) - shift (reel A x 0) (difZ A x Label.dc)) := by
  have ha : Cash b x 0 A := ⟨H.hol,H.price⟩
  have hd : Cash b x p (fun y => C y-A y) := ⟨H.hol'.sub H.hol,H.diff⟩
  have hu : Price 0 (Label.dc : Label K) := by zprice []
  have h₁ := H.focus.price.pair ((ha.dif hu).price.mono (by rarith))
  have h₂ : Price (p-b) ((reel C x 0,difZ C x Label.dc)-(reel A x 0,difZ A x Label.dc)) :=
    (H.close 0).pair (hd.dsub H.hol hu).price
  have hi := FairZ.id H.fee.le h₁
  exact ((fair_shift hi.fst hi.snd).price_sub (mem_disc.mpr
    (h₂.high (by price [H.fee,H.bound]))) h₂).mono (by price [H.fee])

omit [ArcTheory] in
private theorem face_eq (C : Gauge) (x : Label K) :
    C.face x = x.atAng (x.θ + (shift (reel C x 0) (difZ C x Label.dc)).1)
      (x.ψ - (shift (reel C x 0) (difZ C x Label.dc)).2) := rfl

end Alike

omit [ArcTheory] in
theorem source_eq (A : Gauge) (x : Label K) (n : NK) :
    A.source (x,n) = src x (reel A x n) := rfl

theorem Alike.source_face (H : Alike b p x A C) :
    Price (p-1e6*b) (C.source (x,0) - A.source (x,0), C.face x - A.face x) := by
  refine Price.pair ?_ ?_
  · have hd := H.close 0
    have he := (H.focus.short.price_sub (mem_disc.mpr
      (hd.high (by price [H.fee,H.bound]))) hd).mono
      (show p-1e6*b ≤ _ by price [H.fee])
    rw [source_eq,source_eq]
    simp only [src, Label.atC, Prod.mk_sub_mk, sub_self]
    exact (he.fst.pair .zero).pair he.snd
  · rw [Alike.face_eq,Alike.face_eq]
    simp only [Label.atAng,Prod.mk_sub_mk,sub_self,add_sub_add_left_eq_sub,sub_sub_sub_cancel_left]
    have he := H.shift_compare
    exact .pair .zero (.pair .zero (.pair (he.fst.pair he.snd.sub_symm) .zero))

theorem Alike.stability (H : Alike b p x A C)
    (hg : Hol g (disc b (A.source (x,0)))) (hg' : Hol g' (disc b (A.source (x,0))))
    (hp : ∀ z ∈ disc b (A.source (x,0)), Price (-b) (g z))
    (hd : ∀ z ∈ disc b (A.source (x,0)), Price p (g' z - g z)) :
    Price (p-1e6*b) ((C.push g').jet x - (A.push g).jet x,
      (C.push g').hess x - (A.push g).hess x) := by
  have h₁ : Cinema b A x g := ⟨H.focus,hg,hp⟩
  have h₂ : Cinema b A x g' :=
    ⟨H.focus,hg',fun z hz => by zprice [hd z hz,hp z hz,H.fee,H.bound]⟩
  exact h₁.compare h₂ (H.close.near (by price [H.fee,H.bound])) .self H.close
    (fun z hz => (hd z hz).mono (by price [H.fee])) (by price [H.fee])

end

/-! ## Stages -/

/-- Setup minus solvability hypotheses. -/
structure Stage (P : ScheduleZ (Label K)) (b : ℝ) (A : Gauge)
    (f : Note) (g : Graph) : Prop where
  fee : 0 < b
  width : P.Open b
  fiber {x y : Label K} : x ∈ P.dom → x.c = y.c → y ∈ P.dom
  small : ∀ x ∈ P.dom, Price 0 x.c
  pair {x y : Label K} : P.Pair x y → x.c = y.c
  gauge : Wage P A
  price : ∀ x ∈ P.dom, Price 0 (A x)
  scale : ∀ x ∈ P.dom, ExactPrice 0 (A.scale (x,0))
  foot : Foot P A
  note : Wage P f
  toric : ∀ x ∈ P.dom, f.toric x
  graph : LiftsOn g (tube b A P.dom)
  onTube : ∀ z ∈ tube b A P.dom, Price (-b) (g z)
  probe {x : K → Label K} {z : K → Cylinder K} :
    P.Trial x → Arc z → (∀ t ∈ delta, z t ∈ disc b (A.source (x t,0))) →
    Arc (fun t => g (z t))
  shift {x y : Label K} (h : P.Pair x y) :
    ∀ z ∈ disc b (A.source (x,0)), g (z.1+(y-x),z.2) = g z
  hess : ∀ x ∈ P.dom, Cart.size ((A.push g).hess x - NM.diag) ≤ 1e-12
  jet : ∀ x ∈ P.dom, Price (1e10*b) ((A.push g).jet x - (f x,0))

variable {f : Note} {D : Set K}

theorem Setup.stage {k : Patch} (H : Setup P b A f k g) : Stage P b A f g :=
  { H with }

private theorem zero_foot : Foot P 0 := by
  have he : (0 : Gauge).face = fun x => x := funext Gauge.zero_face
  have hi : P.Map P (fun x => x) := ⟨.id,fun _ h => h,fun h => h,fun h => h⟩
  constructor <;> rw [he]
  · exact hi
  · exact ⟨_,hi,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Rig.stage (H : Rig b D f g) : Stage (.iso b (slab D)) b 0 f g where
  fee := H.fee
  width := H.width.iso
  fiber {x y} hx h := show y.c ∈ D from h ▸ (show x.c ∈ D from hx)
  small := H.small
  pair h := h.rel.elim
  gauge := Wage.const 0
  price _ _ := Price.zero
  scale _ _ := Gauge.zero_scale _ ▸ ExactPrice.one
  foot := zero_foot
  note := H.note
  toric := H.toric
  graph := by
    simp only [tube,Gauge.zero_source]
    exact H.graph.lifts
  onTube := by
    rintro z ⟨x,hx,h⟩
    rw [Gauge.zero_source] at h
    exact H.price x hx z h
  probe {x z} hx hz hd := by
    simp only [Gauge.zero_source] at hd
    refine H.graph.arc ⟨hz,fun t ht => ⟨_,hx.maps ht,hd t ht⟩,fun t ht => ?_⟩
    have he : (x t,(0 : NK)) ∈ disc b (x 0,0) :=
      mem_disc.mpr ((mem_disc.mp (hx.probe ht)).pair (show High b ((0 : NK)-0) by zprice []))
    rw [disc_eq (hd 0 zero_mem_delta),← disc_eq he]
    exact hd t ht
  shift h := h.rel.elim
  hess := by rw [Gauge.zero_push]; exact H.hess
  jet := by rw [Gauge.zero_push]; exact H.jet

/-- Perturbation class used throughout. -/
structure Safe (P : ScheduleZ (Label K)) (b : ℝ) (A C : Gauge) : Prop where
  wage : Wage P C
  small : ∀ x ∈ P.dom, Price (9e9*b) (C x-A x)

variable {c : K}

namespace Stage
variable (H : Stage P b A f g)
include H

theorem safe : Safe P b A A :=
  ⟨H.gauge,fun _ _ => by rw [sub_self]; exact .zero⟩

theorem cash (hx : x ∈ P.dom) : Cash b x 0 A :=
  ⟨H.gauge.hol H.width hx,fun _ hy => H.price _ (H.width.buffered hx hy)⟩

theorem face_mem (hx : x ∈ P.dom) : A.face x ∈ P.dom := H.foot.forward.maps hx

theorem face_hol (hx : x ∈ P.dom) : HolAt A.face x :=
  ⟨b,fun _ ha hm => (H.foot.forward.trial (H.width.tiny hx ha hm)).arc⟩

theorem c_wage : Wage P Label.c :=
  ⟨LiftsOn.id.fst,fun ha => ha.arc.fst,fun hp => H.pair hp⟩

variable [ArcTheory]

theorem cinema (hx : x ∈ P.dom) : Cinema b A x g :=
  ⟨mk_focus H.fee (H.small x hx) (H.cash hx) (H.scale x hx),
    (fun _ ha hm => H.probe (H.width.tiny hx (.const x)
      (fun _ _ => mem_disc_self)) ha fun _ ht => hm ht),
    fun z hz => H.onTube z ⟨x,hx,hz⟩⟩

theorem close_pair (he : Safe P b A E) (hc : Safe P b A C)
    (hp : Slice P p (fun x => E x-C x) c)
    (hx : x ∈ P.dom) (hx' : x.c = c) : Close x (p-b) E C :=
  close_of_slice H.fee (he.wage.hol H.width hx) (hc.wage.hol H.width hx)
    fun y hy hy' => hp y (H.width.buffered hx hy) (hy'.trans hx')

theorem close (hc : Safe P b A C) (hx : x ∈ P.dom) : Close x (9e9*b-b) C A :=
  H.close_pair hc H.safe (fun _ hy _ => hc.small _ hy) hx rfl

theorem near (hc : Safe P b A C) (hx : x ∈ P.dom) : Near b A x C :=
  (H.close hc hx).near (by price [H.fee])

theorem stable (he : Safe P b A E) (hc : Safe P b A C)
    (hp : Slice P p (fun x => E x-C x) c) :
    Slice P (p-303*b) (fun x => (E.push g).jet x - (C.push g).jet x) c :=
  fun _ hx hx' => ((H.cinema hx).compare (H.cinema hx) (H.near he hx) (H.near hc hx)
    (H.close_pair he hc hp hx hx') (fun z _ => by zprice []) (by rarith)).fst

end Stage

section
variable {M : Label K → Param}
variable {Y : Label K → Cell}

private theorem wage_u (h : Wage P M) :
    Wage P (fun x => (M x).u) :=
  h.fst.fst.snd.fst.sub h.fst.snd.snd.snd

private theorem wage_eval (h : Wage P M) (k : Wage P Y) :
    Wage P (fun x => (M x).φ (Y x)) :=
  (k.fst.add (k.snd.fst.mul (wage_u h))).add (k.snd.snd.mul h.fst.fst.snd.snd)

private theorem wage_j (h : Wage P M) :
    Wage P (fun x => (M x).j) :=
  (Wage.const 1).add (wage_eval h h.snd.fst.fst)

private theorem wage_short [ArcTheory] (h : Wage P M)
    (he : ∀ x ∈ P.dom, ExactPrice 0 (M x).j) :
    Wage P (fun x => (M x).short) := by
  have hc := h.fst.fst.fst.sub (wage_eval h h.snd.fst.snd)
  have hp := h.fst.fst.snd.snd.add h.fst.snd.snd.fst
  exact (hc.div (wage_j h) he).pair ((wage_u h).pair (hp.div (wage_j h) he))

private theorem wage_graph [ArcTheory] (H : Stage P b A f g) (h : Wage P M)
    (he : ∀ x ∈ P.dom, M x ∈ disc (100*b) (reel A x 0)) :
    Wage P (fun x => g (src x (M x))) := by
  have hd x hx := (H.cinema hx).focus.src_disc x (he x hx)
  have hs := wage_short h fun x hx => (H.cinema hx).focus.scale (he x hx)
  constructor
  · have hl := hs.lifts
    exact H.graph.comp ((hl.fst.pair LiftsOn.id.snd).pair hl.snd)
      fun x hx => ⟨x,hx,hd x hx⟩
  · intro a ha
    have hz := hs.arc ha
    exact H.probe ha ((hz.fst.pair ha.arc.snd).pair hz.snd) fun _ ht => hd _ (ha.maps ht)
  · intro x y hp
    have heq : ((src x (M x)).1+(y-x),(src x (M x)).2) = src y (M y) := by
      rw [h.eq hp]
      simp [src, Label.atC, Prod.ext_iff, show x.1 = y.1 from H.pair hp]
    rw [← H.shift hp _ (hd x hp.left),heq]

end

theorem Stage.terrace [ArcTheory] [TransferTheory] [FilterTheory]
    (H : Stage P b A f g) (hc : Safe P b A C) :
    Terrace P (100*b) (-(b+b)) (C.push g) where
  trace _ hx := (H.cinema hx).trace (H.near hc hx)
  wage {n} hn := by
    simp only [← tape_reel]
    have hd := hc.wage.dif H.width
    have h : Wage P (fun x => reel C x n) :=
      ((H.c_wage.pair (Wage.const n)).pair hc.wage).pair
        (((hd _).pair (hd _)).pair (hd _))
    exact (wage_eval h h.snd.snd).add ((wage_j h).mul
      (wage_graph H h fun _ hx => (H.near hc hx).maps hn))

/-! ## Exact tape differential

Now compute the differential in form adapted to the gauge interpretation.
The same vector field on labels arises in both Euler's identity for the
Hamiltonian and its differential.
-/

def wind (w : NK) : Label K := (0,0,w,1)

/-- Extend angular coefficients to the transport mix. -/
def turn (w : NK) (t a b : Cell) : Cell := t + w.1 • a + w.2 • b

def Param.mix (R : Param) (w : NK) := turn w R.Yt R.Yθ R.Yψ

namespace Tape

variable (g : Graph) (x : Label K) (R : Param)

abbrev dc : Cylinder K := (Label.dc,0)
def gc := difZ g (src x R) dc
def gu := difZ g (src x R) Cylinder.du
def gp := difZ g (src x R) Cylinder.dp

def drift : NK :=
  (g (src x R) - R.short.1 * gc g x R - R.short.2.2 * gp g x R,-gc g x R)

def load : NK :=
  (R.j * gu g x R + (R.mix (drift g x R)).2.1, gp g x R + (R.mix (drift g x R)).2.2)

private theorem eval_turn (w : NK) (t a b : Cell) :
    R.φ (turn w t a b) = R.φ t + w.1 * R.φ a + w.2 * R.φ b := by
  simp only [turn,Param.φ,Gauge.eval,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  karith

/-- Euler identity in mixed slots. -/
theorem euler (hj : R.j ≠ 0) :
    tape g x R = (drift g x R).1 - R.c * (drift g x R).2 +
      R.φ (R.mix (drift g x R)) + (R.n.2+R.G.2.1) * gp g x R := by
  have hc : R.short.1 * R.j = R.c - R.φ R.Yψ := div_mul_cancel₀ _ hj
  have hp : R.short.2.2 * R.j = R.n.2+R.G.2.1 := div_mul_cancel₀ _ hj
  rw [tape, Param.mix, eval_turn]
  have d₁ : (drift g x R).1 = g (src x R) - R.short.1 * gc g x R - R.short.2.2 * gp g x R := rfl
  rw [show (drift g x R).2 = -gc g x R from rfl]
  karith [d₁ * R.j,hc * gc g x R,hp * gp g x R,
    (show R.j = 1 + R.φ R.Yθ from rfl) * (drift g x R).1]

end Tape

/-- Differentiate affine evaluation (total). -/
theorem has_eval [Add X] [SMul K X] {x v : X}
    {Y : X → Cell} {u p : X → K} {dY : Cell} {du dp : K}
    (hY : HasDifZ Y x v dY) (hu : HasDifZ u x v du) (hp : HasDifZ p x v dp) :
    HasDifZ (fun y => Gauge.eval (Y y) (u y) (p y)) x v
      (Gauge.eval dY (u x) (p x)+(Y x).2.1*du+(Y x).2.2*dp) := by
  rw [Gauge.eval]
  rw [add_right_comm _ (dY.2.2 * p x),add_assoc _ (dY.2.1 * u x),add_assoc _ (dY.2.2 * p x)]
  exact (hY.fst.add (hY.snd.fst.mul hu)).add (hY.snd.snd.mul hp)

namespace Tape

private theorem has_quot [Add X] [SMul K X] {x v : X} {a b : X → K} {da db : K}
    (ha : HasDifZ a x v da) (hb : HasDifZ b x v db) (hn : b x ≠ 0) :
    ∃ dq, HasDifZ (fun y => a y / b y) x v dq ∧ b x*dq = da - (a x/b x)*db := by
  refine ⟨_,ha.div hb hn,?_⟩
  field_simp

variable (R S : Param)

private def dropY (Y dY : Cell) :=
  R.φ dY + Y.2.1*S.u + Y.2.2*S.n.2

private theorem drop_mix (w : NK) :
    dropY R S (R.mix w) (S.mix w) =
      dropY R S R.Yt S.Yt + w.1 * dropY R S R.Yθ S.Yθ + w.2 * dropY R S R.Yψ S.Yψ := by
  simp only [dropY,Param.mix,eval_turn]
  simp only [turn,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
  karith

private theorem has_u : HasDifZ Param.u R S S.u := by
  have i : HasDifZ (fun Q => Q) R S S := .id
  exact i.fst.fst.snd.fst.sub i.fst.snd.snd.snd

private theorem has_drop {Y : Param → Cell} {dY}
    (h : HasDifZ Y R S dY) :
    HasDifZ (fun Q => Q.φ (Y Q)) R S (dropY R S (Y R) dY) := by
  have i : HasDifZ (fun Q => Q) R S S := .id
  exact has_eval h (has_u R S) i.fst.fst.snd.snd

private theorem has_j : HasDifZ Param.j R S (dropY R S R.Yθ S.Yθ) := by
  have i : HasDifZ (fun Q => Q) R S S := .id
  have := (HasDifZ.const 1).add (has_drop R S (Y:=Param.Yθ) i.snd.fst.fst)
  rw [zero_add] at this
  exact this

private theorem has_src (x : Label K) (hj : R.j ≠ 0) :
    ∃ a d : K, HasDifZ (src x) R S (((a,0) : Label K),S.u,d) ∧
      R.j * a = S.c - dropY R S R.Yψ S.Yψ - R.short.1 * dropY R S R.Yθ S.Yθ ∧
      R.j * d = S.n.2+S.G.2.1 - R.short.2.2 * dropY R S R.Yθ S.Yθ := by
  have i : HasDifZ (fun Q => Q) R S S := .id
  have ψ := has_drop R S (Y:=Param.Yψ) i.snd.fst.snd
  obtain ⟨a,ha,ea⟩ := has_quot (i.fst.fst.fst.sub ψ) (has_j R S) hj
  obtain ⟨d,hd,ed⟩ := has_quot (i.fst.fst.snd.snd.add i.fst.snd.snd.fst) (has_j R S) hj
  exact ⟨a,d,(ha.pair (.const x.2)).pair ((has_u R S).pair hd),ea,ed⟩

variable [ArcTheory]

private theorem coord (hg : HolAt g (src x R)) (a l d : K) :
    difZ g (src x R) ((a,0),l,d) = a * gc g x R + l * gu g x R + d * gp g x R := by
  have he : (((a,0),l,d) : Cylinder K) = a • dc + l • Cylinder.du + d • Cylinder.dp := by
    simp [dc,Label.dc,Cylinder.du,Cylinder.dp,Prod.ext_iff]
  rw [he,hg.difZ_dir_add,hg.difZ_dir_add,hg.difZ_dir_smul,hg.difZ_dir_smul,hg.difZ_dir_smul]
  rfl

private theorem initial (hg : HolAt g (src x R)) (hj : R.j ≠ 0) :
    difZ (tape g x) R S =
      gc g x R * S.c + R.j*gu g x R*S.u + gp g x R*(S.n.2+S.G.2.1) +
      dropY R S (R.mix (drift g x R)) (S.mix (drift g x R)) := by
  obtain ⟨a,d,h,ea,ed⟩ := has_src R S x hj
  have i : HasDifZ (fun Q => Q) R S S := .id
  have ht := has_drop R S (Y:=Param.Yt) i.snd.snd
  have e := (ht.add ((has_j R S).mul (h.comp hg))).difZ
  change difZ (tape g x) R S = _ at e
  rw [e,coord R hg,drop_mix,drift]
  dsimp only
  karith [ea * gc g x R,ed * gp g x R]

theorem differential (hg : HolAt g (src x R)) (hj : R.j ≠ 0) :
    difZ (tape g x) R S =
      -(drift g x R).2 * S.c +
      (load g x R).1 * S.u + (load g x R).2 * S.n.2 +
      gp g x R * S.G.2.1 + R.φ (S.mix (drift g x R)) := by
  rw [initial R S hg hj,dropY,load,show (drift g x R).2 = -gc g x R from rfl]
  dsimp only
  karith

end Tape

namespace Cinema

open Tape
variable [ArcTheory] {n : NK} (H : Cinema b A x g)
include H

theorem hol_drift : Hol (drift g x) (disc (100*b) (reel A x 0)) := by
  have hf := H.focus
  intro a ha hm
  have hs := (hf.hol_src x).arc ha hm
  have hd := (hf.src_disc x).comp hm
  have hg := H.graph.hol.arc hs hd
  have hc := H.graph.hol.arc_difZ (.disc ..) hs (.const dc) hd
  have hp := H.graph.hol.arc_difZ (.disc ..) hs (.const Cylinder.dp) hd
  exact ((hg.sub (hs.fst.fst.mul hc)).sub (hs.snd.snd.mul hp)).pair hc.neg

private theorem normal (hn : n ∈ disc (100*b) 0) (v : NK) :
    difZ (fun n => A.push g (x,n)) n v =
      (load g x (reel A x n)).1 * v.1 + (load g x (reel A x n)).2 * v.2 := by
  have hR : reel A x n ∈ disc (100*b) (reel A x 0) := Near.self.maps hn
  have hg := H.graph.hol.at_disc (H.focus.src_disc x hR)
  let S : Param := (((0,v),0),0)
  have hs : HasDifZ (reel A x) n v S :=
    (((HasDifZ.const _).pair .id).pair (.const _)).pair (.const _)
  simp only [← tape_reel]
  rw [(hs.comp (H.cash.hol.at_disc hR)).difZ,differential _ _ hg (H.focus.scale hR).ne_zero]
  have hm (w : NK) : S.mix w = 0 := by
    change 0 + w.1 • 0 + w.2 • 0 = (0 : Cell)
    rw [smul_zero,smul_zero,add_zero,add_zero]
  have eu : S.u = v.1 := sub_zero _
  have ez (R : Param) : R.φ 0 = 0 := by simp [Param.φ,Gauge.eval]
  rw [hm,ez,eu,show S.c = 0 from rfl,show S.G.2.1 = 0 from rfl,mul_zero,mul_zero,zero_add,
    add_zero,add_zero]

theorem load_eq (hn : n ∈ disc (100*b) 0) :
    load g x (reel A x n) = (A.push g).slope (x,n) := by
  rw [slope_eq,H.normal hn,H.normal hn]
  simp

end Cinema

/-! ## Transport identity

For a variation fed into the tape by a gauge `Y`, we find the transport
of `Y` evaluated in our normal slots. Specializing this to the variation
by the inclination derivative of baseline gauge, we obtain transport
of the `ψ` face angle. The `θ` angle then follows by Euler.
-/

/-- Evaluate an affine variation at fixed target normal. -/
def mark (A Y : Gauge) (n : NK) (x : Label K) :=
  (reel A x n).φ (Y x)

/-- Tape input variation (with an inclination change `δ`). -/
def vary (x : Label K) (δ : K) (Y : Gauge) : Param :=
  (((δ,0),Y x),(difZ Y x Label.dθ, difZ Y x Label.dψ),difZ Y x Label.dt)

/-- Tape drift at actual input. -/
def gust (g : Graph) (A : Gauge) (x : Label K) (n : NK) :=
  Tape.drift g x (reel A x n)

section
variable [ArcTheory] {Y : Gauge} {n : NK}

theorem dif_wind (ha : HolAt A x) (w : NK) :
    difZ A x (wind w) = turn w (difZ A x Label.dt) (difZ A x Label.dθ) (difZ A x Label.dψ) := by
  have h : wind w = Label.dt + w.1 • Label.dθ + w.2 • Label.dψ := by
    simp [wind,Label.dt,Label.dθ,Label.dψ]
  rw [h,ha.difZ_dir_add,ha.difZ_dir_add,ha.difZ_dir_smul,ha.difZ_dir_smul]
  rfl

private theorem has_mark (ha : HolAt A x) (hy : HolAt Y x) (n : NK) (w : NK) :
    HasDifZ (mark A Y n) x (wind w)
      ((reel A x n).φ (difZ Y x (wind w)) -
        Y.b x * ((reel A x n).mix w).2.2) := by
  have h := has_eval (hy.hasDifZ (wind w))
    ((HasDifZ.const n.1).sub (ha.hasDifZ (wind w)).snd.snd) (HasDifZ.const n.2)
  rw [mul_zero,add_zero,zero_sub,mul_neg,← sub_eq_add_neg,dif_wind ha] at h
  exact h

private theorem has_mark' (ha : HolAt A x) (hy : HolAt Y x) (n : NK) (w : NK) :
    HasDifZ (mark A Y n) x (wind w) (difZ (mark A Y n) x (wind w)) := by
  have h := has_mark ha hy n w
  rw [h.difZ]
  exact h

open Tape

omit [ArcTheory] in
private theorem gust_gp (g : Graph) (A : Gauge) (x : Label K) (n : NK) :
    (load g x (reel A x n)).2 = gp g x (reel A x n) + ((reel A x n).mix (gust g A x n)).2.2 := rfl

theorem Cinema.variation (H : Cinema b A x g)
    (ha : HolAt A x) (hy : HolAt Y x) (hn : n ∈ disc (100*b) 0) (δ : K) :
    difZ (tape g x) (reel A x n) (vary x δ Y) =
      -(gust g A x n).2 * δ + difZ (mark A Y n) x (wind (gust g A x n)) +
        ((A.push g).slope (x,n)).2 * Y.b x - ((A.push g).slope (x,n)).1 * Y.d x := by
  have hR : reel A x n ∈ disc (100*b) (reel A x 0) := Near.self.maps hn
  have hg := H.graph.hol.at_disc (H.focus.src_disc x hR)
  rw [differential _ _ hg (H.focus.scale hR).ne_zero,
    (has_mark ha hy n _).difZ,dif_wind hy,← H.load_eq hn,gust_gp]
  rw [show Tape.drift g x (reel A x n) = gust g A x n from rfl]
  rw [show (vary x δ Y).u = 0 - Y.d x from rfl]
  have e (w : NK) :
      (vary x δ Y).mix w = turn w (difZ Y x Label.dt) (difZ Y x Label.dθ) (difZ Y x Label.dψ) :=
    rfl
  rw [e,show (vary x δ Y).n.2 = 0 from rfl,show (vary x δ Y).c = δ from rfl,
    show (vary x δ Y).G.2.1 = Y.b x from rfl]
  karith

private theorem Cinema.euler_zero (H : Cinema b A x g) (ha : HolAt A x) :
    A.push g (x,0) =
      (gust g A x 0).1 - x.c * (gust g A x 0).2 +
        difZ (mark A A 0) x (wind (gust g A x 0)) + A.b x * ((A.push g).slope (x,0)).2 := by
  rw [← tape_reel,euler g x _ H.focus.j.ne_zero,
    show drift g x (reel A x 0) = gust g A x 0 from rfl,
    show (reel A x 0).n.2 = 0 from rfl,
    show (reel A x 0).G.2.1 = A.b x from rfl,
    show (reel A x 0).c = x.c from rfl,
    (has_mark ha ha _ _).difZ,← H.load_eq mem_disc_self,gust_gp]
  have e : difZ A x (wind (gust g A x 0)) = (reel A x 0).mix (gust g A x 0) := dif_wind ha _
  rw [e]
  karith

def shade (A : Gauge) : Gauge := fun x => difZ A x Label.dc

private theorem reel_dc (ha : HolAt A x) :
    HasDifZ (fun y => reel A y 0) x Label.dc (vary x 1 (shade A)) := by
  have i : HasDifZ (fun x => x) x Label.dc Label.dc := .id
  have d v : HasDifZ (fun y => difZ A y v) x Label.dc (difZ (shade A) x v) := by
    have h := (ha.holAt_difZ_const v).hasDifZ Label.dc
    rw [ha.difZ_comm] at h
    exact h
  exact ((i.fst.pair (.const _)).pair (ha.hasDifZ _)).pair (((d _).pair (d _)).pair (d _))

private theorem Cinema.dc_eq (H : Cinema b A x g) (ha : HolAt A x) :
    difZ (fun y => A.push g (y,0)) x Label.dc =
      -(gust g A x 0).2 + difZ (mark A (shade A) 0) x (wind (gust g A x 0)) +
      ((A.push g).slope (x,0)).2 * (shade A).b x -
      ((A.push g).slope (x,0)).1 * (shade A).d x := by
  have h : difZ (fun y => A.push g (y,0)) x Label.dc =
      difZ (tape g x) (reel A x 0) (vary x 1 (shade A)) := by
    refine (((reel_dc ha).comp H.cash.holAt).congr_line (.of_forall fun t => ?_)).difZ
    rw [← tape_reel]
    have : (x+t • Label.dc).2 = x.2 := by
      change x.2 + t • 0 = _
      rw [smul_zero,add_zero]
    simp only [tape,src,Label.atC,this]
  have hs : HolAt (shade A) x := ha.holAt_difZ_const _
  rw [h,H.variation ha hs mem_disc_self,mul_one]

private theorem face_dif (ha : HolAt A x) (w : NK) :
    difZ A.face x (wind w) =
      wind (w.1 + (difZ (mark A A 0) x (wind w) -
        x.c * difZ (mark A (shade A) 0) x (wind w)),
        w.2 - difZ (mark A (shade A) 0) x (wind w)) := by
  have ef : A.face = fun y => y.atAng
      (y.θ + (mark A A 0 y - y.c * mark A (shade A) 0 y))
      (y.ψ - mark A (shade A) 0 y) := by
    funext y
    rw [Gauge.face,Gauge.dest,show ((0 : NK).2) = 0 from rfl,zero_mul,sub_zero]
    rfl
  have i : HasDifZ (fun x => x) x (wind w) (wind w) := .id
  have a := i.snd.snd.fst
  have h := has_mark' ha (show HolAt (shade A) x from ha.holAt_difZ_const _) 0 w
  have h₁ := a.fst.add ((has_mark' ha ha 0 w).sub (i.fst.mul h))
  rw [show (wind w).1 = 0 from rfl,zero_mul,zero_add] at h₁
  rw [ef]
  exact (i.fst.pair (i.snd.fst.pair ((h₁.pair (a.snd.sub h)).pair i.snd.snd.snd))).difZ

theorem Cinema.transport (H : Cinema b A x g) (ha : HolAt A x) :
    ∃ a d : K,
      difZ A.face x (wind (gust g A x 0)) = wind (a,d) ∧
      a = A.push g (x,0) + x.c * d - A.b x * ((A.push g).slope (x,0)).2 ∧
      d = -difZ (fun y => A.push g (y,0)) x Label.dc +
        ((A.push g).slope (x,0)).2 * (shade A).b x - ((A.push g).slope (x,0)).1 * (shade A).d x := by
  refine ⟨_,_,face_dif ha _,?_,?_⟩
  · karith [H.euler_zero ha]
  · karith [H.dc_eq ha]

theorem Cinema.gust_hol (H : Cinema b A x g) :
    Hol (gust g A x) (disc (100*b) 0) :=
  H.hol_drift.comp (reel_hol ..) Near.self.maps

end

namespace Stage
variable (H : Stage P b A f g)
include H

private theorem face_X (hx : x ∈ P.dom) : f.X (A.face x) = f.X x := by
  have he : f (A.face x) = f x := H.toric x hx _ _
  have hd : difZ f (A.face x) Label.dc = difZ f x Label.dc := by
    apply difZ_congr_line
    filter_upwards [(limZ_line x Label.dc).tendsto.eventually_mem
      (disc_mem_nhdsZ b)] with t ht
    exact H.toric _ (H.width.buffered hx ht) _ _
  simp only [Note.X,Note.ω,Note.Ω,he,hd]
  rfl

theorem value_small (hx : x ∈ P.dom) :
    Price (1e10*b) (A.push g (x,0)-f x) := (H.jet _ hx).fst

theorem slope_small (hx : x ∈ P.dom) :
    Price (1e10*b) ((A.push g).slope (x,0)) := by
  have : Price (1e10*b) ((A.push g).slope (x,0)-0) := (H.jet _ hx).snd
  rwa [sub_zero] at this

variable [ArcTheory] [TransferTheory] [FilterTheory]

private theorem dc_small (hx : x ∈ P.dom) :
    Price (1e10*b-b) (difZ (fun y => A.push g (y,0)) x Label.dc - difZ f x Label.dc) := by
  have hn := H.note.hol H.width hx
  have hv : Cash b x (1e10*b) (fun y => A.push g (y,0)-f y) :=
    ⟨((H.terrace H.safe).base.hol H.width hx).sub hn,
      fun _ hy => H.value_small (H.width.buffered hx hy)⟩
  exact (hv.dsub hn (by zprice [])).price

/-- The drift of the tape pushes forward to the toric drift, up to
an error as small as the baseline mismatch (minus one width fee). -/
theorem gust_error (hx : x ∈ P.dom) :
    let v := difZ A.face x (wind (gust g A x 0)) - f.X (A.face x)
    v.c = 0 ∧ Price (1e10*b-b) v := by
  obtain ⟨a,d,hw,ha,hd⟩ := (H.cinema hx).transport (H.cash hx).holAt
  rw [hw,H.face_X hx]
  have hy : Price (0-b) (shade A x) := ((H.cash hx).dif (by zprice [])).price
  have hs := H.slope_small hx
  have h₂ : Price (1e10*b-b) (d-f.Ω x) := by
    rw [hd,Note.Ω,sub_right_comm,add_sub_right_comm,neg_sub_neg]
    exact ((H.dc_small hx).sub_symm.add ((hs.snd.mul hy.snd.fst).mono (by rarith))).sub
      ((hs.fst.mul hy.snd.snd).mono (by rarith))
  have h₁ : Price (1e10*b-b) (a-f.ω x) := by
    rw [ha,show f.ω x = f x + x.c * f.Ω x from by rw [Note.ω,Note.Ω,mul_neg,sub_eq_add_neg]]
    rw [sub_right_comm,add_sub_add_comm,← mul_sub]
    exact (((H.value_small hx).mono (by rarith [H.fee])).add
      (((H.small x hx).mul h₂).mono (by rarith))).sub
        (((H.price x hx).snd.fst.mul hs.snd).mono (by rarith [H.fee]))
  simp only [Note.X,wind,Prod.mk_sub_mk,sub_self]
  exact ⟨trivial,.pair .zero (.pair .zero (.pair (h₁.pair h₂) .zero))⟩

end Stage

/-! ## Mixed variations and linearization -/

/-- Add this to the gauge to vary by `v + normal · w`
in baseline target slots. -/
def mix (A : Gauge) (v : Note) (w : Label K → NK) : Gauge :=
  fun x => (v (A.face x) + (w (A.face x)).1 * A.d x,w (A.face x))

theorem mark_mix (A : Gauge) (v : Note) (w : Label K → NK) (n : NK) (x : Label K) :
    mark A (mix A v w) n x =
      v (A.face x) + (w (A.face x)).1*n.1 + (w (A.face x)).2*n.2 := by
  change v (A.face x) + (w (A.face x)).1 * A.d x +
    (w (A.face x)).1 * (n.1 - A.d x) + (w (A.face x)).2*n.2 = _
  karith

private def ride [Sub B] [SMul K B] [Prices B]
    (g : Graph) (A : Gauge) (u : Label K → B) (x : Label K) (n : NK) :=
  difZ (fun y => u (A.face y)) x (wind (gust g A x n))

private def movement (g : Graph) (A : Gauge)
    (v : Note) (w : Label K → NK) (x : Label K) (n : NK) :=
  ride g A v x n + (ride g A w x n).1*n.1 + (ride g A w x n).2*n.2 +
    ((A.push g).slope (x,n)).2 * (w (A.face x)).1 -
    ((A.push g).slope (x,n)).1 * (w (A.face x)).2

variable {v : Note} {w : Label K → NK}

namespace Stage
variable (H : Stage P b A f g)
include H

theorem mix_wage (hv : Wage P v) (hw : Wage P w) : Wage P (mix A v w) :=
  ((hv.pull H.foot.forward).add ((hw.pull H.foot.forward).fst.mul H.gauge.snd.snd)).pair
    (hw.pull H.foot.forward)

theorem mix_small (hv : Slice P p v c) (hw : Slice P p w c) :
    Slice P p (mix A v w) c := by
  intro x hx hx'
  have hu := hw _ (H.face_mem hx) hx'
  exact ((hv _ (H.face_mem hx) hx').add ((hu.fst.mul (H.price x hx).snd.snd).mono
    (by rarith))).pair hu

variable [ArcTheory]

section
variable {T : Type} [Reps B T] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {u : Label K → B}

private theorem hol_ride (hu : Wage P u) (hx : x ∈ P.dom) :
    Hol (ride g A u x) (disc (100*b) 0) := by
  intro a ha hm
  have hw := (H.cinema hx).gust_hol.arc ha hm
  exact ((hu.pull H.foot.forward).hol H.width hx).arc_difZ (.disc ..)
    (.const x) (.pair (.const 0) (.pair (.const 0) (hw.pair (.const 1)))) (fun _ _ => mem_disc_self)

private theorem ride_close [TransferTheory] [FilterTheory]
    (hu : Wage P u) (hs : Slice P p u c)
    (hx : x ∈ P.dom) (hx' : x.c = c) :
    Price (p+7e9*b) (ride g A u x 0 - difZ u (A.face x) (f.X (A.face x))) := by
  have hh := hu.hol H.width (H.face_mem hx)
  have ha := hh.at_disc mem_disc_self
  obtain ⟨hc,he⟩ := H.gust_error hx
  rw [ride,ha.difZ_comp (H.face_hol hx),← ha.difZ_dir_sub]
  exact (slice_dif hh (fun y hy hy' => hs y (H.width.buffered (H.face_mem hx) hy)
    (hy'.trans hx')) hc he).mono (by price [H.fee])

end

private theorem mark_move (hv : Wage P v) (hw : Wage P w) (hx : x ∈ P.dom) (n : NK) :
    difZ (mark A (mix A v w) n) x (wind (gust g A x n)) =
      ride g A v x n + (ride g A w x n).1*n.1 + (ride g A w x n).2*n.2 := by
  have ht := ((hv.pull H.foot.forward).holAt H.width hx).hasDifZ (wind (gust g A x n))
  have hr := ((hw.pull H.foot.forward).holAt H.width hx).hasDifZ (wind (gust g A x n))
  have hs := (ht.add (hr.fst.mul (.const n.1))).add (hr.snd.mul (.const n.2))
  rw [mul_zero,mul_zero,add_zero,add_zero] at hs
  rw [funext (mark_mix A v w n)]
  exact hs.difZ

end Stage

/-- Perturbation data with estimate on one slice. -/
structure Step (P : ScheduleZ (Label K)) (b : ℝ) (A E C : Gauge)
    (v : Note) (w : Label K → NK) (c : K) (p : ℝ) : Prop where
  after : Safe P b A E
  before : Safe P b A C
  eqn : (fun x => E x-C x) = mix A v w
  value : Wage P v
  normal : Wage P w
  v_small : Slice P p v c
  w_small : Slice P p w c

namespace Stage
variable (H : Stage P b A f g) [ArcTheory]
include H

private theorem response (h : Step P b A E C v w c p) (hx : x ∈ P.dom)
    {n : NK} (hn : n ∈ disc (100*b) 0) :
    difZ (tape g x) (reel A x n) (reel E x n-reel C x n) = movement g A v w x n := by
  have hd := (h.after.wage.holAt H.width hx).difZ_sub (h.before.wage.holAt H.width hx)
  have heq : reel E x n-reel C x n = vary x 0 (mix A v w) := by
    rw [← h.eqn]
    simp only [reel,vary,Prod.mk_sub_mk,hd,sub_self]
    rfl
  rw [heq,(H.cinema hx).variation (H.cash hx).holAt
    ((H.mix_wage h.value h.normal).holAt H.width hx) hn,H.mark_move h.value h.normal hx,
    mul_zero,zero_add]
  rfl

variable [TransferTheory] [FilterTheory]

private theorem movement_hol (hv : Wage P v) (hw : Wage P w) (hx : x ∈ P.dom) :
    Hol (movement g A v w x) (disc (100*b) 0) := by
  have hr := H.hol_ride hw hx
  have hs := ((H.terrace H.safe).slope.trace x hx).hol
  exact ((((H.hol_ride hv hx).add (hr.fst.mul Hol.id.fst)).add
    (hr.snd.mul Hol.id.snd)).add (hs.snd.mul (.const _))).sub (hs.fst.mul (.const _))

private theorem error (h : Step P b A E C v w c p) (hx : x ∈ P.dom) (hx' : x.c = c) :
    Cash (100*b) 0 (p+8e9*b) (fun n =>
      E.push g (x,n) - C.push g (x,n) - movement g A v w x n) := by
  refine ⟨(((H.terrace h.after).trace x hx).hol.sub
    ((H.terrace h.before).trace x hx).hol).sub (H.movement_hol h.value h.normal hx),
    fun n hn => ?_⟩
  have hd : Slice P p (fun x => E x-C x) c := h.eqn.symm ▸ H.mix_small h.v_small h.w_small
  rw [← H.response h hx hn,← tape_reel,← tape_reel]
  exact (((H.cinema hx).cash.center (Near.self.maps hn)).secant (by price [H.fee])
    (H.close h.before hx n) (H.close h.after hx n)
    (H.close_pair h.after h.before hd hx hx' n)).mono (by price [H.fee])

/-- Value linearization with gain. -/
theorem change_value (h : Step P b A E C v w c p) :
    Slice P (p+7e9*b) (fun x => E.push g (x,0) - C.push g (x,0) -
      difZ v (A.face x) (f.X (A.face x))) c := by
  intro x hx hx'
  have he := (H.error h hx hx').price
  have hc := H.ride_close h.value h.v_small hx hx'
  have hs := H.slope_small hx
  have hw := h.w_small _ (H.face_mem hx) hx'
  dsimp only
  rw [← sub_add_sub_cancel _ (movement g A v w x 0)]
  refine (he.mono (by price [H.fee])).add ?_
  simp only [movement,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero]
  rw [sub_right_comm, add_sub_right_comm]
  exact (hc.add ((hs.snd.mul hw.fst).mono (by price [H.fee]))).sub
    ((hs.fst.mul hw.snd).mono (by price [H.fee]))

private theorem movement_dif (hw : Wage P w) (hx : x ∈ P.dom) (u : NK) :
    difZ (movement g A 0 w x) 0 u =
      (ride g A w x 0).1 * u.1 + (ride g A w x 0).2 * u.2 +
        (df (A.push g).slope u (x,0)).2 * (w (A.face x)).1 -
        (df (A.push g).slope u (x,0)).1 * (w (A.face x)).2 := by
  have he : ride g A (0 : Note) x = fun _ => 0 := by
    funext n
    exact (HasDifZ.const 0).difZ
  have hv := ((H.hol_ride hw hx).at_disc mem_disc_self).hasDifZ u
  have hs := ((H.terrace H.safe).slope.trace x hx).holAt.hasDifZ u
  have i : HasDifZ (fun y => y) 0 u u := .id
  have hd := ((((hv.fst.mul i.fst).add (hv.snd.mul i.snd)).add
    (hs.snd.mul (.const (w (A.face x)).1))).sub (hs.fst.mul (.const (w (A.face x)).2))).difZ
  simp only [Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add,add_zero] at hd
  unfold movement
  simp only [he,zero_add,df_eq]
  exact hd

private theorem movement_star (hw : Wage P w) (hx : x ∈ P.dom) :
    (difZ (movement g A 0 w x) 0 e₁, difZ (movement g A 0 w x) 0 e₂) =
      ride g A w x 0 + ((A.push g).hess x).star.mul (w (A.face x)) := by
  rw [H.movement_dif hw hx,H.movement_dif hw hx]
  simp only [e₁,e₂,mul_one,mul_zero,zero_add,add_zero,sub_eq_add_neg,add_assoc,← neg_mul]
  rfl

/-- Normal linearization, on pure-normal variations, with gain. -/
theorem change_slope (h : Step P b A E C 0 w c p) :
    Slice P (p+7e9*b) (fun x => (E.push g).slope (x,0) - (C.push g).slope (x,0) -
      (difZ w (A.face x) (f.X (A.face x)) + ((A.push g).hess x).star.mul (w (A.face x)))) c := by
  intro x hx hx'
  dsimp only
  have hc := H.ride_close h.normal h.w_small hx hx'
  have hd {u} (hu : Price 0 u) : Price (p+7e9*b)
      (df (E.push g) u (x,0) - df (C.push g) u (x,0) - difZ (movement g A 0 w x) 0 u) := by
    rw [df_eq,df_eq,← ((H.terrace h.after).trace x hx).holAt.difZ_sub
      ((H.terrace h.before).trace x hx).holAt]
    exact ((H.error h hx hx').dsub (H.movement_hol h.value h.normal hx) hu).price.mono
      (by price [H.fee])
  rw [← sub_add_sub_cancel _ (difZ (movement g A 0 w x) 0 e₁,
    difZ (movement g A 0 w x) 0 e₂)]
  refine Price.add ((hd (by zprice [])).pair (hd (by zprice []))) ?_
  rw [H.movement_star h.normal hx,add_sub_add_right_eq_sub]
  exact hc

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Engine
