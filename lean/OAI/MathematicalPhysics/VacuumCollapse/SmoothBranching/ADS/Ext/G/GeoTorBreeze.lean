module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorTune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Regularity tubes for the optical operator

Make day-level regularity and denominator conditions available
to residual estimates in the AdS iteration. The setting
`Stage.Optics` is also useful before a full day's data have been
established.

* `Tor.Gate`: conditions on arguments to the null root;
  stability and estimates.
* `Stage.Optics.tunnel`: evaluate the optical operator at
  perturbed inputs, jointly on the reel and in the other inputs.
* Nominal linearization: `edge`, `flight`, `velocity`.
* Safety for nearby seeds: `optSafe`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix KArith RealArith

open ZoomCalc Set
open scoped FastAdd
open scoped Matrix FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

namespace Tor

def radicand (G : KMat 4 4) (p : KV 3) : K :=
  let v := ktx 0 p
  (G⁻¹ *ᵥ v) 0 ^ 2 - G⁻¹ 0 0 * (v ⬝ᵥ (G⁻¹ *ᵥ v))

structure Gate (G : KMat 4 4) (p : KV 3) : Prop where
  metric : Price 0 G
  momentum : Price 0 p
  det : ExactPrice 0 G.det
  upper : ExactPrice 0 (G⁻¹ 0 0)
  disc_price : ExactPrice 0 (radicand G p)
  pos : 0 < radicand G p

variable [ArcTheory]

section
variable {A A₀ : Type} [Reps A A₀]
variable {P : Pad A} {g : A → KMat 4 4} {v : A → KV 3}

private theorem first (h : Fringe P 0 (fun x => (g x)⁻¹)) (k : Fringe P 0 v) :
    Fringe P 0 (fun x => (((g x)⁻¹ *ᵥ ktx 0 (v x)) 0, radicand (g x) (v x))) := by
  have e : Fringe P 0 (fun x => ktx 0 (v x)) :=
    (Star.zero.event ⟨fringe_light k,k.price⟩).fringe
  have u := (h.mulVec e).mono (zero_add _).ge
  unfold radicand
  simp only [sq]
  exact (u.apply 0).pair ((((u.apply 0).mul (u.apply 0)).mono (zero_add _).ge).sub
    (((h.entry 0 0).mul (e.dot u)).mono (by rarith)))

theorem fringe_root [ElemTheory] (h : Fringe P 0 g) (k : Fringe P 0 v)
    (m : ∀ x ∈ P.s, Gate (g x) (v x)) :
    Fringe P 0 (fun x => OpticK.root (g x) (v x)) :=
  let i := h.invMatrix (fun _ hx => (m _ hx).det.low)
  let u := first i k
  let d := (u.snd.sqrt (fun _ hx => (m _ hx).disc_price.low)).mono (zero_div _).ge
  ((u.fst.sub d).div (i.entry 0 0) (fun _ hx => (m _ hx).upper.low)).mono (sub_zero _).ge

end

section
variable {A A₀ B B₀ : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A A₀]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B B₀]

private theorem fan {f : A → B} {x : A} (h : Fringe (Mesh.disc 0 (disc 0 x)).pad 0 f)
    {y} (hy : y ∈ disc 0 x) : High 0 (f y - f x) :=
  (fringe_light h).high (Mesh.cozy_disc (fun _ hz => (disc_eq hz).subset))
    mem_disc_self hy

private theorem unit {f : A → B} {x : A} (h : Fringe (Mesh.disc 0 (disc 0 x)).pad 0 f)
    (k : ExactPrice 0 (f x)) {y} (hy : y ∈ disc 0 x) : ExactPrice 0 (f y) := by
  simpa only [add_sub_cancel] using k.add (fan h hy)

omit [ArcTheory] in
private theorem cone {x : A} (hx : Price 0 x) :
    Fringe (Mesh.disc 0 (disc 0 x)).pad 0 (fun y => y) :=
  Light.id.fringe fun _ hy => by
    simpa only [add_sub_cancel] using hx.add (mem_disc.mp hy).price

end

omit [ArcTheory] in
private theorem east {a b : K} (p : 0 < a) (l : Low 0 a) (h : High 0 (b-a)) :
    0 < b := by
  by_contra! hb
  have v : High 0 a := h.of_abs_le (by rw [abs_of_pos p]; karith [hb, neg_le_abs (b-a)])
  exact lt_irrefl _ (v.lt l)

namespace Gate
variable {G G' : KMat 4 4} {p p' : KV 3}

theorem near (h : Gate G p) (m : High 0 (G'-G)) (k : High 0 (p'-p)) :
    Gate G' p' :=
  let f := cone (h.metric.pair h.momentum)
  let d := f.fst.det.mono (mul_zero _).ge
  let i := f.fst.invMatrix (fun y hy => (unit (y := y) d h.det hy).low)
  let s := (first i f.snd).snd
  have t : (G',p') ∈ disc 0 (G,p) := m.pair k
  have a := f.price t
  have b := unit d h.det t
  have c := unit (i.entry 0 0) h.upper t
  have e := unit s h.disc_price t
  have j := fan s t
  ⟨a.1, a.2, b, c, e, east h.pos h.disc_price.low j⟩

def domain : Set (KMat 4 4 × KV 3) := {x | Gate x.1 x.2}

theorem cozy : (Mesh.disc 0 domain).Cozy :=
  Mesh.cozy_disc (fun _ hx _ hy => near hx (mem_disc.mp hy).fst (mem_disc.mp hy).snd)

variable [ElemTheory]

theorem fringe : Fringe (Mesh.disc 0 domain).pad 0 (fun x => OpticK.root x.1 x.2) :=
  let i := Light.id (r := 0) (S := domain)
  fringe_root (i.fst.fringe (fun _ hx => metric hx))
    (i.snd.fringe (fun _ hx => momentum hx)) (fun _ hx => hx)

theorem holAt (h : Gate G p) : HolAt (fun x => OpticK.root x.1 x.2) (G,p) :=
  fringe.holAt cozy h

theorem root (h : Gate G p) : HolAt (OpticK.root G) p :=
  h.holAt.comp ((HolAt.const G).pair .id)

theorem fringe_direction {v : KV 3} (hv : Price 0 v) :
    Fringe (Mesh.disc 0 domain).pad 0 (fun x => difZ (OpticK.root x.1) x.2 v) := by
  have d : Price 0 ((0 : KMat 4 4),v) := ⟨.zero,hv⟩
  refine ((fringe.diff cozy d).mono (sub_zero 0).ge).congr ?_
  intro x hx
  exact (((HasDifZ.const x.1).pair (HasDifZ.id (x := x.2) (v := v))).comp
    (holAt (G := x.1) (p := x.2) hx)).difZ.symm

end Gate
end Tor

/-! ## Stage assumptions -/

open Tor TS Porch AxK

/-- Background on the optical reel. Captures what we need from the
ground and seed here. Usually `e = s.ret`; we also allow other
apertures suitable for the linearized solver. -/
structure Stage.Optics (s : Stage) (g : KV 4 → KMat 4 4) (e : K) : Prop where
  good : s.Good
  stored : Stored 0 (σG/100) s.booth.spacePer g
  hues : s.Hues
  mem : e ∈ Icc 0 1
  safe {z} : z ∈ s.booth.Reel e →
    Safe s.booth.toTicks z (g (s.booth.seat z)) (gradTS s.seed.a z)

theorem Stage.optics [PorchTheory] {s : Stage} {g f e}
    (h : s.Good) (k : Ground s.booth g f e) (p : s.Hues) :
    s.Optics g e :=
  ⟨h,k.stored,p,k.mem,fun hz => (k.report.reel p ⟨le_rfl,k.mem.2⟩ _ hz).2⟩

theorem Day.Sound.optics [PorchTheory] {d : Day} (h : d.Sound) :
    d.toStage.Optics d.g d.ret :=
  Stage.optics h.good h.ground h.hues

namespace Stage.Optics

variable {s : Stage} {g : KV 4 → KMat 4 4} {e : K} {z : TS K}
variable (h : s.Optics g e)
include h

set_option quotPrecheck false
local notation "R" => s.booth.Reel e
local notation "dA" => gradTS s.seed.a
variable {r : ℝ}
local notation "M" => (Mesh.disc r R).pad

theorem plain : s.booth.Plain := Booth.plain_of_stage h.good h.hues

theorem abs_le : |e| ≤ 1 := by rw [abs_of_nonneg h.mem.1]; exact h.mem.2

theorem well (hz : z ∈ R) : z.Well := (h.plain.reel h.abs_le hz).well

private theorem color (hz : z ∈ R) : z ∈ s.booth.Band (-1/8) := by
  obtain ⟨δ,k,m⟩ := hz
  have p := ((Price.ofNat 8).mul_high k).mono (zero_add _).ge
  have a := (le_abs_self _).trans_lt p.abs_lt_mon
  rw [mon_zero] at a
  change 8 * δ < 1 at a
  exact Booth.band_mono h.good.ticks.scale_pos (by karith [a, h.mem.1]) m.1

variable [ArcTheory]

theorem generator (hr : σG/1000 ≤ r) : Fringe M 0 s.seed.a :=
  ((h.good.melody_a hr).mono (fun _ => h.well)).fringe

theorem grad_star (hr : σG/1000 ≤ r) : Star M r dA :=
  (((h.good.melody_a hr).grad (cozy_water (by rarith [hr]))).mono
    (fun _ => h.well)).star

theorem grad (hr : σG/1000 ≤ r) : Fringe M 0 dA :=
  (h.grad_star hr).fringe

theorem holAt_a (hz : z ∈ R) : HolAt s.seed.a z :=
  ((h.good.melody_a le_rfl).quiet (h.well hz)).hol

theorem cast (hz : z ∈ R) : (z.castTo s.seed.a).Well := by
  have p := (Prism.mom h.hues _ (h.color hz) 2).trans
    (pow_le_pow_left₀ h.good.ticks.slack_pos.le h.good.ticks.slack_le _)
  have y := (h.plain.reel h.abs_le hz).belt.y
  have w := h.well hz
  have c := w.crown
  refine ⟨crown_of_cos ?_ c.west c.unit (h.safe hz).cos.low c.py_price,
    w.r.add (((h.grad le_rfl).price hz).snd.snd.apply 1), w.pr⟩
  exact lt_of_le_of_lt (abs_add_le _ _) (by karith [p,y,pi_bounds.1])

variable [ElemTheory]

theorem metric (hr : σG/100 ≤ r) :
    Fringe M 0 (fun z => g (s.booth.seat z)) :=
  have k : Fringe (Mesh.disc r univ).pad 0 g :=
    .mesh h.stored.lift (fun _ _ => h.stored.price _) (fun _ _ => (h.stored.hol _).mono (disc_anti hr))
  k.comp ((h.plain.seat_light h.abs_le (by rarith [hr])).map (mapsTo_univ ..))

theorem jac (hr : 0 ≤ r) :
    Fringe M 0 (fun z => polarJac z.loc) :=
  (Light.id.loc.polarJac hr (fun _ hz => (h.well hz).r)).fringe

theorem sky (hr : σG/100 ≤ r) :
    Fringe M 0 (fun z => s.booth.sky g z.loc) :=
  let j := h.jac (r := r) (by rarith [hr])
  ((j.transpose.matMul (h.metric hr)).matMul j).mono (by rarith)

omit [ElemTheory] in
theorem old_momentum (hr : σG/1000 ≤ r) :
    Fringe M 0 (fun z => z.2.2 + (dA z).2.1) :=
  (Light.id.snd.snd.fringe (fun _ hz => (h.well hz).mom)).add (h.grad hr).snd.fst

theorem gate (hz : z ∈ R) :
    Gate (s.booth.sky g z.loc) (z.2.2 + (dA z).2.1) :=
  let k := h.safe hz
  have b := (h.sky le_rfl).price hz
  have p := (h.old_momentum le_rfl).price hz
  ⟨b,p,k.det,k.upper,k.discr_price,k.discr_pos⟩

omit [ElemTheory] in
theorem cast_near (hz : z ∈ R) {a : TS K} (k : High 0 (a - dA z)) :
    Well (z.1, z.2.1 + a.2.2, z.2.2) :=
  (h.cast hz).near (by
    change High 0 (z.1-z.1, z.2.1+a.2.2 - (z.2.1+(dA z).2.2), z.2.2-z.2.2)
    rw [sub_self, sub_self, add_sub_add_left_eq_sub]
    exact .pair .zero (.pair k.snd.snd .zero))

theorem gate_near (hz : z ∈ R) {m : KMat 4 4} {a : TS K}
    (hm : High 0 (m - g (s.booth.seat z))) (ka : High 0 (a - dA z)) :
    Gate (polarForm z m) (z.2.2 + a.2.1) := by
  let j := h.jac le_rfl
  refine (h.gate hz).near ?_ ?_
  · change High 0 (polarForm z m - polarForm z (g (s.booth.seat z)))
    rw [polarForm, polarForm, ← sub_mul, ← mul_sub]
    exact (((j.transpose.price hz).mul_high hm).mul_price (j.price hz)).mono (by rarith)
  · rw [add_sub_add_left_eq_sub]
    exact ka.snd.fst

theorem edge (hz : z ∈ R) :
    s.booth.Edge (s.booth.sky g) s.seed.a s.seed.hi z :=
  ⟨h.holAt_a hz, (h.gate hz).root, ((h.good.melody_target le_rfl).quiet (h.cast hz)).hol⟩

theorem flight (hz : z ∈ R) :
    Flight z (g (s.booth.seat z)) (dA z) (s.booth.arrow g s.seed.a s.seed.hi z) :=
  ⟨(h.edge hz).arrow_t, (h.edge hz).arrow_x⟩

theorem velocity (hr : σG/100 ≤ r) :
    Fringe M 0 (s.booth.arrow g s.seed.a s.seed.hi) := by
  have k : σG/1000 ≤ r := by rarith [hr]
  let c := cozy_water (r := r) (by rarith [hr])
  let x := ((h.good.melody_a k).castTo c).mono (S := water) (U := R)
    (fun _ => h.well)
  let b := (((h.good.melody_target k).grad c).comp (x.down (m := 997) (by decide)) (fun _ => h.cast))
  have a := ((h.sky hr).pair (h.old_momentum k)).map_disc (S := Gate.domain)
    (fun _ hz => h.gate hz)
  let p := fun i => (Gate.fringe_direction (price_ex i).snd.fst).comp a
  rw [s.booth.arrow_def]
  exact ((Fringe.const (.one (A := K))).pair ((Fringe.pi p).pair b.fringe.snd.fst.neg)).congr
    (fun _ hz => (Prod.ext (h.edge hz).arrow_t
      (Prod.ext (funext (h.edge hz).arrow_x) (h.edge hz).arrow_p)).symm)

omit h [ArcTheory] [ElemTheory] in
private theorem small {p : ℝ} (hp : 0 < p) {x : K} (k : Low 0 x) : mon p ≤ |x| :=
  (le_abs_self _).trans (((Price.mon _).high hp).abs_lt k).le

/-- Safety for a nearby seed. No identification of tick data needed
here: we compare the respective metric values at the respective seats. -/
theorem optSafe {t : Seed K} {p : ℝ} (hz : z ∈ R)
    (hm : High 0 (t.g (t.seat z) - g (s.booth.seat z)))
    (ka : High 0 (gradTS t.a z - dA z))
    (hp : 0 < p) :
    t.OptSafe (mon p) z :=
  let a := h.gate_near hz hm ka
  have d := small hp a.det.low
  have u := small hp a.upper.low
  have c := small hp (h.cast_near hz ka).crown.cos_low
  have l := (small hp a.disc_price.low).trans (abs_of_pos a.pos).le
  ⟨d, u, c, l⟩

/-! ## Perturbation tube -/

variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {u : I → TS K → K}

/-- Varying the raw loft varies the target regularly. -/
theorem goal (hr : σG/1000 ≤ r) (hu : Fringe (P.prod (Mesh.disc r water).pad) r (Function.uncurry u)) :
    Fringe (P.prod (Mesh.disc r water).pad) 0
      (fun x => s.booth.target (clean (s.seed.loft + u x.1)) x.2) := by
  have a := (h.good.melody_target hr).fringe
  have nn : 0 ≤ r := by rarith [hr]
  refine (a.right.add ((hu.clean_right nn).mono (sub_self _).ge)).congr ?_
  rintro ⟨i,y⟩ ⟨hi,hy⟩
  change (_ + clean s.seed.loft y) + clean (u i) y = _ + clean (s.seed.loft + u i) y
  rw [add_assoc, clean_add]
  · exact holAt_rehom (Well.foot hy).crown.unit.ne_zero ⟨_, h.good.ready.loft.hol _⟩
  · exact ((hu.rehom_right nn).fixLeft hi).holAt (cozy_water nn) (Well.foot hy)

/-- Evaluation with perturbations on an arbitrary pad. -/
theorem eval (hr : σG/100 ≤ r)
    (hu : Fringe (P.prod (Mesh.disc r water).pad) r (Function.uncurry u))
    {x : I → TS K} {m : I → KMat 4 4} {v : I → TS K}
    (hx : P.Map M x) (hm : Fringe P r m) (hv : Fringe P r v) :
    Fringe P 0 (fun i =>
      s.booth.klAlg (g (s.booth.seat (x i)) + m i)
        (clean (s.seed.loft + u i)) (x i) (dA (x i) + v i)) := by
  let a i := dA (x i) + v i
  let f i := g (s.booth.seat (x i)) + m i
  let y i : TS K := ((x i).1, (x i).2.1 + (a i).2.2, (x i).2.2)
  have pos : 0 < r := by rarith [hr]
  have k : σG/1000 ≤ r := by rarith [hr]
  have ka i (hi : i ∈ P.s) : High 0 (a i - dA (x i)) := by
    unfold a
    rw [add_sub_cancel_left]
    exact (hv.price hi).high pos
  have gate' i (hi : i ∈ P.s) :
      Gate (polarForm (x i) (f i)) ((x i).2.2 + (a i).2.1) :=
    h.gate_near (hx.maps hi)
      (by unfold f; rw [add_sub_cancel_left]; exact (hm.price hi).high pos)
      (ka i hi)

  let j := (h.jac pos.le).comp hx
  let gm : Fringe P 0 f := ((h.metric hr).comp hx).add (hm.mono pos.le)
  let gp : Fringe P 0 (fun i => polarForm (x i) (f i)) :=
    ((j.transpose.matMul gm).matMul j).mono (by rarith)
  let ga : Star P r a :=
    ((h.grad_star k).comp hx).plus ⟨fringe_light hv,(hv.mono pos.le).price⟩
  let X := (light_map_iff.mp hx).1
  let p := X.snd.snd.fringe fun _ hi => (h.well (hx.maps hi)).mom

  let ym : P.Map (Mesh.disc r water).pad y :=
    (X.fst.pair ((X.snd.fst.plus ga.toLight.snd.snd).pair X.snd.snd)).map
      (fun _ hi => h.cast_near (hx.maps hi) (ka _ hi))

  let H := (h.goal k hu).comp (.pair .id ym)
  exact ((fringe_root gp (p.add ga.fringe.snd.fst) gate').add ga.fringe.fst).sub H

omit h [ArcTheory] [ElemTheory] in
private theorem small_pair : Fringe (Pad.whole (disc r (0 : KMat 4 4 × TS K))) r (fun x => x) :=
  .whole .id (fun _ hx => by rw [mem_disc, sub_zero] at hx; exact hx.price) .id

/-- Evaluate the operator in a tube around the nominal jet, with a
parameter-dependent loft. -/
theorem tunnel (hr : σG/100 ≤ r)
    (hu : Fringe (P.prod (Mesh.disc r univ).pad) r (Function.uncurry u)) :
    Fringe (P.prod ((M).prod (Pad.whole (disc r (0 : KMat 4 4 × TS K))))) 0 (fun j =>
      s.booth.klAlg (g (s.booth.seat j.2.1) + j.2.2.1)
        (clean (s.seed.loft + u j.1)) j.2.1 (dA j.2.1 + j.2.2.2)) := by
  refine h.eval (P := P.prod ((M).prod (Pad.whole (disc r (0 : KMat 4 4 × TS K))))) hr ?_ Pad.Map.right.fst
    small_pair.right.right.fst small_pair.right.right.snd (u := fun j => u j.1)
  exact hu.comp (.pair Pad.Map.left.fst (Pad.Map.right.mono_right
    (Mesh.pad_mono (Mesh.disc_mono le_rfl (subset_univ _)))))

/-- The special case of a fixed loft. -/
theorem tube (hr : σG/100 ≤ r) {L : TS K → K}
    (hu : Fringe (Mesh.disc r univ).pad r L) :
    Fringe ((M).prod (Pad.whole (disc r (0 : KMat 4 4 × TS K)))) 0 (fun j =>
      s.booth.klAlg (g (s.booth.seat j.1) + j.2.1)
        (clean (s.seed.loft + L)) j.1 (dA j.1 + j.2.2)) :=
  h.eval hr (hu.restrict (Mesh.pad_mono (Mesh.disc_mono le_rfl (subset_univ _)))).right
    .left small_pair.right.fst small_pair.right.snd (u := fun _ => L)

theorem work (hr : σG/100 ≤ r) {m : KV 4 → KMat 4 4}
    (k : Fringe M r (fun z => m (s.booth.seat z))) :
    Fringe M 0 (s.booth.kl (g+m) s.seed.a s.seed.hi) := by
  have a := h.eval hr (u := fun _ => 0) (.const .zero) .id k (v := 0) (.const .zero)
  simp only [Pi.zero_apply, add_zero] at a
  exact a

theorem regular (hr : σG/100 ≤ r) :
    Fringe M 0 (s.booth.kl g s.seed.a s.seed.hi) := by
  simpa only [add_zero] using h.work hr (m := 0) (.const .zero)

end Stage.Optics

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
