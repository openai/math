module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.EdgeStamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.CatalystTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.Gear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Pool

/-!
Ignition (ADS gcompiler): finite jet tubes, incoming payments, and
construction of the daily base fields.

# Finite jet tubes

Part of the ignition argument. First we establish the finite jet
tubes of `Letter`. This gives access to variations in terms of
finite dimensional linear algebra; see also `Stamp` for the
details of that passage.

Then we use them to analyze the incoming checkpoint
(namespace `Ignite`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith

section
namespace Letter

open ZoomCalc Set
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

section Einstein

local notation "M" => Sq 4 K

variable {A A₀ : Type} [Reps A A₀] {P : Pad A}
    {g u : A → M} {dg : A → Fin 4 → M} {ddg : A → Fin 4 → Fin 4 → M}

private theorem half : Fringe P 0 (fun _ => (EE.half : K)) := by
  apply Fringe.const
  rw [EE.half, map_inv₀, map_ofNat]
  simpa only [map_inv₀, map_ofNat] using Price.real (2⁻¹)

private theorem christ {p q : ℝ} (hu : Fringe P p u) (hdg : Fringe P q dg) (i j k) :
    Fringe P (p+q) (fun a => EE.christ (u a) (dg a) i j k) := by
  rw [← zero_add (p+q)]
  unfold EE.christ
  exact half.mul (.sum fun b _ => (hu.entry i b).mul
    ((((hdg.apply j).entry k b).add ((hdg.apply k).entry j b)).sub ((hdg.apply b).entry j k)))

private theorem einstein (hg : Fringe P 0 g) (hu : Fringe P 0 u)
    (hdg : Fringe P (-4) dg) (hddg : Fringe P (-8) ddg) :
    Fringe P (-8) (fun a => EE.einstein (-3) (g a) (u a) (dg a) (ddg a)) := by
  have Γ' (i j k l) : Fringe P (-8)
      (fun a => EE.dChrist (u a) (dg a) (ddg a) i j k l) := by
    have inv : Fringe P (-4) (fun a => EE.linInv (u a) (dg a i)) :=
      ((hu.matMul (hdg.apply i)).matMul hu).neg.mono (by rarith)
    exact ((christ hu (hddg.apply i) j k l).mono (by rarith)).add
      ((christ inv hdg j k l).mono (by rarith))
  have Γ := christ hu hdg
  have ric : Fringe P (-8) (fun a => EE.ricci (u a) (dg a) (ddg a)) := by
    simp only [EE.ricci, EE.contract]
    refine .matrix fun j l => ?_
    simp only [Matrix.of_apply]
    refine .sum fun i _ => ?_
    simp only [EE.riemannUp, EE.curl, EE.wedge, Pi.add_apply]
    refine .add ((Γ' i i l j).sub (Γ' l i i j)) (.sum fun b _ => ?_)
    exact (((Γ i i b).mul (Γ b l j)).sub ((Γ i l b).mul (Γ b i j))).mono (by rarith)
  have sc : Fringe P (-8) (fun a => EE.scalar (u a) (dg a) (ddg a)) := by
    unfold EE.scalar EE.pair
    exact .sum fun i _ => .sum fun j _ => ((hu.entry i j).mul (ric.entry i j)).mono (by rarith)
  have n : Fringe P (0 + -8) (fun _ => (-3 : K)) :=
    .const ((Price.ofNat 3).neg.mono (by rarith))
  exact ric.add (((n.sub (half.mul sc)).smul hg).mono (by rarith))

variable [ArcTheory]

private theorem ein_fringe {x : A → KV 4} {J : A → Bundle M}
    (hω : Fringe P (-1) (fun a => bundle (x a) omega))
    (h : Fringe P (-1) J)
    (h₀ : Fringe P 0 (fun a => (J a).1))
    (hd : ∀ a ∈ P.s, Low 0 (J a).1.det) :
    Fringe P (-8) (fun a => ein (x a) (J a)) := by
  let W (a : A) := WAction.Raw.weight (omega (x a)) (WAction.dz K omega (x a))
    (WAction.ddz K omega (x a)) (J a)
  have ω : Fringe P (-1) (fun a => omega (x a)) := hω.fst
  have d (i) : Fringe P (-1) (fun a => WAction.dz K omega (x a) i) := hω.snd.fst.apply i
  have dd (i j) : Fringe P (-1) (fun a => WAction.ddz K omega (x a) i j) :=
    (hω.snd.snd.apply i).apply j
  have n (k : ℕ) [k.AtLeastTwo] : Fringe P 0 (fun _ => (ofNat(k) : K)) :=
    .const (.ofNat _)
  refine einstein (dg := fun a => (W a).2.1) (ddg := fun a => (W a).2.2)
    h₀ (h₀.invMatrix hd) (.pi fun i => ?_) (.pi fun i => .pi fun j => ?_)
  · exact ((ω.smul (h.snd.fst.apply i)).mono (by rarith)).sub
      ((((n 2).mul (d i)).smul h₀).mono (by rarith))
  · have ab := (((dd i j).smul h.fst).add ((d j).smul (h.snd.fst.apply i))).add
      ((d i).smul (h.snd.fst.apply j))
    have r := (ω.pow 2).smul ((h.snd.snd.apply i).apply j)
    have s := ((n 2).mul ω).smul ab
    have t := (((n 6).mul (d i)).mul (d j)).smul h₀
    exact ((r.mono (by norm_num)).sub (s.mono (by rarith))).add (t.mono (by rarith))

end Einstein

section Center

variable {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

private theorem move {x y : X} {p : ℝ} (hx : Price p x) (h : y ∈ disc p x) : Price p y := by
  rw [mem_disc] at h
  simpa only [add_sub_cancel] using hx.add h.price

variable [Reps X X₀]

omit [AddCommGroup X] [Module K X] [Cart X] in
private theorem fringe_id (p : ℝ) :
    Fringe (Pad.whole {x : X | Price p x}) p (fun x => x) :=
  .whole .id (fun _ hx => hx) .id

private theorem offset :
    Fringe (Pad.whole (disc 1000 (0 : X))) 1000 (fun x => x) :=
  .whole .id (fun _ hx => move .zero hx) .id

omit [AddCommGroup X] [Module K X] [Prices X] [Cart X] in
private theorem hol
    {Y Y₀ : Type} [Reps Y Y₀] [Prices Y] [Arcs Y]
    {p : ℝ} {s t : Set X} {f : X → Y} (h : Fringe (Pad.whole t) p f) (hs : s ⊆ t) :
    Hol f s :=
  fun _ ha hm => h.arc ⟨ha, fun _ hx => hs (hm hx)⟩

private theorem slide [ArcTheory] {m : X → Sq 4 K}
    (h : Fringe (Pad.whole {x | Price 0 x}) 0 m)
    {x y} (hx : Price 0 x) (hy : y ∈ disc 0 x) (d : ExactPrice 0 (m x).det) :
    ExactPrice 0 (m y).det := by
  have H := h.det
  rw [mul_zero] at H
  have e := (hol H (fun _ hp => move hx hp)).high_sub_disc
    (fun _ hp => H.price (move hx hp)) hy mem_disc_self (mem_disc.mp hy)
  rw [sub_zero, add_zero] at e
  simpa using d.add e

variable [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]

private theorem wall_bundle [ArcTheory] {S : Set (KV 4)}
    (b : Belt σG wallFee S) {u : KV 4 → X} (h : Fringe (Mesh.wall σG S).pad 0 u) :
    Fringe (Mesh.wall σG S).pad (-1) (fun x => bundle x u) := by
  have k : (Mesh.wall σG S).cost ≤ 1/2 := by
    change wallFee ≤ _
    unfold wallFee
    rarith
  exact (h.bundle_solo b.cozy (by rarith) k).mono (by rarith)

end Center

section ET

variable [SpoolTheory] [ArcTheory] [ElemTheory]

theorem ein_tube {S : Set (KV 4)} (b : Belt σG wallFee S)
    {g : KV 4 → Sq 4 K} (h : Fringe (Mesh.wall σG S).pad 0 g)
    (hd : ∀ x ∈ S, ExactPrice 0 (g x).det) :
    Tube (Mesh.wall σG S).pad (fun x => bundle x g) ein where
  center := (wall_bundle b h).mono (by rarith)
  fringe := by
    refine (ein_fringe (wall_bundle b b.fringe_omega).left
      ((wall_bundle b h).left.add (offset.right.mono (by rarith))) ?_ ?_).mono (by rarith)
    · exact h.left.add (offset.right.fst.mono (by rarith))
    · intro a ha
      have he := (offset.price ha.2).fst
      refine (slide (fringe_id 0) (h.price ha.1) ?_ (hd _ ha.1)).low
      change g a.1 + _ ∈ disc 0 (g a.1)
      rw [mem_disc, add_sub_cancel_left]
      exact he.high (by rarith)

end ET

omit [Zoom] in
private theorem rate : σG ∈ Icc (0 : ℝ) wallFee := by
  constructor
  · rarith
  · unfold wallFee; rarith

section Ground

variable [SpoolTheory] [PorchTheory] {d : Day}

theorem det (hb : Ground d.booth d.g d.fleet d.ret)
    {x : KV 4} (hx : x ∈ d.booth.Ice d.ret) :
    ExactPrice 0 (d.g x).det := by
  have hr : d.ret ∈ Icc (-1) 1 := ⟨(neg_nonpos.mpr zero_le_one).trans hb.mem.1, hb.mem.2⟩
  exact (hb.report.metric
    (ice_disc_dom hb.ticks hb.frugal hr hx hr.2 mem_disc_self)).det

private theorem ground_ein [ArcTheory] [ElemTheory] (hb : Ground d.booth d.g d.fleet d.ret) :
    Tube (Mesh.wall σG (d.booth.Ice d.ret)).pad (gJet d) ein := by
  have hr : d.ret ∈ Icc (-1) 1 := ⟨(neg_nonpos.mpr zero_le_one).trans hb.mem.1, hb.mem.2⟩
  exact ein_tube (belt_ice hb.ticks hb.frugal rate hr)
    (hb.report.ice (by rarith) ⟨le_rfl, hr.2⟩).metric fun _ hx => det hb hx

end Ground

section Wall

local notation "J" => Bundle (Paint K)

/-- Wall regularity statement for fabric as a function of values. -/
abbrev Clad (s : Stage) : Prop :=
  Fringe (nearWall.prod (.whole {v | Price 0 v})) 0
    (fun p => s.seed.drum.fabricAt p.1 p.2)

variable {s : Stage}

theorem Clad.sleeve (h : Clad s) {x : KV 4} (hx : High 0 (z x))
    {j : J} (hj : Price 0 j.1) :
    Sleeve j (fabric s x) := by
  have f := h.fixLeft hx
  have y {k : J} (hk : k ∈ disc 1000 j) : Price 0 k.1 :=
    move hj ((mem_disc.mp hk).fst.mono (by rarith))
  refine ⟨fun v a m => f.arc (g := fun t => (v t).1) ⟨a.fst, fun _ ht => y (m ht)⟩,
    fun k hk => (f.price (y hk)).mono (by rarith)⟩

variable [ArcTheory]

theorem Ready.shift (h : Clad s) {x : KV 4} (hx : High 0 (z x))
    {j k : J} (r : Ready s x j) (hk : k ∈ disc 1000 j) :
    Ready s x k where
  value := move r.value ((mem_disc.mp hk).fst.mono (by rarith))
  total := move r.total ((mem_disc.mp hk).mono (by rarith))
  det := slide (h.fixLeft hx) r.value ((mem_disc.mp hk).fst.mono (by rarith)) r.det

variable {A A₀ : Type} [Reps A A₀] {P : Pad A} {x : A → KV 4} {j : A → J}

theorem Written.tube (h : Written s (yy s)) (hf : Clad s) (hx : P.Map nearWall x)
    (hj : Fringe P (-1) j) (hr : ∀ a ∈ P.s, Ready s (x a) (j a)) :
    Tube P j (fun a => yy s (x a)) ∧ Tube P j (fun a => fabric s (x a)) := by
  let Q := P.prod (.whole (disc 1000 (0 : J)))
  have ext : Fringe Q (-1) (fun i => j i.1 + i.2) :=
    hj.left.add (offset.right.mono (by rarith))
  have r : ∀ i ∈ Q.s, Ready s (x i.1) (j i.1 + i.2) := by
    intro i hi
    apply (hr _ hi.1).shift hf (hx.maps hi.1)
    rw [mem_disc, add_sub_cancel_left]
    have e := mem_disc.mp hi.2
    rwa [sub_zero] at e
  have hj' : Fringe P (-1000) j := hj.mono (by rarith)
  refine ⟨⟨hj', ?_⟩, ⟨hj', ?_⟩⟩
  · exact (h.fringe.comp (((hx.comp .left).pair (ext.map (mapsTo_univ ..))).cut r)).mono
      (by rarith)
  · exact (hf.comp (.pair (hx.comp .left)
      (ext.fst.map (fun _ hi => (r _ hi).value)))).mono (by rarith)

theorem Written.sleeve (h : Written s (yy s)) (hf : Clad s)
    {x : KV 4} (hx : High 0 (z x)) {j : J} (r : Ready s x j) :
    Sleeve j (yy s x) :=
  (h.tube hf (P := nearWall) (.const hx) (.const r.total) (fun _ _ => r)).1.sleeve hx

end Wall

theorem yard_hall : Yard ⊆ Day.hall := by
  intro x hx
  change |z x| ≤ _
  exact ((price_z_yard hx).high (by unfold wallFee; rarith)).abs_lt_mon.le

section Opt

variable [ArcTheory] [ElemTheory] {d : Day}

private theorem optics (h : d.toStage.Optics d.g d.ret)
    {r : ℝ} (hr : r ∈ Icc σG (3 * σG)) {u : TS K → K}
    (hu : Fringe (Mesh.disc r univ).pad 1000 u) :
    Tube (Mesh.disc r (d.booth.Reel d.ret)).pad (oJet d)
      (opt d.toStage (d.seed.loft + u)) := by
  have l : σG / 100 ≤ r := by rarith [hr.1]
  have t : r ≤ 1000 := by rarith [hr.2]
  refine ⟨((h.metric l).pair (h.grad (by rarith [l]))).mono (by rarith), ?_⟩
  have w : Pad.whole (disc 1000 (0 : BundleOpt K)) ≤ Pad.whole (disc r 0) :=
    fun _ p => ⟨p.1, fun _ hs => disc_anti t (p.2 hs)⟩
  exact ((h.tube l (hu.mono t)).restrict (Pad.prod_mono le_rfl w)).mono (by rarith)

end Opt

section Pack

variable [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
    {d : Day}

private theorem collect
    (hw : Written d.toStage (yy d.toStage))
    (hf : Clad d.toStage)
    (hb : Ground d.booth d.g d.fleet d.ret)
    (hy : Stored 0 (σG/100) d.booth.spacePer d.y)
    (he : ∀ x ∈ Day.hall, d.g x = d.seed.drum.fabric d.y x)
    (ho : d.toStage.Optics d.g d.ret) :
    Stamps d := by
  have y : Fringe (Mesh.wall σG Yard).pad 0 d.y := hy.fringe_cord (by rarith)
  have f := wall_bundle (belt_yard wallFee_pos rate) y
  have r : ∀ x ∈ Yard, Ready d.toStage x (yJet d x) := by
    intro x hx
    refine ⟨y.price hx, f.price hx, ?_⟩
    have g := det hb (yard_subset_ice hx)
    rw [he x (yard_hall hx)] at g
    exact g
  have wz {x} (hx : x ∈ Yard) : High 0 (z x) := (price_z_yard hx).high wallFee_pos
  have hp : (Mesh.wall σG Yard).pad ≤ nearWall :=
    Mesh.pad_mono (Mesh.cord_le_disc.trans (Mesh.disc_mono (by rarith) (fun _ => wz)))
  obtain ⟨a, b⟩ := hw.tube hf (.of_le hp) f r
  refine ⟨a, ?_, b, ground_ein hb, optics ho⟩
  intro x v hx hv h
  exact hw.eq (wz hx) hv (((r x hx).shift hf (wz hx) h).det.ne_zero)

end Pack

section Wave

variable {s : Stage} (h : s.Good)
include h

theorem framed : s.seed.drum.Framed := by
  have r : (2 : K)⁻¹ ≤ s.seed.drum.rate := le_trans (by norm_num) h.ticks.rate_mem.1
  have p : 0 < s.seed.drum.rate := lt_of_lt_of_le (by norm_num) r
  refine ⟨p.ne', h.frugal.data 4, ?_, h.frugal.data 5⟩
  refine (Price.ofNat 2).of_abs_le ?_
  rw [abs_of_pos (inv_pos.mpr p), abs_of_pos (by norm_num : (0:K) < 2)]
  exact (inv_le_comm₀ p (by norm_num)).mpr r

variable [Drums.FrameTheory] [ArcTheory]

private theorem clad : Clad s := by
  let Q := nearWall.prod (.whole {v : Paint K | Price 0 v})
  let j (p : KV 4 × Paint K) : Bundle (Paint K) := (p.2, 0)
  have a : Fringe Q 0 (fun p => (j p).1) := (fringe_id 0).right
  exact (Gear.fringe_fabric ((Gear.fringe_params h (framed h)).left) a).congr
    (fun p _ => (Gear.fabricAt_eq _ _ _ (j p)).symm)

theorem written_gear [Drums.Theory] :
    Written s (fun x => Gear.wave (Gear.params s.seed.drum s.seed.ink x)) where
  eq hx hy hd := Gear.wave_eq (framed h) hx
    ⟨(framed h).velvet.regularAt hx, ⟨_, h.ready.ink.hol _⟩, hy, hd⟩
  fringe := by
    have e : (page s).Map (nearWall.prod (.whole univ)) id := .of_le Pad.cut_le
    have j : Fringe (page s) (-1) Prod.snd :=
      ⟨e.snd.lift, fun hp => hp.2.total, fun ha => (e.snd.path ha).plot⟩
    refine Gear.fringe_wave ((Gear.fringe_params h (framed h)).comp e.fst) j
      (fun _ hp => hp.2.value) ?_
    intro p hp
    rw [← Gear.fabricAt_eq]
    exact hp.2.det

private theorem written [Drums.Theory] : Written s (yy s) :=
  Classical.epsilon_spec (p := Written s) ⟨_, written_gear h⟩

end Wave

omit [Zoom] in
theorem theory [Drums.FrameTheory] [Drums.Theory] [ArcTheory] [ElemTheory]
    [PorchTheory] [SpoolTheory] : Theory where
  yy h := written h
  fabric h := clad h
  stamp h hb _ hh hy he _ :=
    collect (written h) (clad h) hb hy he (Stage.optics h hb hh)

end Letter
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Letter.theory

/-!
# Incoming checkpoint and its pulses

Part of the ignition argument for a day in the AdS iteration.
Here we analyze the weak checkpoint tests at the incoming seed.

* `Intake`: basic estimates on the cached pulses.
* `Ledger`: the conjugate-pair correction in a mean test. For
  each nonlinear equation we will have a ledger at each spacetime
  point (or point on the reel). In jet variables this gives exactly
  the sort of prepayment needed to start the compiler;
  `Ledger.pay` is our main tool to use it.
* `Draft`: we are given the fields defining the day; to be a sound
  day there remain two residual estimates. We verify them; we
  also start comparing on the finer scale of the leg tests.

The labels (notes) in the ledger are the labels for the *current*
catalyst.
-/

section
namespace Ignite

open ZoomCalc Set Letter
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

/-- Conditions on the stage and incoming checkpoint. -/
structure Intake (s : Stage) (c : Catalyst K) (w : Cache K KC) : Prop where
  good : s.Good
  big : (10 : ℝ)^100 ≤ s.k
  cat : c.Good 1
  sharp : c.Sharp s.seed.slack
  tests : Check.Tests false s.seed s.e w c 1 s.k
  hues : s.Hues

abbrev notes (s : Stage) (c : Catalyst K) := c.labels s.seed.beats
abbrev paper (s : Stage) (c : Catalyst K) := Pad.loose (notes s c).set

/-! ## Families over a set of labels -/
scoped instance [IntegrationTheory] (c : Catalyst K) (b : K) : (c.labels b).Finite :=
  IntegrationTheory.finite_gridBoxZ ..

section

variable {I I₀ : Type} [Reps I I₀] {D : Set I}
    {X X₀ Y Y₀ : Type} [Reps X X₀] [Reps Y Y₀] [Prices Y] [Arcs Y]
    {f : I → X → Y} {p : ℝ}

variable [AddCommGroup X] [Prices X] [Arcs X]

theorem stored_family [PriceGroup X] [Deck X] {d : X} {r s : ℝ} (h : StoredOn D p r d f)
    (hrs : r ≤ s) :
    Fringe ((Pad.loose D).prod (Mesh.disc s univ).pad) p (fun j => f j.1 j.2) where
  lift := h.lift
  price hj := h.price _ hj.1 _
  arc {g} hg := by
    refine (h.hol _ hg.fst.zero _ hg.snd.plot.1
      (fun _ ht => High.mono (hg.snd.plot.2 ht) hrs)).congr ?_
    intro t ht
    exact congrArg (fun i => f i (g t).2) (hg.fst.plot t ht).symm

variable [Module K X] [Cart X] [ArcTheory] [ElemTheory]

theorem refine_wave {M N : Mesh X} (c : M.Cozy)
    (hn : N ≤ M) (fine : N ≤ Mesh.disc (M.cost - p) univ)
    (hp : p ≤ 0) {φ : X → K} (h : Fringe M.pad p φ) :
    Fringe N.pad 0 (fun x => KC.wave (φ x)) := by
  refine fringe_wave.comp ⟨(h.restrict (Mesh.pad_mono hn)).lift, ?_⟩
  intro g hg
  have hm := hg.mono (Mesh.pad_mono hn)
  refine ⟨⟨h.arc hm, fun t ht => ?_⟩, mapsTo_univ ..⟩
  have u := hg.mono (Mesh.pad_mono fine)
  have ty : High (M.cost - p) (g t - g 0) := u.plot.2 ht
  have s := (h.hol_disc c hm.zero).high_sub_disc (fun _ hy => h.price ?_)
    (ty.mono ?_) mem_disc_self ty
  · exact s.mono (by rarith)
  · exact c.sub hm.zero (c.disc hm.zero hy)
  · rarith [hp]

theorem fine_wave {φ : I × X → K}
    (h : Fringe ((Pad.loose D).prod (Mesh.disc σG univ).pad) (-2) φ) :
    Fringe ((Pad.loose D).prod (Mesh.disc 1000 univ).pad) 0 (fun j => KC.wave (φ j)) := by
  refine .of_loose h.lift.wave ?_
  intro i hi
  exact refine_wave Mesh.cozy_disc_univ
    (Mesh.disc_mono (by rarith) .rfl)
    (Mesh.disc_mono (by change σG - -2 ≤ _; rarith) .rfl)
    (by rarith) (h.fixLeft hi)

end

section

variable {A A₀ : Type} [Reps A A₀] {P : Pad A} {p : ℝ}
    {F F₀ : Type} [Reps F F₀] [Field F] [Algebra K F] [Prices F] [Arcs F] [Cart F]
    [PriceMul F] [PriceOne F]
    [AddCommGroup F₀] [Module ℝ F₀] [RepsCart F F₀]

private theorem skew {f : A → Paint F} (h : Fringe P p f) (half : Price 0 (2 : F)⁻¹) :
    Fringe P p (fun a => Drum.skew (f a)) := by
  have e : Fringe P 0 (fun _ => (Drum.form : Sq 5 F)) := by
    refine .const (fun i j => ?_)
    rw [Drum.form, Matrix.diagonal_apply]
    split
    · split
      exact Price.one.neg
      exact .one
    exact .zero
  unfold Drum.skew Drum.sk
  refine .pi fun i => ?_
  have s := (e.matMul (h.apply i).transpose).matMul e
  exact ((Fringe.const half).smul ((h.apply i).sub (s.mono (by rarith)))).mono (by rarith)

omit [PriceOne F] in
theorem even {n : ℕ} {f : A → Sq n F} (h : Fringe P p f) (half : Price 0 (2 : F)⁻¹) :
    Fringe P p (fun a => evenM (f a)) :=
  ((Fringe.const half).smul (h.add h.transpose)).mono (by rarith)

end

theorem half : Price 0 (2 : K)⁻¹ := by
  simpa only [map_inv₀, map_ofNat] using Price.real (2⁻¹)

theorem halft : Price 0 (2 : KC)⁻¹ := by
  simpa using half.ofK

namespace Intake

variable {s : Stage} {c : Catalyst K} {w : Cache K KC} (h : Intake s c w)

include h

theorem base :
    Fringe (Mesh.disc (σG/1000) univ).pad (-σG/10000) w.base := by
  have k := h.tests.bounds.soft.fringe_disc
  simp only [Check.softPrice, Check.rate, Bool.cond_false, one_mul] at k
  exact (skew k half).mono (by rarith)

theorem phase (i : Bool) :
    Fringe ((paper s c).prod (Mesh.disc σG univ).pad) (-2)
      (fun j => w.phase j.1 j.2 i) := by
  refine ((stored_family h.tests.bounds.phase ?_).apply i).mono ?_
  · simp only [Check.rate, Bool.cond_false]; rarith
  · simp only [Check.phasePrice, Bool.cond_false]; rarith

theorem geom {r : ℝ} (hr : σG ≤ r) (i : Bool) :
    Fringe ((paper s c).prod (Mesh.disc r univ).pad) (94/100 * s.k)
      (fun j => evenM (w.geom j.1 j.2 i)) := by
  refine (even ((stored_family h.tests.bounds.geom ?_).apply i) halft).mono ?_
  · simp only [Check.rate, Bool.cond_false]; rarith [hr]
  · simp only [Check.wavePrice, Bool.cond_false]; rarith

theorem coat {r : ℝ} (hr : σG ≤ r) (i : Bool) :
    Fringe ((paper s c).prod (Mesh.disc r univ).pad) (94/100 * s.k)
      (fun j => Drum.skew (w.coat j.1 j.2 i)) := by
  refine (skew ((stored_family h.tests.bounds.coat ?_).apply i) halft).mono ?_
  · simp only [Check.rate, Bool.cond_false]; rarith [hr]
  · simp only [Check.wavePrice, Bool.cond_false]; rarith

theorem cross {r : ℝ} (hr : σG ≤ r) :
    Fringe ((paper s c).prod (Mesh.disc r univ).pad) (188/100 * s.k)
      (fun j => Drum.skew (w.cross j.1 j.2)) := by
  refine (skew (stored_family h.tests.bounds.cross ?_) halft).mono ?_
  · simp only [Check.rate, Bool.cond_false]; rarith [hr]
  · simp only [Check.crossPrice, Check.wavePrice, Bool.cond_false]; rarith

theorem light {r : ℝ} (hr : σG ≤ r) (i : Bool) :
    Fringe ((paper s c).prod (Mesh.disc r univ).pad) (94/100 * s.k)
      (fun j => w.light j.1 j.2 i) := by
  refine ((stored_family h.tests.bounds.light ?_).apply i).mono ?_
  · simp only [Check.rate, Bool.cond_false]; rarith [hr]
  · simp only [Check.wavePrice, Bool.cond_false]; rarith

variable [ArcTheory] [ElemTheory]

theorem dg (i : Bool) :
    Fringe ((paper s c).prod (Mesh.disc 1000 univ).pad) (94/100 * s.k)
      (fun j => w.dg j.1 i j.2) :=
  ((fine_wave (h.phase i)).smul (h.geom (by rarith) i)).mono (by rarith)

theorem leg (i : Bool) :
    Fringe ((paper s c).prod (Mesh.disc 1000 univ).pad) (94/100 * s.k)
      (fun j => w.leg j.1 i j.2) :=
  ((fine_wave (h.phase i)).smul (h.coat (by rarith) i)).mono (by rarith)

theorem mixed :
    Fringe ((paper s c).prod (Mesh.disc 1000 univ).pad) (188/100 * s.k)
      (fun j => w.mixed j.1 j.2) :=
  ((fine_wave ((h.phase true).sub (h.phase false))).smul
    (h.cross (by rarith))).mono (by rarith)

theorem da {U : Set (TS K)}
    (seat : (Mesh.disc 1000 U).pad.Map (Mesh.disc 1000 univ).pad s.booth.seat)
    (i : Bool) :
    Fringe ((paper s c).prod (Mesh.disc 1000 U).pad) (94/100 * s.k)
      (fun j => w.da s.booth.toTicks j.1 i j.2) :=
  (((fine_wave (h.phase i)).comp (.pair .left (seat.comp .right))).mul
    ((h.light (by rarith) i).restrict (Pad.prod_mono le_rfl
      (Mesh.pad_mono (Mesh.disc_mono le_rfl (subset_univ _)))))).mono (by rarith)

end Intake

namespace Intake

variable [Catalyst.Theory]
    {s : Stage} {c : Catalyst K} {w : Cache K KC} (h : Intake s c w)
include h

theorem kit : c.Kit s.seed.beats 1 := by
  have i := h.good.ticks.beats_int
  exact Catalyst.Theory.kit h.cat (by rarith) ((h.good.frugal.data 8).mono (by rarith))
    (by simpa only [add_halves] using i.add i)

theorem mass : Price (-1) (notes s c).mass :=
  h.kit.labels_mass.mono (by rarith)

end Intake

theorem yard_wall {x : KV 4} (hx : z x = 0) : x ∈ Yard :=
  mem_yard (by rw [hx, abs_zero]; exact mul_nonneg (by norm_num) (mon_pos _).le)

theorem dr_wall [SpoolTheory] {x : KV 4} (hx : z x = 0) : Price 0 (AxK.dr x) :=
  (belt_yard wallFee_pos ⟨le_rfl, wallFee_pos.le⟩).fringe_dr.price (yard_wall hx)

namespace Intake

variable [SpoolTheory] [ArcTheory] [ElemTheory]
    {s : Stage} {c : Catalyst K} {w : Cache K KC} (h : Intake s c w)

include h

theorem cost_mixed {x : KV 4} (hx : z x = 0) :
    Fringe (paper s c) (188/100*s.k - 1000)
      (fun l => Tint.re (Cache.traceZ (w.mixed l) x)) := by
  have f : Fringe (paper s c) (188/100*s.k - 1000)
      (fun l => Cache.traceZ (w.mixed l) x) :=
    .pair ((h.mixed.fixRight (mem_univ x)).mono (by rarith))
      ((h.mixed.diff_right Mesh.cozy_disc_univ (dr_wall hx).neg).fixRight (mem_univ x))
  exact f.linearMap ((LinearMap.fst ..).comp (Tint.axes K _).toLinearMap)
    fun _ h => (Tint.price_iff.mp h).1

theorem trace [IntegrationTheory] [Catalyst.Theory] [GenericTheory] {x : KV 4} (hx : z x = 0) :
    Price (187/100*s.k) (Cache.traceZ w.base x -
      (0, s.seed.drum.initial s.seed.charge s.seed.pot x)) := by
  have e := h.tests.mean.collapse x hx
  simp only [Check.mean, Bool.cond_false, Cache.collapseMean] at e
  have f := h.cost_mixed hx
  have k := (Price.ofNat 2 : Price 0 (2 : K)).smul
    (price_integralZ_finite h.mass f.lift (fun _ hi => f.price hi))
  have b := h.big
  convert (e.mono (q := 187/100*s.k) (by rarith [b])).sub (k.mono (by rarith [b])) using 1
  rw [sub_right_comm, add_sub_cancel_right]

end Intake

/-! ## The incoming ledger, at a point -/

section

variable {A B Z A₀ B₀ Z₀ : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [Tint Z A]
    [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
    [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]

/-- Prepayment in the cache, written in jet variables. -/
structure Ledger (s : Stage) (c : Catalyst K) (f : A → B) (y : A)
    (V : Label K → Bool → Z) (target : B) : Prop where
  sleeve : Sleeve y f
  pulses : Fringe (paper s c) (94/100*s.k - 2000) V
  paid : Price (Check.mean false 1 s.k)
    (prepaid (notes s c) f y V - target)

namespace Ledger

variable [Tint.Plus Z A] [Tint.Via K Z A] [Tint.Priced Z A]
    [IntegrationTheory] [GenericTheory] [Catalyst.Theory] [ArcTheory]
    {s : Stage} {c : Catalyst K} {w : Cache K KC}
    {f : A → B} {x y : A} {V : Label K → Bool → Z} {target : B}

include A₀ B₀

theorem coarse (h : Ledger s c f y V target) (i : Intake s c w) :
    Price (187/100*s.k) (f y - target) :=
  ((h.sleeve.prepaid_sub i.mass h.pulses.lift (fun _ => h.pulses.price)).sub_symm.mono
    (by rarith [i.big])).sub_trans
    (h.paid.mono (by simp only [Check.mean, Bool.cond_false]; rarith [i.big]))

theorem start (h : Ledger s c f y V 0) (i : Intake s c w) (hd : Price (179/100*s.k) (x-y)) :
    Price (178/100*s.k) (f x) := by
  rw [← sub_zero (f x)]
  exact ((h.sleeve.price_sub (hd.high (by rarith [i.big])) hd).mono (by rarith [i.big])).sub_trans
    ((h.coarse i).mono (by rarith [i.big]))

theorem pay (h : Ledger s c f y V target) (i : Intake s c w)
    (hd : Price (179/100*s.k) (x - y))
    {R : Label K → B} {W : Label K → A}
    (hR : LiftsOn R (notes s c).set) (hW : LiftsOn W (notes s c).set)
    (id : ∀ l ∈ (notes s c).set, Price (31/10*s.k)
      (R l - (difZ f x (W l) + ∑ j, coin f x (V l j)))) :
    Price (304/100*s.k)
      (f x + integralZ (notes s c) R - target - difZ f x (x - y + integralZ (notes s c) W)) := by
  have hx : x ∈ disc 1000 y := hd.high (by rarith [i.big])
  have p := (h.sleeve.shift hx).pay i.mass h.pulses.lift (fun _ => h.pulses.price)
    (by rw [disc_eq hx]; exact mem_disc_self) hd.sub_symm hR hW (t := 304/100*s.k)
    (by rarith [i.big]) (by rarith [i.big])
    (fun l hl => (id l hl).mono (by rarith [i.big]))
  convert p.add (h.paid.mono (by simp only [Check.mean, Bool.cond_false]; rarith)) using 1
  abel

end Ledger
end

namespace Intake

variable {s : Stage} {c : Catalyst K} {w : Cache K KC} (h : Intake s c w)
    {l : Label K} {x : KV 4} {z : TS K}

/-! Pulses of the incoming ledger. -/

abbrev yP (w : Cache K KC) (x : KV 4) (l : Label K) (i : Bool) :=
  bundle x (w.leg l i)

abbrev gP (w : Cache K KC) (x : KV 4) (l : Label K) (i : Bool) :=
  bundle x (w.dg l i)

abbrev oP (s : Stage) (w : Cache K KC) (z : TS K) (l : Label K) (i : Bool) :=
  bundleOpt s z (w.dg l i, w.da s.booth.toTicks l i)

/-! Centers of the incoming ledger. -/

abbrev yW (w : Cache K KC) (x : KV 4) := bundle x w.base
abbrev gW (s : Stage) (x : KV 4) := bundle x s.seed.g
abbrev oW (s : Stage) (z : TS K) := bundleOpt s z (s.seed.g, s.seed.a)

include h

theorem base_hol (x) : HolAt w.base x :=
  h.base.holAt Mesh.cozy_disc_univ (mem_univ x)

variable [ArcTheory] [ElemTheory]

theorem leg_hol (hl : l ∈ (notes s c).set) (i x) : HolAt (w.leg l i) x :=
  ((h.leg i).fixLeft hl).holAt Mesh.cozy_disc_univ (mem_univ x)

theorem dg_hol (hl : l ∈ (notes s c).set) (i x) : HolAt (w.dg l i) x :=
  ((h.dg i).fixLeft hl).holAt Mesh.cozy_disc_univ (mem_univ x)

theorem yp (x) : Fringe (paper s c) (94/100*s.k - 2000) (yP w x) := by
  refine .pi fun i => ?_
  have f := (h.leg i).bundle Mesh.cozy_disc_univ (r := 1000) (by rarith) le_rfl
  exact (f.fixRight (mem_univ x)).mono (by rarith)

theorem gp (x) : Fringe (paper s c) (94/100*s.k - 2000) (gP w x) := by
  refine .pi fun i => ?_
  have f := (h.dg i).bundle Mesh.cozy_disc_univ (r := 1000) (by rarith) le_rfl
  exact (f.fixRight (mem_univ x)).mono (by rarith)

variable [Letter.Theory]

omit [ArcTheory] [ElemTheory] in
theorem clad : Clad s := Theory.fabric h.good

omit [ArcTheory] [ElemTheory] in
theorem written : Written s (yy s) := Theory.yy h.good

theorem ledger_fabric (hx : x ∈ Check.Collar false 1) (hz : High 0 (G.z x))
    (hp : Price 0 (w.base x)) :
    Ledger s c (fabric s x) (yW w x) (yP w x) (s.seed.g x) := by
  refine ⟨h.clad.sleeve hz hp, h.yp x, ?_⟩
  have k := h.tests.mean.fit _ hx
  rw [Cache.fitMean, (fabric_factorsAt s (h.base_hol _)).prepaid_bundle
    (fun _ hl i => h.leg_hol hl i _)] at k
  exact k

omit [ElemTheory] in
theorem yy_at (hz : High 0 (G.z x)) (hr : Ready s x (yW w x)) :
    FactorsAt (fun y => s.seed.drum.wave s.seed.ink y x) w.base {y | HolAt y x}
      (yy s x) (bundle x) :=
  .localize (h.base_hol x) (fun _ hf _ hv => bundle_affine hf hv)
    (fun _ hv hd => h.written.eq hz hv (hr.shift h.clad hz hd).det.ne_zero)

theorem ledger_yy (hx : x ∈ Check.Collar false 1) (hz : High 0 (G.z x)) (hr : Ready s x (yW w x)) :
    Ledger s c (yy s x) (yW w x) (yP w x) 0 := by
  refine ⟨h.written.sleeve h.clad hz hr, h.yp x, ?_⟩
  have k := h.tests.mean.wave _ hx
  rw [Cache.waveMean, (h.yy_at hz hr).prepaid_bundle (fun _ hl i => h.leg_hol hl i _)] at k
  rw [sub_zero]
  exact k

end Intake

namespace Intake

variable {s : Stage} {c : Catalyst K} {w : Cache K KC} (h : Intake s c w)
include h

theorem storedG : Stored 0 (σG/1000) s.booth.spacePer s.seed.g :=
  let k := h.good.ready.cloth
  (even k.fringe_disc half).toStored (fun _ ht _ => congrArg _ (k.tile ht _))

theorem storedG_hol (x) : HolAt s.seed.g x :=
  ⟨_, h.storedG.hol x⟩

theorem e_ret : s.e < s.ret :=
  lt_add_of_pos_right _ (div_pos h.good.slide_pos (by norm_num))

theorem e_ret_price : Low 0 (s.ret - s.e) := by
  have a : Low 0 s.slide := by
    simpa using h.good.slide_price.inv (inv_ne_zero h.good.slide_pos.ne')
  rw [Stage.ret, add_sub_cancel_left]
  simpa only [sub_zero] using a.div (.ofNat 4) (by norm_num)

theorem reel_rink : s.booth.Reel s.ret ⊆ s.booth.Rink s.e :=
  Booth.reel_rink h.good.ticks h.e_ret h.e_ret_price

theorem sea_lane : s.booth.Sea s.ret ⊆ s.booth.Lane s.e := by
  intro x hx
  refine ⟨?_, sub_nonneg.mp (sea_pos hx).le⟩
  rcases hx.1 with ⟨δ, hd, ha, _⟩ | hy
  · have k := (le_abs_self _).trans_lt (hd.abs_lt h.e_ret_price)
    rw [abs_of_pos (sub_pos.mpr h.e_ret)] at k
    exact (laneLow_lt h.good.ticks (lt_sub_comm.mp k)).le.trans ha
  · have k : s.e ∈ Icc (-1) 1 :=
      ⟨ge_trans h.good.e_mem.1 (by norm_num), h.good.e_mem.2.trans (by norm_num)⟩
    exact (laneLow_mem h.good.ticks k).2.trans (srad_yard wallFee_pos hy).1

end Intake

/-! ## Day draft

All the day's conditions except the residual estimates on the ice
and the reel. We show this suffices for a sound day. We also record
extra conditions at daybreak (the closeness conditions).
-/

open Intake

structure Draft (d : Day) (w : Cache K KC) : Prop extends Intake d.toStage d.now w where
  cloth : d.toStage.Cloth d.g
  ground : Ground d.booth d.g d.fleet d.ret
  stored : Stored 0 (σG/100) d.booth.spacePer d.y
  skew (x) : Drum.skew (d.y x) = d.y x
  wave : ∀ x ∈ Day.hall, d.seed.drum.wave d.seed.ink d.y x = 0
  fab : ∀ x ∈ Day.hall, d.g x = d.seed.drum.fabric d.y x
  cauchy : ∀ x, z x = 0 → d.seed.drum.CauchyAt d.seed.charge d.seed.pot d.y x
  vac : ∀ x ∈ Day.hall, WAction.B omega d.g x = 0
  soon : d.soon.Good HG
  le_height : d.k ≤ d.height
  height_le : d.height ≤ d.k + 1
  pen_near : d.pencil.Near d.seed.pen (0.27 * d.k / HG)
  y_near : ∀ x ∈ Yard, Price (18/10*d.k) (d.y x - w.base x)
  ready {x} : x ∈ Yard → Ready d.toStage x (yW w x)

namespace Draft

variable {d : Day} {w : Cache K KC} (h : Draft d w)
include h

theorem g_near (x) : Price (18/10*d.k) (d.g x - d.seed.g x) := by
  rw [show (18/10 : ℝ) = 1.8 by norm_num]
  exact h.cloth.near x

theorem y_hol (x) : HolAt d.y x := ⟨_, h.stored.hol x⟩
theorem g_hol (x) : HolAt d.g x := ⟨_, h.ground.stored.hol x⟩

end Draft

theorem sub_bundle {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [ArcTheory] {f g : KV 4 → Y} {x} {p : ℝ}
    (hf : Hol f (disc 1000 x)) (hg : Hol g (disc 1000 x))
    (h : ∀ y ∈ disc 1000 x, Price p (f y - g y)) :
    Price (p - 2000) (bundle x f - bundle x g) := by
  rw [← bundle_sub ⟨_, hf⟩ ⟨_, hg⟩]
  exact (bundle_price (by rarith) (hf.sub hg) h).mono (by rarith)

namespace Draft

variable {d : Day} {w : Cache K KC} (h : Draft d w)
include h

theorem gJet_near [ArcTheory] (x) :
    Price (179/100*d.k) (gJet d x - gW d.toStage x) :=
  (sub_bundle ((h.ground.stored.hol x).mono (disc_anti (by rarith)))
    ((h.storedG.hol x).mono (disc_anti (by rarith))) (fun _ _ => h.g_near _)).mono
      (by rarith [h.big])

theorem oJet_near (x) :
    Price (179/100*d.k) (oJet d x - oW d.toStage x) := by
  refine ⟨(h.g_near _).mono (by rarith [h.big]), ?_⟩
  change Price _ ((oJet d x).2 - (oJet d x).2)
  rw [sub_self]
  exact .zero

omit h in
theorem fine {r : ℝ} {S} (b : Belt r wallFee S) {x} (hx : x ∈ S) :
    disc 1000 x ⊆ S :=
  fun _ hy => b.cozy.sub hx (b.cozy.disc hx (disc_anti (by
    change wallFee ≤ _; unfold wallFee; rarith) hy))

theorem yJet_near [ArcTheory] [SpoolTheory] {x} (hx : x ∈ Yard) :
    Price (179/100*d.k) (yJet d x - yW w x) :=
  let b := belt_yard wallFee_pos ⟨le_rfl, wallFee_pos.le⟩
  (sub_bundle ((h.stored.hol x).mono (disc_anti (by rarith)))
    ((h.base.hol_disc Mesh.cozy_disc_univ (mem_univ x)).mono
      (disc_anti (by change σG/1000 ≤ _; rarith)))
    (fun _ hy => h.y_near _ (fine b hx hy))).mono (by rarith [h.big])

theorem optics [PorchTheory] : d.toStage.Optics d.g d.ret :=
  Stage.optics h.good h.ground h.hues

theorem stamps [Letter.Theory] : Stamps d :=
  Theory.stamp h.good h.ground h.cloth h.hues h.stored h.fab h.big

section

variable [ArcTheory] [ElemTheory] [PorchTheory]

theorem seat :
    (Mesh.disc 1000 (d.booth.Reel d.ret)).pad.Map (Mesh.disc 1000 univ).pad d.booth.seat :=
  (h.optics.plain.seat_light h.optics.abs_le (by rarith)).map (mapsTo_univ ..)

variable [IntegrationTheory] {x : TS K}

theorem reelCozy {r : ℝ} (hr : 0 ≤ r) : (Mesh.disc r (d.booth.Reel d.ret)).Cozy :=
  h.optics.plain.cozy h.optics.abs_le hr

theorem da_hol {l} (hl : l ∈ (notes d.toStage d.now).set) (i) (hx : x ∈ d.booth.Reel d.ret) :
    HolAt (w.da d.booth.toTicks l i) x :=
  ((h.da h.seat i).fixLeft hl).holAt (h.reelCozy (by rarith)) hx

theorem op (hx : x ∈ d.booth.Reel d.ret) :
    Fringe (paper d.toStage d.now) (94/100*d.k - 2000) (oP d.toStage w x) := by
  refine .pi fun i => ?_
  have f := (h.da h.seat i).bundleOpt d.toStage (g := fun b => w.dg b.1 i b.2)
    (r := 2000)
    (((h.dg i).comp (.pair .left (h.seat.comp .right))).mono (by rarith))
    (h.reelCozy (by rarith)) (by change (1000 : ℝ) ≤ _; rarith)
  exact f.fixRight hx

theorem ledger_opt [Letter.Theory] (hx : x ∈ d.booth.Reel d.ret) :
    Ledger d.toStage d.now (opt d.toStage d.seed.loft x) (oW d.toStage x) (oP d.toStage w x) 0 := by
  refine ⟨(h.stamps.opt_seed.sleeve hx).shift
    ((h.oJet_near x).sub_symm.high (by rarith [h.big])), h.op hx, ?_⟩
  rw [sub_zero]
  have e := (opt_factorsAt d.toStage d.seed.loft
    (y := (d.seed.g, d.seed.a)) (h.optics.holAt_a hx)).prepaid_bundleOpt
      (U := fun l i => (w.dg l i, w.da d.booth.toTicks l i)) (fun _ hl i => h.da_hol hl i hx)
  exact e ▸ h.tests.mean.opt _ (h.reel_rink hx)

end

variable [ArcTheory] [ElemTheory] [Letter.Theory]

theorem ledger_ein {x} (hx : x ∈ d.booth.Sea d.ret) :
    Ledger d.toStage d.now (ein x) (gW d.toStage x) (gP w x) 0 := by
  refine ⟨(h.stamps.ein.sleeve hx.1).shift
    ((h.gJet_near x).sub_symm.high (by rarith [h.big])), h.gp x, ?_⟩
  rw [sub_zero]
  have k := h.tests.mean.ein _ (h.sea_lane hx)
  rw [Cache.einMean, (ein_factorsAt (h.storedG_hol _)).prepaid_bundle
    (fun _ hl i => h.dg_hol hl i _)] at k
  exact k

variable [Catalyst.Theory] [IntegrationTheory] [GenericTheory]

theorem start_ein {x} (hx : x ∈ d.booth.Ice d.ret) :
    Price (178/100*d.k) (WAction.B omega d.g x) := by
  rw [ice_eq_union] at hx
  rcases hx with hy|hs
  · rw [h.vac _ (yard_hall hy)]
    exact .zero
  · rw [ein_eq (h.g_hol x)]
    exact (h.ledger_ein hs).start h.toIntake (h.gJet_near x)

variable [PorchTheory]

theorem start_opt {x} (hx : x ∈ d.booth.Reel d.ret) :
    Price (178/100*d.k) (d.booth.kl d.g d.seed.a d.seed.hi x) := by
  rw [show d.booth.kl d.g d.seed.a d.seed.hi x = opt d.toStage d.seed.loft x (oJet d x)
    from opt_eq d.toStage d.seed.loft x (d.g, d.seed.a)]
  exact (h.ledger_opt hx).start h.toIntake (h.oJet_near x)

theorem sound : d.Sound where
  good := h.good
  ground := h.ground
  hues := h.hues
  g_near := h.cloth.near
  stored := h.stored
  skew := h.skew
  wave := h.wave
  fabric := h.fab
  cauchy := h.cauchy
  vac := h.vac
  ein _ hx := (h.start_ein hx).mono (by rarith [h.big])
  opt _ hx := (h.start_opt hx).mono (by rarith [h.big])
  now := h.cat
  sharp := h.sharp
  soon := h.soon
  le_height := h.le_height
  height_le := h.height_le

end Draft

/-! ## Transferring the leg tests to the day's fields

We show that the pulses of the incoming checkpoint still satisfy
their variation tests after moving the center to the day's fields.
-/

section Transfer

variable {A B Z Z₀ W : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Prices Z] [Arcs Z] [Reps Z Z₀]
    [AddCommGroup W] [Prices W] [PriceGroup W]
    [Tint Z A] [Tint W B] [Hue A Z] [Hue B W]
    [Tint.Priced Z A] [Tint.Priced W B] [Tint.Plus W B]
    [ArcTheory] {s : Stage} {c : Catalyst K}
    {f : A → B} {x y : A} {V : Label K → Bool → Z} {target : B}

theorem Ledger.leg (h : Ledger s c f y V target) (hk : (10 : ℝ)^100 ≤ s.k)
    (hd : Price (179/100*s.k) (x-y))
    {l} (hl : l ∈ (notes s c).set) {i} {t : W}
    (test : Price (Check.single false 1 s.k) (var1 f y (V l i) - t)) :
    Price (26/10*s.k) (var1 f x (V l i) - t) :=
  ((h.sleeve.shift_var1 (hd.high (by rarith [hk])) hd (h.pulses.price hl i)).mono
    (by rarith [hk])).sub_trans (test.mono (by simp only [Check.single, Bool.cond_false]; rarith))

theorem Ledger.leg0 (h : Ledger s c f y V target) (hk : (10 : ℝ)^100 ≤ s.k)
    (hd : Price (179/100*s.k) (x-y))
    {l} (hl : l ∈ (notes s c).set) {i}
    (test : Price (Check.single false 1 s.k) (var1 f y (V l i))) :
    Price (26/10*s.k) (var1 f x (V l i)) := by
  rw [← sub_zero (var1 ..)]
  exact h.leg hk hd hl (by rwa [sub_zero])

theorem Ledger.pair (h : Ledger s c f y V target) (hk : (10 : ℝ)^100 ≤ s.k)
    (hd : Price (179/100*s.k) (x-y))
    {l} (hl : l ∈ (notes s c).set)
    {m : Z} (hm : Price (188/100*s.k - 2000) m)
    (test : Price (Check.mean false 1 s.k)
      (var1 f y m + var2 f y (V l true) (Tint.bar (V l false)))) :
    Price (304/100*s.k)
      (var1 f x m + var2 f x (V l true) (Tint.bar (V l false))) := by
  have hx : x ∈ disc 1000 y := hd.high (by rarith [hk])
  have a := h.pulses.price hl true
  have b : Price (94/100*s.k - 2000) (Tint.bar (V l false)) := by
    rw [(Tint.price_iff (A := A)), Tint.re_bar, Tint.im_bar]
    have c := (Tint.price_iff (A := A)).mp (h.pulses.price hl false)
    exact ⟨c.1, c.2.neg⟩
  rw [← sub_add_cancel (var1 _ _ _ + _) (var1 f y m + var2 f y (V l true) (Tint.bar (V l false))),
    add_sub_add_comm]
  exact (((h.sleeve.shift_var1 hx hd hm).mono (by rarith [hk])).add
    ((h.sleeve.shift_var2 hx hd a b).mono (by rarith [hk]))).add
    (test.mono (by simp only [Check.mean, Bool.cond_false]; rarith))

end Transfer

theorem bar_hol {A Z : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A]
    {x : KV 4} {f : KV 4 → Z} (hf : HolAt f x) : HolAt (Tint.bar f) x :=
  let c := Tint.axes K Z
  hf.linear (c.symm.toLinearMap.comp
    (((LinearMap.fst ..).prod (-LinearMap.snd ..)).comp c.toLinearMap))

theorem yardAt_collar {p : ℝ} (hp : σG/500 < p) :
    YardAt p ⊆ Check.Collar false 1 := by
  intro x hx
  rw [Check.Collar, mem_ofPred_eq, Bool.cond_false, one_mul, Check.width, one_mul]
  exact ((price_z_yard hx).high hp).abs_lt_mon.le

theorem yard_collar : Yard ⊆ Check.Collar false 1 :=
  yardAt_collar (by unfold wallFee; rarith)

theorem yard_z {x} (hx : x ∈ Yard) : High 0 (z x) :=
  (price_z_yard hx).high wallFee_pos

namespace Draft

variable [ArcTheory] [ElemTheory] [Letter.Theory]
    {d : Day} {w : Cache K KC} (h : Draft d w) {x : KV 4} {s : TS K}
    {l : Label K}
include h

theorem ledgerFab (hx : x ∈ Yard) :
    Ledger d.toStage d.now (fabric d.toStage x) (yW w x) (yP w x) (d.seed.g x) :=
  h.ledger_fabric (yard_collar hx) (yard_z hx) (h.ready hx).value

theorem ledgerYY (hx : x ∈ Yard) :
    Ledger d.toStage d.now (yy d.toStage x) (yW w x) (yP w x) 0 :=
  h.ledger_yy (yard_collar hx) (yard_z hx) (h.ready hx)

variable (hl : l ∈ (notes d.toStage d.now).set)
include hl

theorem testEin (hx : x ∈ d.booth.Sea d.ret) (i) :
    Price (26/10*d.k) (var1 (ein x) (gJet d x) (gP w x l i)) := by
  have e := ((h.tests.waves _ hl).leg i).ein _ (h.sea_lane hx)
  rw [Cache.einLeg, (ein_factorsAt (h.storedG_hol x)).var1_bundle (h.dg_hol hl i x)] at e
  exact (h.ledger_ein hx).leg0 h.big (h.gJet_near x) hl e

theorem testOpt [PorchTheory] [IntegrationTheory] (hs : s ∈ d.booth.Reel d.ret) (i) :
    Price (26/10*d.k)
      (var1 (opt d.toStage d.seed.loft s) (oJet d s) (oP d.toStage w s l i)) := by
  have e := ((h.tests.waves _ hl).leg i).opt _ (h.reel_rink hs)
  have r := (opt_factorsAt d.toStage d.seed.loft
    (y := (d.seed.g, d.seed.a)) (h.optics.holAt_a hs)).var1_bundleOpt
      (u := (w.dg l i, w.da d.booth.toTicks l i)) (h.da_hol hl i hs)
  exact (h.ledger_opt hs).leg0 h.big (h.oJet_near s) hl (r ▸ e)

variable [SpoolTheory]

theorem testFab (hx : x ∈ Yard) (i) :
    Price (26/10*d.k)
      (var1 (fabric d.toStage x) (yJet d x) (yP w x l i) - w.dg l i x) := by
  have e := ((h.tests.waves _ hl).leg i).fit _ (yard_collar hx)
  rw [Cache.fitLeg,
    (fabric_factorsAt _ (h.base_hol x)).var1_bundle (h.leg_hol hl i x)] at e
  exact (h.ledgerFab hx).leg h.big (h.yJet_near hx) hl e

theorem testYY (hx : x ∈ Yard) (i) :
    Price (26/10*d.k) (var1 (yy d.toStage x) (yJet d x) (yP w x l i)) := by
  have e := ((h.tests.waves _ hl).leg i).wave _ (yard_collar hx)
  rw [Cache.waveLeg,
    (h.yy_at (yard_z hx) (h.ready hx)).var1_bundle (h.leg_hol hl i x)] at e
  exact (h.ledgerYY hx).leg0 h.big (h.yJet_near hx) hl e

theorem testPair (hx : x ∈ Yard) :
    Price (304/100*d.k)
      (var1 (yy d.toStage x) (yJet d x) (bundle x (w.mixed l)) +
        var2 (yy d.toStage x) (yJet d x) (yP w x l true) (Tint.bar (yP w x l false))) := by
  have e := (h.tests.waves _ hl).mixed _ (yard_collar hx)
  have m := h.mixed.fixLeft hl
  have p := h.leg_hol hl true x
  have q := h.leg_hol hl false x
  have f := h.yy_at (yard_z hx) (h.ready hx)
  simp only [Cache.waveMixed] at e
  rw [f.var1_bundle (m.holAt Mesh.cozy_disc_univ (mem_univ x)),
      f.var2_bundle p (bar_hol q), bundle_bar q] at e
  have a := m.bundle_solo Mesh.cozy_disc_univ (r := 1000) (by rarith) le_rfl
  exact (h.ledgerYY hx).pair h.big (h.yJet_near hx) hl
    ((a.price (mem_univ x)).mono (by rarith)) e

end Draft
end Ignite
end

/-!
# Weaving the daily fields

Construction at the start of an iteration stage.
We use the wall forge in the cove. We work with true periods,
then fold to produce fields with the artificial periods.

* Y: folded, tapered connection from forge
* g: seed metric plus folded, tapered correction;
  in the hall, agrees with fabric of Y.

Thus we have exact vacuum and wall equations there.
-/

namespace Ignite

open ZoomCalc Set Filter Letter Respond
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

/-! ## Time shifts -/

open AxK

theorem shift_dif {Y : Type} [AddCommGroup Y] [SMul K Y] [Prices Y] [PriceGroup Y]
    {x t} {f g : KV 4 → Y} (h : ∀ᶠ y in nhdsZ x, f (y+t) = g y) (v) :
    difZ f (x+t) v = difZ g x v := by
  refine Eq.trans ?_ (difZ_congr h v)
  exact difZ_congr_line (.of_forall fun _ => congrArg _ (add_right_comm ..))

section

variable {b : Ticks K} {t : KV 4} (h : Slides b.trueSpace t)
include h

theorem shift_sp (x) : ksp (x+t) = ksp x := by
  obtain ⟨i, _, rfl⟩ := b.slides_trueSpace.mp h
  funext j
  fin_cases j <;> exact add_zero _

theorem shift_sr (x) : srad (x+t) = srad x := by
  rw [srad, srad, shift_sp h x]

theorem shift_z (x) : z (x+t) = z x := by rw [z, z, shift_sr h x]

theorem shift_omega (x) : omega (x+t) = omega x := by rw [omega, omega, shift_sr h x]

theorem shift_fabricAt (d : Drum K) (x a) : d.fabricAt (x+t) a = d.fabricAt x a := by
  have k y : Drum.X (y+t) = Drum.X y := by
    simp only [Drum.X, sdir, shift_sr h, shift_sp h]
  simp only [Drum.fabricAt, Drum.coframe, k x, shift_dif (.of_forall k),
    shift_dif (.of_forall (shift_omega h))]

end

/-! ## Coves and extension -/

local notation "q" => (σG/400)
local notation "p" => (σG/100)

omit [Zoom] in
private theorem q_pos : 0 < σG/400 := by rarith

theorem cove_z {x} (hx : x ∈ cove) : High 0 (z x) := (price_z_yard hx).high q_pos

theorem cove_collar : cove ⊆ Check.Collar false 1 :=
  yardAt_collar (by rarith)

private theorem wider (x) {r : ℝ} (h : |z x| ≤ mon r) : x ∈ YardAt r :=
  mem_yard (h.trans (le_mul_of_one_le_left (mon_pos _).le (by norm_num)))

theorem yard_cove : Yard ⊆ cove :=
  fun _ hx => wider _ (((price_z_yard hx).high
    (by unfold wallFee; rarith)).abs_lt_mon.le)

theorem shift_cove {b : Ticks K} {t} (h : Slides b.trueSpace t) (x) :
    x+t ∈ cove ↔ x ∈ cove := by
  simp only [cove, YardAt, mem_ofPred_eq, shift_z h]

theorem fold_cove {x} (hx : x ∈ cove) : foldSpace x = x := by
  apply foldSpace_small
  exact Fin.cases (fun h => (h rfl).elim)
    (fun i _ => (abs_coord_srad x i).trans ((srad_yard q_pos hx).2.trans (by norm_num)))

private def taper (x : KV 4) : K :=
  Tor.guardBox (mon q) (-(8 * mon q)) (8 * mon q) (z x)

private theorem taper_mem {x} (h : taper x ≠ 0) : x ∈ cove :=
  mem_yard (Tor.box_abs (mon_pos _) h)

section Sewing
variable [SpoolTheory]

private theorem taper_hall {x} (hx : x ∈ Day.hall) :
    ∀ᶠ y in nhdsZ x, y ∈ cove ∧ taper y = 1 := by
  have hm := wider x hx
  have k : 0 < σG/200 := by rarith
  have c := (belt_yard k ⟨le_rfl, k.le⟩).cozy
  refine (eventually_mem_set.mpr (disc_mem_nhdsZ (σG/200))).mono ?_
  intro y hy
  have h := c.sub hm (c.disc hm hy)
  have a : |z y| ≤ mon q := ((price_z_yard h).high (by rarith)).abs_lt_mon.le
  refine ⟨wider _ a, Tor.box_abs_one (mon_pos _) ?_⟩
  rw [show (8:K) = 7 + 1 by norm_num, add_mul, one_mul]
  gcongr
  exact a.trans (le_mul_of_one_le_left (mon_pos _).le (by norm_num))

theorem belt_cove : Belt (σG/1000) q cove :=
  belt_yard q_pos ⟨by rarith, by rarith⟩

theorem cozy_cove : coveMesh.Cozy := belt_cove.cozy

private theorem cove_full {x} (hx : x ∈ cove) : disc p x ⊆ cove :=
  fun _ hy => cozy_cove.sub hx (cozy_cove.disc hx
    (disc_anti (show q ≤ p by rarith) hy))

omit [SpoolTheory] in
private theorem taper_lift : LiftsOn taper univ := by
  have i (j : Fin 3) : LiftsOn (fun x : KV 4 => ksp x j) univ := LiftsOn.id.apply j.succ
  have h : LiftsOn z univ :=
    (LiftsOn.const _).sub (LiftsOn.sum fun j _ => (i j).mul (i j)).sqrt
  unfold taper Tor.guardBox Tor.guardLow
  simp only [div_eq_mul_inv]
  exact ((h.sub (.const _)).mul (.const _)).smoothTransition.mul
    ((h.neg.sub (.const _)).mul (.const _)).smoothTransition

variable [ArcTheory] [ElemTheory]

private theorem taper_fringe : Fringe coveMesh.pad 0 taper :=
  ((Tor.fringe_light (fringe_z_yard q_pos belt_cove.rate)).guard
    (ExactPrice.mon _).low _ _).fringe

section Extension

variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]

private def sew (f : KV 4 → Y) (x : KV 4) : Y :=
  taper (foldSpace x) • f (foldSpace x)

omit [ArcTheory] [ElemTheory] [Prices Y] [Arcs Y] [Cart Y] in
private theorem sew_hall (f : KV 4 → Y) {x} (hx : x ∈ Day.hall) :
    sew f =ᶠ[nhdsZ x] f :=
  (taper_hall hx).mono fun _ h => by rw [sew, fold_cove h.1, h.2, one_smul]

variable [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]

private theorem stored_sew {f : KV 4 → Y} {r} {b : Ticks K}
    (h : Fringe coveMesh.pad r f) (t : TilesOn b.trueSpace cove f) :
    Stored r p b.spacePer (sew f) := by
  have g := taper_fringe.smul h
  rw [zero_add] at g
  have z {x} (hx : x ∉ cove) : taper x = 0 :=
    by_contra fun hn => hx (taper_mem hn)
  have v {x} (hx : x ∉ cove) : taper x • f x = 0 := by rw [z hx, zero_smul]
  refine Stored.wrap (f := fun x => taper x • f x) ⟨?_, ?_, ?_, ?_⟩ b.wrap_space (by rarith)
  · intro x
    by_cases hx : x ∈ cove
    · exact g.price hx
    rw [v hx]; exact .zero
  · intro x
    by_cases hx : x ∈ cove
    · exact (g.hol_disc cozy_cove hx).mono (disc_anti (show q ≤ p by rarith))
    exact (Hol.const 0).congr (fun _ hy => (v (fun h => hx (cove_full h (by
      rw [disc_eq hy]; exact mem_disc_self)))).symm)
  · intro t' ht x
    dsimp only
    by_cases hx : x ∈ cove
    · rw [t ht hx]
      unfold taper
      rw [shift_z ht]
    rw [v hx, v (mt (shift_cove ht x).mp hx)]
  · refine liftsOn_of_guard (T := cove) (by rw [univ_inter]; exact g.lift)
      taper_lift (fun _ _ => z) (fun a => ⟨a-r, fun x _ hp => ?_⟩)
    by_cases hx : x ∈ cove
    · simpa only [sub_add_cancel] using hp.smul (h.price hx)
    rw [v hx]
    exact .zero

end Extension
end Sewing

/-! ## Forge -/

open Intake

variable {s : Stage} {c : Catalyst K} {w : Cache K KC}
    {y : KV 4 → Paint K} {x : KV 4}

private theorem ready [SpoolTheory] [ArcTheory]
    (a : Primed s y) (hx : x ∈ cove) : Ready s x (bundle x y) :=
  have f := a.fringe.bundle_solo cozy_cove q_pos.le le_rfl
  ⟨(a.high _ hx).price, (f.price hx).mono (by rarith), a.exact _ hx⟩

section

variable [SpoolTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [Catalyst.Theory]
    [GenericTheory]

private theorem unfired (h : Intake s c w) : Unfired s w where
  stored := h.tests.bounds.soft
  wall _ hx := (h.trace hx).mono (by rw [show (1.86:ℝ) = 186/100 by norm_num]; rarith [h.big])

private theorem fire [SurfPool] [Letter.Theory] (h : Intake s c w) (hk : (10:ℝ)^200 ≤ s.k) :
    Primed s w.base ∧ ∃ y, Fired s w y := by
  have a := SurfPool.forge_base h.good (unfired h) hk
  refine ⟨a, SurfPool.forge h.good (unfired h) hk ?_⟩
  intro x hx
  rw [(h.yy_at (cove_z hx) (ready a hx)).value]
  have e := (h.ledger_yy (cove_collar hx) (cove_z hx) (ready a hx)).coarse h
  rw [sub_zero] at e
  exact e.mono (by rw [show (1.86:ℝ) = 186/100 by norm_num]; rarith [h.big])

end

/-! ## Weaving -/

private def patch (s : Stage) (y : KV 4 → Paint K) (x) :=
  s.seed.drum.fabric y x - s.seed.g x

private def cloth (s : Stage) (y : KV 4 → Paint K) (x) :=
  s.seed.g x + sew (patch s y) x

private theorem seed_symm (s : Stage) (x) : (s.seed.g x).IsSymm := by
  simp only [Matrix.IsSymm, Seed.g, evenM, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

private theorem cloth_symm (s : Stage) (y : KV 4 → Paint K) (x) :
    (cloth s y x).IsSymm :=
  (seed_symm s x).add
    (((s.seed.drum.fabric_symm y _).sub (seed_symm s _)).smul _)

variable [SpoolTheory]

private theorem cloth_hall (s : Stage) (y : KV 4 → Paint K) (hx : x ∈ Day.hall) :
    cloth s y =ᶠ[nhdsZ x] s.seed.drum.fabric y :=
  (sew_hall _ hx).mono fun _ hy => by rw [cloth, hy, patch, add_sub_cancel]

variable [Letter.Theory]
    (h : Intake s c w) (a : Primed s w.base) (b : Fired s w y)

omit [SpoolTheory] in
private theorem fabric_cove (hs : s.Good) (hy : Primed s y) :
    Fringe coveMesh.pad 0 (s.seed.drum.fabric y) := by
  have hp : coveMesh.pad ≤ nearWall := Mesh.pad_mono
    (Mesh.cord_le_disc.trans (Mesh.disc_mono le_rfl (fun _ => cove_z)))
  exact ((Theory.fabric hs).comp (.pair (.of_le hp)
    (hy.fringe.map (fun _ hx => (hy.high _ hx).price)))).congr (fun _ _ => rfl)

variable [ArcTheory]

include b h a

omit [Letter.Theory] in
private theorem near (hx : x ∈ cove) :
    Price (184/100*s.k) (bundle x y - bundle x w.base) := by
  have d : disc 1000 x ⊆ disc q x := disc_anti (by rarith)
  exact (sub_bundle ((b.fringe.hol_disc cozy_cove hx).mono d)
    ((a.fringe.hol_disc cozy_cove hx).mono d)
    (fun _ hz => b.diff _ (cozy_cove.sub hx (cozy_cove.disc hx (d hz))))).mono
      (by rw [show (1.85:ℝ) = 185/100 by norm_num]; rarith [h.big])

section Price

variable [IntegrationTheory] [GenericTheory] [Catalyst.Theory] [ElemTheory]

private theorem patch_small (hx : x ∈ cove) :
    Price (18/10*s.k) (patch s y x) := by
  have k := h.ledger_fabric (cove_collar hx) (cove_z hx) (a.high _ hx).price
  have e := near h a b hx
  exact ((k.sleeve.price_sub (e.high (by rarith [h.big])) e).mono
    (by rarith [h.big])).sub_trans ((k.coarse h).mono (by rarith [h.big]))

private theorem patch_sew :
    Stored (18/10*s.k) p s.booth.spacePer (sew (patch s y)) := by
  have g := h.storedG
  refine stored_sew (((fabric_cove h.good b.toPrimed).sub
    (g.fringe_cord le_rfl)).reprice (fun _ => patch_small h a b)) ?_
  intro t ht x hx
  rw [patch, patch, Drum.fabric, Drum.fabric, b.tiles ht hx,
    g.tile (s.booth.space_true.trans ht), shift_fabricAt ht]

private theorem cloth_ready : s.Cloth (cloth s y) where
  symm := cloth_symm s y
  near x := by
    rw [cloth, add_sub_cancel_left, show (1.8:ℝ) = 18/10 by norm_num]
    exact (patch_sew h a b).price x
  stored := by
    have g := h.storedG
    have k := patch_sew h a b
    refine ((g.fringe_disc.restrict (Mesh.pad_mono (Mesh.disc_mono (by rarith) .rfl))).add
      (k.fringe_disc.mono (by rarith [h.big]))).toStored ?_
    exact fun _ ht _ => congrArg₂ (· + ·) (g.tile ht _) (k.tile ht _)

end Price

omit a

omit [ArcTheory] in
private theorem sew_wave (hx : x ∈ Day.hall) :
    s.seed.drum.wave s.seed.ink (sew y) x = 0 := by
  have hc := (of_eventually_nhdsZ (taper_hall hx)).1
  have e := sew_hall y hx
  have z := cove_z hc
  have d := h.written
  have k := b.fringe.holAt cozy_cove hc
  have m := (b.exact _ hc).ne_zero
  rw [d.eq z (k.congr e.symm) ?_, bundle_congr e, ← d.eq z k m]
  · exact b.wave _ hc
  · rw [Drum.fabric, of_eventually_nhdsZ e]; exact m

private theorem cloth_vac (hx : x ∈ Day.hall) : WAction.B omega (cloth s y) x = 0 := by
  have hc := (of_eventually_nhdsZ (taper_hall hx)).1
  have e := cloth_hall s y hx
  have k := (fabric_cove h.good b.toPrimed).holAt cozy_cove hc
  rw [ein_eq (k.congr e.symm), bundle_congr e, ← ein_eq k]
  exact b.ein _ hc

omit h [Letter.Theory] [ArcTheory] [SpoolTheory] in
private theorem sew_skew (x) : Drum.skew (sew y x) = sew y x := by
  rw [sew, ← Drum.skewLinear_apply, map_smul, Drum.skewLinear_apply]
  by_cases z : taper (foldSpace x) = 0
  · rw [z, zero_smul, zero_smul]
  · rw [b.skew _ (taper_mem z)]

omit b

theorem draft [ElemTheory] [IntegrationTheory] [Catalyst.Theory] [GenericTheory] [SurfPool]
    (hk : (10:ℝ)^200 ≤ s.k) (repair : s.Repair) {c' : Catalyst K} {n}
    (dc : c'.Good HG) (low : s.k ≤ n) (high : n ≤ s.k + 1) :
    ∃ d : Day, d.toStage = s ∧ d.now = c ∧ d.soon = c' ∧ d.height = n ∧ Draft d w := by
  obtain ⟨aw, v, bv⟩ := fire h hk
  have g := cloth_ready h aw bv
  obtain ⟨f, ground, pen⟩ := repair g h.tests.pen
  refine ⟨⟨s, cloth s v, sew v, f, c, c', n⟩, rfl, rfl, rfl, rfl, h, g, ground,
    stored_sew bv.fringe bv.tiles, sew_skew bv, fun _ => sew_wave h bv,
    ?_, ?_, fun _ => cloth_vac h bv, dc, low, high, pen, ?_, fun hx => ready aw (yard_cove hx)⟩
  · intro x hx
    change cloth s v x = _
    rw [of_eventually_nhdsZ (cloth_hall s v hx), Drum.fabric, Drum.fabric]
    have e := of_eventually_nhdsZ (sew_hall v hx)
    exact congrArg (s.seed.drum.fabricAt x) e.symm
  · intro x hx
    have e := sew_hall v (yard_hall (yard_wall hx))
    change s.seed.drum.CauchyAt _ _ (sew v) x
    rw [Drum.CauchyAt, of_eventually_nhdsZ e, difZ_congr e]
    exact bv.cauchy x hx
  · intro x hx
    change Price (18/10*s.k) (sew v x - _)
    rw [of_eventually_nhdsZ (sew_hall v (yard_hall hx))]
    exact (near h aw bv (yard_cove hx)).fst.mono (by rarith [h.big])

end Ignite

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
