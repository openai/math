module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutSurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard.CutLawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KHullArc

/-!
# Transition waves: phases along motion

* Geometry of slides and gears; what happens at duplicates and to derivatives.
* Motion estimates. ADS `dann`, F.C2. Poses testing the raw invariant
  are designed to keep center constant and pay certain variation of W
  (`dw`). This is sufficient to pay the currency in
  the difference between actual and group phases. And within a pose built
  to traverse a tiny distance in position space, even group phases
  have affordable variation.
* Finish `Lawn`: differentiation via tiny translations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

namespace Yard

variable [Zoom] {ρ : Type} {y : Yard m ρ} {h : Hue m}

namespace Proper

variable [Finite ρ] [Flute] [Pen.Press] [Camera] [Heads] [CameraLaw] [Return]
variable (hy : y.Proper)
include hy

theorem coast (h : Hue m) : y.b.Coast hy.year.A h := by
  rw [hy.roll]
  exact hy.ready.coast h

section
variable [ArcTheory]
open Filter

theorem center_fixed {a} (ha : y.b.Lit h a) :
    (y.center h) =ᶠ[nhdsZ a] fun _ => y.center h a := by
  let s := y.b.spindle h
  let rat := fun u => (y.center h u - s.first) / s.step
  obtain ⟨_, _, q, c⟩ := (hy.coast h).equipped
  have l : HolAt (y.b.chart h).light a :=
    ((q.chart.light.hol (0, a)).atZ (.disc ..)).comp ((HolAt.const 0).pair .id)
  have t : HolAt (y.center h) a :=
    ((c.hol a.1).atZ (.disc ..)).comp HolAt.id.fst
  have g : HolAt rat a := by
    simp only [rat, div_eq_mul_inv]
    exact (t.sub (.const _)).mul (.const _)
  have i (u) (hu : y.b.Lit h u) : IntK (rat u) := (hy.well.deck.key h u hu).lattice
  filter_upwards [l.contAtZ.tendsto (mem_nhdsZ.mpr (.disc 0 _)),
    g.contAtZ.tendsto (mem_nhdsZ.mpr (.disc 0 _))] with b lb gb
  have ib := i b (Stave.Bright.congr ha lb)
  have ia := i a ha
  have e : rat b = rat a := by
    by_contra! n
    exact (Roll.low_int (ib.sub ia) (sub_ne_zero.mpr n)) gb
  exact sub_left_inj.mp ((div_left_inj' (hy.coast h).step.ne').mp e)

variable [E.Size] {a : Coord K}

theorem calm_hol (ha : y.b.Lit h a) : HolAt (calm y.b h) a := by
  obtain ⟨_, _, q, _⟩ := (hy.coast h).equipped
  have u : HolAt (y.W h) a :=
    ((q.w.hol 0 (0, a)).atZ ((NearZ.disc ..).prod (.disc ..))).comp
      (x := a) (f := fun b => (0, 0, b)) ((HolAt.const 0).pair ((HolAt.const 0).pair .id))
  refine ((HolAt.id.fst.pair u).linear (mix y.b h (y.center h a))).congr ?_
  filter_upwards [hy.center_fixed ha] with b e
  rw [y.calm_mix, e]

theorem germ (ha : y.b.Lit h a) (σ : ρ → K) :
    y.gear h σ =ᶠ[nhdsZ a] fun u => calm y.b h u + y.gustMap h (y.center h a) (y.wind σ) := by
  filter_upwards [hy.center_fixed ha] with b e
  rw [gear_calm, e]

theorem gear_hol (ha : y.b.Lit h a) (σ : ρ → K) : HolAt (y.gear h σ) a :=
  ((hy.calm_hol ha).add (.const _)).congr (hy.germ ha σ).symm

theorem gear_dif (ha : y.b.Lit h a) (σ : ρ → K) :
    difZ (y.gear h σ) a = difZ (calm y.b h) a := by
  funext v
  rw [difZ_congr (hy.germ ha σ), (hy.calm_hol ha).difZ_add (.const _), difZ_const, add_zero]

end

theorem seam {a a'} (ha : y.b.Lit h a) (haa : (y.b.chart h).Same a a') (σ : ρ → K) :
    y.b.Seam h (y.packet h σ a) (y.packet h σ a') := by
  let t := (y.wind σ).1
  let z := (y.wind σ).2
  let m := y.b.surf h t z
  have e {u} (s : y.b.Surf hy.year.A h t z u (m u)) :
      y.packet h σ u = y.b.packet h (m u) := by
    unfold packet Roll.packet
    rw [s.center, s.w]
    rfl
  have s := (hy.coast h).glide haa.left t z
  have s' := (hy.coast h).glide haa.right t z
  rw [e s, e s']
  apply hy.well.deck.duplicate _ _ _ (s.lit ha)
  unfold m
  exact ⟨(s.lit ha).light_pos, s'.light.symm ▸ haa.right, by rw [s.pos, s'.pos, haa.pos]⟩

theorem witness_lit {x a} (ha : y.Witness h x a) : y.b.Lit h a :=
  (hy.coast h).lit ha.1

theorem same {x a a'} (ha : y.Witness h x a) (ha' : y.Witness h x a') :
    (y.b.chart h).Same a a' :=
  ⟨(hy.witness_lit ha).light_pos, (hy.witness_lit ha').light_pos, ha.2.trans ha'.2.symm⟩

theorem related {x a a'} (ha : y.Witness h x a) (ha' : y.Witness h x a') :
    ∃ z, y.b.Surf hy.year.A h 0 z a a' :=
  (hy.coast h).same (hy.same ha ha')

theorem patch_of_lit {x a} (hx : x ∈ y.patch h) (ha : y.b.Lit h a)
    (e : (y.b.chart h).pos a = x) : y.Witness h x a := by
  obtain ⟨c, u, v⟩ := hx.2.2
  obtain ⟨_, t⟩ := (hy.coast h).same
    ⟨((hy.coast h).lit u).light_pos, ha.light_pos, v.trans e.symm⟩
  exact ⟨t.attached u, e⟩

theorem witness_seam {x a a'} (ha : y.Witness h x a) (ha' : y.Witness h x a') (σ) :
    y.b.Seam h (y.packet h σ a) (y.packet h σ a') :=
  hy.seam (hy.witness_lit ha) (hy.same ha ha') σ

theorem shift_jump {x a a'} (ha : y.Witness h x a) (ha' : y.Witness h x a')
    (σ) (i : Pin m) : IntK (y.shift h σ a i - y.shift h σ a' i) := by
  have s := hy.witness_seam ha ha' σ
  cases i with
  | mask => exact s.mask
  | knot p i =>
    simp only [shift]; split
    · rw [← sub_div]
      exact s.vertex _ _ _ _ .one .zero
    · rw [sub_zero]
      exact .zero
  | tick p i =>
    simp only [shift]; split
    · rw [← sub_div]
      exact s.vertex _ _ _ _ .zero .one
    · rw [sub_zero]
      exact .zero

end Proper

/-! ## Paying for contractions with W -/

open BandPrice

variable [Finite ρ] [Flute] [Pen.Press] [Camera] [Heads]

namespace Proper

variable (hy : y.Proper)
include hy

theorem shifted (p) : Price 0 (y.b.shift p) := by
  have o : Price 0 y.b.offset := by
    rw [hy.register.offset]
    ezprice [hy.register.pos]
  rw [hy.well.ink.printed.shift]
  cases p with
  | stress d _ =>
    change Price 0 (Pen.Print.offset y.b.offset d)
    intro i j
    simp only [Pen.Print.offset, Matrix.of_apply]
    exact iteInduction (fun _ => o) (fun _ => Price.zero)
  | solo _ | pole _ => exact Price.zero

omit [Request] [Design] [Forecast] [Finite ρ] [Flute] [Pen.Press] [Camera] [Heads] hy in
theorem contract_comm (u v : Head.Sym K) : contract u v = contract v u := by
  simp only [contract, mul_comm]

/-- Contraction. -/
def pinch (w : Head.Sym K) : Head.Sym K →ₗ[K] K where
  toFun := contract w
  map_add' := contract_add w
  map_smul' k v := contract_smul w v k

theorem bill_paid {w : Head.Sym K} (pw : Price 0 w)
    (wp : Price (y.toll h) (contract w (y.b.P h))) (wq : Price (y.toll h) (contract w (y.b.Q h)))
    {d} (td : y.b.Tight h d) (k) : Price 0 (contract w (y.b.bill h k d)) := by
  change Price 0 (pinch w (∑ p, _))
  rw [map_sum]
  refine Price.sum fun p _ => ?_
  let u := (k p).atLast (d.knot p)
  let v := (k p).atLast (d.tick p)
  have ku : Price 0 u := by
    unfold u Label.atLast; split
    · exact (td.knot_price hy.register _ _).neg
    · exact Price.zero
  have kv : Price (-(y.skin.f * h.band.grid)) v := by
    unfold v Label.atLast; split
    · exact (td.tick_price hy.register _ _).neg
    · exact Price.zero
  have plot : Price 0 (y.b.plot h v) := by
    unfold Roll.plot
    ezprice [kv, hy.register.mesh_price h, hy.register.tau]
  have shift : Price 0 (contract w (y.b.shift p)) := by
    unfold contract
    apply Price.sum; intro i _
    apply Price.sum; intro j _
    ezprice [pw, hy.shifted p]
  change Price 0 (pinch w (y.b.money h p u v))
  simp only [Roll.money, map_add, map_smul, map_sub,
    pinch, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  rw [hy.register.chirp]
  ezprice [ku, plot, wp, wq, shift]

theorem cash_arc [ElemTheory] {z a} (g : y.Flight h z a) {d}
    (td : y.b.Tight h d) (k) : Arc (fun t => KC.phase (y.cash h k d (a t))) := by
  simp only [cash, fun t => contract_comm (y.W h (a t)) (y.b.bill h k d)]
  let L := pinch (y.b.bill h k d)
  apply (g.w.linear L).phase
  intro t ht
  rw [← map_sub]
  change Price 0 (contract _ _)
  rw [contract_comm]
  obtain ⟨pw, u, v⟩ := g.dw t ht
  exact hy.bill_paid pw u v td k

theorem tailwind [ElemTheory] [Return] [CameraLaw] : y.Tailwind where
  lit t := (hy.coast _).lit t
  repay g _ td := hy.cash_arc g td _

end Proper

/-! ## Small motions -/

section

variable (y : Yard m ρ)

/-- Pay if data vary this little. -/
abbrev tiny := y.skin.f * (db m * c 11.8)
/-- Target gear variation. -/
abbrev pin := y.skin.f * (db m * c 10)
/-- Smaller variation cost, for frequency bounds. -/
abbrev mite := y.skin.f * (db m * c 6)

end

namespace Proper

variable (hy : y.Proper)
include hy

theorem weight_bound (h p i) {k t} (pk : Price 0 k) (pt : Price 0 t) :
    Price 0 (y.b.weight h p i k t) := by
  have q : Price 0 (y.b.plot h t) := by
    unfold Roll.plot
    ezprice [pt, hy.register.mesh_price h, hy.register.tau, hy.register.grid_pos h]
  ezprice [hy.well.ink.repair h p i k t pk q, pk, hy.well.ink.ref p i, hy.register.pos]

private abbrev fee (y : Yard m ρ) := y.skin.f * (db m * c 11.7)

private theorem fees :
    0 < fee y ∧ Roll.clarity m y.skin.f ≤ fee y ∧ y.pin ≤ y.tiny - 4 * fee y := by
  eprice [hy.register.pos]

omit [Finite ρ] [Flute] [Pen.Press] [Camera] [Heads] hy in
private theorem mask_calc (h z) {r T : ℝ} (hr : 0 ≤ r)
    (s : Price (-r) (y.b.soft h)) (p : Price (-r) y.b.pitch) (f : Price (-r) (y.b.fix h z))
    {l} (pl : Price T l) : Price (T - 4 * r) (y.b.penMask h z l) := by
  unfold Roll.penMask
  zprice [hr, s, p, f, pl]

theorem mask_paid (h z) {l} (pl : Price y.tiny l) :
    Price y.pin (y.b.penMask h z l) := by
  obtain ⟨r, u, v⟩ := hy.fees
  refine (mask_calc h z r.le ?_ ?_ ((hy.well.marks.fix h z).mono (neg_le_neg u)) pl).mono v
  · rw [hy.register.soft]
    refine (ExactPrice.mon _).price.mono (neg_le_neg ?_)
    apply mul_le_mul_of_nonneg_left _ hy.register.pos.le
    exact h.mask_bounds.2.trans (by eprice [])
  · rw [hy.register.pitch]; ezprice [hy.register.pos]

omit [Finite ρ] [Flute] [Pen.Press] [Camera] [Heads] hy in
private theorem pen_calc (h z p i) {r T : ℝ} (hr : 0 ≤ r)
    (s : Price (-r) (y.b.hard h)) (a : Low r y.b.alpha)
    (v : Price 0 (y.b.vel p i))
    (d : ∀ j, Price (-r) (y.b.dot h p i j z))
    {k t} (pk : Price 0 k) (pt : Price 0 t) (w : Price 0 (y.b.weight h p i k t))
    {u} (pu : Price T u) : Price (T - 4 * r) (y.b.pen h p i k t (z, u)) := by
  dsimp only [Roll.pen]
  zprice [hr, s, a, v, d 0, d 1, pk, pt, w, pu]

theorem pen_paid (h z p i) {k t} (pk : Price 0 k) (pt : Price 0 t)
    {u} (pu : Price y.tiny u) : Price y.pin (penLinear y.b h z p i k t u) := by
  obtain ⟨r, l, m⟩ := hy.fees
  refine (pen_calc h z p i r.le ?_ ?_ (hy.well.ink.vel p i)
    (fun j => (hy.well.marks.dot h p i j z).mono (neg_le_neg l))
    pk pt (hy.weight_bound _ _ _ pk pt) pu).mono m
  · rw [Roll.hard, hy.register.n, hy.register.tier]
    have t := hy.register.tau.pow (level h)
    rw [mul_zero] at t
    ezprice [t, hy.register.pos]
  · rw [hy.register.alpha]
    ezprice [hy.register.pos]

variable [E.Size]

theorem mix_paid (h z) {u} (pu : Price y.tiny u) : Price y.pin (mix y.b h z u) := by
  have one : Price 0 (1 : K) := by zprice []
  intro i
  obtain ⟨⟨j, p⟩ | _, rfl⟩ := (dial m).surjective i
  · change Price _ (embed _ (note _ _ _ _) (clock j p))
    by_cases e : j = h
    swap
    · rw [embed_ne _ e]; exact Price.zero
    subst j
    rw [embed_clock]
    cases p with
    | mask => exact hy.mask_paid h z pu.1
    | knot q i =>
      rw [note]
      split
      · zprice [hy.pen_paid h z q i.castSucc one Price.zero pu]
      · exact Price.zero
    | tick q i =>
      rw [note]
      split
      · zprice [hy.pen_paid h z q i.castSucc Price.zero one pu]
      · exact Price.zero
  · change Price _ (embed ..)
    rw [embed_extra]
    exact Price.zero

theorem gust_paid {z} (k : y.b.Key h z) {v} (pv : Price y.tiny v) :
    Price y.pin (y.gustMap h z v) := by
  apply hy.mix_paid
  change Price _ ((y.b.spindle h).delta z v.1 v.2, _)
  dsimp only [Spindle.delta]
  zprice [k.azim, k.tilt, pv]

omit [E.Size] in
theorem route_le : y.route ≤ y.skin.cost := by eprice [hy.register.pos]

omit [E.Size] in
theorem cost_le : y.skin.cost ≤ y.skin.f := by eprice [hy.register.pos]

omit [E.Size] in
theorem stamp_paid (h : Hue m) (i : Fin 3) : 0 ≤ y.stamp h i := by
  fin_cases i <;> simp [stamp] <;> eprice [hy.register.pos]

theorem tiny_sky {a} (ha : y.b.Lit h a) {σ τ} (v : τ ∈ disc y.skin.cost σ) :
    Price y.pin (y.gear h τ a - y.gear h σ a) := by
  rw [gear_calm, gear_calm, add_sub_add_left_eq_sub, ← map_sub]
  exact hy.gust_paid (hy.well.deck.key h a ha) (hy.variation _ _ v)

variable [Return] [CameraLaw] [ArcTheory]

theorem tiny_walk {x x'} (hx : x ∈ y.patch h) (xmem : x' ∈ disc y.skin.cost x) (σ) :
    ∃ a a', y.Witness h x a ∧ y.Witness h x' a' ∧
      Price y.pin (y.gear h σ a' - y.gear h σ a) ∧
      High 0 ((y.b.wing h).shine a'.1 - (y.b.wing h).shine a.1) := by
  obtain ⟨u, t, a, f, rfl, rfl, ht, hi⟩ := hy.day.traverse hx σ hy.route_le xmem
  have g : High y.tiny t := hi.mono (by eprice [hy.register.pos])
  refine ⟨_, _, f.witness 0 zero_mem_delta, f.witness t ht, ?_, ?_⟩
  · rw [gear_calm, gear_calm, y.calm_mix, y.calm_mix,
      show y.center h (a t) = _ from f.center _ ht, add_sub_add_right_eq_sub, ← map_sub]
    apply hy.mix_paid
    let v := fun r => ((a r).1, y.W h (a r))
    have pv (r) (hr : r ∈ delta) : Price 0 (v r - v 0) :=
      ⟨fun i => (f.stamp r hr i).price.mono (hy.stamp_paid h i), (f.dw r hr).1⟩
    have av : Arc (fun r => v r - v 0) := (f.arc.fst.pair f.w).sub (.const _)
    simpa only [zero_add, sub_self, sub_zero] using
      av.price_sub pv ht zero_mem_delta (show Price y.tiny _ by simpa using g.price)
  · obtain ⟨_, q, _⟩ := (hy.coast h).equipped
    apply f.shine.high_sub _ ht zero_mem_delta
    intro r _
    obtain ⟨l, u⟩ := q.shine (a r).1
    exact (show Price 0 (1 : K) by zprice []).of_abs_le (by simpa [abs_of_nonneg l] using u)

theorem tiny_jump {x x'} (hx : x ∈ y.patch h) (xmem : x' ∈ disc y.skin.cost x)
    {a a'} (ha : y.Witness h x a) (ha' : y.Witness h x' a') (σ) (i) :
    Roll.NearTurn y.pin (y.shift h σ a' i - y.shift h σ a i) := by
  obtain ⟨b, b', hb, hb', p, _⟩ := hy.tiny_walk hx xmem σ
  have p := p.apply (clock h i)
  rw [Pi.sub_apply, gear, gear, embed_clock, embed_clock] at p
  use (y.shift h σ a' i - y.shift h σ b' i) - (y.shift h σ a i - y.shift h σ b i)
  refine ⟨(hy.shift_jump ha' hb' σ i).sub (hy.shift_jump ha hb σ i), ?_⟩
  rw [sub_sub_sub_comm, sub_sub_cancel, sub_sub_cancel]
  exact p

omit [E.Size] [Return] [CameraLaw] [ArcTheory] in
theorem tiny_patch {x x'} (hx : x ∈ y.patch h) (xmem : x' ∈ disc y.skin.cost x) :
    x' ∈ y.patch h :=
  hy.day.open_patch hx (High.mono xmem hy.route_le)

theorem tiny_has {k x x'} (s : y.Has x k) (xmem : x' ∈ disc y.skin.cost x) : y.Has x' k :=
  { s with
    patch := fun h n => hy.tiny_patch (s.patch h n) xmem
    shiny := by
      intro h n a ha r hr
      obtain ⟨b, b', hb, hb', _, p⟩ := hy.tiny_walk (s.patch_hard n) xmem 0
      obtain ⟨_, g⟩ := hy.related hb' ha
      rw [g.shine]
      obtain ⟨v, l, u⟩ := exists_between hr
      have low := s.shiny h n b hb v u
      have step := Stave.Bright.gt_high (Stave.Bright.real (sub_pos.mpr l)) p.neg
      rw [map_sub] at step
      linarith only [step, low] }

theorem tiny_sat {x x'} (hx : x ∈ y.patch h) (xmem : x' ∈ disc y.skin.cost x)
    {a a'} (ha : y.Witness h x a) (ha' : y.Witness h x' a')
    {d θ σ} (v : y.Orbit h d θ σ a) : y.Orbit h d θ σ a' := by
  apply Roll.Satellite.shift hy.register v
  cases y.fixed with
  | some _ =>
    simp only [Option.getD_some, sub_self]
    exact .int .zero
  | none =>
    simp only [Option.getD_none, add_sub_add_left_eq_sub]
    obtain ⟨w, i, p⟩ := hy.tiny_jump hx xmem ha ha' σ .mask
    exact ⟨w, i, p.mono (by eprice [hy.register.pos])⟩

end Proper

/-! ## Undoing jumps

Comparing outfits possibly with different chart choices over an arc.
When patches are present at nearby spatial arguments, the corresponding
outfit components differ by integers plus affordable amounts (tiny_jump).
Along the arc we don't have to pay for the integers, because they are
constant. Use the intermediate value theorem.
-/

section
open scoped ZoomCalc.KGrow
omit [Request] [Design] [Forecast] [Finite ρ] [Flute] [Pen.Press] [Camera] [Heads]

theorem flatten {r : ℝ} (p : 0 < r) {x : K} (h : |x| ≤ 1 / 2) (j : Roll.NearTurn r x) :
    Price r x := by
  obtain ⟨z, iz, u⟩ := j
  by_cases e : z = 0
  · simpa [e] using u
  have a : |x - z| < 1 / 2 := by kgrow [p, u]
  have b := abs_sub_le z x 0
  rw [sub_zero, sub_zero, abs_sub_comm z] at b
  linarith only [h, a, b, Roll.one_int iz e]

theorem no_jump [ArcTheory] [IntegrationTheory] {r : ℝ} (p : 0 < r)
    {u : K → K} (a : Arc u) (j : ∀ s ∈ delta, Roll.NearTurn r (u s))
    {t} (ht : t ∈ delta) : Price r (u t - u 0) := by
  have b : Set.uIcc 0 t ⊆ delta := by
    intro s hs
    rw [mem_delta]
    refine (mem_delta.mp ht).of_abs_le (abs_le.mpr ?_)
    rcases Set.mem_uIcc.mp hs with ⟨l, h⟩ | ⟨l, h⟩
    · exact ⟨(neg_nonpos.mpr (abs_nonneg _)).trans l, h.trans (le_abs_self _)⟩
    · exact ⟨(neg_abs_le _).trans l, h.trans (abs_nonneg _)⟩
  suffices |u t - u 0| ≤ 1 / 2 from flatten p this ((j _ ht).sub (j _ zero_mem_delta))
  by_contra! h
  obtain ⟨y, yh, ye⟩ : ∃ y ∈ Set.uIcc (u 0) (u t), |y - u 0| = 1 / 2 := by
    rw [lt_abs] at h
    rcases h with h | h
    · exact ⟨u 0 + 1 / 2, Set.mem_uIcc.mpr (.inl ⟨by linarith, by linarith⟩), by simp⟩
    · exact ⟨u 0 - 1 / 2, Set.mem_uIcc.mpr (.inr ⟨by linarith, by linarith⟩), by simp⟩
  obtain ⟨s, hs, rfl⟩ := intermediate_valueZ (a.lifts_delta.mono b) yh
  have py := flatten p ye.le ((j _ (b hs)).sub (j _ zero_mem_delta))
  kgrow [py, p, ye]
end

variable [E.Size]

omit [Finite ρ] [Flute] [Pen.Press] [Camera] [Heads] in
theorem row_entry (k : Mode m K) (h : Hue m) (i) :
    k (clock h i) = (score k h).write i := by cases i <;> rfl

omit [Finite ρ] [Flute] [Pen.Press] [Camera] [Heads] in
theorem Has.active {x k} (s : y.Has x k) {j} (n : k j ≠ 0) :
    ∃ h i, x ∈ y.patch h ∧ j = clock h i := by
  obtain ⟨⟨h, i⟩ | j, rfl⟩ := (dial m).surjective j
  · refine ⟨h, i, s.patch h (fun e => n ?_), rfl⟩
    change k (clock h i) = 0
    rw [row_entry k, e]
    cases i <;> rfl
  · exact (n (s.extras j)).elim

namespace Proper
open scoped ZoomCalc.ZRead

variable (hy : y.Proper)
include hy

theorem wage {x k} (s : y.Has x k) (r : y.b.Range y.skin.f (score k)) : Price (-y.mite) k := by
  intro i
  obtain ⟨⟨h, i⟩ | j, rfl⟩ := (dial m).surjective i
  · change Price _ (k (clock h i))
    rw [row_entry k]
    cases i with
    | mask => exact (r.mask h).2.mono (by eprice [hy.register.pos])
    | knot p i => exact ((r.hard h).1.knot_price hy.register p i).mono (by eprice [hy.register.pos])
    | tick p i => exact ((r.hard h).1.tick_price hy.register p i).mono (by eprice [hy.register.pos])
  rw [s.extras]
  exact Price.zero

variable {f : Surface m ρ} [FourierTheory]

theorem wage_mode (s : y.Grows f) {k} (ik : CartInt k) {z} (n : Clock.mode f k z ≠ 0) :
    Price (-y.mite) k :=
  hy.wage (s.has k ik z.1 z.2 n) (hy.score_range s ik n)

variable [Return] [CameraLaw] [ArcTheory] [ElemTheory] [IntegrationTheory]

/-- Weather using clock shifts based at nearby points
(at each instant the reference uses the same sky parameter). -/
theorem nearby (s : y.Grows f) {z} (hz : z ∈ y.poses) {x : K → K4} {q}
    (close : ∀ t ∈ delta, x t ∈ disc y.skin.cost (z t).2)
    (o : y.Outfit (fun t => ((z t).1, x t)) q) :
    ∀ θ, Arc (fun t => f (θ - q t, z t)) := by
  refine (weather_mode s.lifts s.periodic z q).mpr fun k ik => ?_
  by_cases a : ∀ t ∈ delta, Clock.mode f k (z t) = 0
  · exact (Arc.const 0).congr (fun t ht => by dsimp only; rw [a t ht, mul_zero])
  push Not at a
  obtain ⟨r, hr, n⟩ := a
  have b := s.has k ik (z r).1 (z r).2 n
  have p := hy.wage_mode s ik n
  obtain ⟨w, d⟩ := hy.outfit hz
  suffices a : Arc (fun t => waveZ k (w t - q t)) by
    refine (a.mul (s.mode hz d ik)).congr fun t _ => ?_
    dsimp only
    rw [← mul_assoc, ← waveZ_add_right, show w t - q t + -w t = -q t by abel]
  simp only [waveZ, pairZ_mode, dotProduct]
  refine Arc.wave (.sum fun i _ => (Arc.const _).mul ((d.arc.sub o.arc).apply i)) fun t ht => ?_
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun j _ => ?_
  rw [← mul_sub]
  by_cases e : k j = 0
  · rw [e, zero_mul]
    exact Price.zero
  have diff : Price y.pin ((w t - q t) j - (w 0 - q 0) j) := by
    refine no_jump (by eprice [hy.register.pos]) ((d.arc.sub o.arc).apply j) ?_ ht
    obtain ⟨h, i, patch, rfl⟩ := b.active e
    obtain ⟨_, u⟩ := hy.day.kin hz hr patch
    intro r hr
    have here := u.patch r hr
    obtain ⟨a, ha, e⟩ := d.match_shift r hr h here
    obtain ⟨a', ha', e'⟩ := o.match_shift r hr h (hy.tiny_patch here (close r hr))
    rw [Pi.sub_apply, e, e', ← neg_sub]
    exact (hy.tiny_jump here (close r hr) ha ha' _ i).neg
  exact ((p.apply j).mul diff).mono (by eprice [hy.register.pos])

/-- Width in position, over disc where we can use some hue.
With support on that hue, this gives width everywhere. -/
theorem x_on_patch (s : y.Grows f) {x} (hx : x ∈ y.patch h) (θ σ) :
    Hol (fun p => f (θ, σ, p)) (disc y.skin.cost x) := by
  intro u a b
  have hz := hy.day.on_route hx σ a (fun _ ht => High.mono (b ht) hy.route_le)
  obtain ⟨q, o⟩ := hy.outfit hz
  have d : y.Outfit (fun _ => (σ, u 0)) (fun _ => q 0) :=
    ⟨.const _, fun _ _ => o.match_shift 0 zero_mem_delta⟩
  have m := hy.nearby s hz (x := fun _ => u 0)
    (fun _ ht => by rw [disc_eq (b ht)]; exact b zero_mem_delta) d (θ + q 0)
  simpa using m

theorem x_width (s : y.Grows f) (θ σ x)
    (support : ∀ p, f (θ, σ, p) ≠ 0 → p ∈ y.patch h) :
    Hol (fun p => f (θ, σ, p)) (disc y.skin.cost x) := by
  by_cases a : ∀ p ∈ disc y.skin.cost x, f (θ, σ, p) = 0
  · exact (Hol.const 0).congr (fun _ h => (a _ h).symm)
  push Not at a
  obtain ⟨p, m, n⟩ := a
  rw [← disc_eq m]
  exact hy.x_on_patch s (support p n) θ σ

theorem translate (s : y.Grows f) {d : K4} (hd : High y.skin.f d) :
    y.Grows (fun z => f (z.1, z.2.1, z.2.2 + d)) := by
  have m (x : K4) : x ∈ disc y.skin.cost (x + d) := by
    change High _ _
    rw [show x - (x + d) = -d by abel]
    exact hd.neg.mono hy.cost_le
  exact {
    lifts := by zread [s.lifts]
    periodic z := s.periodic (z.1, z.2 + d)
    has k ik σ x n := hy.tiny_has (s.has k ik σ (x + d) n) (m x)
    sat h k ik θ σ x n a wa := by
      by_cases e : (score k).hard h = 0
      · rw [e]
        exact hy.orbit_zero ..
      change slice h f k (θ, σ, x + d) ≠ 0 at n
      obtain ⟨j, ij, rfl, v⟩ := slice_ne_mode h (lifts_clock s.lifts _) (s.periodic _) ik n
      rw [hard_trim] at e
      have p := (s.has j ij _ _ v).patch_hard e
      obtain ⟨b, wb⟩ := p.2.2
      exact hy.tiny_sat p (m x) wb wa (s.sat h _ ik θ σ (x + d) n b wb)
    weather z hz q o :=
      hy.nearby s (hy.day.shift hz hd) (x := fun t => (z t).2) (fun _ _ => m _) o
  }

/-- Differentiate translations within the hull. -/
theorem dif [HullTheory] (s : y.Grows f) (w) (u : UniformZ w f) (v : K4) :
    y.Grows (fun z => difZ f z (0, 0, v)) := by
  let F (d) (_ : Unit) : Surface m ρ := fun z => f (z.1, z.2.1, z.2.2 + d)
  let r := max y.skin.f w
  have lane (d) (h : d ∈ disc r 0) : y.Grows (F d ()) :=
    hy.translate s ((show High r d by simpa [disc] using h).mono (le_max_left ..))
  have hol (b z) : Hol (fun d => F d b z) (disc r 0) := by
    rintro a g h
    apply (u.hol z).arc ((Arc.const _).pair ((Arc.const _).pair ((Arc.const _).add g)))
    rintro t ht
    exact High.pair mem_disc_self (High.pair mem_disc_self
      (by simpa [disc] using disc_anti (le_max_right ..) (h ht)))
  have got : y.Grows _ := (stable_grows hy.day).hol_difZ lane hol v
  refine (congrArg y.Grows (funext fun z => ?_)).mp got
  rcases z with ⟨θ, σ, x⟩
  dsimp only
  rw [← difZ_line, ← difZ_line (f := f)]
  simp [F]

theorem government [HullTheory] : y.Law where
  lifts_gear := hy.lifts_gear
  dot := y.dot_gear
  music := y.music_gear
  hol_gear _ _ _ l := hy.gear_hol l _
  dif_gear _ _ _ l := hy.gear_dif l _
  outfit := hy.outfit
  stationary _ s := hy.stationary _ s (fun _ => hy.outfit)
  stable := stable_grows hy.day
  mul := Grows.mul
  star := Grows.star
  from_modes := hy.from_modes
  dif := hy.dif
  range s _ i n _ _ := hy.range s i n
  width s _ k σ _ := hy.width hy.tailwind false s k σ
  width_song s _ k σ _ := hy.width hy.tailwind true s k σ

end Proper
end Yard

theorem makeLawn [Flute] [E.Size] [Pen.Press] [Camera] [Heads] [CameraLaw] [Return]
    [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory] [HullTheory] : Lawn where
  law h := h.government

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.makeLawn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
