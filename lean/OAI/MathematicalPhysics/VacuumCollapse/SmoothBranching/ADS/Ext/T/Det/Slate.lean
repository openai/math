module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.DetAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Observe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderFan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Recording the pocket tests

We use a real success criterion (`Slate`) slightly larger in coverage
than the actual centers required. In particular, this lets us export
the early tests to arbitrarily late use. See `Offer` for its contents.
Passage works as follows:

* On writing, we start with `Promise`, good tests against the
  nonzero zoom integers at finalization. There's room in the price for
  going back to a raw clearance.
* On reading, we use raw success to certify `Ready` (zoom tests).
  Even at late stages we can read the data, and the clearance is
  still sufficient.

There is no need to record *preferred* private axial frequencies up to
a certain cutoff; the real criterion works for the whole lattice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc Glide Stage Ultra Filter D.E.Touch
open scoped Matrix.Norms.Elementwise

/-! ## The raw slate -/

/-- Record a pocket chart germ using raw derivatives in all pullbacks. -/
def rawG (b : Ann ℝ) (q : V 4) : Mat 4 4 :=
  (b.len^2)⁻¹ • Film.rawPull b.gCart b.chart q

def rawPocket (b : Ann ℝ) (lam mz : ℝ) (u : V 4) : Film ℝ where
  g v := b.a^2 • Film.rawPull (rawG b) b.pocket (u+v)
  lam := b.pocketUnit^2 * lam
  freq := mz * (b.pocketUnit/3)

def rawCenter (b : Ann ℝ) : Fin 4 → ℝ :=
  ![b.offR, Real.pi - b.offL, Real.pi + b.offL, 2 * Real.pi - b.offR]

structure Zone (l : Lane) (b : Ann ℝ) (cut : ℝ) (u : V 4) (j : Fin 2) : Prop where
  bounded (i) : |u i| ≤ 101
  depth : |u 2| ≤ cut
  door : l = .main → ∃ (i : Fin 4) (k : ℤ), side i = j ∧
    |u 3 / b.a - (rawCenter b i + k * (2 * Real.pi))| < b.door

def Paper.LightR {n} (p : Paper ℝ n) (cut : ℝ) : Prop :=
  |p.ratio - 1| ≤ 1/10^7 ∧
    ∀ i k j, |p.coeff i k j| ≤ cut⁻¹

section
variable [Request] [Design] [Battery] [Block]

/-- Two fixed cards suffice; for the pocket to either side
of a given equatorial crossing, use the corresponding card. -/
structure Offer (l : Lane) (b : Ann ℝ) (lam mz cut : ℝ)
    (P : Fin 2 → Card ℝ) : Prop where
  light (j) : (P j).LightR cut
  pass (u j) : Zone l b cut u j →
    ((rawPocket b lam mz u).report (P j)).Pass cut

def Slate (l : Lane) (b : Ann ℝ) (lam mz cut : ℝ) : Prop := ∃ P, Offer l b lam mz cut P
end

/-! ## Reading the pocket -/

section
variable [Zoom]

private lemma wide {b : Ann K} {p} (hp : b.Wide p) :
    NearZ p b.pitches := by
  obtain ⟨v, h⟩ := exists_low (sub_pos.mpr hp).ne'
  refine ⟨v, fun q hq => (abs_sub_le q p b.p₀).trans_lt ?_⟩
  rw [← lt_sub_iff_add_lt]
  zprice +sign [hq, h, sub_pos.mpr hp]

private lemma band {b : Ann K} {q} (hq : q ∈ b.band) :
    NearZ q b.band := by
  obtain ⟨v, h⟩ := wide (b := b) hq
  exact ⟨v, fun _ hx => h ((show High _ _ from hx).apply 2)⟩

private lemma tube {b : Ann K} {w} (a : b.Regular w) {x} (hx : x ∈ b.tube) :
    NearZ x b.tube :=
  (a.pitch_lifts.preimage_near (Set.mem_univ x) (wide (b := b) hx)).mono
    fun y h => h (Set.mem_univ y)

structure View (b : Ann K) (r : Hy (Ann ℝ)) (w : ℝ) : Prop where
  regular : b.Regular w
  link : b.Link r
  chart : TameZ r.chart b.toSpine.band
  cart : TameZ r.gCart b.toSpine.tube

namespace View

variable {b : Ann K} {r : Hy (Ann ℝ)} {w : ℝ}

lemma unit (h : View b r w) : Reads b.pocketUnit r.pocketUnit :=
  h.link.len.div h.link.a h.regular.a.pos.ne'

lemma center (h : View b r w) (i) : Reads (b.center i) (rawCenter r i) := by
  fin_cases i
  · exact h.link.offR
  · exact Reads.pi_const.sub h.link.offL
  · exact Reads.pi_const.add h.link.offL
  · exact ((Reads.ofNat 2).mul .pi_const).sub h.link.offR

lemma law (h : View b r w) (u) : DrawsAt b.pocket r.pocket u := by
  apply DrawsAt.pi
  have v (i) : DrawsAt (fun x => x i) (fun (x : V 4) => x i) u :=
    DrawsAt.id.apply i
  intro i
  fin_cases i
  · exact ((v 0).mul (.const h.unit)).mul (.const h.link.red)
  · exact ((v 1).mul (.const h.unit)).div (.const (.ofNat 3)) (by norm_num)
  · exact .add (.const h.link.pdag)
      ((v 2).div (.const h.link.a) h.regular.a.pos.ne')
  · exact (v 3).div (.const h.link.a) h.regular.a.pos.ne'

variable [TransferTheory]

lemma draws (h : View b r w) {q} (hq : q ∈ b.band) :
    DrawsAt b.g (rawG r) q :=
  .smul (.const ((h.link.len.pow 2).inv (pow_ne_zero 2 h.regular.len.pos.ne')))
    (Film.draws_pull
      ⟨_, band (b := b) hq, h.link.chart, h.chart⟩
      ⟨_, tube h.regular (h.regular.toCharted.into hq), h.link.gCart, h.cart⟩)

lemma film (h : View b r w) {lam mz : K} {lr mr : Hy ℝ}
    (hl : Reads lam lr) (hm : Reads mz mr)
    {u} (hu : u ∈ b.pocketBand) {v : Hy (V 4)} (hv : Reads u v) :
    (pocket b lam mz u).Link (rawPocket r lr mr v) where
  lam := (h.unit.pow 2).mul hl
  freq := hm.mul (h.unit.div (.ofNat 3) (by norm_num))
  draw := .smul (.const (h.link.a.pow 2))
    ((Film.draws_pull (h.law (u+0)) (h.draws
      (show u+0 ∈ b.pocketBand by simpa only [add_zero]))).comp
      (.add (.const hv) .id))

end View
end

/-! ## Reading a card -/

section
variable [Zoom]

private lemma of_bound {b : K} {x y : Hy ℝ} (h : Reads b y) (e : Ev (|x| ≤ y)) :
    Reads (K.of x) x := by
  apply Moderate.reads
  exact h.moderate.of_bound (.of_abs_le (e.mono (fun h => h.trans (le_abs_self _))))

private lemma epsilon : Reads (1 / (10:K)^7) (1 / (10:ℝ)^7) :=
  Reads.one.div ((Reads.ofNat 10).pow _) (by norm_num)

lemma of_light {n} {p : Hy (Paper ℝ n)} {cut : K} {cr : Hy ℝ}
    {w} (hc : Reads cut cr) (cost : Low w cut)
    (light : Ev (p.LightR cr)) :
    ∃ P : Paper K n, P.Link p ∧ P.Light w := by
  obtain ⟨hr, h⟩ := ev_and.mp light
  have e := of_bound epsilon hr
  have ci := hc.inv cost.ne_zero
  have bound (i k j) := h.mono fun hi => hi i k j
  have rd (i k j) := of_bound ci (bound i k j)
  refine ⟨⟨K.of (p.ratio - 1) + 1, fun i k j => K.of (p.coeff i k j)⟩,
    ⟨(e.add .one).congr (Ev.of_forall (sub_add_cancel _ _)),
      fun i k j => rd i k j⟩, ?_, ?_⟩
  · simpa using e.abs.le epsilon hr
  · intro i k j
    change Price _ (K.of (p.coeff i k j))
    zprice +sign [(rd i k j).abs.le ci (bound i k j), cost]

end

/-! ## Write -/

section

private lemma ev_all {α : Type} [Finite α] {P : Hy (α → Prop)}
    (h : ∀ i, Ev (P i)) : Ev (∀ i, P i) :=
  eventually_all.mpr h

private lemma ev_some {α : Type} [Finite α] {P : Hy (α → Prop)}
    (h : Ev (∃ i, P i)) : ∃ i, Ev (P i) := by
  by_contra! e
  have g := ev_all fun i => ev_not.mpr (e i)
  obtain ⟨_, ⟨i, hi⟩, f⟩ := Ev.exists_point (ev_and.mpr ⟨h,g⟩)
  exact f _ hi

variable [Request] [Design] [Block] {l : Lane}
    {b : Ann K} {r : Hy (Ann ℝ)} {w : ℝ} {cr : Hy ℝ}

lemma thin_light {P} (t : Thin P) {p : Hy (Card ℝ)} (link : P.Link p)
    (hc : Reads (mon (annWidth l)) cr) : Ev (p.LightR cr) := by
  apply ev_and.mpr
  constructor
  · exact ((link.1.sub .one).abs.ev_lt epsilon (by zprice +sign [t.ratio])).mono
      (fun h => h.le)
  · apply ev_all; intro i
    apply ev_all; intro k
    apply ev_all; intro j
    exact ((link.2.apply i |>.apply k |>.apply j).abs.ev_lt
      (hc.inv (mon_pos _).ne') (by zprice +sign [fee_room l, t.light.2 i k j])).mono
        (fun h => h.le)

lemma zone_write (a : View b r w)
    (door : l = .main → b.door = mon (s 578))
    (hc : Reads (mon (annWidth l)) cr)
    {v : Hy (V 4)} {j : Fin 2} (z : Ev (Zone l r cr v j)) :
    ∃ u, Reads u v ∧ RequestAt l b u j := by
  let u : KV 4 := fun i => K.of (v i)
  have hv : Reads u v := fun i => of_bound (Reads.ofNat 101) (z.mono fun h => h.bounded i)
  refine ⟨u,hv, ?_, ?_⟩
  · zprice +sign [(hv.apply 2).abs.le hc (z.mono fun h => h.depth)]
  · intro hl
    obtain ⟨i, hk⟩ := ev_some (z.mono fun h => h.door hl)
    obtain ⟨k, he⟩ := ev_exists.mp hk
    obtain ⟨side, close⟩ := ev_and.mp he
    let d : Hy ℝ := v 3 / r.a - (rawCenter r i + k * (2 * Real.pi))
    have f : Ev (|d| ≤ r.door) := close.mono fun h => h.le
    have g := of_bound a.link.door f
    let x := u 3 / b.a
    let y := b.center i
    have rx := (hv.apply 3).div a.link.a a.regular.a.pos.ne'
    have rr := (rx.sub g).sub (a.center i)
    refine ⟨i, x - K.of d - y, (Ev.exists_point side).choose_spec, ?_, ?_⟩
    · refine ⟨k, (rr.div ((Reads.ofNat 2).mul .pi_const) (by zprice [])).congr
        (Ev.of_forall ?_)⟩
      intro
      dsimp only [d]
      rw [sub_sub_cancel, add_sub_cancel_left, mul_div_cancel_right₀ _ (by positivity)]
    · change Price _ (x - (y + _))
      rw [add_sub_cancel, sub_sub_cancel]
      have h := g.abs.le a.link.door f
      rw [door hl] at h
      zprice +sign [h]

variable [Battery] [TransferTheory] [D.Geo.OrthoTheory]

theorem write_slate (a : View b r w) (f : Promise l b)
    (door : l = .main → b.door = mon (s 578))
    (hc : Reads (mon (annWidth l)) cr)
    {lr mr : Hy ℝ} (hl : Reads (lambda .base) lr) (hm : Reads (lattice l) mr) :
    Ev (Slate l r lr mr cr) := by
  obtain ⟨P, thin, pass⟩ := f
  let p : Hy (Fin 2 → Card ℝ) := fun j => ⟨rep (P j).ratio, rep (P j).coeff⟩
  have link (j) : (P j).Link (p j) := ⟨.rep _, .rep _⟩
  have light : Ev (∀ j, (p j).LightR cr) :=
    ev_all fun j => thin_light (thin j) (link j) hc
  have cert : Ev (∀ v j, Zone l r cr v j →
      ((rawPocket r lr mr v).report (p j)).Pass cr) := by
    refine ev_forall.mpr fun v => ev_all fun j => ev_imp.mpr fun z => ?_
    obtain ⟨u, hv, g⟩ := zone_write a door hc z
    obtain ⟨hu, success⟩ := pass u j g
    exact success.passes
      ((a.film hl hm hu hv).report (level_pocket a.regular hu)
        (thin j).light (link j))
      hc ((Price.mon _).high (safe_lt l))
  exact (light.and cert).mono fun h => ⟨p, h.1, h.2⟩

end

/-! ## Read -/

/-- An actual rule on real inputs, so we can also read a chart family. -/
def tag (l : Lane) (b : Ann ℝ) (v : V 4) : Fin 2 :=
  if l = .main then
    if 0 < Real.cos (v 3 / b.a) then 0 else 1
  else 0

private lemma raw_tag {b : Ann ℝ} {v : V 4} {i : Fin 4} {k : ℤ}
    (R : |b.offR| < 1/10) (L : |b.offL| < 1/10) (D : b.door < 1/10)
    (h : |v 3 / b.a - (rawCenter b i + k * (2 * Real.pi))| < b.door) :
    tag .main b v = side i := by
  rw [tag, ite_eq_left rfl]
  obtain ⟨e,he,hx⟩ : ∃ e, |e| < 1/10 ∧
      v 3 / b.a = e + rawCenter b i + k * (2 * Real.pi) :=
    ⟨_, h.trans D, by rw [add_assoc, sub_add_cancel]⟩
  have pos {x} (hx : |x| < 1/10) : 0 < Real.cos (e + x) :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp <|
      (abs_add_le e x).trans_lt ((add_lt_add he hx).trans_le
        (by linarith only [Real.pi_div_two_pos, Real.two_le_pi])))
  rw [hx, Real.cos_add_int_mul_two_pi]
  fin_cases i
  · exact ite_eq_left (pos R)
  · refine ite_eq_right (not_lt_of_ge (le_of_lt ?_))
    change Real.cos (e + (Real.pi - b.offL)) < 0
    rw [sub_eq_add_neg, add_comm Real.pi, ← add_assoc, Real.cos_add_pi, neg_lt_zero]
    exact pos (by rwa [abs_neg])
  · refine ite_eq_right (not_lt_of_ge (le_of_lt ?_))
    change Real.cos (e + (Real.pi + b.offL)) < 0
    rw [add_comm Real.pi, ← add_assoc, Real.cos_add_pi, neg_lt_zero]
    exact pos L
  · refine ite_eq_left ?_
    change 0 < Real.cos (e + (2 * Real.pi - b.offR))
    rw [sub_eq_add_neg, add_comm (2 * Real.pi), ← add_assoc, Real.cos_add_two_pi]
    exact pos (by rwa [abs_neg])

variable [Zoom] {b : Ann K} {r : Hy (Ann ℝ)} {l : Lane}
    {cut : K} {cr : Hy ℝ} {w : ℝ} {u : KV 4}

private lemma bounds (a : b.Regular w) (h : u ∈ centers b w) (i) :
    |u i| < 101 := by
  rcases h with ⟨z, y, x, _, tail⟩
  fin_cases i
  · change |u 0| < _
    rw [z]; norm_num
  · change |u 1| < _
    rw [y]; norm_num
  · change |u 2| < _
    zprice +sign [x, a.width]
  · rw [abs_div, abs_of_pos a.a.pos, div_le_iff₀ a.a.pos] at tail
    exact tail.trans_lt ((mul_le_mul_of_nonneg_left a.a_le (by norm_num)).trans_lt
      (by norm_num))

private lemma domain (a : b.Regular w) (h : u ∈ centers b w) :
    u ∈ b.pocketBand := by
  have d : |u 2 / b.a| < b.wide / 2 := by
    zprice +sign [h.2.2.1, a.a.inv, a.a.pos, a.wide.inv, a.wide.pos]
  have c : |b.pdag - b.p₀| ≤ b.wide / 2 :=
    a.pdag.trans (by
      linarith only [a.quiet_small, a.near_small, a.wide.pos])
  change |b.pdag + _ - b.p₀| < _
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt c d).trans_eq (add_halves _))

private lemma door_read (h : View b r w)
    (orient : l = .main → b.orient ≠ 1) (hu : u ∈ centers b w) :
    ∃ j : Fin 2, ∀ v : Hy (V 4), Reads u v →
      Ev (tag l r v = j ∧
        (l = .main → ∃ (i : Fin 4) (k : ℤ), side i = j ∧
          |v 3 / r.a - (rawCenter r i + k * (2 * Real.pi))| < r.door)) := by
  by_cases hl : l = .main
  swap
  · exact ⟨0, fun v _ => Ev.of_forall ⟨by rw [tag, ite_eq_right hl], fun he => (hl he).elim⟩⟩
  subst l
  obtain ⟨i,t,⟨k,hk⟩,d⟩ := hu.2.2.2.1.resolve_left (orient rfl)
  have ht := hk.mul ((Reads.ofNat 2).mul .pi_const)
  rw [div_mul_cancel₀ _ (by zprice [])] at ht
  have ten : Reads (1/10 : K) (fun [_] => (1/10 : ℝ)) :=
    Reads.one.div (show Reads (10 : K) _ from .ofNat 10) (by norm_num)
  have pos : 0 < 10 * b.door :=
    mul_pos (by norm_num) h.regular.door.pos
  have aux {x : K} (hx : 10 * b.door < x ∧ x < 1/100) : |x| < 1/10 :=
    (abs_of_pos (pos.trans hx.1)).trans_lt (hx.2.trans (by norm_num))
  have eD : b.door < 1/10 := by
    linarith only [h.regular.offR.1, h.regular.offR.2]
  have R := h.link.offR.abs.ev_lt ten (aux h.regular.offR)
  have L := h.link.offL.abs.ev_lt ten (aux h.regular.offL)
  have D := h.link.door.ev_lt ten eD
  refine ⟨side i, fun v hv => ?_⟩
  have ang := (hv.apply 3).div h.link.a h.regular.a.pos.ne'
  have ed := (ang.sub ((h.center i).add ht)).abs.ev_lt h.link.door d
  exact (ed.and ((R.and L).and D)).mono fun ⟨g, ⟨a,b⟩,c⟩ =>
    ⟨raw_tag a b c g, fun _ => ⟨i,k,rfl,g⟩⟩

lemma zone_read (h : View b r w)
    (orient : l = .main → b.orient ≠ 1)
    (hc : Reads cut cr) (cost : Low w cut) (pos : 0 < cut) :
    ∃ index : KV 4 → Fin 2, ∀ u ∈ centers b w, ∀ v : Hy (V 4), Reads u v →
      Ev (tag l r v = index u ∧ Zone l r cr v (index u)) := by
  choose! index hi using (fun u (hu : u ∈ centers b w) => door_read h orient hu)
  refine ⟨index, fun u hu v hv => ?_⟩
  have bounded : Ev (∀ i, |v i| ≤ 101) :=
    ev_all fun i => ((hv.apply i).abs.ev_lt (.ofNat 101) (bounds h.regular hu i)).mono
      (fun g => g.le)
  have depth := (hv.apply 2).abs.ev_lt hc (by zprice +sign [hu.2.2.1, cost, pos])
  exact ((hi u hu v hv).and (bounded.and depth)).mono fun ⟨⟨i,f⟩,g,d⟩ => ⟨i,g,d.le,f⟩

variable [Request] [Design] [Battery] [Block]
    [D.Geo.OrthoTheory] [TransferTheory] [ArcTheory]

theorem read_slate (a : View b r w) (orient : l = .main → b.orient ≠ 1)
    (hc : Reads cut cr) (cost : Low w cut) (pos : 0 < cut)
    {lam mz : K} {lr mr : Hy ℝ} (hl : Reads lam lr) (hm : Reads mz mr)
    (good : Ev (Slate l r lr mr cr)) :
    Ready Battery.tests b lam mz w := by
  obtain ⟨p, offer⟩ := ev_exists.mp good
  choose P link light using fun (j : Fin 2) =>
    of_light hc cost (offer.mono fun h => h.light j)
  obtain ⟨index, zone⟩ := zone_read a orient hc cost pos
  have level (u) (hu : u ∈ centers b w) : (pocket b lam mz u).Level :=
    level_pocket a.regular (domain a.regular hu)
  refine ready_of_paper (fun u => P (index u)) a.regular.width
    (fun u hu i => by zprice +sign [bounds a.regular hu i])
    level (fun _ _ => light _) (fun v => p (tag l r v)) (rawPocket r lr mr)
    (fun u hu v hv => ⟨?_, a.film hl hm (domain a.regular hu) hv⟩) ?_
  · exact ⟨(link _).1.congr ((zone u hu v hv).mono fun h => by simp only [h.1]),
      (link _).2.congr ((zone u hu v hv).mono fun h => by simp only [h.1])⟩
  · intro u hu
    exact pass_chart (level _ hu) (light _)
      (a.film hl hm (domain a.regular hu) (.rep _)) (link _) hc cost pos
      ((offer.and (zone _ hu _ (.rep _))).mono fun h => h.1.pass _ _ h.2.2)

end

/-!
# The test certificate at each compact step

Stores a slate as environment condition; passes the result
to `Receipt` at any offset.
-/

section

open scoped Matrix.Norms.Elementwise
open Ultra ZoomCalc Stage Glide D.Geo D.E.Touch

variable [Request] [Design] [Forecast] [Block] [Battery]

def certified [UIdx] (l : Lane) (r : Ann ℝ) : Prop :=
  Slate l r (-3 * m^2) (if l = .main then 1 else mz) (d ^ annWidth l)

def checkSlate : EnvTest := fun p =>
  letI := p.world
  certified p.lane p.env.ann

stage_ok checkSlate

variable [Forecast.Ready]

/-! ## Receipt -/
section
open Desk Stage.Scenario

variable [Script]

attribute [local instance] calendar

section
variable [Zoom] [Desk] [Compact] [Scenario]

omit [Battery] in
private lemma fee_ge {i : ℤ} (hi : Ev (0 ≤ here.i + i)) :
    spineWidth = Calendar.dw * annWidth Scenario.lane ∧
    spineWidth ≤ 1000 * fee (xw i) (menu i) := by
  unfold fee spineWidth
  by_cases h : Late
  · rw [ite_eq_left h, Calendar.dw_late h, zero_mul]
    exact ⟨rfl, mul_nonneg (by norm_num)
      (div_nonneg (xw_pos i).le (pow_nonneg (Nat.cast_nonneg _) _))⟩
  rw [ite_eq_right h, Calendar.dw_early h, one_mul]
  have := Scenario.initial h
  rw [menu_v_first i (by decide)]
  have e := Calendar.xw_ge 0 hi
  rw [Calendar.dw_early h, one_mul, pow_zero, mul_one] at e
  change Scenario.lane.startWt ≤ xw i at e
  refine ⟨rfl, le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right e (pow_nonneg (Nat.cast_nonneg _) _)) (by norm_num))⟩
  cases Scenario.lane <;> rw [annWidth, Lane.startWt] <;> price []

variable [Aperture] [Silo.Vista]

omit [Battery] [Forecast.Ready] in
private lemma lam : Reads hall.lam (Scenario.point.hall.lam) :=
  (Reads.ofNat 3).neg.mul ((Calendar.read_power (s 800)).1.pow 2)

omit [Battery] [Forecast.Ready] in
private lemma order : Reads hall.mz Scenario.point.hall.mz := by
  by_cases h : Scenario.lane = .main <;>
    simp only [hall, Site.hall, Scenario.point, Silo.arenaK, Silo.arena, h, ↓reduceIte]
  · exact .one
  · exact Calendar.mz.1
end

theorem provideReceipt [Aperture] [Silo.Vista] [OrthoTheory] [TransferTheory] [ArcTheory]
    [Ridge] [Loop] [Cap] [Echo] [Observe] [checkSlate.Read] : Receipt where
  ready i hi := by
    obtain ⟨w,g⟩ := fee_ge hi
    obtain ⟨hc,t⟩ := Calendar.read_power (annWidth Scenario.lane)
    have a := Echo.holds
    refine read_slate ⟨a.regular.mono g, a.link, Observe.chart, a.metric_raw.tame⟩ ?_
      hc (t.low.mono (w.ge.trans g)) t.pos lam order
      (Scenario.point_good.mono fun h => checkSlate.Read.get _ h)
    intro h
    change belt.lane = .main at h
    rw [a.position.orient, ite_eq_left h]
    norm_num

end

/-! ## Startup -/

variable [Ridge] [Loop] [Fleet]

open Glide.Writer

variable [Stock] [Cap] [FleetPadding] [Badge]
  [OrthoTheory] [TransferTheory] [ArcTheory]

private lemma store {l : Lane} {r : Hy (Ann ℝ)} {g z} (a : Given l g r z)
    (chart : TameZ r.chart (Ann.shadow r).toSpine.band)
    (front : l = .main → Front (Fleet.naked .main).ann) :
    Ev (certified l r) := by
  have h := Finish.of_echo (Stock.rim l) a.echo a.related
  refine write_slate ⟨a.echo.regular, a.echo.link, chart, a.echo.metric_raw.tame⟩ ?_ ?_
    (mon_reads _) ((Reads.ofNat 3).neg.mul ((mon_reads (s 800)).pow 2)) ?_
  · cases l with
    | main => exact h.main (front rfl)
    | disk => exact h.disk
  · rintro rfl
    exact a.echo.door
  · cases l <;> simp only [lattice, reduceCtorEq, ↓reduceIte]
    · exact .one
    · exact Round.mz_reads

variable [Script] [Play]

theorem storeMain [FinalMain] [Early] [Early.Observe] [Main] [MainEnv] [Main.ann.Packed]
    [Gold] [Tuned] [MainBase] [BareMain] [DiskBase] [BareDisk] [Fleet.True]
    [TrimPasses] : checkSlate.Main where
  done := by
    have chart : TameZ Main.ann.chart (Ann.shadow Main.ann).toSpine.band := by
      rw [Main.anticipated]
      exact Early.Observe.chart.congr fun _ _ _ _ => Ev.of_forall (by intro; rw [Main.raw])
    have front : Front (Fleet.naked .main).ann := by
      rw [Fleet.True.main, BareMain.ann]
      exact TrimPasses.front
    refine (store Main.good chart (fun _ => front)).mono fun h _ _ => ?_
    change certified .main MainEnv.env.ann
    rwa [main_ann]

theorem storeDisk [FinalDisk] [Disk] [Disk.Observe] [DiskEnv] [Disk.ann.Packed] :
    checkSlate.Disk where
  done i := by
    refine (store (Disk.good i) (Disk.Observe.chart i) (by simp)).mono fun h _ _ => ?_
    change certified (.disk i) (DiskEnv.env i).ann
    rwa [disk_ann]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Det.provideReceipt
  SmoothBranching.ADS.Ext.T.Det.storeMain
  SmoothBranching.ADS.Ext.T.Det.storeDisk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det
