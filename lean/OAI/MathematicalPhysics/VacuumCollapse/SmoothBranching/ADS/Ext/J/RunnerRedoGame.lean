module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRedoProfiles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRedoTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Rescue

ADS jbelt and dstations.

Throughout, surrogate residual = through expense minus part
retained from ingress. We earn high price on its tested slots.
Iteratively: decode a Cartesian residual at current price,
repair its profiles, edit the wind to implement both the field
and program demands, and pass to a new Cartesian residual at
a higher price.

## Chart and superposition estimates at rescue

We keep sharp records through two fronts, nested. Cartesian
corrections are mounted from the rectangle (Penrose coordinates),
but the next surrogate error is built by *subtracting* an exact
modal expense on the rectangle. For this to work we need:

* exact slot testing (used inside);
* price control comparing with the Cartesian linear expense and
  divergence (needed outside).

Here: chart comparisons for the price control. Throughout both
through-regions, the venue is exactly the annular metric.
Also detuning, splitting and testing after superposition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Redo

open ZoomCalc Filter Set
open Raw (PriceOn)
open scoped Matrix

variable [Zoom]

private theorem L_local [Cal.ZoomTheory] (Λ : KC) {g g' h h' : MF} {x}
    (mg : Cal.niceM g x) (mh : Cal.niceM h x)
    (eg : g =ᶠ[Cal.hood x] g') (eh : h =ᶠ[Cal.hood x] h') :
    Raw.L Λ g h x = Raw.L Λ g' h' x := by
  unfold Raw.L EE.Spot.linDensity Raw.vol
  rw [Cal.hood_self eg, Cal.hood_self eh, EE.Spot.dm_congr mg eg, EE.Spot.dm_congr mh eh,
    EE.Spot.ddm_congr mg eg, EE.Spot.ddm_congr mh eh]

private theorem div_local [Cal.ZoomTheory] {g g' h h' : MF} {x}
    (mg : Cal.niceM g x) (mh : Cal.niceM h x)
    (eg : g =ᶠ[Cal.hood x] g') (eh : h =ᶠ[Cal.hood x] h') :
    Raw.div g h x = Raw.div g' h' x := by
  unfold Raw.div EE.Spot.divDen EE.Spot.christ
  rw [Cal.hood_self eg, Cal.hood_self eh, EE.Spot.dm_congr mg eg, EE.Spot.dm_congr mh eh]

variable [Request] [Design] [Forecast] (c : Chamber) (s : Stage)

abbrev outer := c.Cradle s (0.74 * s.front)
abbrev track := c.Trail s (0.74 * s.front)

abbrev venue (c : Chamber) := c.full.venue 0

theorem nested : inner c s ⊆ outer c s :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.trans_left
    (mul_le_mul_of_nonneg_right (by norm_num) (mon_pos _).le)⟩

/-- Rescue chart data. -/
structure Charts (G : Rest) : Prop where
  proper : c.Proper s G
  timber : s.Timber G
  pen : (pilot s G).Valid
  patch (u) : Raw.Patch (s.fy 10) (pilot s G).gc u
  metric (x) : EE.Spot.IsMetricAt (venue c) x
  venue_eq : EqOn (pilot s G).gc (c.pullG s (venue c)) (outer c s)
  lambda : ((pilot s G).lam : KC) = ((c.norm s : KC))⁻¹ * c.full.Λ

variable {c s} {G : Rest}

theorem Charts.of_ticket [RecoveryKit] [RoomTheory] {w j} (t : c.Ticket s G w j)
    (pen : (pilot s G).Valid) : Charts c s G where
  proper := t.proper
  timber := t.eligible.trains.timber
  pen := pen
  patch := (RecoveryKit.uniform t.proper.valid t.eligible.trains.timber).2
  metric x := by
    refine ⟨Cal.niceM_zoom.mpr ((t.full.venue_uniform 0).holAt x),
      .of_forall (fun y => (t.full.venue_background 0 y).symmetric), ?_⟩
    have h := (t.full.venue_background 0 x).negative
    intro e
    rw [e] at h
    simp at h
  venue_eq := by
    intro u hu
    have m := t.proper.kit.pullG_ann hu.1
    have e := t.venue 0 (c.pen s u) (hu.2.1.mono (by eprice [s.weight_pos]))
    unfold Room.pullG at m ⊢
    unfold pilot Rest.gc venue
    rw [← m, e, Room.toPenG_apply, Room.toPenG_apply]
    have id : Matrix.map (c.boost s u) (algebraMap K K) = c.boost s u := by
      rw [Algebra.algebraMap_self]
      exact Matrix.map_id _
    rw [id, Matrix.map_smul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    intro
    rw [smul_eq_mul, map_mul, Algebra.smul_def]
  lambda := by
    rw [t.lambda]
    have h : c.len ≠ 0 := t.proper.len.pos.ne'
    change ((s.α ^ 2 * G.lam : K) : KC) = _
    rw [← KC.ofK_inv, ← KC.ofK_mul, Room.norm, inv_inv]
    congr 1
    field_simp

namespace Charts
variable (t : Charts c s G)
include t

private theorem nice (u) : Cal.niceM (pilot s G).gc u :=
  Cal.niceM_zoom.mpr ⟨_, (t.patch u).hol⟩

theorem lam_price : Price (-s.fy 10) ((pilot s G).lam : KC) := by
  have ha : Price (s.fy (-1)) s.α := by
    unfold Params.α
    exact (Price.mon _).mono (by eprice [s.weight_pos])
  rw [pilot, Rest.pen]
  dsimp only
  rw [sq]
  exact ((ha.mul ha).mul t.timber.lam_price).ofK.mono (by eprice [s.weight_pos])

section
variable [RecoveryKit]

theorem boundary : Recoil.Inside s c (0.74 * s.front) := by
  apply RecoveryKit.inside t.proper
  have hf : 0 < s.front := mon_pos _
  constructor <;> linarith

theorem core : Recoil.Inside s c (0.9 * s.front) := by
  apply RecoveryKit.inside t.proper
  have hf : 0 < s.front := mon_pos _
  constructor <;> linarith

private theorem open_outer {u} (hu : u ∈ outer c s) :
    outer c s ∈ Cal.hood u :=
  ⟨_, t.boundary.span.thick u hu⟩

theorem pilot_L (f : MF) :
    (pilot s G).L f = Raw.L (pilot s G).lam (pilot s G).gc f := by
  rw [Rest.L, Raw.L, RecoveryKit.volume t.pen]

end
variable [RecoveryKit] [Cal.ZoomTheory] [RoomTheory]

omit [RecoveryKit] [Cal.ZoomTheory] in
private theorem price_boost {u} (hu : u ∈ s.U) :
    Price (-s.fee) ((c.boost s u).map (algebraMap K KC)) :=
  fun i j => (t.proper.kit.boost_price hu i j).ofK

/-- Compare the Cartesian linearized expense for a mounted metric
with a mounted density, on the larger trail. -/
theorem price_L {p} {h hp H Hp : MF}
    {w v} (reg : UniformZ w hp) (reg' : UniformZ v h) (sym : SymF h)
    (pull : EqOn (c.pullG s h) hp (outer c s))
    (den : EqOn (c.carry s H) Hp (outer c s))
    (err : PriceOn (outer c s) p ((pilot s G).L hp - Hp)) :
    PriceOn (track c s) (p - s.fy 10) (Raw.L c.full.Λ (venue c) h - H) := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := t.boundary.onto hx
  have exact_L : (pilot s G).L hp u = c.carry s (Raw.L c.full.Λ (venue c) h) u := by
    rw [t.pilot_L, t.lambda]
    have a := t.open_outer hu
    rw [L_local _ (t.nice u) (Cal.niceM_zoom.mpr (reg.holAt u))
      (t.venue_eq.eventuallyEq_of_mem a) (pull.symm.eventuallyEq_of_mem a)]
    exact RecoveryKit.carry_lin t.proper hu.1 (t.metric _)
      (Cal.niceM_zoom.mpr (reg'.holAt _)) (.of_forall sym) _
  have e := err u hu
  rw [Pi.sub_apply, exact_L, ← den hu] at e
  unfold Chamber.carry at e
  rw [← map_sub] at e
  have bt : Price (-s.fee) ((c.boost s u).map (algebraMap K KC))ᵀ :=
    fun i j => t.price_boost hu.1 j i
  rw [← t.proper.kit.from_to_D hu.1 ((_ - H) _), Room.fromPenD_apply]
  exact ((t.proper.kit.tick_inv_price hu.1).smul
    (((t.price_boost hu.1).mul e).mul bt)).mono (by eprice [s.weight_pos])

/-- Global divergence price for a density known to be supported in the trail. -/
theorem price_div {Z Zp : MF} {p w v}
    (reg : UniformZ w Zp) (reg' : UniformZ v Z)
    (den : EqOn (c.carry s Z) Zp (outer c s))
    (supp : ∀ x ∉ track c s, Z x = 0)
    (pay : PriceOn (outer c s) p (Raw.div (pilot s G).gc Zp)) :
    Price (p - s.fy 10) (Raw.div (venue c) Z) := by
  intro x
  have n := Cal.niceM_zoom.mpr (reg'.holAt x)
  by_cases hx : x ∈ track c s
  · obtain ⟨u, hu, rfl⟩ := t.boundary.onto hx
    have a := t.open_outer hu
    have e := pay u hu
    rw [div_local (t.nice u) (Cal.niceM_zoom.mpr (reg.holAt _))
      (t.venue_eq.eventuallyEq_of_mem a) (den.symm.eventuallyEq_of_mem a),
      RecoveryKit.carry_div t.proper hu.1 (t.metric _) n] at e
    have b := (t.proper.kit.tick_inv_price hu.1).smul ((t.price_boost hu.1).mulVec e)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, t.proper.kit.boost_lower_map hu.1,
      Matrix.one_mulVec, inv_smul_smul₀ (t.proper.kit.tick_pos hu.1).ne'] at b
    exact b.mono (by eprice [s.weight_pos])
  have z : Z =ᶠ[Cal.hood x] (fun _ => 0) :=
    ⟨Recoil.width s, fun y hy => supp y fun h => hx
      (t.boundary.thick y h (by rw [disc_eq hy]; exact mem_disc_self ..))⟩
  rw [div_local (t.metric x).nice n .rfl z, Raw.div, EE.Spot.divDen, EE.Spot.dm_const]
  intro i
  simp [EE.divDen]

end Charts

/-- A field and its modulation-frozen version at a point. -/
structure Frozen (w p : ℝ) (A B : MF) (x : K4) : Prop where
  wide : UniformZ w A
  fixed : UniformZ w B
  eq : A x = B x
  price : PriceOn (disc w x) p (A - B)

variable {w p : ℝ} {A B : MF} {x : K4}

omit [Request] [Design] [Forecast] in
theorem Frozen.div [Cal.ZoomTheory] [ArcTheory] (h : Frozen w p A B x) (g : MF) :
    Price (p - w) (Raw.div g A x - Raw.div g B x) := by
  intro i
  simp only [Raw.div, EE.Spot.divDen, EE.divDen, Pi.sub_apply, h.eq,
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  apply Price.sum
  intro j _
  rw [← Matrix.sub_apply, ← Pi.sub_apply, ← EE.Spot.dm_sub
    (Cal.niceM_zoom.mpr (h.wide.holAt x)) (Cal.niceM_zoom.mpr (h.fixed.holAt x))]
  have v : Price 0 (Pi.single j 1 : K4) := fun a => by
    rw [Pi.single_apply]; split
    · exact .one
    exact .zero
  have b := (((h.wide.sub' h.fixed).entry j i).hol x).price_difZ_disc
    (fun y hy => h.price y hy j i) (mem_disc_self ..) v
  rw [add_zero] at b
  exact b

theorem Frozen.lin [RecoveryKit] [RawTheory]
    (h : Frozen (s.fy 10) p A B x) (t : Charts c s G) :
    Price (p - 10000 * s.fy 10) ((pilot s G).L A x - (pilot s G).L B x) := by
  rw [t.pilot_L, t.pilot_L, ← Pi.sub_apply, ← RawTheory.L_sub h.wide h.fixed]
  exact Raw.L_price (t.patch x) t.lam_price ((h.wide.sub h.fixed).hol x) h.price

/-! ## Freezing modulation

The equation cost of treating outer modulation as constant in
forming modal expenses. Freeze at each point of evaluation.
On the working disc the frozen and actual fields differ by the
detuning tolerance. On frozen fields the operators commute
exactly with superposition. -/

variable {b : Book} {v : Speed b} {k : ℕ} {r : ℝ} {f : Table b}

namespace Rack

theorem garden [TrellisTheory] (h : Rack s v G k r) : v.Garden s :=
  TrellisTheory.garden h.hs h.hb h.hv le_rfl

theorem report [TrellisTheory] (h : Rack s v G k r) (hf : v.Trellis s k r f) :
    v.TrellisReport s k r f :=
  h.garden.trellis h.garth h.shelves hf

end Rack

namespace Freeze

variable (s v) in
private def mul (x : K4) (m : Ink b.Wave) : KC :=
  KC.phase (v.swing s m.word (s.frame.t x))

variable [FaintTheory] [IntegrationTheory] [GenericTheory]

omit [IntegrationTheory] [GenericTheory] in
private theorem lifts (h : Stand s v) (x) : Lifts (mul s v x) :=
  ((LiftsOn.id.pair (.const x)).post h.lifts_swing).phase

private theorem variation (h : Stand s v) {y} (hy : y ∈ disc (s.fy 10) x) (m) :
    Price (s.fy (s.v 231.29)) (mul s v y m - mul s v x m) := by
  apply Price.phase_sub
  let t := s.frame.t x
  let u := s.frame.t y
  have d : Price 0 (u - t) := (time_change h.hs
    (mem_disc.mpr ((mem_disc.mp hy).mono (by eprice [s.weight_pos])))).price
  have lr : Lifts (v.rate s m.word) :=
    ((LiftsOn.const m.word).pair .id).post h.motion.lifts_rate
  have e : v.phase s m.word u - v.phase s m.word t = ∫ᶻ a in t..u, v.rate s m.word a :=
    sub_eq_iff_eq_add'.mpr (boxZ_add_k (lr.restrict _)).symm
  have z : v.swing s m.word u - v.swing s m.word t =
      ∫ᶻ a in t..u, v.rate s m.word a - v.dc m.word := by
    rw [integralZ_sub, ← e, integralZ_const, boxZ_mass_k, smul_eq_mul]
    unfold Speed.swing
    ring
  rw [z]
  have dm : Price 0 (boxZ t u).mass := by rwa [boxZ_mass_k]
  exact (price_integralZ_finite dm ((lr.sub (.const _)).restrict _)
    (fun _ _ => h.motion.weak _ _)).mono (by simp)

open scoped ZoomCalc.Tablet

private def row (s : Stage) (f : Table b) (m : Ink b.Wave) : MF :=
  fun y => ∫ᶻ i, f m i y ∂s.beats

variable (s v k f x) in
private def fixed : MF :=
  fun y => ∫ᶻ m, (mul s v x m • row s f m) y ∂Ink.countZ b.Wave k

variable [BarkTheory] [TrellisTheory] [RawTheory]

private theorem frozen (h : Rack s v G k r) (hf : v.Trellis s k r f) (hp : Price p f) :
    Frozen (s.fy 10) (p + s.fy (s.v 231.28)) (v.sumAll s k f) (fixed s x v k f) x := by
  have w : Roll s.bandR (row s f) := (h.roll hf).partialSum _
  have l := lifts h.toStand x
  have width : s.bandR ≤ s.fy 10 := by eprice [s.weight_pos]
  refine ⟨(h.report hf).uniform.mono width, ((w.scale l).sum _).mono width, rfl, ?_⟩
  intro y hy
  have cost m : Price (-s.fy (70 * s.b') + p) (row s f m y) := by
    have r : Roll s.bandR (f m) := (h.roll hf).pre ((LiftsOn.const m).pair .id)
    exact price_integralZ_finite s.price_beats_mass ((r.slice y).restrict _)
      (fun i _ => hp m i y)
  change Price _ (fixed s y v k f y - fixed s x v k f y)
  simp only [fixed, Pi.smul_apply, ← integralZ_sub, ← sub_smul]
  refine (hf.reassemble (((lifts h.toStand y).sub l).smul (w.slice y)) ?_ (fun m =>
    (variation h.toStand hy m).smul (cost m))).mono (by eprice [s.weight_pos])
  intro m z
  simp [row, z]

variable [Cal.ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory]

omit [Cal.ZoomTheory] in
theorem detune_L [ProfileTheory] [RecoveryKit]
    (h : Rack s v G k r) (t : Charts c s G) (hf : v.Trellis s k r f) (hp : Price p f) :
    Price (p + s.fy (s.v 231.27)) ((pilot s G).L (v.sumAll s k f) -
      v.sumAll s k (fun m i => (pilot s G).L (f m i))) := by
  intro x
  suffices e : (pilot s G).L (fixed s x v k f) x = v.sumAll s k (fun m i => (pilot s G).L (f m i)) x by
    rw [Pi.sub_apply, ← e]
    exact ((frozen h hf hp).lin t).mono (by eprice [s.weight_pos])
  have w : Roll s.bandR (row s f) := (h.roll hf).partialSum _
  unfold fixed
  rw [(w.scale (lifts h.toStand x)).L_sum]
  refine integralZ_congr fun m _ => ?_
  have r : Roll s.bandR (f m) := (h.roll hf).pre ((LiftsOn.const m).pair .id)
  rw [t.pen.fieldLive.L_smul ⟨_, w.width m⟩, Pi.smul_apply]
  unfold row
  rw [r.L_sum]
  rfl

theorem detune_div (h : Rack s v G k r) (hf : v.Trellis s k r f) (hp : Price p f)
    (g : MF) (pay : Price (p + s.fy (s.v 231.28)) (fun m i => Raw.div g (f m i))) :
    Price (p + s.fy (s.v 231.27)) (Raw.div g (v.sumAll s k f)) := by
  intro x
  have err := (frozen h hf hp (x := x)).div g
  rw [← sub_add_cancel (Raw.div _ _ _) (Raw.div g (fixed s x v k f) x)]
  refine (err.mono (by eprice [s.weight_pos])).add ?_
  have w : Roll s.bandR (row s f) := (h.roll hf).partialSum _
  have ld {A R : Type} [Reps A R] {f : A → MF} (hf : Roll s.bandR f) :
      Lifts (fun t => EE.Spot.divDen g (f t) x) :=
    ((hf.slice x).pair (.pi fun i => (hf.dm i).slice x)).linear
      ((EE.divDen_linear _).toLinearMap.restrictScalars K)
  have sc := w.scale (lifts h.toStand x)
  unfold Raw.div fixed
  rw [sc.div_sum]
  refine (hf.reassemble (ld sc) ?_ (p := -s.fy (70 * s.b') + (p + s.fy (s.v 231.28))) ?_).mono
    (by eprice [s.weight_pos])
  · intro m e
    have : mul s v x m • row s f m = fun _ => 0 := by funext y; simp [row, e]
    rw [this, EE.Spot.divDen, EE.Spot.dm_const]
    funext i; simp [EE.divDen]
  · intro m
    have r : Roll s.bandR (f m) := (h.roll hf).pre ((LiftsOn.const m).pair .id)
    rw [Fill.div_smul ((w.width m).holAt x)]
    unfold row
    rw [r.div_sum]
    exact ((Price.phase _).smul
      (price_integralZ_finite s.price_beats_mass ((ld r).restrict _) (p := _)
        (fun i _ => pay m i x))).mono (by simp)

end Freeze

/-! ## Testing after superposition

Everything from nonzero inks survives in the recoil split
as hard: high axial frequency, supported in the belt. Everything
from the zero ink is stable.
-/

open Recoil
open scoped ZoomCalc.Tablet

private theorem spare {g : Table b} (hf : b.Sparse s f) (hg : b.Sparse s g) :
    b.Sparse s (f + g) := by
  obtain ⟨I, li, ⟨a, pa, ta⟩, si⟩ := hf
  obtain ⟨J, lj, ⟨d, pd, td⟩, sj⟩ := hg
  refine ⟨I ∪ J, li.or lj, ⟨a + d, pa.add pd, ?_⟩, ?_⟩
  · let left : I → ↥(I ∪ J) := fun i => ⟨i, Or.inl i.property⟩
    let right : J → ↥(I ∪ J) := fun j => ⟨j, Or.inr j.property⟩
    refine (ta.sum td).of_surj (f := Sum.elim left right) ?_ ?_
    · exact lifts_sum_elim (.subtype_mk LiftsOn.id.val _) (.subtype_mk LiftsOn.id.val _)
    · rintro ⟨x, h|h⟩
      · exact ⟨.inl ⟨x, h⟩, rfl⟩
      · exact ⟨.inr ⟨x, h⟩, rfl⟩
  · intro m hn
    by_cases e : f m = 0
    · exact .inr (sj m (by simpa [e] using hn))
    exact .inl (si m e)

theorem sum_trellis (ha : b.Bark s) {g : Table b}
    (hf : v.Trellis s k r f) (hg : v.Trellis s k r g) :
    v.Trellis s k r (f + g) where
  lifts := hf.lifts.add hg.lifts
  cane m i := ha.matrix.mpr fun a b =>
    ha.add (ha.matrix.mp (hf.cane m i) a b) (ha.matrix.mp (hg.cane m i) a b)
  stored m i x hn := by
    by_cases e : f m i x = 0
    · exact hg.stored m i x (by simpa [e] using hn)
    exact hf.stored m i x e
  support m i hn := by
    by_cases e : f m i = 0
    · exact hg.support m i (by simpa [e] using hn)
    exact hf.support m i e
  real m i := by simp only [Pi.add_apply, bar_add, hf.real, hg.real]
  sym m i := (hf.sym m i).add (hg.sym m i)
  sparse := spare hf.sparse hg.sparse

namespace Test

open Speed

private def part (f : Table b) (j : Fin 4) : Table b :=
  fun m i => if omitRow m = j then f m i else 0

private theorem part_trellis (h : b.Bark s) (hf : v.Trellis s k r f) (j) :
    v.Trellis s k r (part f j) where
  lifts := by
    have lo : Lifts (fun m : Ink b.Wave => omitRow m = j) := by
      unfold omitRow
      classical
      exact .eq (.if_then_else (.eq .id (.const _)) (.const _) (.const _)) (.const j)
    simp only [part, ite_apply]
    exact .if_then_else (LiftsOn.id.fst.post lo) hf.lifts (.const _)
  cane m i := by
    unfold part; split
    · exact hf.cane ..
    exact h.matrix.mpr fun _ _ => h.zero ..
  stored m i := by
    unfold part; split
    · exact hf.stored m i
    exact fun _ n => (n rfl).elim
  support m i := by
    unfold part; split
    · exact hf.support m i
    exact fun n => (n rfl).elim
  real m i := by unfold part; rw [omit_flip]; split; exact hf.real ..; exact bar_zero
  sym m i := by unfold part; split; exact hf.sym _ _; exact .zero
  sparse := hf.sparse.mono fun m e => funext fun i => by simp [part, e]

private def q (s : Stage) (m : Ink b.Wave) : K :=
  (s.frame.lab (b.charge m.word)).q

private theorem qzero (s : Stage) (b : Book) : q s (b := b) 0 = 0 := by
  simp [q, Book.charge, Frame.lab, Label.q]

private theorem pour_up (hf : v.Trellis s k r f) (m x a) :
    v.pourDC s m (f m) (up x a) = KC.phase (q s m * a) • v.pourDC s m (f m) x := by
  have wave i : f m i (up x a) = KC.phase (q s m * a) • f m i x := by
    have e : (b.tine s m (v.dent s m i)).q = q s m := tag_q s v (m, i)
    simpa only [up, ph, e, mul_zero, zero_add, add_zero] using (hf.cane m i).flo x 0 a 0 .zero
  have time : s.frame.t (up x a) = s.frame.t x := by simp [up, shift4, Frame.t]
  simp only [pourDC, wave, time, integralZ_csmul]
  exact smul_comm ..

private theorem active {m} {x} (n : v.pourDC s m (f m) x ≠ 0) : ∃ i, f m i x ≠ 0 := by
  by_contra! e
  exact n (by simp [pourDC, e])

private theorem parts (s : Stage) (v : Speed b) (k) (f : Table b) :
    v.sumAll s k f - v.sumAll s k (part f 1) = v.sumAll s k (part f 2) := by
  have e : f - part f 1 = part f 2 := by
    funext m i
    simp only [Pi.sub_apply, part, omitRow]
    split <;> simp
  rw [← e]
  exact funext fun x => (v.sumAll_sub ..).symm

variable [BarkTheory]

private theorem loud (h : Rack s v G k r) (hf : v.Trellis s k r f)
    {m i x} (hard : m ≠ 0) (n : f m i x ≠ 0) :
    Low 0 (q s m) ∧ Price (-radius s) (x 2) := by
  have e : f m i ≠ 0 := fun z => n (congrFun z x)
  obtain ⟨size, _, lane, ok⟩ := hf.support m i e
  have low := h.low hf (m, i) e (mt lane hard)
  constructor
  · rwa [tag_q] at low
  · by_contra bad
    refine n (Matrix.ext fun a b => of_not_not fun hn => bad ?_)
    have d := h.bark.near (h.bark.matrix.mp (hf.cane m i) a b)
      (h.dent m ok) (size.trans h.shelves) low.ne_zero
    exact (d.2 x hn).mono (by eprice [s.weight_pos])

private theorem belt (h : Rack s v G k r) (hf : v.Trellis s k r f)
    (hard : f 0 = 0) (x) (n : v.sumAll s k f x ≠ 0) :
    Price (-radius s) (x 2) := by
  by_contra bad
  apply n
  rw [sumAll, ← integralZ_zero (Ink.countZ b.Wave k)]
  refine integralZ_congr fun m _ => of_not_not fun n => bad ?_
  obtain ⟨i, hi⟩ := active n
  exact (loud h hf (fun e => hi (by rw [e, hard];rfl)) hi).2

theorem aperture_belt (h : Rack s v G k r) (hf : v.Trellis s k r f)
    {σ} (ha : Aperture s σ f) :
    ∀ x, v.sumAll s k f x ≠ 0 → Price (-radius s) (x 2) :=
  belt h hf (funext fun i => funext fun x => of_not_not fun n =>
    (ha 0 i x n).1 (by simp [Book.charge]))

variable [TrellisTheory] [RecoveryKit] [RawTheory] [GenericTheory]

private theorem split (h : Rack s v G k r) (hf : v.Trellis s k r f) (Ω) :
    Split s Ω (v.sumAll s k f) (v.sumAll s k (part f 1)) := by
  have g := part_trellis h.bark hf 1
  have r := h.report g
  have zero : part f 1 0 = 0 := by funext i; simp [part, omitRow]
  refine ⟨?_, ?_, fun x _ => belt h g zero x, ?_⟩
  · intro x _ a
    rw [parts]
    refine integralZ_congr fun m _ => ?_
    rw [pour_up (part_trellis h.bark hf 2)]
    by_cases e : m = 0
    · rw [e, qzero, zero_mul, KC.phase_zero, one_smul]
    have : part f 2 m = 0 := by funext i; simp [part, omitRow, e]
    rw [this]
    simp [pourDC]
  · have u := r.uniform.mono (v := width s) (by eprice [s.weight_pos])
    exact ⟨u.lifts.restrict _, fun x _ => u.hol x⟩
  · intro x _
    have lu : Lifts (up x) := by
      refine .add (.const x) (.pi fun i => ?_)
      fin_cases i <;> first| exact .id | exact .const _
    refine RecoveryKit.null_integral (Ink.countZ b.Wave k)
      ((LiftsOn.id.fst.pair (.post (.snd .id) lu)).post r.lifts) ?_
    intro m _
    simp only [pour_up g]
    by_cases n : v.pourDC s m (part f 1 m) x = 0
    · simp [Null, n]
    obtain ⟨i, hi⟩ := active n
    exact RecoveryKit.null_phase (by eprice [s.weight_pos])
      (loud h g (fun e => hi (by rw [e, zero];rfl)) hi).1 _

/-- Exact testing descends. -/
theorem quiet (h : Rack s v G k r) (hf : v.Trellis s k r f)
    (tests : ∀ m i, ∀ x ∈ inner c s, keepOff (omitRow m) (f m i) x = 0)
    (p) : c.Tapped s p (v.sumAll s k f) := by
  have hp j : PriceOn (inner c s) p (keepOff j (v.sumAll s k (part f j))) := by
    intro x hx a b'
    simp only [keepOff, Matrix.of_apply]
    split
    · exact .zero
    next off =>
      have z m i : part f j m i x a b' = 0 := by
        unfold part; split
        next e =>
          have := congrArg (· a b') (tests m i x hx)
          simpa only [e, keepOff, Matrix.of_apply, ite_eq_right off] using! this
        rfl
      simp only [sumAll, sum_entry, pourDC, Matrix.smul_apply, z, integralZ_zero, smul_zero]
      exact .zero
  exact ⟨_, split h hf _, by rw [parts]; exact hp 2, hp 1⟩

/-- A globally tiny table yields testing at matching price. -/
theorem tiny (h : Rack s v G k r) (hf : v.Trellis s k r f)
    (hp : Price (p + s.fy 30) f) : c.Tapped s p (v.sumAll s k f) := by
  have cost j : PriceOn (inner c s) p (keepOff j (v.sumAll s k (part f j))) := by
    intro x _ a b
    simp only [keepOff, Matrix.of_apply]
    split
    · exact .zero
    have e (m i) : Price (p + s.fy 30) (part f j m i x) := by
      unfold part; split
      · exact hp m i x
      exact .zero
    have v := (h.report (part_trellis h.bark hf j)).price e
    rw [add_sub_cancel_right] at v
    exact v a b
  exact ⟨_, split h hf _, by rw [parts]; exact cost 2, cost 1⟩

end Test

end Redo
end

/-!
## Scheduling

Each step widens the radial band (parameter `r`, decreasing) and
increases the degree bound (parameter `k`). The latter can afford
geometric growth throughout.
-/

section
namespace Redo

variable [Request] [Design] [Forecast]

/-- Rescue scheduling envelope. -/
structure Range (s : Params) (k : ℕ) (r : ℝ) : Prop where
  bot : s.m.v 241.28 ≤ k
  top : k ≤ s.m.v 241.33
  outer : 0.341 * s.w ≤ r
  inner : r ≤ 0.343 * s.w

set_option exponentiation.threshold 4096 in
private theorem power (m : Menu) {i} (hi : i ≤ m.v 241.31) :
    (m.v 241.28) ^ (i + 1) ≤ m.v 241.33 := by
  have hm := m.pos (q := 241.31) (by decide +kernel)
  calc _ ≤ (m.v 241.31) ^ (i + 1) := Nat.pow_le_pow_left
          (m.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)).le _
       _ ≤ (m.v 241.31) ^ (m.v 241.31 + 2 ^ 4096) := Nat.pow_le_pow_right hm
          (Nat.add_le_add hi (by decide +kernel))
       _ ≤ _ := (Slot.pow_step _).le.trans
         (m.step (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem rounds (s : Params) (P : ℕ → ℝ → ℝ → Prop) (p : ℝ)
    (start : P (s.m.v 241.28) (0.343 * s.w) p)
    (step : ∀ ⦃k k' r r' q⦄, Range s k r → Range s k' r' →
      k' = k * s.m.v 241.28 → r' < r → p ≤ q →
      P k r q → P k' r' (q + s.fy 1)) :
    ∃ k r, Range s k r ∧ P k r (p + (s.v 241.31) * s.fy 1) := by
  let jump := s.m.v 241.28
  let k (i : ℕ) := jump ^ (i + 1)
  have band (i) (hi : i ≤ s.m.v 241.31) (r)
      (hr : 0.341 * s.w ≤ r) (hr' : r ≤ 0.343 * s.w) :
      Range s (k i) r := by
    have jp : 0 < jump := s.m.pos (by decide +kernel)
    have h : jump ^ 1 ≤ k i := Nat.pow_le_pow_right jp (by omega)
    exact ⟨by simpa using h, power _ hi, hr, hr'⟩
  have go (i) (hi : i ≤ s.m.v 241.31) (r)
      (hr : 0.341 * s.w ≤ r) (hr' : r < 0.343 * s.w) :
      ∃ t, r ≤ t ∧ Range s (k i) t ∧ P (k i) t (p + i * s.fy 1) := by
    induction i generalizing r with
    | zero =>
      exact ⟨_, hr'.le, band _ hi _ (hr.trans hr'.le) le_rfl, by simpa [k] using start⟩
    | succ i ih =>
      obtain ⟨t₀, lo, up⟩ := exists_between hr'
      obtain ⟨t, ht, a, h⟩ := ih (Nat.le_of_succ_le hi) t₀ (hr.trans lo.le) up
      have b := band _ hi r hr hr'.le
      refine ⟨r, le_rfl, b, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step a b (pow_succ ..) (lo.trans_le ht)
        (le_add_of_nonneg_right (mul_nonneg i.cast_nonneg (by eprice [s.weight_pos]))) h
  obtain ⟨t, _, a, h⟩ := go _ le_rfl _ le_rfl (by eprice [])
  exact ⟨_, t, a, h⟩

set_option exponentiation.threshold 4096 in
theorem years [ZoomCalc.Zoom] {c : Chamber} {s : Params} (h : c.Currency s) :
    s.fy (s.v 241.29) ≥ c.top ∧
    s.fy (s.v 231) ≤ c.p := by
  have low : c.z.x * c.z.menu.v 231 ≤ c.p := by eprice [c.z.pos]
  have scale : ((10 : ℝ) ^ 32) ^ 31 ≤ c.z.menu.v 234 := by
    have h1 : ((10 : ℕ) ^ 32) ^ 31 ≤ 2 ^ 4096 := by decide
    exact_mod_cast h1.trans ((Slot.base_step _).le.trans
      (c.z.menu.start (q := 234) (by decide)))
  have up : c.top ≤ c.z.x * c.z.menu.v 241 := by
    unfold Chamber.top Year.P Year.p
    calc
      _ ≤ c.z.f * c.z.menu.v 234.5 * c.z.menu.v 234 * 10 ^ 15 := by
        have := c.z.f_pos
        gcongr
        exact scale
      _ ≤ _ := by eprice [c.z.pos]
  constructor
  · refine up.trans ?_
    rw [h.future]
    have small := (h.advance.small 241).trans
      (s.m.lt (q := 241.29) (by decide) (by decide +kernel) (by decide +kernel))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) s.weight_pos.le
  · refine le_trans ?_ low
    rw [h.future]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.advance.le 231)) s.weight_pos.le

section

variable [ZoomCalc.Zoom] (c : Chamber) (s : Params)

/-- The current cell's nominal price. -/
def base := c.p

/-- Terminal accuracy for the carry tests. -/
def target := 20 * c.top

theorem floor (h : c.Currency s) : s.fy (s.v 231) ≤ base c :=
  (years h).2

theorem ceiling (h : c.Currency s) :
    target c + s.fy (s.v 231) ≤ 40.4 * base c + (s.v 241.31) * s.fy 1 := by
  have up : target c ≤ 20 * s.fy (s.v 241.29) :=
    mul_le_mul_of_nonneg_left (years h).1 (by norm_num)
  eprice [s.weight_pos, up, floor c s h]

end

open ZoomCalc D Chamber
open scoped ComplexConjugate
open Raw (PriceOn)

variable [Zoom] {c : Chamber} {s : Stage} {G : Rest}
  {b : Book} {v : Speed b} {A : c.Allow}
  {k k' : ℕ} {r r' q : ℝ}
  {w w₀ : Wind c.full}

abbrev jump (s : Stage) := s.m.v 241.28
abbrev seed (s : Stage) := s.m.v 241.26
abbrev Tier (s : Stage) (k : ℕ) (r : ℝ) := s.Tier k r s.lastBand

theorem seed_one (s : Stage) : 1 ≤ seed s :=
  s.m.pos (by decide +kernel)

theorem seed_jump (s : Stage) : seed s ≤ jump s := by eprice []
theorem seed_square (s : Stage) : seed s * seed s ≤ jump s := by eprice []

theorem jump_one (s : Stage) : 1 ≤ jump s :=
  (seed_one s).trans (seed_jump s)

abbrev Band (s : Stage) := Range s.toParams

theorem first (s : Stage) : Band s (jump s) (0.343 * s.w) :=
  ⟨le_rfl, by eprice [], by eprice [], le_rfl⟩

theorem tier (h : Band s k r) : Tier s k r :=
  ⟨h.top.trans (by eprice []), by eprice [h.outer], by eprice [h.inner],
    by eprice [s.weight_pos], le_rfl⟩

theorem smaller (h : Tier s k r) (le : k' ≤ k) : Tier s k' r :=
  { h with count := le.trans h.count }

/-- Real symmetric. -/
structure Face (R : MF) : Prop where
  sym : SymF R
  real : bar R = R

section
omit [Request] [Design] [Forecast]

variable {f g : MF}

theorem Face.add (x : Face f) (y : Face g) : Face (f + g) :=
  ⟨x.sym.add y.sym, by rw [bar_add, x.real, y.real]⟩

theorem Face.sub (x : Face f) (y : Face g) : Face (f - g) :=
  ⟨x.sym.sub y.sym, by rw [bar_sub, x.real, y.real]⟩

theorem Face.smul (x : Face f) (m : K4 → K) : Face (fun X => m X • f X) where
  sym X := (x.sym X).smul _
  real := by
    funext X
    rw [bar, Matrix.map_smul]
    · change m X • bar f X = _
      rw [x.real]
    · intro
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      exact congrArg (· * _) (KC.conj_ofK _)

end

theorem face {f} (h : c.Boxed s v r k f) : Face f := ⟨h.sym, h.real⟩

structure Kit (c : Chamber) (s : Stage) {b : Book} (v : Speed b)
    (A : c.Allow) (G : Rest) (u : ℝ) (j : Metric) : Prop where
  t : c.Ticket s G u j
  l : c.LoaderTicket s
  stand : Stand s v
  charts : Charts c s G
  lead : c.Live s A c.lead

variable {u : ℝ} {j : Metric}

namespace Kit
variable (κ : Kit c s v A G u j)
include κ

theorem rack (e : Tier s k r) : Rack s v G k r :=
  ⟨κ.stand, κ.charts.timber, e⟩

theorem cap : c.full.cap ≤ seed s := by
  rw [κ.t.full.cap]
  exact (κ.t.currency.advance.small _).trans (by eprice [])

theorem min : s.fy (s.v 231) ≤ base c :=
  floor c _ κ.t.currency

theorem residual [RawTheory] (h : c.Live s A w) : Face (w.take 0).F1 := by
  have pair : (w.take 0).Pair (w.take 0) := by
    simpa only [still_zero] using (h.prudent κ.t).pair κ.t.full 0
  have fine := h.fine κ.t
  have ok := κ.t.full.toWorks
  exact ⟨sym_F1 ok fine (h.sym κ.t),
    funext fun X => Matrix.ext (real_F1 ok fine pair X)⟩

variable [LoaderTheory]

theorem cellar (e : Tier s k r) : c.Cellar s v r k :=
  LoaderTheory.cellar κ.t κ.l κ.stand.hb κ.stand.hv e

theorem diff [RawTheory] (e : Tier s k' r) (le : k ≤ k') (size : k * seed s ≤ k') (one : 1 ≤ k)
    (h : c.Live s A w) (hw : c.Fort s v k r s.lastBand w) :
    c.Cargo s v k' r s.lastBand ((w.take 0).F1 - (c.lead.take 0).F1) := by
  have cap := (Nat.mul_le_mul_left k κ.cap).trans size
  exact ((κ.cellar (smaller e le)).diff (κ.lead.scene κ.t) (h.scene κ.t) hw one
    (cap.trans e.count)).mono cap le_rfl le_rfl

end Kit

def Rear (c : Chamber) (s : Stage) (X : K4) :=
  c.ann.level X < -2 * s.front ∨ ¬ Price (s.fy (0.34 * s.w)) (c.ann.level X)

/-- Rescue invariant at a round. Remaining expense R; q its price. -/
structure State (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (A : c.Allow)
    (w₀ : Wind c.full) (k : ℕ) (r q : ℝ) (w : Wind c.full) (R : MF) : Prop where
  live : c.Live s A w
  fort : c.Fort s v k r s.lastBand w
  paid : Price (39 * base c) (w.g 0 - w₀.g 0)
  same (X) : Rear c s X →
    w.g 0 X = w₀.g 0 X ∧ ∀ i, w.f 0 i X = w₀.f 0 i X
  cargo : c.Cargo s v k r s.lastBand R
  face : Face R
  price : PriceOn (track c s) q R
  tested : c.Tapped s (target c) (c.carry s (c.arrears w - R))

variable {R : MF}

theorem State.decode [LoaderTheory] (h : State c s v A w₀ k r q w R)
    (κ : Kit c s v A G u j) (e : Tier s k r) :
    ∃ f, v.Trellis s k r f ∧ Price (q - s.fy 10) f ∧
      Set.EqOn (v.sumAll s k f) (c.carry s R) (inner c s) :=
  (κ.cellar e).openBox h.cargo (fun X _ => h.face.sym X)
    (fun X _ => congrFun h.face.real X) h.price

theorem State.close [LoaderTheory] [BarkTheory] [TrellisTheory] [RecoveryKit]
    [RawTheory] [GenericTheory] (h : State c s v A w₀ k r q w R)
    (κ : Kit c s v A G u j) (e : Band s k r) (hi : target c + s.fy (s.v 231) ≤ q) :
    c.Rescue s v A w₀ w where
  live := h.live
  fort := h.fort.mono e.top e.outer le_rfl
  price := h.paid
  same := h.same
  tapped := by
    obtain ⟨f, hf, pf, eq⟩ := h.decode κ (tier e)
    have t := Test.tiny (c := c) (p := target c) (κ.rack (tier e)) hf
      (pf.mono (by eprice [s.weight_pos, hi]))
    have := h.tested.add (t.congr κ.charts.core.span eq)
    rw [← carry_add, sub_add_cancel] at this
    exact this

theorem tail {X} (hx : X ∈ track c s) : s.χtail (c.ann.level X) = 1 := by
  have p : 0 < s.front := mon_pos _
  have d := hx.2.pos (mul_pos (by norm_num) p)
  exact K.smoothTransition.one_of_one_le (by linarith only [div_pos d p])

theorem start [RawTheory] [RecoveryKit] [LoaderTheory] (κ : Kit c s v A G u j)
    (h : c.Live s A w₀) (hp : PriceOn (track c s) q (c.arrears w₀))
    (hw : c.Fort s v (seed s) (0.343 * s.w) s.lastBand w₀) :
    ∃ w R, State c s v A w₀ (jump s) (0.343 * s.w) q w R := by
  let R := (w₀.take 0).F1 - (c.lead.take 0).F1 + c.stub s
  have eq : Set.EqOn (c.arrears w₀) R (track c s) := by
    intro X hx
    simp only [arrears, R, Pi.add_apply, Pi.sub_apply, stub, tail hx, one_mul, sub_smul, one_smul]
    abel
  have t := tier (first s)
  have le := seed_jump s
  refine ⟨_, _, h, hw.mono le le_rfl le_rfl, ?_, fun _ _ => ⟨rfl, fun _ => rfl⟩,
    ?_, ?_, hp.congr eq, Tapped.zero.congr κ.charts.core.span ?_⟩
  · rw [sub_self]
    exact .zero
  · have stub := (κ.cellar t).stub (κ.lead.scene κ.t)
    exact (κ.diff t le (seed_square s) (seed_one s) h hw).add
      (stub.mono (κ.cap.trans le) le_rfl le_rfl)
  · have f := κ.residual κ.lead
    exact ((κ.residual h).sub f).add (f.smul _)
  · intro x hx
    rw [carry, Pi.sub_apply, eq (nested c s hx).2, sub_self, map_zero]
    rfl

/-! ## Updating the wind and remaining expense -/

abbrev fee (s : Stage) (q : ℝ) := q - s.fy (SmoothBranching.ADS.c 147)
abbrev worth (s : Stage) (q : ℝ) := fee s q - s.fy (SmoothBranching.ADS.c 194)

/-- Trade for one step: direct metric edit g, its modal expense e,
and aperture demand d. -/
structure Trade (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (A : c.Allow)
    (k : ℕ) (r q : ℝ) (R g e d : MF) : Prop where
  edit : c.Boxed s v r k g
  expense : c.Boxed s v r k e
  demand : c.Boxed s v r k d
  price : Price (worth s q) g
  remit : ∃ h f, c.Remit s v A k r d (fee s q) h f
  accurate : PriceOn (track c s) (q + s.fy 1) (Raw.L c.full.Λ (venue c) g - e)
  tapped : c.Tapped s (target c) (c.carry s (e + R + d))

section
variable [RawTheory]

theorem boxed_add {f g} (x : c.Boxed s v r k f) (y : c.Boxed s v r k g) :
    c.Boxed s v r k (f + g) where
  wide := by
    simp only [turn_add_field]
    exact x.wide.add y.wide
  periodic a p := by rw [turn_add_field, x.periodic a p, y.periodic a p]
  tail h := by rw [Pi.add_apply, x.tail h, y.tail h, add_zero]
  sym := x.sym.add y.sym
  real := ((face x).add (face y)).real
  cargo := x.cargo.add y.cargo

variable [LoaderTheory] [HullTheory]

omit [RawTheory] in
theorem off (κ : Kit c s v A G u j) (t : Tier s k r)
    {g f} (edit : c.Boxed s v r k g)
    (send : c.Sends s v k r s.lastBand f)
    (tail : ∀ X, c.ann.level X < -2 * s.front → ∀ i, f i X = 0)
    (X) (hx : Rear c s X) : g X = 0 ∧ ∀ i, f i X = 0 := by
  rcases lt_or_ge (c.ann.level X) (-2 * s.front) with h | h
  · exact ⟨edit.tail h.le, tail _ h⟩
  have nf : X ∉ c.forest s r := by
    have harvest := LoaderTheory.harvest κ.t κ.l κ.stand.hb κ.stand.hv
      (smaller t (Nat.zero_le _))
    intro in_forest
    exact hx.elim h.not_gt fun bad =>
      bad ((harvest.rear_level in_forest h).mono
        (mul_le_mul_of_nonneg_left t.lower s.weight_pos.le))
  exact ⟨edit.cargo.rear nf, fun i => send.rear i nf⟩

theorem Trade.step {g e d} (m : Trade c s v A k r' q R g e d)
    (κ : Kit c s v A G u j)
    (t : Tier s k' r') (one : 1 ≤ k)
    (size : k * seed s ≤ k') (rr : r' ≤ r)
    (hi : 40.4 * base c ≤ q)
    (old : State c s v A w₀ k r q w R) :
    ∃ w R, State c s v A w₀ k' r' (q + s.fy 1) w R := by
  obtain ⟨h, f, pay⟩ := m.remit
  have edit := boxed_add m.edit pay.metric
  have thirty : 39 * base c ≤ worth s q := by
    calc _ ≤ q - 0.3 * s.fy (s.v 231) := by eprice [s.weight_pos, hi, κ.min]
         _ ≤ _ := by eprice [s.weight_pos]
  have low : base c ≤ 39 * base c := by eprice [s.weight_pos, κ.min]
  have cost := (m.price.add pay.price).mono thirty
  have le := (Nat.le_mul_of_pos_right k (seed_one s)).trans size
  -- New wind
  let w' : Wind c.full := ⟨fun _ => w.g 0 + (g + h), fun _ => w.f 0 + f⟩
  have g' : w'.g 0 = w.g 0 + (g + h) := rfl
  have f' : w'.f 0 = w.f 0 + f := rfl
  have live := old.live.step g' f' edit.sym
    (fun X => Matrix.ext_iff.mpr (congrFun edit.real X)) edit.wide
    (cost.mono low) edit.periodic pay.plays
  have fort := old.fort.mono le_rfl rr le_rfl
  have fort' : c.Fort s v k r' s.lastBand w' := fort.increment
    (by rw [g', add_sub_cancel_left]; exact edit.cargo)
    (by rw [f', add_sub_cancel_left]; exact pay.send)
  -- New remaining expense
  let R' := (w'.take 0).F1 - (w.take 0).F1 - e - d
  refine ⟨w', R', live, fort'.mono le le_rfl le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g', add_sub_right_comm]
    exact old.paid.add cost
  · intro X hx
    obtain ⟨no, no_f⟩ := off κ (smaller t le) edit pay.send pay.tail X hx
    obtain ⟨old_g, old_f⟩ := old.same X hx
    constructor
    · rw [g', Pi.add_apply, no, add_zero, old_g]
    · intro i
      rw [f', Pi.add_apply, Pi.add_apply, no_f, add_zero, old_f]
  · have cargo := (κ.diff t le size one live fort').sub
      (κ.diff t le size one old.live fort)
    rw [sub_sub_sub_cancel_right] at cargo
    exact (cargo.sub (m.expense.cargo.mono le le_rfl le_rfl)).sub
      (m.demand.cargo.mono le le_rfl le_rfl)
  · exact (((κ.residual live).sub (κ.residual old.live)).sub (face m.expense)).sub
      (face m.demand)
  · intro X hx
    have direct := pay.pays old.live live g' f' m.price
    have eq : R' = ((w'.take 0).F1 - (w.take 0).F1 - Raw.L c.full.Λ (venue c) g - d)
        + (Raw.L c.full.Λ (venue c) g - e) := by unfold R'; abel
    rw [eq, Pi.add_apply]
    exact ((direct X).mono (by eprice [s.weight_pos])).add (m.accurate X hx)
  · have eq : c.arrears w' - R' = (c.arrears w - R) + (e + R + d) := by
      funext X
      simp only [arrears, R', Pi.add_apply, Pi.sub_apply]
      abel
    rw [eq, carry_add]
    exact old.tested.add m.tapped

end

/-! ## Mounting -/

variable {f : Table b}

theorem pullG (x : c.Wrapped s v r k f) :
    Set.EqOn (c.pullG s (c.marshalG s (v.sumAll s k f))) (v.sumAll s k f) (outer c s) :=
  fun _ hx => by rw [x.pullG hx.1, depth, tail hx.2, one_smul]

theorem pullD (x : c.Wrapped s v r k f) :
    Set.EqOn (c.carry s (c.marshalD s (v.sumAll s k f))) (v.sumAll s k f) (outer c s) :=
  fun _ hx => by rw [x.pullD hx.1, depth, tail hx.2, one_smul]

theorem boxed_uniform {e} (x : c.Boxed s v r k e) :
    UniformZ c.gauge e := by
  have := Studio.uniform_freeze x.wide 0
  change UniformZ c.gauge ((0 : Sky).turn.pull e) at this
  rwa [Sky.turn_zero, Rotate.Iso.pull_ident] at this

variable [RecoveryKit] [RoomTheory] [BarkTheory]

theorem hard_support (charts : Charts c s G) (rack : Rack s v G k r)
    (hf : v.Trellis s k r f) {σ} (ha : Aperture s σ f)
    (X) (hx : X ∉ track c s) :
    c.marshalD s (v.sumAll s k f) X = 0 := by
  unfold marshalD Room.mount
  split
  next m =>
    have e : v.sumAll s k f (c.back s X) = 0 := by
      by_contra n
      obtain ⟨lo, hi⟩ := charts.boundary.middle _ (Test.aperture_belt rack hf ha _ n)
      have := (charts.boundary.inner _ lo hi).1.2
      rw [Set.mem_preimage, (charts.proper.kit.back_spec m).2] at this
      exact hx this
    simp only [e, map_zero, smul_zero]
  rw [smul_zero]

omit [RecoveryKit] [RoomTheory] [BarkTheory] in
theorem hatch [RawTheory] {σ χ} (x : Flap s σ χ) : Hatch s χ := by
  have small : s.bandN / 2 ≤ s.bandN := by eprice [s.weight_pos]
  refine ⟨x.wide.mono small, x.price.mono (neg_le_neg small), x.nonneg, x.avg, ?_⟩
  intro y k hk
  apply x.periodic
  simpa only [T.Glide.Turn, mul_div_cancel_left₀ _ (mul_pos zero_lt_two K.pi_pos).ne'] using hk

variable [FaintTheory] [ProfileTheory] [Soft.Sew] [RawTheory] [ArcTheory]
    [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory] [ModeTheory] [WF.HardTheory]
    [IntegrationTheory] [GenericTheory] [BookTheory] [TrellisTheory] [Cal.ZoomTheory]
    [LoaderTheory]

theorem trade (κ : Kit c s v A G u j) (dealer : c.Dealer s v A)
    (t : Tier s k r) (t' : Tier s k r') (rr : r' < r)
    (hi : 40.4 * base c ≤ q)
    (old : State c s v A w₀ k r q w R) :
    ∃ g e d, Trade c s v A k r' q R g e d := by
  obtain ⟨σ, χ, flap, pay⟩ := dealer
  obtain ⟨f, hf, pf, eq⟩ := old.decode κ t
  obtain ⟨h, z, hh, hz, ha, tests, ph, pz, div⟩ :=
    cures κ.t (hatch flap) flap.support (κ.rack t) hf pf t' rr
  have rack := κ.rack t'
  let E : Table b := fun m i => (pilot s G).L (h m i)
  have he : v.Trellis s k r' E := rack_L rack hh
  have mh := (κ.cellar t').wrap hh
  have me := (κ.cellar t').wrap he
  have mz := (κ.cellar t').wrap hz
  refine ⟨_, _, _, mh.metric, me.density, mz.density,
    (mh.priceG ph).mono (by eprice [s.weight_pos]), ?_, ?_, ?_⟩
  · -- aperture demand qualifies
    have threshold : 40.1 * base c ≤ fee s q := by
      calc _ ≤ q - 0.3 * s.fy (s.v 231) := by eprice [s.weight_pos, hi, κ.min]
           _ ≤ _ := by eprice [s.weight_pos]
    refine pay t' hz ha threshold ((mz.priceD pz).mono (by eprice [s.weight_pos])) ?_
    have due := Freeze.detune_div rack hz pz _ div
    exact (κ.charts.price_div (rack.report hz).uniform (boxed_uniform mz.density)
      (pullD mz) (hard_support κ.charts rack hz ha)
      (fun x _ => due x)).mono (by eprice [s.weight_pos])
  · -- the mounted expense is accurate on track
    exact (κ.charts.price_L (rack.report hh).uniform (boxed_uniform mh.metric)
      mh.metric.sym (pullG mh) (pullD me) (fun x _ =>
        Freeze.detune_L rack κ.charts hh ph x)).mono (by eprice [s.weight_pos])
  · -- exact testing in the core
    have row := sum_trellis rack.bark
      (sum_trellis rack.bark he (hf.mono le_rfl rr.le)) hz
    refine (Test.quiet rack row tests _).congr κ.charts.core.span ?_
    rw [carry_add, carry_add, (v.sumAll_linear s k).map_add, (v.sumAll_linear s k).map_add]
    intro x hx
    have m := nested c s hx
    simp only [Pi.add_apply, eq hx, pullD me m, pullD mz m]

end Redo
end

open ZoomCalc Redo

public theorem makeRescueTheory [Request] [Design] [Forecast]
    [RecoveryKit] [RoomTheory] [BarkTheory]
    [FaintTheory] [ProfileTheory] [Soft.Sew] [RawTheory] [ArcTheory]
    [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory] [ModeTheory] [WF.HardTheory]
    [IntegrationTheory] [GenericTheory] [BookTheory] [TrellisTheory] [Cal.ZoomTheory]
    [LoaderTheory] [HullTheory] : RescueTheory where
  game := by
    intro _ c s G u j b v A w₀ t l hb hv dealer lead hw hp fort
    have hs := t.proper.valid
    have κ : Kit c s v A G u j :=
      ⟨t, l, ⟨hs, hb, hv⟩,
        Charts.of_ticket t (coat hs t.eligible.trains.timber).toValid, lead⟩
    obtain ⟨k, r, e, w, R, h⟩ := rounds s.toParams
      (fun k r q => ∃ w R, State c s v A w₀ k r q w R)
      (40.4 * base c) (start κ hw hp fort) (by
        rintro k _ r r' q x y rfl rr hi ⟨_, _, old⟩
        have le := Nat.le_mul_of_pos_right k (jump_one s)
        obtain ⟨_, _, _, m⟩ := trade κ dealer (tier x) (smaller (tier y) le) rr hi old
        exact m.step κ (tier y) ((jump_one s).trans x.bot)
          (Nat.mul_le_mul_left k (seed_jump s)) rr.le hi old)
    exact ⟨_, h.close κ e (ceiling c _ t.currency)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makeRescueTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
