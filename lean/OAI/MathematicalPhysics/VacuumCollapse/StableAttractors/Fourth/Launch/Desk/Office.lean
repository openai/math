module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthPathHSum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthPathShortSecond
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Short waves at a launch patch

We fix a source problem ("desk"). `Signal` will distinguish homogeneous
solutions on the collar; such solutions can be priced from their Cauchy
data at the seam (`Signal.estimate`).

`Air` / `Signal` give us convenient qualitative notions of moderate field /
solution on a slab. Finally we budget a truncated spatial frame
expansion for trace data in our patch box (`frame_low`): we charge
for the high frequency part via individual coefficients, leaving
the low part implicit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch

open scoped Accelerate FastAdditive

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Topology ShortWave Wave Run
open Ep (K)
open scoped ContDiff

variable [Epoch]

/-- The launch hypotheses at one patch. -/
structure Desk (R : Region) (k : Shape) where
  c : Clock
  C : ℋ (Coupler k)
  B : ℋ (Book R k)
  y : ℋ (X 4)
  f : ℋ k.Field
  n : ℕ
  x : ℝ
  b : ℝ
  g : ℝ
  width : 2*R.base ≤ x
  gap : 0 < g
  slack : g ≤ x
  good : c.Good R
  works : Book.Works c C x B
  problem : Source c R C n x b y f

namespace Desk
open scoped Dominance Price

variable {R : Region} {k : Shape} (q : Desk R k)

section
variable [Cur]

/-- The background operator; equals the actual operator on the patch. -/
def P := q.C.back R
@[price_unfold] def s : ℝ := q.y 0 + q.c.d
def ox : X 3 := X.tail q.y

/-- Box of half-height `a`. -/
def cabin (a : ℝ) : ShortWave.Box :=
  ⟨q.s - a, q.s + a, q.ox, √q.c.d/2⟩

/-- Working spacetime box. -/
def box := q.cabin (3*q.c.d)
/-- Seam collar. -/
def col := q.cabin (q.c.d/2)

/-- Spatial margin unit. -/
@[price_unfold] def mark : ℝ := √q.c.d/200

end

/-- Patch geometry ledger. -/
theorem room : Ev (
    0 < q.c.d ∧ q.c.d ≤ q.mark/100 ∧ q.c.d ≤ 1/100 ∧
    100*√q.c.d ≤ q.c.δ ∧
    q.box.r = 100*q.mark ∧ q.col.r = 100*q.mark ∧
    q.box.lo = q.s-3*q.c.d ∧ q.box.hi = q.s+3*q.c.d ∧
    q.col.lo = q.s-q.c.d/2 ∧ q.col.hi = q.s+q.c.d/2) := by
  unfold box col cabin mark Clock.d
  apply Ev.and q.c.eventual
  apply Ev.and (by dominance only [])
  apply Ev.and (by dominance only [])
  apply Ev.and (q.good.spare_sqrt 100)
  exact Ev.all (by intro; dsimp; exact ⟨by ring, by ring, rfl, rfl, rfl, rfl⟩)

@[price_unfold] def cost (a : ℝ) : ℝ := q.b + a*(q.x + q.n*R.base)

theorem cash : 0 < R.soft ∧ 2*R.base ≤ q.x ∧ 0 < q.g ∧ q.g ≤ q.x :=
  ⟨R.soft_pos, q.width, q.gap, q.slack⟩

theorem mark_pos : Ev (0 < q.mark) := by
  evt [q.room] with h
  price only [h]

def sky := View.of K q.box.slab
def collar := View.of K q.col.slab

theorem collar_inside : Ev (∀ p ∈ q.col.slab, q.box.slab ∈ 𝓝 p) := by
  evt [q.room] with h
  intro p hp
  change p 0 ∈ Set.Icc _ _ at hp
  exact (continuous_apply (0 : Fin 4)).continuousAt
    (Icc_mem_nhds (by price) (by price))

theorem col_sub : Ev (q.col.slab ⊆ q.box.slab) :=
  q.collar_inside.mono fun h _ hp => mem_of_mem_nhds (h _ hp)

theorem collar_sub : q.collar.Sub q.sky :=
  fun _ hp => ⟨(q.col_sub.and hp).mono fun ⟨h, hp⟩ => h hp, .refl⟩

theorem col_seam : Ev (q.s ∈ q.col.I) := by
  evt [q.room] with h
  constructor <;> price

theorem seam : Ev (q.s ∈ q.box.I) := by
  evt [q.room] with h
  constructor <;> price

variable {p : ℋ (X 4)}

theorem safe (hp : Ev (dist p q.y ≤ 3*√q.c.d)) :
    Ev (R.safeAt (0.75*q.c.δ) p) := by
  evt [q.problem.safe, hp, q.room] with h hp r
  exact h.shift (by price!)

theorem weather (hp : Ev (dist p q.y ≤ 3*√q.c.d)) :
    Weather R q.c.S p := by
  apply q.good.scope.weather
  evt [q.safe hp, q.room] with h r
  exact h.mono (by price!)

theorem tame (hp : Ev (dist p q.y ≤ √q.c.d)) : K.Tame p R.mesh 0 q.P := by
  have hw := q.weather (p := p) (by evt [hp]; price!)
  exact ((hw.wave k).tame.cap (by price only [q.cash])).prodMk (q.problem.coupled p hp)

theorem reach : Ev (q.box.zone ⊆ Metric.ball q.y (√q.c.d)) := by
  evt [q.room] with h
  intro p hp
  rw [Metric.mem_ball, dsplit]
  have t : p 0 ∈ Set.Icc _ _ := hp.1
  have x : dist (X.tail p) (X.tail q.y) ≤ _ := hp.2
  price!

theorem zone_tame (hp : Ev (p ∈ q.box.zone)) : K.Tame p R.mesh 0 q.P :=
  q.tame ((q.reach.and hp).mono fun ⟨h, hp⟩ => (Metric.mem_ball.mp (h hp)).le)

theorem medium_frugal {n : ℕ} {x : ℝ} (hx : R.mesh ≤ x) :
    (View.of K q.box.zone).Band n x (n*R.mesh) q.P := by
  let d := View.of K q.box.zone
  have ht : d.Band 0 R.mesh 0 q.P :=
    (View.band_zero_bare (d := d) (by price only [q.cash])).mpr fun _ hp => (q.zone_tame hp).sym
  exact ((ht.trade n).widen hx).grow (by
    simp only [tsub_zero, zero_add]
    price only [q.cash])

theorem box_prep {a : ℋ ℝ} (ha : Ev (a ∈ Set.Ioc 0 (3*q.c.d))) :
    PowerBox K R.soft (q.cabin a) q.P.diag := by
  apply q.good.install _ k
  evt [ha, q.problem.safe, q.room] with ha hs h
  dsimp only [ShortWave.Box.dt, cabin]
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> price!
  · constructor <;> price!
  · have he : dist q.y (X.cons (q.s - a) q.ox) ≤ √q.c.d := by
      rw [dcons]
      dsimp only [ox]
      rw [dist_self]
      price!
    exact hs.shift (by rw [dist_comm]; price!)

theorem box_power : PowerBox K R.soft q.box q.P.diag := by
  apply q.box_prep
  evt [q.room] with h
  constructor <;> price

theorem col_power : PowerBox K R.soft q.col q.P.diag := by
  apply q.box_prep
  evt [q.room] with h
  constructor <;> price

theorem medium_smooth : Ev (∃ s, IsOpen s ∧ q.box.zone ⊆ s ∧ COn ⊤ q.P.off s) := by
  have sm : Ev (COn ⊤ q.P.off (Metric.ball q.y (√q.c.d))) :=
    Ev.forall_imp.mpr fun _ hp =>
      (q.problem.coupled _ (hp.mono fun h => (Metric.mem_ball.mp h).le)).smooth
  evt [sm, q.reach] with sm h
  exact ⟨_, Metric.isOpen_ball, h, sm⟩

abbrev V (k : Shape) := Twin.Idx k.Idx → ℂ

/-- Seam displacement. -/
def D [Cur] (u : k.Field) := disp q.s u
/-- Seam velocity. -/
def N [Cur] (u : k.Field) := velo q.s u

/-- Spatial radius from the patch center. -/
def Near [Cur] {E : Type} [Zero E] (r : ℝ) (v : X 3 → E) :=
  ∀ x, r*q.mark < dist x q.ox → v x = 0

theorem D_band {n : ℕ} {x a} {u : ℋ k.Field} (h : q.sky.Band n x a u) :
    (View.all K (X 3)).Band n x a (q.D u) := by
  have hm (y : ℋ (X 3)) : q.sky.has (X.cons q.s y) :=
    q.seam.mono fun h => (ShortWave.Box.cons_slab _).mpr h
  apply View.Band.intro
  · intro y _ m _
    exact (h.uc _ (hm y) m le_top).mono fun h => cAt_slice h
  · intro w y _
    have hh := h.jet (w.map Fin.succ) _ (hm y)
    rw [List.length_map] at hh
    exact hh.congr ((h.uc _ (hm y) w.length le_top).mono fun h => (pds_slice w h).symm)

theorem N_band {n : ℕ} {x a} {u : ℋ k.Field} (h : q.sky.Band n x a u) :
    (View.all K (X 3)).Band n x (a + max x 0) (q.N u) :=
  q.D_band (h.pd 0)

/-- A smooth field on the slab with controlled support and growth. -/
structure Air (r : ℝ) (u : ℋ k.Field) : Prop where
  sm : Ev (COn ⊤ u q.box.slab)
  thin : Ev (Tight q.box (r*q.mark) u)
  poly (p : ℋ (X 4)) : Ev (p ∈ q.box.slab) → K.Modt (u p)

/-- A solution to negligible on the collar. -/
structure Signal (r : ℝ) (u : ℋ k.Field) : Prop extends q.Air r u where
  solution : q.collar.Null (q.P.act u)

theorem air_band {r : ℝ} {u : ℋ k.Field} {n : ℕ} {x a}
    (h : q.sky.Band n x a u) (hs : Ev (COn ⊤ u q.box.slab))
    (ht : Ev (Tight q.box (r*q.mark) u)) : q.Air r u :=
  ⟨hs, ht, fun _ hp => (View.bd_bare (d := q.sky) |>.mp h.bd _ hp).modt⟩

variable {q} {u v : ℋ k.Field} {r : ℝ}

namespace Air

variable (hu : q.Air r u)
include hu

theorem regular (p : ℋ (X 4)) (hp : Ev (p ∈ q.box.slab)) : UCAt ⊤ u p :=
  fun _ _ => (hu.sm.and hp).mono fun ⟨h, p⟩ => (h _ p).lower le_top

theorem widen {s} (hs : r ≤ s) : q.Air s u := by
  refine ⟨hu.sm, ?_, hu.poly⟩
  evt [hu.thin, q.mark_pos] with h p
  intro y hy hi
  exact h y hy (by price!)

theorem smooth_D : Ev (ContDiff ℝ ∞ (q.D u)) := by
  evt [hu.sm, q.seam] with h s
  exact contDiff_iff_contDiffAt.mpr fun y => cAt_slice (h _ ((ShortWave.Box.cons_slab y).mpr s))

theorem smooth_N : Ev (ContDiff ℝ ∞ (q.N u)) := by
  evt [hu.sm, q.seam] with h s
  exact contDiff_iff_contDiffAt.mpr fun y =>
    cAt_slice ((h _ ((ShortWave.Box.cons_slab y).mpr s)).pd _ le_top)

theorem near : Ev (q.Near r (q.D u) ∧ q.Near r (q.N u)) := by
  evt [q.room, q.seam, hu.sm, hu.thin] with h s sm ht
  have len : q.box.lo < q.box.hi := by price only [h]
  have hm y := (ShortWave.Box.cons_slab y).mpr s
  constructor
  · intro y hy
    exact ht _ (hm y) (by rwa [X.tail_cons])
  · intro y hy
    exact ht.zero_pds len (hm y) (by rwa [X.tail_cons]) [0] ((sm _ (hm y)).lower le_top)

theorem add (hv : q.Air r v) : q.Air r (u + v) := by
  refine ⟨(hu.sm.and hv.sm).mono fun ⟨h, h'⟩ p hp => (h p hp).add (h' p hp), ?_,
    fun p hp => (hu.poly p hp).add (hv.poly p hp)⟩
  evt [hu.thin, hv.thin] with h h'
  intro p hp i
  rw [Pi.add_apply, h p hp i, h' p hp i, add_zero]

theorem star : q.Air r (star u) := by
  refine ⟨hu.sm.mono fun h p hp => (starL ℝ (A := V k)).contDiff.comp_contDiffAt p (h p hp),
    ?_, fun p hp => ?_⟩
  · evt [hu.thin] with h
    intro p hp i
    rw [Pi.star_apply, h p hp i, star_zero]
  · obtain ⟨a, ha⟩ := hu.poly p hp
    exact ⟨a, ha.mono_left (Ev.all (by intro; rw [Pi.star_apply, norm_star]))⟩

theorem smul {z : ℋ ℂ} (hz : K.Modt z) : q.Air r (z • u) := by
  refine ⟨hu.sm.mono fun h p hp => contDiffAt_const.smul (h p hp), ?_, fun p hp => ?_⟩
  · evt [hu.thin] with h
    intro p hp i
    rw [Pi.smul_apply, h p hp i, smul_zero]
  · obtain ⟨a, ha⟩ := hu.poly p hp
    obtain ⟨b, hb⟩ := hz
    exact (hb.smul ha).modt

end Air

section
variable {I : ℋ Type} [∀ [Cur], Nonempty I] {t : ℋ (Finset I)}

omit [Epoch] in
theorem modt_sum {F : Type} [NormedAddCommGroup F] {f : ℋ (I → F)}
    (ht : K.Modt (t.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ t) → K.Modt (f i)) :
    K.Modt (∑ i ∈ t, f i) := by
  by_cases hn : Ev t.Nonempty
  · obtain ⟨i, hi⟩ : ∃ i : ℋ I, Ev (i ∈ t ∧ ∀ j ∈ t, ‖f j‖ ≤ ‖f i‖) :=
      Ev.exists_dep.mp (hn.mono fun h => Finset.exists_max_image _ _ h)
    obtain ⟨a, ha⟩ := h i (hi.mono fun h => h.1)
    obtain ⟨b, hb⟩ := ht
    exact (hb.dhsum fun _ hj => ha.mono_left ((hi.and hj).mono fun ⟨i, h⟩ => i.2 _ h)).modt
  · refine (K.const_bd (0 : F)).modt.congr ?_
    evt [Ev.not_iff.mpr hn] with h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : View K E} {f : ℋ (I → E → F)}
omit [Epoch]

theorem band_sum {n : ℕ} {x a b : ℝ} (ht : K.Bd b (t.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ t) → d.Band n x a (f i)) :
    d.Band n x (a+b) (∑ i ∈ t, f i) :=
  (View.Band.dhsum ht h).congr (Ev.all (by intro; funext y; rw [Finset.sum_apply]))

theorem null_sum (ht : K.Modt (t.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ t) → d.Null (f i)) :
    d.Null (∑ i ∈ t, f i) := by
  obtain ⟨b, hb⟩ := ht
  exact fun n c => (band_sum (n := n) (x := 0) (a := c-b) hb fun i hi =>
    (h i hi).band).low.grow (by price)

end

variable {f : ℋ (I → k.Field)}

theorem air_sm
    (h : ∀ i : ℋ I, Ev (i ∈ t) → q.Air r (f i)) :
    Ev (∀ i ∈ t, COn ⊤ (f i) q.box.slab) :=
  Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (h i hi).sm

theorem air_sum (ht : K.Modt (t.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ t) → q.Air r (f i)) :
    q.Air r (∑ i ∈ t, f i) := by
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · evt [air_sm h] with h
    intro p hp
    rw [Finset.sum_fn]
    exact ContDiffAt.sum fun i hi => h i hi _ hp
  · have e : Ev (∀ i ∈ t, Tight q.box (r*q.mark) (f i)) :=
      Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (h i hi).thin
    evt [e]
    intro p hp r
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => e i hi p hp r
  · simp only [Finset.sum_apply]
    exact modt_sum ht fun i hi => (h i hi).poly p hp

end

theorem null_transfer (hn : q.collar.Null u) (e : Ev (Set.EqOn u v q.box.slab)) :
    q.collar.Null v := by
  refine hn.germ fun p hp => ?_
  change Ev (p ∈ q.col.slab) at hp
  evt [hp, e, q.collar_inside] with hp e hi
  exact eventually_of_mem (hi p hp) fun _ h => e h

namespace Signal

variable (hu : q.Signal r u)
include hu

theorem widen {s} (hs : r ≤ s) : q.Signal s u :=
  ⟨hu.toAir.widen hs, hu.solution⟩

theorem add (hv : q.Signal r v) : q.Signal r (u + v) := by
  refine ⟨hu.toAir.add hv.toAir, null_transfer (hu.solution.add hv.solution) ?_⟩
  evt [hu.sm, hv.sm] with h g
  exact fun p hp => (Twin.act_add _ ((h p hp).lower le_top) ((g p hp).lower le_top)).symm

theorem smul {z : ℋ ℂ} (hz : K.Modt z) : q.Signal r (z • u) := by
  refine ⟨hu.toAir.smul hz, null_transfer (hu.solution.const_smul hz) ?_⟩
  evt [hu.sm] with h
  exact fun p hp => (Twin.act_smul _ _ ((h p hp).lower le_top)).symm

theorem star : q.Signal r (star u) := by
  refine ⟨hu.toAir.star, null_transfer hu.solution.star ?_⟩
  evt [hu.sm] with h
  exact fun p hp => (Twin.act_clm _ Complex.conjCLE.toContinuousLinearMap
    ((h p hp).lower le_top)).symm

theorem neg : q.Signal r (-u) := by
  simpa only [neg_smul, one_smul] using hu.smul (K.const_bd (-1 : ℂ)).modt

theorem sub (hv : q.Signal r v) : q.Signal r (u-v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Price a signal on the collar from its seam data. -/
theorem estimate {x a : ℝ} (hx : R.mesh ≤ x) (hr : r ≤ 50)
    (hd : (View.all K (X 3)).Band 0 x a (q.D u))
    (hv : (View.all K (X 3)).Band 0 x a (q.N u)) :
    q.collar.Band 0 x (a + 30*x) u := by
  have sub : (View.of K q.col.zone).Sub (View.of K q.box.zone) :=
    fun p hp => ⟨(q.col_sub.and hp).mono fun ⟨h, t, x⟩ => ⟨h t, x⟩, .refl⟩
  have hf : (View.of K q.col.zone).Band 0 x a (q.P.act u) :=
    hu.solution.band.restrict fun _ hp => ⟨Ev.mono hp fun h => h.1, .refl⟩
  have sm (p : ℋ (X 4)) hp := hu.regular p ((q.collar_sub p hp).1)
  refine (q.col_power.coupled (A := q.P) (by price only [q.cash, hx]) (by simp) q.col_seam
    sm ?_ (Ev.all (by intro _ p _; rfl))
    hd hv hf (((q.medium_frugal hx).restrict sub).off)).grow (by simp)
  evt [q.col_sub, hu.thin, q.room] with s t h
  intro p hp hi
  exact t p (s hp) (by change _ < dist _ q.col.x; price!)

end Signal

theorem signal_sum {I : ℋ Type} [∀ [Cur], Nonempty I] {t : ℋ (Finset I)}
    {f : ℋ (I → k.Field)} (ht : K.Modt (t.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ t) → q.Signal r (f i)) :
    q.Signal r (∑ i ∈ t, f i) := by
  have ha (i : ℋ I) hi := (h i hi).toAir
  refine ⟨air_sum ht ha, null_transfer
    (null_sum (f := fun i => q.P.act (f i)) ht fun i hi => (h i hi).solution) ?_⟩
  evt [air_sm ha] with h
  intro p hp
  rw [Finset.sum_apply]
  exact (Twin.act_sum _ fun i hi => (h i hi p hp).lower le_top).symm

/-! ## The two exact solves -/

variable (q)

/-- Exact short inhomogeneous solve, with a displacement datum. -/
theorem direct {t : ℋ ℝ} {g : ℋ (X 3 → V k)} {f : ℋ k.Field} {n : ℕ} {x a : ℝ}
    (hx : R.mesh ≤ x) (ht : Ev (t ∈ q.box.I)) (hr : r ∈ Set.Icc 0 20)
    (hg : (View.all K (X 3)).Band n x a g) (hf : (View.all K (X 4)).Band n x a f)
    (gs : Ev (ContDiff ℝ ∞ g)) (fs : Ev (ContDiff ℝ ∞ f))
    (gt : Ev (q.Near r g)) (ft : Ev (Tight q.box (r*q.mark) f))
    (hn : q.collar.Null f) :
    ∃ u : ℋ k.Field, q.Signal (r+2) u ∧
      q.sky.Band n x (a + 5*n*R.mesh + 30*x) u ∧
      Ev (disp t u = g ∧ velo t u = 0 ∧ Set.EqOn (q.P.act u) f q.box.slab ∧
        (t = q.box.lo → g = 0 → ∀ t', (∀ y, y 0 < t' → f y = 0) →
          ∀ y ∈ q.box.slab, y 0 < t' → u y = 0)) := by
  obtain ⟨M, _, _, hh⟩ := q.box_power.short
  obtain ⟨u, h⟩ := Ev.exists_iff.mp ((hh.and
    (q.medium_smooth.and (ht.and (fs.and (gs.and (ft.and (gt.and q.room))))))).mono
      fun ⟨s, m, t, f, g, ft, gt, r⟩ =>
        coupledSolve (A := q.P) s m t f g (by price!) (by price!) ft gt)
  simp only [Ev.and_iff] at h
  obtain ⟨sm, thin, d, v, e, p⟩ := h
  have hs : Ev (COn ⊤ u q.box.slab) := sm.mono fun h _ _ => h.contDiffAt
  have ht' : Ev (Tight q.box ((r+2)*q.mark) u) := by
    evt [q.room, thin] with h f
    intro p hp i
    exact f p hp (by price!)
  have band : q.sky.Band n x (a + 5*n*R.mesh + 30*x) u := by
    refine (q.box_power.coupled (by price only [q.cash, hx]) (by price only [q.cash]) ht ?_ ?_
      (e.mono fun h _ p => h p.1)
      (hg.congr (d.mono Eq.symm)) (View.Band.zero.congr (v.mono Eq.symm))
      (hf.restrict fun _ _ => ⟨trivial, .refl⟩) (q.medium_frugal hx).off).grow
        (by price only [q.cash])
    · intro p _ _ _
      exact sm.mono fun h => CAt.lower h.contDiffAt le_top
    · evt [ht', q.room] with f h
      intro p hp i
      exact f p hp (by price!)
  exact ⟨u, ⟨q.air_band band hs ht', null_transfer hn (e.mono fun h => h.symm)⟩,
    band, d.and (v.and (e.and p))⟩

/-- First use: lift seam displacement data, with no velocity. -/
theorem lift {g : ℋ (X 3 → V k)} {x a} (hx : R.mesh ≤ x)
    (hg : (View.all K (X 3)).Band 0 x a g)
    (gs : Ev (ContDiff ℝ ∞ g)) (gt : Ev (q.Near 12 g)) :
    ∃ u : ℋ k.Field, q.Signal 14 u ∧ q.sky.Band 0 x (a + 30*x) u ∧
      Ev (q.D u = g) ∧ Ev (q.N u = 0) := by
  obtain ⟨u, s, b, h⟩ := q.direct hx q.seam (by constructor <;> norm_num)
    hg View.Band.zero gs (Ev.all contDiff_const) gt
    (Ev.all (by intro _ p _ _; rfl)) View.Null.zero
  exact ⟨u, s.widen (by norm_num), b.grow (by simp), h.mono (·.1), h.mono (·.2.1)⟩

theorem small_source : Ev (∀ p, q.f p ≠ 0 →
    dist (X.tail p) q.ox ≤ 2*q.mark ∧ p 0 ∈ Set.Icc
      (q.s - 5*q.c.d/4) (q.s - 3*q.c.d/4)) := by
  have e : Ev (q.c.d^3 ≤ q.c.d/4) := by unfold Clock.d; dominance only
  evt [q.problem.support, e, q.room] with h e r
  intro p hp
  have i := (h p hp).trans e
  rw [dsplit] at i
  dsimp only [ox]
  obtain ⟨t, x⟩ := max_le_iff.mp i
  exact ⟨by price only [x, r.2.1], by price! only [t], by price! only [t]⟩

theorem inactive : q.collar.Null q.f := by
  refine View.Null.zero.germ fun p hp => ?_
  change Ev (p 0 ∈ Set.Icc _ _) at hp
  evt [hp, q.small_source, q.room] with hp h r
  have hl : q.s - 3*q.c.d/4 < p 0 := by price!
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually (lt_mem_nhds hl)] with y hy
  symm
  exact not_ne_iff.mp fun hn => hy.not_ge (h y hn).2.2

/-- Short retarded solution. -/
structure Start (u : ℋ k.Field) : Prop extends q.Signal 4 u where
  band : q.sky.Band q.n q.x (q.cost 100) u
  real : Ev (star u = u)
  eqn : Ev (Set.EqOn (q.P.act u) q.f q.box.slab)
  past : Ev (∀ t, (∀ y, y 0 < t → q.f y = 0) → ∀ y ∈ q.box.slab, y 0 < t → u y = 0)

/-- Other use: solve with zero past. Symmetrize for reality. -/
theorem start : ∃ u : ℋ k.Field, q.Start u := by
  have tf : Ev (Tight q.box (2*q.mark) q.f) := by
    evt [q.small_source] with s
    exact fun p _ i => not_ne_iff.mp fun h => i.not_ge (s _ h).1
  have sf := q.problem.smooth.mono fun h => contDiff_iff_contDiffAt.mpr fun _ => h _ trivial
  have ht : Ev (q.box.lo ∈ q.box.I) := by
    evt [q.room] with h
    constructor <;> price
  obtain ⟨u, s, b, h⟩ := q.direct (by price only [q.cash]) ht (by constructor <;> norm_num)
    View.Band.zero q.problem.band (Ev.all contDiff_const) sf
    (Ev.all (by intro _ p i; rfl)) tf q.inactive
  have z := K.const_bd (2 : ℂ)⁻¹
  refine ⟨_, ((s.add s.star).smul z.modt).widen (by norm_num),
    ((b.add b.star).const_smul z).grow (by price only [q.cash]), ?_, ?_, ?_⟩
  · evt []
    simp [add_comm]
  · evt [h, s.sm, s.star.sm, q.problem.real] with h sm sm' re
    intro p hp
    have e : q.P.act (star u) p = star (q.P.act u p) :=
      Twin.act_clm _ Complex.conjCLE.toContinuousLinearMap ((sm p hp).lower le_top)
    rw [Twin.act_smul _ _
        (show CAt 2 (u + star u) p from CAt.lower ((sm p hp).add (sm' p hp)) le_top),
      Twin.act_add _ ((sm p hp).lower le_top) ((sm' p hp).lower le_top), e, h.2.2.1 hp,
      ← Pi.star_apply, re]
    module
  · evt [h]
    intro t ht p hp hl
    simp only [Pi.smul_apply, Pi.add_apply, Pi.star_apply, h.2.2.2 rfl rfl t ht p hp hl,
      star_zero, add_zero, smul_zero]

variable {q}

theorem Air.N_add {r'} (hu : q.Air r u) (hv : q.Air r' v) :
    Ev (q.N (u+v) = q.N u + q.N v) := by
  evt [q.seam, hu.sm, hv.sm] with s h g
  funext y
  have hy := (ShortWave.Box.cons_slab y).mpr s
  exact pds_add [0] ((h _ hy).lower le_top) ((g _ hy).lower le_top)

theorem Air.N_sub {r'} (hu : q.Air r u) (hv : q.Air r' v) :
    Ev (q.N (u-v) = q.N u - q.N v) := by
  evt [q.seam, hu.sm, hv.sm] with s h g
  funext y
  have hy := (ShortWave.Box.cons_slab y).mpr s
  exact pds_sub [0] ((h _ hy).lower le_top) ((g _ hy).lower le_top)

theorem D_sum [Cur] {I : Type} (t : Finset I) (f : I → k.Field) :
    q.D (∑ i ∈ t, f i) = ∑ i ∈ t, q.D (f i) := by
  funext y
  simp only [D, disp, slice, Finset.sum_apply]

theorem N_sum {I : ℋ Type} [∀ [Cur], Nonempty I] {t : ℋ (Finset I)} {f : ℋ (I → k.Field)}
    (h : ∀ i : ℋ I, Ev (i ∈ t) → q.Air r (f i)) :
    Ev (q.N (∑ i ∈ t, f i) = ∑ i ∈ t, q.N (f i)) := by
  evt [q.seam, air_sm h] with s h
  funext y
  rw [Finset.sum_apply]
  have hy := (ShortWave.Box.cons_slab y).mpr s
  rw [Finset.sum_fn]
  exact pds_sum [0] fun i hi => (h i hi _ hy).lower le_top

/-! ## Spatial frame -/
variable (q)

section
variable [Cur]

def letter (a : Atom R k) : Twin.Idx k.Idx :=
  Sum.elim id (fun _ => Classical.ofNonempty) a.fiber

/-- The tile displacement datum. -/
def stamp (a : Atom R k) (y : X 3) : V k :=
  Pi.single (letter a) (R.grid.euAtom a.tile y)

/-- Displacement frame coefficient. -/
def coeff (g : X 3 → V k) (a : Atom R k) : ℂ :=
  R.grid.euCoeff a.tile (fun y => g y (letter a))

def token : R.Tile × Twin.Idx k.Idx ↪ Atom R k where
  toFun i := ⟨q.s, i.1, .inl i.2⟩
  inj' := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

scoped instance : Nonempty (Atom R k) :=
  ⟨⟨0, Classical.ofNonempty, .inl Classical.ofNonempty⟩⟩

/-- All tiles through a frequency limit; also indexing the fiber components. -/
def pages (t : ℝ) : Finset (Atom R k) :=
  ((R.grid.through (K.val^t)) ×ˢ Finset.univ).map q.token

/-- Internal high index set. -/
def frame (r s t : ℝ) : Finset (Atom R k) :=
  (q.pages t).filter fun a => dist a.z.1 q.ox ≤ r*q.mark ∧ K.val ^ s ≤ a.M

theorem frame_mem {r s t} {a} (ha : a ∈ q.frame r s t) :
    a.s = q.s ∧ a.fiber = .inl (letter a) ∧ dist a.z.1 q.ox ≤ r*q.mark ∧
    K.val ^ s ≤ a.M ∧ a.M ≤ K.val ^ t := by
  obtain ⟨hp, hx, hl⟩ := Finset.mem_filter.mp ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
  exact ⟨rfl, rfl, hx, hl, (Grid.mem_through ..).mp (Finset.mem_product.mp hi).1⟩

theorem pages_sum (g : X 3 → V k) (t : ℝ) (y : X 3) (i : Twin.Idx k.Idx) :
    (∑ a ∈ q.pages t, coeff g a • stamp a) y i =
    ∑ j ∈ R.grid.through (K.val ^ t), R.grid.euCoeff j (fun y => g y i) * R.grid.euAtom j y := by
  rw [pages, Finset.sum_map, Finset.sum_product]
  simp only [Finset.sum_apply, Pi.smul_apply, stamp, coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ l : Twin.Idx k.Idx, R.grid.euCoeff j (fun y => g y l) •
    (Pi.single l (R.grid.euAtom j y) : V k) i) = _
  simp [Pi.single_apply]

end

theorem res_mag (R : Region) (i : Fin 3) : K.Mag R.mesh (R.grid.res i) := by
  apply Grid.of_mag _ R.mesh_pos.le
  · exact Ev.all (by intro; unfold Region.h; exact inv_nonneg.mpr (Real.rpow_nonneg K.pos.le _))
  · unfold Region.h
    dominance only []

theorem res_large (R : Region) : Ev (∀ i, 32 ≤ R.grid.N i) := by
  refine Ev.forall_finite.mpr fun i => ?_
  have hp : Ev (0 ≤ R.grid.res i) := Ev.all (by intro; unfold Grid.res; positivity)
  have h : Ev (32 ≤ R.grid.res i) := by dominance only [hp, res_mag R i, R.mesh_pos]
  unfold Grid.res at h
  evt [h]
  exact_mod_cast h

theorem pages_card {t : ℝ} (ht : t ∈ Set.Icc 0 (3*q.x)) :
    K.Bd (10*q.x) ((q.pages t).card : ℋ ℝ) := by
  simp only [pages, Finset.card_map, Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have h := Grid.card_through_bd _ (fun i => (res_mag R i).bd) ht.1 (K.pow_mag t).bd
  exact (h.mul (K.const_bd _)).mono (by norm_num; price only [q.cash, ht])

theorem frame_card {t : ℝ} (ht : t ∈ Set.Icc 0 (3*q.x)) (r s : ℝ) :
    K.Bd (10*q.x) ((q.frame r s t).card : ℋ ℝ) := by
  refine (q.pages_card ht).mono_left (Ev.all ?_)
  intro
  simp only [Real.norm_eq_abs, Nat.abs_cast, Nat.cast_le]
  exact Finset.card_filter_le ..

theorem window : Ev (∀ y z, z ∈ R.grid.box y 1 → dist z y ≤ q.mark/4) := by
  have e : Ev (∀ i, 2*Real.pi < R.grid.res i * (q.mark/4)) := by
    refine Ev.forall_finite.mpr fun i => ?_
    have hp : Ev (0 ≤ R.grid.res i) := Ev.all (by intro; unfold Grid.res; positivity)
    unfold mark Clock.d
    dominance only [hp, res_mag R i, q.cash, q.good.sub]
  evt [e, q.mark_pos] with e p
  intro y z hz
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [Real.dist_eq]
  have hp : 0 ≤ R.grid.res i := by unfold Grid.res; positivity
  have hi : R.grid.res i * |z i - y i| ≤ _ := hz i
  price! [e i]

variable {a : ℋ (Atom R k)}

theorem cell_weight (R : Region) : K.Mag (3*R.mesh) (Fintype.card R.grid.Cell : ℋ ℝ) := by
  simpa only [Nat.cast_ofNat] using Grid.card_cell_mag _ (res_mag R)

theorem stamp_band {z : ℝ} (hz : R.mesh ≤ z) (ha : K.Bd z a.M) :
    (View.all K (X 3)).Band 0 z 0 (stamp a) := by
  obtain ⟨i, hi⟩ := Ev.exists_const (letter a)
  have h := Grid.euAtom_band _ (fun i => (res_mag R i).bd.mono hz) a.tile
    (ha.mono_left (Ev.all fun {_} => (norm_le_len _).trans (Real.le_norm_self _)))
  refine (h.map (ContinuousLinearMap.single ℝ (fun _ => ℂ) i)).congr ?_
  evt [hi]
  funext y
  rw [stamp, hi]
  rfl

theorem coeff_size {n : ℕ} {b : ℝ} {g : ℋ (X 3 → V k)}
    (hg : (View.all K (X 3)).Low n b g) (a : ℋ (Atom R k)) :
    K.Bd (b + n*R.mesh) (a.M^n * ‖coeff g a‖) := by
  have h : K.g.Dom (‖coeff g a‖ * (1 + a.M)^n)
      (K.val ^ (b + n*R.mesh) / Fintype.card R.grid.Cell) :=
    Grid.euCoeff_bd _ (hg.eval (letter a)) (fun i => (res_mag R i).bd)
      R.mesh_pos.le a.tile
  have hp : Ev (0 ≤ a.M) := Ev.all (len_nonneg _)
  dominance only [hp, h, cell_weight R, R.mesh_pos]

theorem coeff_val {n : ℕ} {b m : ℝ} {g : ℋ (X 3 → V k)}
    (hg : (View.all K (X 3)).Low n b g) (ha : K.Mag m a.M) :
    K.Bd (b + n*R.mesh - n*m) (coeff g a) := by
  dominance only [coeff_size hg a, ha]

theorem center_bound {y : ℋ (X 3)} (hy : Ev (dist y q.ox ≤ 100*q.mark)) :
    Ev (‖y‖ ≤ 3) := by
  have hp : Ev (dist (X.cons q.s y) q.y ≤ 3*√q.c.d) := by
    evt [hy, q.room] with hy r
    rw [dist_comm, dcons, dist_comm _ y]
    dsimp only [ox] at hy
    price!
  simpa only [X.tail_cons] using (q.weather hp).center

variable {g : ℋ (X 3 → V k)} {z b r s t : ℝ}

theorem pages_null (hz : R.mesh ≤ z) (hr : r ≤ 100) (ht : z < t)
    (hg : (View.all K (X 3)).Cap z g) (hs : Ev (q.Near r g)) :
    (View.all K (X 3)).Null
      (g - ∑ a ∈ q.pages t, coeff g a • stamp a) := by
  have he : Ev (∀ y, dist y q.ox ≤ 100*q.mark → ‖y‖ ≤ 3) :=
    Ev.forall_imp.mpr fun _ h => q.center_bound h
  apply View.Null.pi (a := fun i y => g y i - (∑ a ∈ q.pages t, coeff g a • stamp a) y i)
  intro i
  simp only [pages_sum]
  refine Grid.through_null _ (hg.eval i) ?_ (by price only [q.cash, hz])
    (fun i => (res_mag R i).bd.mono hz) (res_large R)
    (Ev.all (Real.rpow_nonneg K.pos.le _)) (by dominance only [ht])
  evt [he, hs, q.mark_pos] with he hs p
  apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
  intro y hy
  have hl : dist y q.ox ≤ r*q.mark := le_of_not_gt fun h => hy (congrFun (hs y h) i)
  exact he y (by price!)

theorem coeff_zero (hs : Ev (q.Near r g))
    (ha : Ev ((r+1)*q.mark < dist a.z.1 q.ox)) :
    Ev (coeff g a = 0) := by
  evt [hs, ha, q.window, q.mark_pos] with hs ha w p
  unfold coeff Grid.euCoeff
  suffices e : (fun y => starRingEnd ℂ (R.grid.euAtom a.tile y) * g y (letter a)) = 0 by
    rw [e]; simp
  funext y
  by_cases h : R.grid.euAtom a.tile y = 0
  · simp [h]
  have hy : dist y a.z.1 ≤ q.mark/4 :=
    w _ _ (Grid.euAtom_tsupp _ _ (subset_tsupport _ h))
  have hi : r*q.mark < dist y q.ox := by
    rw [dist_comm] at hy
    price! [dist_triangle a.z.1 y q.ox]
  simp [hs y hi]

/-- One-sided frame expansion. Removing the high near terms leaves a low remainder. -/
theorem frame_low {r'} (hz : R.mesh ≤ z) (hr : r ≤ 100) (hr' : r+1 ≤ r')
    (hs : R.mesh ≤ s) (ht : t ∈ Set.Ioc z (3*q.x))
    (hg : (View.all K (X 3)).Band 0 z b g) (hnear : Ev (q.Near r g)) :
    (View.all K (X 3)).Band 0 s (b + 10*q.x)
      (g - ∑ a ∈ q.frame r' s t, coeff g a • stamp a) := by
  classical
  have e := q.pages_null hz hr ht.1 hg.cap hnear
  have hc := q.pages_card ⟨show 0 ≤ t by price only [q.cash, hz, ht], ht.2⟩
  let missing := fun [Cur] => q.pages t \ q.frame r' s t
  have hc' : K.Bd (10*q.x) (missing.card : ℋ ℝ) := by
    refine hc.mono_left (Ev.all ?_)
    intro
    simp only [Real.norm_eq_abs, Nat.abs_cast, Nat.cast_le]
    exact Finset.card_le_card Finset.sdiff_subset
  have hterm (a : ℋ (Atom R k)) (ha : Ev (a ∈ missing)) :
      (View.all K (X 3)).Band 0 s b (coeff g a • stamp a) := by
    by_cases hx : Ev (dist a.z.1 q.ox ≤ r'*q.mark)
    · have hm : K.Bd s a.M := by
        refine (K.pow_mag s).bd.mono_left ?_
        evt [ha, hx]
        obtain ⟨p, n⟩ := Finset.mem_sdiff.mp ha
        rw [Real.norm_of_nonneg (show 0 ≤ a.M from len_nonneg _)]
        exact (le_of_not_gt fun h => n (Finset.mem_filter.mpr ⟨p, hx, h.le⟩)).trans
          (Real.le_norm_self _)
      have cb : K.Bd b (coeff g a) := by
        have c := coeff_size hg.low a
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at c
        dominance only [c]
      exact ((stamp_band hs hm).const_smul cb).grow (by price)
    · have e : Ev (coeff g a = 0) := q.coeff_zero hnear (by
        evt [Ev.not_iff.mpr hx, q.mark_pos] with hx p
        price!)
      exact View.Band.zero.congr (e.mono fun h => by rw [h, zero_smul]; rfl)
  refine (e.band.add (band_sum (f := fun a => coeff g a • stamp a) hc' hterm)).congr (Ev.all ?_)
  intro
  dsimp only [missing, frame]
  rw [Finset.sum_sdiff_eq_sub (Finset.filter_subset ..)]
  funext y
  simp only [Pi.sub_apply]
  abel

/-- High tile tests suffice to certify that a displacement is low. -/
theorem frame_detect {r'} (hz : R.mesh ≤ z) (hr : r ≤ 100) (hr' : r+1 ≤ r')
    (hs : R.mesh ≤ s) (ht : t ∈ Set.Ioc z (3*q.x))
    (hg : (View.all K (X 3)).Band 0 z b g) (hnear : Ev (q.Near r g))
    (h : ∀ a : ℋ (Atom R k), Ev (a ∈ q.frame r' s t) → K.Negl (coeff g a)) :
    (View.all K (X 3)).Band 0 s (b + 10*q.x) g := by
  have hc := q.frame_card ⟨show 0 ≤ t by price only [q.cash, hz, ht], ht.2⟩ r' s
  have e : (View.all K (X 3)).Null (∑ a ∈ q.frame r' s t, coeff g a • stamp a) := by
    refine null_sum hc.modt fun a ha => ?_
    have hm : K.Bd t a.M := by
      refine (K.pow_mag t).bd.mono_left ?_
      evt [ha]
      rw [Real.norm_of_nonneg (show 0 ≤ a.M from len_nonneg _)]
      exact (q.frame_mem ha).2.2.2.2.trans (Real.le_norm_self _)
    have stamp := stamp_band (hz.trans ht.1.le) hm
    intro n c
    exact ((stamp.const_smul (h a ha (c - n * max t 0))) n).grow (by simp)
  exact ((q.frame_low hz hr hr' hs ht hg hnear).add e.band).congr
    (Ev.all (by intro; funext y; exact sub_add_cancel _ _))

end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch
