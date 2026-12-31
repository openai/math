module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Desk.Music
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport

/-!
# Completing ELaunch

We use the retarded solution from Office, then use frames twice:

* Resolve both traces and split into two temporal signs, up to low.
* Re-frame displacement for the positive part and issue the handoff.
  The coefficients are accurate projections to the source. And the
  difference is low in **both** traces thanks to the sign information.
  These are the reading arguments in Music.

This permits a short smooth cutoff leaving only a low residual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch

open scoped Accelerate FastAdditive

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Price Sat.Tactic

section
namespace Desk
open scoped Dominance
open Run Filter Topology
open Ep (K)
variable [Epoch] {R : Region} {k : Shape} (q : Desk R k)

@[price_unfold] def mid := q.x + q.g/2

/-- First frame. -/
def first [Cur] := q.frame 6 (R.base/2) q.mid

theorem first_card : K.Bd (10*q.x) (q.first.card : ℋ ℝ) :=
  q.frame_card (by constructor <;> price only [q.cash]) _ _

variable {q} {a : ℋ (Atom R k)}

theorem first_high (ha : Ev (a ∈ q.first)) :
    ∃ m, m ≤ q.mid ∧ q.High a 6 m := by
  obtain ⟨m, hm, h⟩ := frame_high ha (by norm_num) le_rfl (by price only [q.cash])
  exact ⟨m, hm.2, h⟩

variable (q)
section
variable [Cur]

/-- Normalization factor: dividing each tile datum by this gives eligible
data for resolution; we then multiply the WKB solutions back by this. -/
def rent (a : Atom R k) : ℂ := ((K.val ^ (q.cost 120) / a.M^q.n : ℝ) : ℂ)

def seed (g : Page k) (a : Atom R k) : Page k :=
  ((q.rent a)⁻¹ * coeff g a) • stamp a

end

variable {q}
variable {m : ℝ}

theorem rent_mag (h : q.High a 6 m) : K.Mag (q.cost 120 - m*q.n) (q.rent a) := by
  unfold rent
  dominance only [(K.pow_mag (q.cost 120)).div (h.mag.pow q.n)]

theorem seed_ink (h : q.High a 6 m)
    {g : ℋ (Page k)} (hg : (View.all K (X 3)).Low q.n (q.cost 110) g) :
    Ink a false m 0 (q.seed g a) :=
  h.ink_stamp
    (((rent_mag h).lo.inv.mul (coeff_val hg h.mag)).mono (by price only [q.cash]))

variable {u : ℋ k.Field}

namespace Start
variable (hu : q.Start u)
include hu

theorem D_band : (View.all K (X 3)).Band q.n q.x (q.cost 110) (q.D u) :=
  (q.D_band hu.band).grow (by price only [q.cash])

theorem N_band : (View.all K (X 3)).Band q.n q.x (q.cost 110) (q.N u) :=
  (q.N_band hu.band).grow (by price only [q.cash])

theorem resolve :
    ∃ F : ℋ (Atom R k → Duo k), ∀ a : ℋ (Atom R k), Ev (a ∈ q.first) →
      q.Resolved a false (q.seed (q.D u) a) (q.seed (q.N u) a) (F a) := by
  obtain ⟨F, hF⟩ := Sat.selector
    (R := fun a v => q.Resolved a false (q.seed (q.D u) a) (q.seed (q.N u) a) v)
    (q.sat_stage Prod.fst false
      (fun z => q.seed (q.D u) z.1) (fun z => q.seed (q.N u) z.1) Prod.snd
      (View.sat_null (by sati)))
  refine ⟨F, fun a ha => hF a ?_⟩
  obtain ⟨_, _, h⟩ := first_high ha
  exact h.resolve (seed_ink h hu.D_band.low) (seed_ink h hu.N_band.low)

end Start

theorem Air.N_smul {r} (h : q.Air r u) (z : ℋ ℂ) :
    Ev (q.N (z • u) = z • q.N u) := by
  evt [q.seam, h.sm] with s g
  funext y
  have hx : X.cons q.s y ∈ q.box.slab := s
  exact pd_clm _ (ContinuousLinearMap.lsmul ℝ ℂ z) ((g _ hx).diff le_top)

structure Side (q : Desk R k) (t : Bool) (v : ℋ k.Field) : Prop
    extends q.Mono 8 t v where
  band : q.sky.Band q.n q.mid (q.cost 140) v

theorem side (h : q.High a 6 m) (hm : m ≤ q.mid)
    {v : ℋ k.Field} {t} (hv : q.Sol a false t (10*q.x) v) :
    q.Side t (q.rent a • q.pulse a false t v) := by
  have b := (rent_mag h).bd
  refine ⟨((h.mono hv).smul b.modt).widen (by norm_num),
    (((h.band hv.1).trade q.n).widen hm |>.const_smul b).grow ?_⟩
  simp only [Nat.sub_zero]
  price only [h.high, q.cash]

namespace Start
variable (hu : q.Start u)
include hu

theorem sides :
    ∃ x y : ℋ (Atom R k → k.Field), ∀ a : ℋ (Atom R k), Ev (a ∈ q.first) →
      q.Side false (x a) ∧ q.Side true (y a) ∧
      Ev (q.D (x a + y a) = coeff (q.D u) a • stamp a) ∧
      (View.all K (X 3)).Null (q.N (x a + y a) - coeff (q.N u) a • stamp a) := by
  obtain ⟨F, f⟩ := hu.resolve
  refine ⟨fun a => q.rent a • q.pulse a false false (F a).1,
    fun a => q.rent a • q.pulse a false true (F a).2, fun a ha => ?_⟩
  obtain ⟨m, hm, h⟩ := first_high ha
  have g := f a ha
  have air : q.Air (6+1) (q.both a false (F a)) := (h.air g.pos.1).add (h.air g.neg.1)
  have hx : Ev (∀ w, q.rent a • q.seed w a = coeff w a • stamp a) := by
    evt [(rent_mag h).lo.ne_zero] with n
    intro w
    rw [seed, smul_smul, mul_inv_cancel_left₀ n]
  refine ⟨side h hm g.pos, side h hm g.neg, ?_,
    (g.velo.const_smul (rent_mag h).bd.modt).congr ?_⟩
  · evt [g.disp, hx] with d hx
    rw [← smul_add]
    change q.rent a • q.D (q.both a false (F a)) = _
    rw [d, hx]
  · evt [air.N_smul (q.rent a), hx] with n hx
    rw [← smul_add, ← both, n, ← hx, ← smul_sub]
    rfl

/-- Resolve both traces of U. Each lower-frame residual meets the input
assumptions to `estimate`, yielding low error on the whole collar. -/
theorem pair :
    ∃ v w : ℋ k.Field,
      q.Mono 8 false v ∧ q.Mono 8 true w ∧
      q.sky.Band q.n q.mid (q.cost 160) v ∧
      q.sky.Band q.n q.mid (q.cost 160) w ∧
      q.collar.Band 0 (R.base/2) (q.cost 160) (u-(v+w)) := by
  have lp {g : ℋ (Page k)}
      (bg : (View.all K (X 3)).Band q.n q.x (q.cost 110) g)
      (ng : Ev (q.Near 4 g)) :
      (View.all K (X 3)).Band 0 (R.base/2) (q.cost 110 + 10*q.x)
        (g - ∑ a ∈ q.first, coeff g a • stamp a) :=
    q.frame_low (by price only [q.cash]) (by norm_num) (by norm_num)
      (by price only [q.cash]) (by constructor <;> price only [q.cash])
      (bg.lower (Nat.zero_le _)) ng

  obtain ⟨x, y, f⟩ := hu.sides
  have c := q.first_card
  have v := mono_sum (f := x) c.modt (fun a h => (f a h).1.toMono)
  have w := mono_sum (f := y) c.modt (fun a h => (f a h).2.1.toMono)
  have s := v.toSignal.add w.toSignal
  have r := (hu.toSignal.widen (by norm_num)).sub s
  refine ⟨_, _, v, w,
    (band_sum c (fun a h => (f a h).1.band)).grow (by price only [q.cash]),
    (band_sum c (fun a h => (f a h).2.1.band)).grow (by price only [q.cash]),
    (r.estimate (a := q.cost 110+10*q.x) (by price only [q.cash]) (by norm_num) ?_ ?_).grow
      (by price only [q.cash])⟩
  · have e : Ev (∀ a ∈ q.first, q.D (x a + y a) = coeff (q.D u) a • stamp a) :=
      Ev.forall_dep.mpr fun a => Ev.imp_iff.mpr fun h => (f a h).2.2.1
    refine (lp hu.D_band (hu.toAir.near.mono (·.1))).congr ?_
    evt [e]
    rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl e, ← D_sum]
    rfl
  · have n := null_sum (f := fun a => q.N (x a + y a) - coeff (q.N u) a • stamp a)
      c.modt fun a h => (f a h).2.2.2
    refine ((lp hu.N_band (hu.toAir.near.mono (·.2))).sub n.band).congr ?_
    have e := N_sum (t := q.first) (f := fun a => x a + y a)
      (fun a h => (f a h).1.toAir.add (f a h).2.1.toAir)
    evt [e, hu.toAir.N_sub s.toAir] with e l
    rw [l, ← Finset.sum_add_distrib, e, Finset.sum_sub_distrib]
    funext p
    simp only [Pi.sub_apply]
    abel

end Start

/-- Future component of the wave, modulo lows. -/
structure Split (q : Desk R k) (u v : ℋ k.Field) : Prop where
  start : q.Start u
  future : q.Mono 8 false v
  band : q.sky.Band q.n q.mid (q.cost 160) v
  rest : q.collar.Band 0 (R.base/2) (q.cost 160) (u - (v + star v))

/-- Reality: conjugation swaps the roles, so symmetrize. -/
theorem split (q : Desk R k) : ∃ u v : ℋ k.Field, q.Split u v := by
  obtain ⟨u, h⟩ := q.start
  obtain ⟨v, w, x, y, b, g, r⟩ := h.pair
  have s := K.const_bd (2 : ℂ)⁻¹
  refine ⟨u, _, h, (x.add y.star).smul s.modt, ((b.add g.star).const_smul s).grow (by price),
    (((r.add r.star).const_smul s).grow (by price)).congr ?_⟩
  evt [h.real] with e
  change (2 : ℂ)⁻¹ • ((u-(v+w)) + star (u-(v+w))) = _
  rw [star_sub, star_add, star_smul, star_add, e, star_star, star_inv₀, star_ofNat]
  module

/-! ## Hand off the second frame -/

def final (q : Desk R k) [Cur] := q.frame 10 R.base (q.x+q.g)

theorem final_card (q : Desk R k) : K.Bd (10*q.x) (q.final.card : ℋ ℝ) :=
  q.frame_card (by constructor <;> price only [q.cash]) _ _

theorem final_high (ha : Ev (a ∈ q.final)) :
    ∃ m ∈ Set.Icc R.base (q.x+q.g), q.High a 10 m :=
  frame_high ha (by norm_num) (by price only [q.cash]) (by price only [q.cash])

theorem valid (q : Desk R k) :
    Ev (∀ a ∈ q.final, a.Start ∧ a.s = q.s ∧ dist a.pt q.y ≤ √q.c.d ∧
      K.val ^ R.base ≤ a.M ∧ a.M ≤ K.val ^ (q.x + q.g)) := by
  refine Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun ha => ?_
  obtain ⟨_, _, h⟩ := final_high ha
  evt [ha, h.site] with ha s
  obtain ⟨t, i, _, w⟩ := q.frame_mem ha
  exact ⟨⟨_, i⟩, t, s, w⟩

section
variable (q) [Cur]
def weight (v : k.Field) := coeff (R := R) (q.D v)

/-- The actual shipment of (future) waves for the next step. -/
def ship (v : k.Field) :=
  ∑ a ∈ q.final, q.weight v a • q.B.wave a

end

variable {v : ℋ k.Field}

theorem final_book (ha : Ev (a ∈ q.final)) :
    q.Mono 12 false (q.B.wave a) ∧
      q.sky.Band 0 (2*q.x) (200*q.x) (q.B.wave a) ∧
      Ev (q.D (q.B.wave a) = stamp a) ∧
      Ev (COn ⊤ (q.B.wave a) Set.univ) := by
  obtain ⟨m, hm, h⟩ := final_high ha
  have b := q.works a h.safe m (by constructor <;> price only [hm, q.cash]) h.mag
  have s := h.book b ((ha.and q.valid).mono fun ⟨ha, v⟩ => (v _ ha).1)
  refine ⟨(h.mono s).widen (by norm_num),
    ((h.band s.1).widen (by price only [hm, q.cash])).grow (by price only [hm, q.cash]), ?_,
    Ev.forall_iff.mpr (fun p => Ev.imp_iff.mpr fun _ => (b.tame p).smooth)⟩
  evt [ha, b.start] with ha f
  obtain ⟨t, i, _⟩ := q.frame_mem ha
  unfold D
  rw [← t]
  exact funext (f _ i)

namespace Split
variable (h : q.Split u v)
include h

theorem projects (ha : Ev (a ∈ q.final)) : Projects q.c q.x q.f a (q.weight v a) := by
  obtain ⟨_, hm, g⟩ := final_high ha
  exact g.projects hm.1 h.start h.future h.rest

theorem size (a : ℋ (Atom R k)) :
    K.Bd (q.b + fee R q.n q.x) (a.M ^ q.n * ‖q.weight v a‖) :=
  (coeff_size (q.D_band h.band).low a).mono (by unfold fee; price only [q.cash])

theorem weight_val (ha : Ev (a ∈ q.final)) :
    K.Bd (q.cost 170) (q.weight v a) := by
  obtain ⟨_, hm, g⟩ := final_high ha
  exact (coeff_val (q.D_band h.band).low g.mag).mono (by price only [hm, q.cash])

theorem ship_mono : q.Mono 12 false (q.ship v) :=
  mono_sum q.final_card.modt fun _ ha => (final_book ha).1.smul (h.weight_val ha).modt

/-- Low displacement by construction; the velocity trace comes along too,
thanks to shared sign! -/
theorem slow_gap :
    q.collar.Band 0 (slow R) (q.cost 500) (v - q.ship v) := by
  have b := h.band.lower (Nat.zero_le _)
  have gap := (h.future.widen (by norm_num)).sub h.ship_mono
  refine (gap.low (c := q.cost 420) ?_ ?_).grow (by price only [q.cash])
  · have e : Ev (∀ a ∈ q.final, q.D (q.B.wave a) = stamp a) :=
      Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun ha => (final_book ha).2.2.1
    refine ((q.frame_low (by price only [q.cash]) (by norm_num)
      (r' := 10) (by norm_num) (by price only [q.cash])
      (t := q.x+q.g) (by constructor <;> price only [q.cash])
      (q.D_band b) (h.future.toAir.near.mono (·.1))).grow (by price only [q.cash])).congr ?_
    evt [e]
    change q.D v - _ = q.D v - q.D (q.ship v)
    rw [ship, D_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [← e i hi]; rfl)
  · have vb : q.sky.Band 0 (2*q.x) (q.cost 400) v :=
      (b.widen (by price only [q.cash])).grow (by price only [q.cash])
    have sz : q.sky.Band 0 (2*q.x) (q.cost 400) (q.ship v) :=
      (band_sum q.final_card fun _ ha =>
        (final_book ha).2.1.const_smul (h.weight_val ha)).grow (by price only [q.cash])
    exact (q.N_band (vb.sub sz)).grow (by price only [q.cash])

end Split

section
variable (q) [Cur]

def hold (v : k.Field) := q.ship v + star (q.ship v)

def emit (u : k.Field) : k.Field := fun p =>
  if q.s-2*q.c.d < p 0 then u p - R.cut q.s p • u p else 0

def jumpOp : k.Field → k.Field := q.P.comm (R.cut q.s)

def parcel (u v : k.Field) : Output R k :=
  ⟨q.emit u, -q.jumpOp (u-q.hold v), q.final, q.weight v⟩

theorem jump_add {u v : k.Field} {p} (hu : CAt ⊤ u p) (hv : CAt ⊤ v p) :
    q.jumpOp (u+v) p = q.jumpOp u p + q.jumpOp v p :=
  Twin.comm_add _ ((R.smooth_cut _ p trivial).lower le_top)
    (hu.lower le_top) (hv.lower le_top)

theorem jump_sum {I : Type} (s : Finset I) (f : I → k.Field) {p}
    (hf : ∀ i ∈ s, CAt ⊤ (f i) p) :
    q.jumpOp (∑ i ∈ s, f i) p = ∑ i ∈ s, q.jumpOp (f i) p :=
  map_sum_on (fun u => CAt ⊤ u p) (fun u => q.jumpOp u p)
    (fun ha hb => ha.add hb) contDiffAt_const q.jump_add hf

theorem jump_star {u : k.Field} {p} (hu : CAt ⊤ u p) :
    q.jumpOp (star u) p = star (q.jumpOp u p) :=
  Twin.comm_clm _ Complex.conjCLE.toContinuousLinearMap
    ((R.smooth_cut _ p trivial).lower le_top) (hu.lower le_top)

theorem jump_smul {u : k.Field} {p} (hu : CAt ⊤ u p) (c : ℂ) :
    q.jumpOp (c • u) p = c • q.jumpOp u p :=
  Twin.comm_clm _ (ContinuousLinearMap.lsmul ℝ ℂ c)
    ((R.smooth_cut _ p trivial).lower le_top) (hu.lower le_top)

end

theorem convoy (q : Desk R k) (v : ℋ k.Field) :
    Ev (q.jumpOp (q.hold v) = ∑ a ∈ q.final,
      (q.weight v a • q.B.J q.C a + star (q.weight v a • q.B.J q.C a))) := by
  have sf : Ev (∀ a ∈ q.final, COn ⊤ (q.B.wave a) Set.univ) :=
    Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun ha => (final_book ha).2.2.2
  evt [sf, q.valid] with sf t
  funext p
  have gs (a) ha : CAt ⊤ (q.weight v a • q.B.wave a) p :=
    contDiffAt_const.smul (sf a ha p trivial)
  have sm : CAt ⊤ (q.ship v) p := by
    rw [ship, Finset.sum_fn]
    exact ContDiffAt.sum gs
  rw [hold, q.jump_add (v := star (q.ship v)) sm
      ((starL ℝ (A := V k)).contDiff.comp_contDiffAt p sm),
    q.jump_star sm, ship, q.jump_sum _ _ gs, star_sum, ← Finset.sum_add_distrib,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [q.jump_smul (sf a ha p trivial), Book.J, (t a ha).2.1]
  rfl

omit [Epoch] in
theorem inside_band {D : ℋ (Set (X 4))} {n : ℕ} {x b : ℝ}
    (hb : (View.of K D).Band n x b u) (hs : Ev (COn ⊤ u D))
    (ht : Ev (∀ p ∈ tsupport v, p ∈ D ∧ v =ᶠ[𝓝 p] u)) :
    Ev (COn ⊤ v Set.univ) ∧ (View.all K (X 4)).Band n x b v := by
  constructor
  · evt [hs, ht]
    exact fun p _ => contDiffAt_of_tsupport fun h => (hs p (ht p h).1).congr (ht p h).2
  · refine .of_support ((hb.restrict ?_).germ ?_)
    · exact fun p hp => ⟨(ht.and hp.2).mono (fun i => (i.1 p i.2).1), .refl⟩
    · exact fun p hp => (ht.and hp.2).mono fun i => (i.1 p i.2).2.symm

theorem cut_band (q : Desk R k) (D : ℋ (Set (X 4))) (n : ℕ) {x : ℝ}
    (hx : R.mesh ≤ x) :
    (View.of K D).Band n x (n*R.mesh) (R.cut q.s) :=
  have h := (View.band_zero_bare (d := View.of K D) (by price only [q.cash])).mpr
    (fun p _ => (R.tame_cut q.s p).sym)
  ((h.trade n).widen hx).grow (by price only [q.cash])

def interval [Cur] (q : Desk R k) := Set.Ioo (q.s-2*q.c.d) (q.s+2*q.c.d)

theorem time_room (q : Desk R k) : Ev (
    q.interval ⊆ q.box.I ∧ Set.Icc q.s (q.s+R.h) ⊆ q.interval ∧
    Set.Icc (q.s-5*q.c.d/4) (q.s+R.h) ⊆ q.interval ∧
    Set.Icc q.s (q.s+R.h) ⊆ q.col.I) := by
  evt [q.room, q.short_cut] with g h
  unfold interval
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro t ht <;> constructor <;> price!

namespace Start
variable (h : q.Start u)
include h

theorem on : Ev (∀ p, q.emit u p ≠ 0 →
    p 0 ∈ Set.Icc (q.s-5*q.c.d/4) (q.s+R.h) ∧ p ∈ q.box.zone ∧ u p ≠ 0) := by
  evt [q.room, h.past, q.small_source, h.thin, q.short_cut] with g past src thin cut
  intro p hp
  unfold emit at hp
  split at hp
  next pt =>
    have nz : u p ≠ 0 := fun e => hp (by rw [e, smul_zero, sub_zero])
    have t : p 0 ≤ q.s+R.h := le_of_not_gt fun i => hp (by rw [R.cut_one i.le, one_smul, sub_self])
    have s : p ∈ q.box.slab := by constructor <;> price!
    refine ⟨⟨le_of_not_gt (fun i => nz (past _ ?_ _ s i)), t⟩, ⟨s, ?_⟩, nz⟩
    · exact fun y hy => not_ne_iff.mp fun n => hy.not_ge (src y n).2.1
    · exact le_of_not_gt fun i => nz (thin p s (by price!))
  · exact (hp rfl).elim

theorem env : Ev (∀ p ∈ tsupport (q.emit u),
    p 0 ∈ q.interval ∧ p ∈ q.box.zone ∧ dist p q.y ≤ √q.c.d) := by
  evt [h.on, q.time_room, q.reach] with h t r
  have cx : IsClosed q.box.zone :=
    (isClosed_Icc.preimage (continuous_apply _)).inter
      (isClosed_le (X.continuous_tail.dist continuous_const) continuous_const)
  have e : tsupport (q.emit u) ⊆ {p | p 0 ∈ Set.Icc (q.s-5*q.c.d/4) (q.s+R.h)} ∩ q.box.zone :=
    closure_minimal (fun _ hp => ⟨(h _ hp).1, (h _ hp).2.1⟩)
      ((isClosed_Icc.preimage (continuous_apply _)).inter cx)
  exact fun _ hp => ⟨t.2.2.1 (e hp).1, (e hp).2, (Metric.mem_ball.mp (r (e hp).2)).le⟩

omit h in
theorem now [Cur] (u : k.Field) {p : X 4} (hp : p 0 ∈ q.interval) :
    q.emit u =ᶠ[𝓝 p] (fun y => u y - R.cut q.s y • u y) := by
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually (lt_mem_nhds hp.1)]
    with y hy
  exact ite_eq_left hy

theorem ready :
    Ev (COn ⊤ (q.emit u) Set.univ) ∧
    (View.all K (X 4)).Band q.n q.x (q.b + fee R q.n q.x) (q.emit u) := by
  have b := h.band.smul_left (q.cut_band q.box.slab q.n (by price only [q.cash]))
  refine inside_band (((h.band.grow ?_).sub b).grow ?_) ?_ ?_
  · price only [q.cash]
  · unfold fee; price only [q.cash]
  · exact h.sm.mono fun g p hp =>
      (g p hp).sub ((R.smooth_cut _ p trivial).smul (g p hp))
  · exact h.env.mono fun e p hp => ⟨(e p hp).2.1.1, now _ (e p hp).1⟩

theorem equation :
    Ev ((q.C.op R).act (q.emit u) = q.f - q.jumpOp u) := by
  evt [h.env, h.sm, h.eqn, q.time_room, q.small_source, q.room, q.problem.clear]
    with env s eq t src g clear
  funext p
  have bu : (q.C.op R).act (q.emit u) p = q.P.act (q.emit u) p := by
    by_cases hp : p ∈ tsupport (q.emit u)
    · exact Twin.act_congr_left (clear (env p hp).2.2) _
    · have z := notMem_tsupport_iff_eventuallyEq.mp hp
      rw [Twin.act_eq_zero _ z, Twin.act_eq_zero _ z]
  rw [bu, Pi.sub_apply]
  by_cases hp : p 0 ∈ q.interval
  · have ps : p ∈ q.box.slab := t.1 hp
    have su := (s p ps).lower (le_top (a := 2))
    have cv : CAt 2 (fun y => R.cut q.s y • u y) p :=
      ((R.smooth_cut _ p trivial).lower le_top).smul su
    have e : R.cut q.s p • q.f p = 0 := by
      by_cases n : q.f p ≠ 0
      · have ht := (src p n).2
        rw [R.cut_zero (by price!), zero_smul]
      · rw [not_ne_iff.mp n, smul_zero]
    refine (q.P.act_congr (now _ hp)).trans ((q.P.act_sub su cv).trans ?_)
    rw [jumpOp, Twin.comm, eq ps, e, sub_zero]
  · have z := notMem_tsupport_iff_eventuallyEq.mp (fun i => hp (env p i).1)
    have f : q.f p = 0 := by
      by_contra n
      have ht := (src p n).2
      exact hp ⟨by price!, by price!⟩
    have w : q.jumpOp u p = 0 := not_ne_iff.mp fun n => hp (t.2.1 (slot R n))
    rw [Twin.act_eq_zero _ z, f, w, sub_zero]

end Start

theorem Air.jump_local (h : q.Air 12 u) :
    Ev (∀ p ∈ tsupport (q.jumpOp u),
      p 0 ∈ Set.Icc q.s (q.s+R.h) ∧ p ∈ q.col.slab ∧ p ∈ q.box.zone) :=
  h.comm_local (by norm_num) q.P (q.time_room.mono (·.2.2.2))

theorem Air.jump_band (h : q.Air 12 u) (b : q.collar.Band 0 (slow R) (q.cost 500) u) :
    Ev (COn ⊤ (q.jumpOp u) Set.univ) ∧
    (View.all K (X 4)).Band 0 (slow R) (q.b + fee R q.n q.x) (q.jumpOp u) := by
  have x : R.mesh ≤ slow R := by unfold slow; price only [q.cash]
  let D : ℋ (Set (X 4)) := q.col.slab ∩ q.box.zone
  have w : (View.of K D).Band 0 (slow R) 0 q.P := by
    have s : (View.of K D).Sub (View.of K q.box.zone) := fun _ p => ⟨Ev.mono p (·.2), .refl⟩
    exact ((q.medium_frugal x).restrict s).grow (by simp)
  have v : (View.of K D).Band 0 (slow R) (q.cost 500) u :=
    b.restrict fun _ p => ⟨Ev.mono p (·.1), .refl⟩
  have c := q.cut_band D 0 x
  have p := (v.smul_left c).act w
  have t := (v.act w).smul_left c
  refine inside_band (((p.grow ?_).sub t).grow ?_) ?_ ?_
  · simp
  · unfold fee slow; price only [q.cash]
  · evt [q.box_smooth, h.sm] with m s
    exact fun p hp => (m p hp.2).twinComm (R.smooth_cut _ p trivial) (s p hp.2.1)
  · exact h.jump_local.mono fun g p hp => ⟨(g p hp).2, EventuallyEq.rfl⟩

theorem delivered (q : Desk R k) :
    ∃ out : ℋ (Output R k), Launched q.c q.C q.n q.x q.b q.g q.B q.y q.f out := by
  obtain ⟨u, v, h⟩ := q.split
  have gap := h.slow_gap
  have b : q.collar.Band 0 (slow R) (q.cost 500) (u-q.hold v) := by
    have a : q.collar.Band 0 (slow R) (q.cost 500) (u-(v+star v)) :=
      (h.rest.widen (by unfold slow; price only [q.cash])).grow (by price only [q.cash])
    refine ((a.add gap).add gap.star).congr (Ev.all ?_)
    intro
    funext p
    simp only [hold, Pi.sub_apply, Pi.add_apply, Pi.star_apply, star_sub]
    abel
  have s := h.start
  have wh := h.ship_mono.toSignal
  have w : q.Signal 12 (q.hold v) := wh.add wh.star
  have r := (s.toSignal.widen (by norm_num)).sub w
  obtain ⟨su, bu⟩ := s.ready
  obtain ⟨sl, bl⟩ := r.toAir.jump_band b
  refine ⟨q.parcel u v, su.and (sl.mono fun l p hp => (l p hp).neg),
    bu, bl.neg, ?_, ?_, ?_, ?_, q.final_card, q.valid,
    fun a _ => h.size a, fun _ ha => h.projects ha⟩
  · evt [s.equation, q.convoy v, q.time_room, w.sm, r.sm] with e c t w r
    dsimp only [parcel]
    rw [← c, e]
    funext p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    by_cases hp : p 0 ∈ Set.Icc q.s (q.s+R.h)
    · have ps : p ∈ q.box.slab := t.1 (t.2.1 hp)
      have g := q.jump_add (r p ps) (w p ps)
      rw [sub_add_cancel] at g
      rw [g]
      abel
    · have z x : q.jumpOp x p = 0 := not_ne_iff.mp fun n => hp (slot R n)
      rw [z, z, z]
      abel
  · evt [s.on, q.reach] with i r
    exact fun p hp => ⟨(Metric.mem_ball.mp (r (i p hp).2.1)).le, (i p hp).1.2⟩
  · evt [s.on, s.past] with i w
    intro t ht p hp
    by_contra n
    obtain ⟨_, g, z⟩ := i p n
    exact z (w t ht p g.1 hp)
  · evt [r.toAir.jump_local, q.reach] with g f
    intro p hp
    have np : q.jumpOp (u-q.hold v) p ≠ 0 := neg_ne_zero.mp hp
    obtain ⟨i, _, z⟩ := g p (subset_tsupport _ np)
    exact ⟨(Metric.mem_ball.mp (f z)).le, i⟩

end Desk
end

open Desk Run
variable [Epoch] {R : Region} {k : Shape}

theorem sat_out (c : Clock) (C : ℋ (Coupler k)) (n : ℕ) (x b g : ℝ) (B : ℋ (Book R k)) :
    Sat (fun z : ℋ ((X 4 × k.Field) × Output R k) =>
      Launched c C n x b g B z.1.1 z.1.2 z.2) := by
  sati

theorem deliver {c : Clock} (hc : c.Good R)
    {C : ℋ (Coupler k)} {B : ℋ (Book R k)} {n : ℕ} {x b g Xcap : ℝ}
    (hx : 2 * R.base ≤ x) (hx' : x ≤ Xcap) (hg : 0 < g) (hxg : g ≤ x)
    (hw : Book.Works c C Xcap B) :
    ∃ L : ℋ (X 4 → k.Field → Output R k),
      ∀ (y : ℋ (X 4)) (f : ℋ k.Field), Source c R C n x b y f →
        Launched c C n x b g B y f (L y f) := by
  obtain ⟨F, f⟩ := Sat.selector
    (R := fun (z : ℋ (X 4 × k.Field)) out => Launched c C n x b g B z.1 z.2 out)
    (sat_out c C n x b g B)
  have w : Book.Works c C x B :=
    fun a s m h => hw a s m ⟨h.1, by price only [hx', h]⟩
  exact ⟨fun y u => F (y, u), fun y u h => f (y, u)
    (Desk.delivered ⟨c, C, B, y, u, n, x, b, g, hx, hg, hxg, hc, w, h⟩)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch
