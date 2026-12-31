module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum.Verse
public import OAI.NumberTheory.Langlands.Tiller
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Margin
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-!
# Softly on constant cargo

Intern takes a passenger in from the horizon cheaply. The resulting
fee identity propagates between the two fast stages by the fee
mirror theorem: a pilot always extends when rising, and at fixed
width, any pilot sees the same passenger fee by snapping.
Thus scanning the fast stage with a constant passenger gives a
zero limit through the row ports.

`Acoustics` isolates the seed isomorphism supply needed for our
application of these mechanisms.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open _root_.CategoryTheory LatticeModifications Emission Supply Caravel DG PIT _root_.Filter _root_.Topology
open scoped Ac

structure Acoustics (K : Ac.{0}) [Tensor K] [Serre.Available.{0}] : Prop where
  emits {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
      {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
      {p q s F m n r} {c : Seal.Mode} :
    k.Air p q s F m n r →
    (k.projector F m n).Emits c (x.screen U F m) (y.screen V F n) r
      ((bareDepot K c).emit k F m n)
  sampled {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
      {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {x : Years K S} {π : (W.bind Z).Reindex U} {p s F m} (c : Seal.Mode) :
    x.Choir π p s F m →
    (x.clips π F m).Emulates (eff := F.plainHead.eff) (x.venue U c F m) (x.repeatBook π F m c)
      ((x.scene U F m).gen c) (x.clipRows π F m c) ((bareDepot K c).scan x π F m)
  landing {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
      {p s F m n r} (c : Seal.Mode) :
    x.Incl U p s F m n r → Nonempty (x.Landing U c F m n)

namespace Acoustics

open Diagonal
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] (ac : Acoustics K)
    {σ : SpoolData K} {S : Store.{0}} {s : Diagonal.Stage σ S}
    [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}]

section Regatta

variable {x : Plan s} {z : Chart x} {a : x.Flag} {h : x.Helm}

private abbrev crate (x : Plan s) (P : K) : x.Cargo :=
  ⟨fun _ => P, ⟨_, .of_forall fun _ => le_rfl⟩,
    ⟨_, .of_forall fun _ => le_rfl⟩, ⟨_, .of_forall fun _ => le_rfl⟩⟩

private abbrev portCase (z : Chart x) (P : K) (w) : (z.port w).wires :=
  ⟨fun _ => wires s P, _, .of_forall fun _ => le_rfl⟩

include ac

private theorem late_free (p : z.Cohort h)
    {u v} (c : z.Calm h u v) (l : z.Live a) (A : x.Cargo) :
    v (l.late.obj A.late) = 0 := by
  let i : ((x.horizon.lot x.y z.p.F z.m).core.seeds z.p.F.plainHead.eff).Obj :=
    (⟨a.skiff.grain A.X, (l.horizon.with z.p.F.plainHead.eff A.horizon).1.property⟩, a.skiff.yaw)
  let j := (ac.emits (c := z.p.c) p.intern).gusset.chi i
  exact (c.valid.iso j.symm).trans (c.still _)

private theorem port_fee (sings : z.Choir)
    {f : z.Fees} (p : f.Priced h) (l : z.Live a) (P : K) :
    Tendsto (fun b => f.row b ((l.row b).obj (portCase z P (x.width b.2.1))))
      x.tide.rows.f (𝓝 (f.fast (l.fast.obj (crate x P).late))) := by
  let c := x.late.clips x.tide.sampler z.p.F z.m.fast
  let eff := z.p.F.plainHead.eff
  let n := (l.fast.with eff (crate x P).late).1
  let j (b) := (l.row b).with eff (portCase z P (x.width b.2.1))
  let v : (c.grove.seeds eff).Obj :=
    (⟨n.1, n.2, fun _ => n.1.width, .of_forall fun b => (j b).1.property⟩, a.skiff.yaw)
  obtain ⟨lift, ev, ⟨fold⟩⟩ := (ac.sampled z.p.c sings).issues
  obtain ⟨w, hw, ht, recovers⟩ := p.sample
  let X := lift.obj v
  have h₁ : w (z.songbook.bup.ob X) = f.fast (l.fast.obj (crate x P).late) :=
    (hw.iso (Graph.Rep.isoAt fold v)).trans (recovers _)
  rw [← h₁]
  refine (ht X).congr' (.of_forall fun b => ?_)
  let ok : (c.lift eff b).ok v := (j b).1.property
  let e := Graph.Rep.isoAt (ev b).some v ≪≫ (c.lift eff b).iso _ v ok
  exact (p.valid _).iso e

end Regatta

section Chamber

variable {y : Yard s} (L : Lock y) {p : L.years.Buttons} {k : ℕ → ℕ}
    {m n : L.Officers} (a : Pilot (L := L) m)
    {u v : (L.pier m).Rate}

private abbrev seed (X : L.Wire) :=
  (a.live.with y.p.F.plainHead.eff X).1

private theorem weight (X : L.Wire) :
    PIT.rank (L.years.machine m) L.U (seed L a X).1.box = Bench.Thread.wt X :=
  ((Bench.Thread.tendsto X).congr
    (fun _ => (Grain.weight_box _ _).symm)).limUnder_eq

/-- All pilots with same width and payload weight have equal fees. -/
theorem flat [SnapLaw] (hm : L.years.Grown L.U p k y.p.F m)
    (hu : (L.pier m).Valid u) (b : Pilot (L := L) m)
    (e : a.v.width = b.v.width) (X Y : L.Wire) (w : Bench.Thread.wt X = Bench.Thread.wt Y) :
    u (a.seat X) = u (b.seat Y) := by
  obtain ⟨_, h⟩ := hm
  obtain ⟨i⟩ := Years.Snapping.orbit h (SnapLaw.snapping h y.p.c)
    (seed L a X) (seed L b Y) e ((weight L a X).trans (w.trans (weight L b Y).symm)) a.v.yaw
  exact (hu.iso i).trans (congrArg
    (fun yaw => u (((L.years.scene L.U y.p.F m).gen y.p.c).obj (seed L b Y, yaw)))
    (Subsingleton.elim a.v.yaw b.v.yaw))

include ac

/-- A pilot rises and carries his seat along with inclusion. -/
private theorem takeoff (h : L.years.Incl L.U p k y.p.F m n 1) (X : L.Wire) :
    ∃ b : Pilot (L := L) n, a.v.width = b.v.width ∧
      Nonempty (((bareDepot K y.p.c).incl L.U L.years y.p.F m n).obj (a.seat X) ≅ b.seat X) := by
  obtain ⟨j⟩ := ac.landing y.p.c h
  exact ⟨⟨_, j.trim a.live⟩, rfl,
    ⟨Graph.Rep.isoAt j.bill (a.live.with y.p.F.plainHead.eff X)⟩⟩

end Chamber
end Acoustics
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Emission Supply PIT
open Tempest VHS Caravel
open _root_.CategoryTheory _root_.Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    [VelocityKit.{0}] [Reamp.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes}
    {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs}

variable (d : Drum c)

private def hush (L : Lock d.yard) (P : d.K) (m : L.Officers)
    (u : (L.pier m).Rate) : Prop :=
  ∀ a : Pilot (L := L) m, a.v.width = d.ζ → u (a.seat (L.hilum P)) = 0

namespace Offer

variable [SnapLaw] {d} (ok : d.Offer)
include ok

private theorem hush_iff (L : Lock d.yard) (P : d.K)
    {e m} (hm : Here d.b d.G (U := L.U) e m)
    {u} (hu : (L.pier m).Valid u)
    (a : Pilot (L := L) m) (ha : a.v.width = d.ζ) :
    d.hush L P m u ↔ u (a.seat (L.hilum P)) = 0 :=
  ⟨fun h => h a ha, fun h b hb =>
    (Acoustics.flat L b (ok.age L hm).grown hu a (hb.trans ha.symm) _ _ rfl).trans h⟩

variable (ac : Acoustics W.bg.N.op)
include ac

private theorem keeps_hush (L : Lock d.yard) (P : d.K) :
    d.Keeps L (fun _ => d.hush L P) := by
  intro e m e' n step u v hu hv pay
  obtain ⟨w, h, eq⟩ := ok.amber L step.src
  let a : Pilot (L := L) m := ⟨⟨w.w, w.width, 0⟩, h.usage, h.width⟩
  obtain ⟨b, hab, ⟨j⟩⟩ := ac.takeoff L a
    (step.incl (ok.lit L) d.yVisible) (L.hilum P)
  have same := (pay _).symm.trans (hv.iso j)
  change d.hush L P m u ↔ d.hush L P n v
  rw [ok.hush_iff L P step.src hu a eq,
      ok.hush_iff L P step.tgt hv b (hab.symm.trans eq), same]

variable [Theme.GrowLaw] (l : d.depot.BasicLaw) (f : d.Cone)
include l

section
variable (r : Regatta) (hr : r.Brisk) {i : Node d.G r.y} (hi : Stem d.b d.G i)
    {a : (d.plan r).Flag} (ha : d.Flies r i a)
include hr hi ha

open Acoustics

private theorem fast_hush (P : d.K) :
    (d.fees r i f).fast ((d.live r ha).fast.obj (crate (d.plan r) P).late) = 0 := by
  let v := d.live r ha
  let L := d.deep r
  have t := d.late_stem r hi
  have s := d.fast_stem r hi
  have zero := ac.late_free (ok.cohort r hr hi) (ok.calm r hr hi f) v (crate (d.plan r) P)
  have late := (ok.hush_iff L P t (ok.valid L f (i := d.late r i) t) ⟨_, v.late⟩ ha.1).mpr zero
  have fast := (ok.mirror L f l (ok.keeps_hush ac L P)
    t s (d.late_le_fast r hi)).mp late
  exact fast ⟨_, v.fast⟩ ha.1

private theorem port_limit [Lab.BookLaw] (par : d.Par f) (P : d.K) :
    Tendsto (fun b => (d.fees r i f).row b
      (((d.live r ha).row b).obj
        (portCase (d.chart r i) P (r.width b.2.1)))) (d.tide r).rows.f (𝓝 0) := by
  have lim := ac.port_fee (ok.choir r hi) (ok.priced l r hr hi f par) (d.live r ha) P
  rw [ok.fast_hush ac l f r hr hi ha P] at lim
  exact lim

omit ha

private theorem good_month [Lab.BookLaw] (par : d.Par f)
    (X : Bench.thread r.y (fun _ => c.d.s.D.bench)) (ε : ℝ) (pos : 0 < ε) :
    ∃ j : r.M, ∀ b : Pilot ((d.quay i).captain (r.width j)), b.v.width = d.ζ →
      |d.income f i (r.width j) (b.seat X)| < ε := by
  let P : d.K := W.foundry.aux (Bench.Thread.wt X)
  have wt : c.σ.mass P = Bench.Thread.wt X := by
    rw [ok.capsule.mass]
    exact ok.capsule.register.on.aux ((Bench.weight _ _).nonneg X)
  obtain ⟨w, hw, e⟩ := ok.amber ((d.quay i).lock d.ν) hi
  let a : (d.plan r).Flag := ⟨⟨w.w, w.width, 0⟩⟩
  have ha : d.Flies r i a := ⟨e, hw⟩
  obtain ⟨j, hj⟩ := ((ok.port_limit ac l f r hr hi ha par P).eventually
    (Ioo_mem_nhds (neg_neg_of_pos pos) pos)).exists
  refine ⟨j.2.1, fun b hb => ?_⟩
  let L := (d.quay i).lock (r.width j.2.1)
  have wt' : Bench.Thread.wt (L.hilum P) = Bench.Thread.wt X :=
    tendsto_nhds_unique (Bench.Thread.tendsto _)
      (tendsto_const_nhds.congr fun _ => ((c.d.s.rank_root P).trans wt).symm)
  have eq := flat L ⟨_, (d.live r ha).row j⟩ (ok.age L hi).grown
    (ok.valid L f hi) b (ha.1.trans hb.symm) (L.hilum P) X wt'
  exact lt_of_eq_of_lt (congrArg _ eq.symm) (abs_lt.mpr hj)

end

variable [Lab.BookLaw]

theorem quiet_par (par : d.Par f)
    {I : Type} {U : UFrame I} {i : Node d.G U} (hi : Stem d.b d.G i)
    (X : Bench.thread U (fun _ => c.d.s.D.bench)) (ε : ℝ) (pos : 0 < ε) :
    ∃ δ > 0, ∀ (w : Multiplier), w.val < δ →
    ∀ a : Pilot ((d.quay i).captain w), a.v.width = d.ζ →
      |d.income f i w (a.seat X)| < ε := by
  let Good (w : Multiplier) :=
    ∀ a : Pilot ((d.quay i).captain w), a.v.width = d.ζ →
      |d.income f i w (a.seat X)| < ε
  change ∃ δ > 0, ∀ (w : Multiplier), w.val < δ → Good w
  by_contra! bad
  obtain ⟨r, _, posr, limr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose w lt fails using fun j => bad (r j) (posr j)
  have lim : Tendsto (fun j => (w j).val) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limr
      (fun j => (w j).2.le) (fun j => (lt j).le)
  let r : Regatta := ⟨I, U, ℕ, fetch, I, U, w⟩
  have hr : r.Brisk := tendsto_nhdsWithin_iff.mpr
    ⟨lim.mono_left fetch_atTop, .of_forall fun j => (w j).2⟩
  obtain ⟨j, h⟩ := ok.good_month ac l f r hr hi par X ε pos
  exact fails j h

end Offer

/-- Scaling a campaign to unit cost. -/
theorem Offer.scale [Price.InitialAPI] {d : Drum c} (ok : d.Offer) (l : d.depot.BasicLaw)
    (f : d.Cone) : ∃ k > (0 : ℝ), d.Par (k • f) := by
  obtain ⟨M, hM, b⟩ := Bonus.spread_bound l ok.sound ok.yShort ok.reg ok.reg' f d.zone
  have pos : 0 < M + 1 := add_pos_of_nonneg_of_pos hM zero_lt_one
  refine ⟨_, inv_pos.mpr pos, ?_⟩
  intro I U w i hi X
  have h := b w (fun _ => d.ν) (d.yWorks hi) X
  have j := EraStock.Sound.bench l ok.sound ok.yShort w (d.yWorks hi)
  have eq := j.fare_eq d.zone X
  rw [eq] at h
  change |(M+1)⁻¹ * d.fee f w i X| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr pos), inv_mul_le_iff₀ pos]
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (((d.lock U w).pier i.data).price.mass_nonneg X))

theorem Offer.quiet [SnapLaw] [Theme.GrowLaw] [Lab.BookLaw] [Price.InitialAPI]
    {d : Drum c} (ok : d.Offer) (ac : Acoustics W.bg.N.op) (l : d.depot.BasicLaw)
    {I : Type} {U : UFrame I} {i : Node d.G U} (hi : Stem d.b d.G i) :
    d.Quiet i := by
  intro f P ε pos
  obtain ⟨k, hk, par⟩ := ok.scale l f
  obtain ⟨δ, hδ, b⟩ := ok.quiet_par ac l _ par hi P _ (mul_pos hk pos)
  refine ⟨δ, hδ, fun w hw a ha => (mul_lt_mul_iff_right₀ hk).mp ?_⟩
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk]
  exact b w hw a ha

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum
