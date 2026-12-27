module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Feed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Glaze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BandRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.LakeY

/-!
# Systems side of the transfer

Above one reserve at horizon scale, we have cabins, at any working size
which still dominates our slot data.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 OpenPort Invariant Wide _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log Panel Counter

variable {I J : Type} {C : Context} {u : I → ℝ}
    {d : I → Port} {r : Lin u (reach d)}
    {X : I → Braid C} {K : ℝ} {H : Cut u}
    {v : (sea d r).Channel} {x : Caps (sea d r)}
    {k j k' j' : Cut u}

open Filter Windows
open scoped ENNReal

lemma Firm.past (f : Firm d X) :
    ∀ᶠ H in atTop, (f.buoy (.refl _)).Past H := by
  have h := Laurent.expLin_radius f.clear.ceil f.clear.floor
    (sea d (.refl _)).s (PoleCtrl.zero (reach d)).expLin
  exact (pastTop h).mono fun _ e i => Int.cast_le.mp (e i)

abbrev uniform (P : Primary) : Wrd Unit := .ins (.plus P) () 0

structure Lock (K : ℝ) (P : Primary) (p : Wick d X) (H : Cut (reach d)) : Prop where
  dye : Wall K (p.prim P) H
  clear : Wall K p.plain H
  pos : 1 ≤ H
  past : ((p.whole.prim P).buoy (.refl _)).Past H
  plain : (p.whole.bare.buoy (.refl _)).Past H

lemma Lock.comp {p : Wick d X} {P H} (l : Lock K P p H) (e : J → I) :
    Lock K P (p.comp e) (H.reindex e) :=
  ⟨l.dye.comp e,l.clear.comp e,fun i => l.pos (e i), fun i => l.past (e i), fun i => l.plain (e i)⟩

variable (b : Bright d u X) (P : Primary)

lemma Bright.lock (pos : 0 ≤ K) :
    ∃ H, Lock K P b.wick H := by
  apply Eventually.exists (f:=atTop)
  filter_upwards [b.wall (uniform P) pos,b.wall 1 pos,
    eventually_ge_atTop 1,(b.firm.prim P).past,b.firm.bare.past]
  exact fun _ a z t p q => ⟨a,z,t,p,q⟩

@[reducible] def Firm.sign (P : Primary) (f : Firm d X) (r : Lin u (reach d)) :
    Beacon P.obj.ι (InkCat C) (sea d r) :=
  ⟨_,_,(f.prim P).buoy r,f.bare.buoy r,f.glass r P⟩

abbrev Bright.sign := b.firm.sign P b.lin

/-! Size bounds. -/

lemma ink_rank (A : InkCat C) :
    A.rank ≤ ENNReal.ofReal (2 * (Fintype.card A.raw.shape * C.R.W.dim)) := by
  rw [InkCat.rank,← ENNReal.ofReal_toReal (finite_ink A).rank_ne_top,Ban.toReal_rank,
    InkCat.obj,Ban.dim_complex]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Ban.dim_evalRaw_le _ C.R.W.finite A.raw) zero_le_two)

lemma Meter.small {T : Profile I} {M} (x : Meter T (skyAll C) M) :
    Caliber InkCat.rank T (dot T x.slab).seq :=
  Caliber.dot ((ExpLin.const _ 2).mul (x.slim.mul (.const ..))) (fun _ => ink_rank _)

open RankCat

include b in
lemma Bright.lithe : Lithe u 0 (fun i => (weave X P i).pool.wide) := by
  obtain ⟨M,m⟩ := b.polished.mass_bound
  have g := C.R.b_pos.le
  have e := expLin_prod b.polished.toSkinny.leaves_card
    (f:=fun i j => ((fibers X i).star.spoke j).mass / C.R.b) (M/C.R.b)
    (fun i j h => by
      rw [abs_of_nonneg (div_nonneg (Spoke.mass_nonneg _) g)]
      exact div_le_div_of_nonneg_right (m i j h) g)
  have clear := (b.firm.prim P).clear
  refine .of_unit (clear.ceil.mono b.lin) (clear.floor.mono b.lin)
    ((ExpLin.const _ (Fintype.card P.obj.ι / C.R.b)).mul e) (fun i v t => ?_)
  have h := (weave X P i).valid.band_rank (Ribbon.Ranked.prim P 0) v t (t+1)
  rw [show max (t+1-t) 0 = 1 by simp,mul_one,
    Ribbon.density_nominal (weave X P i).X C (b.nominal' i)] at h
  rw [← C.R.W.logRankA_mat_eq_rk C.R.W_dim]
  exact h.le

lemma Bright.caliber :
    Caliber InkCat.rank u (b.sign P).M.Y.seq :=
  lakey (A:=fun i => (weave X P i).pool) (b.lithe P) (sea d b.lin).card (fun _ => (apex _).property)

variable {P}

lemma Bright.cabin {H} (l : Lock K P b.wick H) (a : Workshop C P K) :
    Nonempty (Cabin InkCat.rank (b.sign P) (H.resize b.lin)) := by
  let p := b.wick
  let H' := H.resize b.lin
  obtain ⟨m⟩ := b.linen.cabinet a
  obtain ⟨n⟩ := b.linen.desk K
  let g : Mount (p.firm.glass b.lin P) H' :=
    p.firm.mount b.lin l.dye.start l.clear.start m n
  have a1 : g.prim.Full :=
    (p.firm.prim P).track_full b.lin l.dye.start m.toShelf
  have a2 : g.raw.Full :=
    p.firm.bare.track_full b.lin l.clear.start n.toShelf
  let dye := (p.prim P).fuze b.lin (H:=H') l.dye.stop
    (l.dye.protect b (uniform P))
  let clear := p.plain.fuze b.lin (H:=H') l.clear.stop
    (l.clear.protect b 1)
  refine ⟨{
    toMount := g.activate a1 a2 dye clear (fun c k j => p.color_comm b.lin P k j c)
    pos := l.pos
    past := l.past
    past' := l.plain
    nonneg := fun i => ((b.sign P).M.model i).Y_nonneg
    caliber := b.caliber P
    small := ?_
  }⟩
  intro k j
  exact Meter.small (T:=tide d b.lin) (m.bar ((sea d b.lin).place (sea d b.lin).arch) k.bound j.bound)

/-! Obtaining interoperable rolls. -/

namespace Roll
variable (p : Roll P d X j)

abbrev flag := p.stock.bright.sign P

/-- An interoperable feed. The price tests should survive sampling on trim tests. -/
def Silk : Prop :=
  ∀ {J : Type} (e : J → I) (k : Lin (reach (d ∘ e)) (u ∘ e)),
    ∃ H, Nonempty (Cabin InkCat.rank (p.flag.test e k) H) ∧
      Nonempty (Feed (p.flag.test e k) H ((j.reindex e).resize k) (p.spool.test e k))

variable {p}

lemma Silk.reindex (h : Silk p) (e : J → I) : Silk (p.reindex e) :=
  fun w k => h (e ∘ w) k

lemma silky (a : Workshop C P K)
    {H} (l : Lock K P p.stock.bright.wick H)
    (f : Feed p.flag (H.resize p.stock.bright.lin) j p.spool) : Silk p :=
  fun e k => ⟨_, ((p.stock.bright.comp e).mono k).cabin (l.comp e) a, ⟨f.test e k⟩⟩

end Roll

lemma Bright.supply (a : Workshop C P K)
    {H} (l : Lock K P b.wick H) (le : H.resize b.lin ≤ j) :
    ∃ p : Roll P d X j, p.Silk := by
  obtain ⟨m⟩ := b.cabin l a
  obtain ⟨_,⟨f⟩⟩ := m.feed le
  exact ⟨⟨⟨b,(b.sign P).M.Y.format⟩,_⟩, Roll.silky a l f⟩

include b in
theorem Bright.ready (a : Workshop C P K) :
    ∃ H : Cut (reach d), ∀ {L : Type} (e : L → I) {v}, Lin v (u ∘ e) →
      ∀ j : Cut v, (∀ i, H (e i) ≤ j i) → ∃ p : Roll P (d ∘ e) (X ∘ e) j, p.Silk :=
  let ⟨_,l⟩ := b.lock P (zero_le_one.trans a.pos)
  ⟨_, fun e _ k _ => ((b.comp e).mono k).supply a (l.comp e)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
