module
public import OAI.NumberTheory.EllipticRank.Gate.Wave.Square
public import OAI.NumberTheory.EllipticRank.Gate.Wave.Cross
public import OAI.NumberTheory.EllipticRank.Gate.Song.Gear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

namespace Frame
variable {t : Theater} {r : Shard} {F : t.Frame r}
open Housing Track
abbrev Line (F : t.Frame r) := F.Track (t.S r)

/-- Live gate microphone, shared across calls. -/
structure Band (F : t.Frame r) where
  mic : t.Mic r
  live : F.τ.Live F.deck mic.sym

namespace Band
variable (o : F.Band) {a b c d : t.stock.Table}

/-- Wave on tracks. -/
def play (a : t.stock.Table) (x : F.Line) : F.Line :=
  ⟨_,x.tune.wave (a := a) _,wave_live o.mic x.tune x.live o.live⟩

lemma sub (x y : F.Line) :
    Agree (o.play a (x-y)).sig (o.play a x - o.play a y).sig :=
  wave_sub o.mic (a := a) x.tune y.tune

lemma listen (ha : Gate t.stock a) (x : F.Line) :
    (o.play a x).Listen (t.s^5) x := by
  have h := (wave_fee o.mic x.tune ha 1 0 F.τ).trans
    ((May.le Test.snd_le).add ((o.live.at_depth 0).up Test.fst_le))
  simp at h
  exact h.mono (t.leak_small)

lemma listen_sub (ha : Gate t.stock a) (x y : F.Line) :
    (o.play a x-o.play a y).Listen (t.s^5) (x-y) :=
  (o.listen ha _).change (o.sub x y)

lemma loss (ha : Gate t.stock a) : Loss (o.play a) (t.s^5) :=
  fun x y => (o.listen_sub ha x y).entropy

lemma set_budget (t : Theater) (r : Shard) :
    3*(t.s^3 * (t.S r).vol) + (t.s^5+t.s^5) + (t.s^5+t.s^5) ≤ t.s^2 := by
  gpay t [t.S_rate r,(t.S r).vol_nonneg]

lemma square (ha : Gate t.stock a) (hb : Gate t.stock b)
    (hc : Gate t.stock c) (hd : Gate t.stock d)
    (sq : Square t.toEnv t.stock a b c d) (x : F.Line) :
    (o.play a (o.play b x)-o.play c (o.play d x)).H ≤ t.s^2 :=
  (crop_cross ((o.loss ha).comp (o.loss hb)) ((o.loss hc).comp (o.loss hd))
    (fun _ h i => diamond o.mic sq h i.1 i.2.1 i.2.2) x).trans (set_budget ..)

lemma cross (g : F.Gear) (ha : Gate t.stock a) (x : F.Line) :
    (o.play a (g.go x)-g.go (o.play a x)).H ≤ t.s^2 := by
  have p : Loss (a := t.S r) g.go (t.s^5) := fun x y =>
    (g.go_dist x y).trans (add_le_add le_rfl (by gpay t [t.S_rate r]))
  exact (crop_cross ((o.loss ha).comp p) (p.comp (o.loss ha))
    (fun _ h i => pass_wave o.mic g.motor ha h i.1 i.2.1 i.2.2) x).trans (set_budget ..)

def graph (a : t.stock.Table) (x : F.Line) := x.pair (o.play a x)

lemma graph_cap (ha : Gate t.stock a) (x : F.Line) :
    (o.graph a x).H ≤ x.H + t.s^5 := by
  simpa [graph] using (Listen.self.pair (o.listen ha x)).entropy

/-- Graph absorption. By crossing, this difference is close to the
graph of the same gate on its first component. -/
lemma absorb (g : F.Gear) (ha : Gate t.stock a) (x y : F.Line) :
    (o.graph a x - g.go (o.graph a y)).H ≤ (t.S r).vol + t.I.dust := by
  let e := o.play a (g.go y) - g.go (o.play a y)
  let w := o.play a x - o.play a (g.go y)
  rw [graph,graph,g.go_pair]
  change ((x - g.go y).pair (o.play a x - g.go (o.play a y))).H ≤ _
  rw [show o.play a x - g.go (o.play a y) = w + e from (sub_add_sub_cancel ..).symm]
  have bound : ((x-g.go y).pair w).H ≤ (x-g.go y).H + (0+t.s^5) :=
    (Listen.self.pair (o.listen_sub ha x (g.go y))).entropy
  have read : ((x-g.go y).pair (w+e)).H ≤ ((x-g.go y).pair w).H + e.H :=
    pair_bound (fun _ _ => congrArg₂
      (fun (p : ((t.S r).prod (t.S r)).Label) (q : (t.S r).Label) i =>
        ((p i).1, (p i).2+q i)))
  have c : e.H ≤ t.s^2 := o.cross g ha y
  have small : t.s^5 + t.s^2 ≤ t.I.dust := by gpay t
  exact read.trans <| (add_le_add (bound.trans (add_le_add (cap _) le_rfl)) c).trans <| by
    rw [zero_add,add_assoc]
    exact add_le_add le_rfl small
