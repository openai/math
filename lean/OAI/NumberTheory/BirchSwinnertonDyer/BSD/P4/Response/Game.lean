module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Wrap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Schedule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Dispatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Lane.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High

/-!
# The dual seed game

A game uses a fixed geometric schedule on a bumped plot.
We play at two widths, with the higher chosen so the x readings
are epimorphic. Here we verify the return and landing geometries
simultaneously at both tests. This includes transit for all
x readings up to the indicated bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Response
open P2 Log SharedCat Short Net

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} {α : Type} {b : Budget α}

structure Game (R : Realization) (b : Budget α) extends Run b.bump.u where
  lightPlot : b.Light
  lin : Lin (rate₀ b) c
  rate : 2 ≤ p

namespace Game
variable (g : Game R b)

lemma small (a) : Small (rate₀ b) (g.c.times a) :=
  (ExpLin.const _ a).mul g.lin.exp

lemma one_le : 1 ≤ g.r :=
  le_trans (le_trans (by norm_num) g.rate) g.price

abbrev budget : Span b.bump.u :=
  g.c.span (g.e.m/6) (div_nonneg g.e.m_pos.le (by norm_num))

lemma divide :
    ∃ n : Shares b.bump.u, n.Multiplies R.b ∧ n.w ≤ g.budget.val :=
  shares R.b_pos (g.c.times_unit (div_pos g.e.m_pos (by norm_num)))

def gift : Shares b.bump.u := g.divide.choose

lemma pay : g.gift.Multiplies R.b :=
  g.divide.choose_spec.1

def coin : Span b.bump.u := ⟨g.gift.w, fun _ => (g.gift.unit.pos _).le⟩

lemma small_coin : g.coin ≤ g.budget := g.divide.choose_spec.2

lemma coin_le : g.coin ≤ g.H :=
  g.small_coin.trans (g.c.span_le (by linarith [g.e.m_pos]))

def finalMark := g.coin + g.H

lemma moderate : g.finalMark ≤ g.H + g.H := add_le_add g.coin_le le_rfl

def J : ViewSet b := Set.Iic g.long'

def X : Focus (tests g.J) := focus _

lemma tidy : g.X.Tidy :=
  byView fun v => (g.small (3*g.r)).le v.val.property v.property

lemma snag : g.X.Snag (Plus.ends ()) g.S g.P :=
  ⟨byView fun v => Panel.safe_rule (g.guardS v.property),
    byView fun v => Panel.guard_rule (g.guardS v.property)⟩

lemma clear : Clear (pair b) g.Q g.finalMark g.fee :=
  ⟨both (g.guardQ g.moderate) (g.guardQ g.moderate)⟩

def lo : OTb b.bump Unit := iheft () g.height

def hi : OTb b.bump Unit := g.lo + (peg () g.long').val

lemma raise : Raise () g.long' g.lo g.hi := ⟨rfl⟩

lemma lo_width : g.lo.width () = g.height := by simp [lo,iheft_eq]

lemma hi_width : g.hi.width () = g.height + g.long'.val := by simp [hi,lo_width,width_peg]

def start : (pair b).Weft Unit := weft g.raise.le

def stop : (pair b).Weft Unit := g.start.up (iarch () g.fee).val

lemma move : UpBy g.start g.stop (iarch () g.fee) := fun _ => rfl

lemma shift : Shift () g.fee (g.start low) (g.stop low) := ⟨rfl⟩
lemma shift_hi : Shift () g.fee (g.start high) (g.stop high) := ⟨rfl⟩

lemma raise_stop : Raise () g.long' (g.stop low) (g.stop high) :=
  ⟨add_right_comm g.lo _ _⟩

def spare : OTb b.bump Unit := iheft () g.v₀

def spare' : OTb b.bump Unit := g.spare + (iarch () g.H).val

lemma shift_spare : Shift () g.H g.spare g.spare' := ⟨rfl⟩

lemma raise_edge : Raise x g.long' (g.T₀ g.lo) (g.T₀ g.hi) := by
  refine ⟨?_⟩
  simp [Run.T₀,hi,hang.add_old,peg,unaryCut,x]

def Z : (pair b).Weft Ax := weft g.raise_edge.le

def depart := g.Z.up g.Q.val

def expanded := g.depart.up (iarch y g.H).val

def residualWeft := (g.depart.up (iarch y g.P).val).down g.S.val

def finish := (g.Z.up (iarch x g.fee).val).up (iarch y g.H).val

lemma lane : Lane (Plus.ends ()) g.S g.H g.P g.P' g.depart g.expanded g.residualWeft g.X :=
  ⟨g.Ps.symm,g.small _,g.tidy,(fun _ => rfl),(fun _ => rfl),g.snag⟩

lemma land : Landing g.lane g.Q g.finalMark g.fee g.Z g.finish :=
  ⟨g.clear,(fun _ => rfl),g.moderate.trans g.H_add,(fun _ => rfl)⟩

lemma start_rect : Rectangle g.spare g.start g.Z :=
  let h d : g.T₀ d = knot g.spare d := by simp [Run.T₀,spare,iheft_eq]
  both (h g.lo) (h g.hi)

lemma stop_rect : Rectangle g.spare' g.stop g.finish := by
  have h d : g.T₀ d + (iarch x g.fee).val + (iarch y g.H).val =
      knot g.spare' (d + (iarch () g.fee).val) := by
    simp [Run.T₀,hang,knot,spare',spare,iheft_eq,iarch_eq,x,y]
    abel
  exact both (h g.lo) (h g.hi)

abbrev charge : Cost b Unit := fun _ => g.toll

lemma lo_temper : Temper (rate₀ b) g.lo.width :=
  fun | () => by rw [g.lo_width]; exact g.small _

lemma hi_temper : Temper (rate₀ b) g.hi.width :=
  fun | () => by rw [g.hi_width]; exact (g.small _).add (g.small _)

lemma runway (E : Edge b.bump.u) (hε : E.ε ≤ g.c.unit) :
    Runway () g.X g.charge g.toll g.residualWeft E g.retHeight :=
  { gap := (E.w_small.trans hε).trans (fun _ => by
      rw [← one_mul (g.c.unit _)]
      exact g.c.times.monotone' (by linarith [g.v_price,g.rate]) _)
    small := g.small _
    transit := both (g.transit g.lin g.lo_temper g.lo_width.ge E hε)
      (g.transit g.lin g.hi_temper ((le_add_of_nonneg_right g.long'.property).trans g.hi_width.ge) E hε)
    marked := byView fun v => g.transit_X g.lin g.hi_temper g.hi_width.ge E hε v.property }

lemma room_q (m) : Short.Room (rate₀ b) Set.univ g.Q.val m := by
  let c : Scale (rate₀ b) := ⟨g.c, g.lin⟩
  have h := (Room.auto (Twist.pair x y (c.seam g.q)) 0).reindex id b.linLe_bump.lin
  rw [Twist.reindex_pair] at h
  exact h.mono (fun _ hi => (hi trivial).elim)

lemma room_out {d : OTb b.bump Unit}
    (hd : Temper (rate₀ b) d.width) (m) :
    Short.Room (rate₀ b) (Plus.ends ()).set (g.T d + (iarch y g.H).val) m := by
  have hs : d.seam = 0 := by ext; simp
  rw [Run.T, add_comm _ g.Q.val, Run.T₀, iarch_eq, val_archMark]
  exact (((g.room_q m).add (by simp [hang,hs])
    (by rw [hang.width]; exact hd.append (g.small _))
    (fun _ hi => (hi trivial).elim)).add
    (by simp)
    (temper_heft (g.small _) y)
    (fun _ hi => (hi trivial).elim)).enlarge keys

lemma output : ∀ i,
    Short.Room i.v (Plus.ends ()).set (g.expanded i) (i.profile (Short.append g.charge g.toll)) :=
  both (g.room_out g.lo_temper _) (g.room_out g.hi_temper _)


/-!
## Paying and playing
-/

abbrev active : (pair b).Ferry := .quiet _ g.c.fixed_dual

abbrev spareWord : (pair b).Ferry := .quiet _ g.c.fixed_positive

abbrev joint := g.spareWord.withNew g.active.fabric

private lemma safe_height (w : Wrd Unit) :
    safe w () ≤ w.margin (fun a => a.height) () := by
  refine w.margin_mono _ fun a _ _ => ?_
  unfold Letter.poleHeight Letter.height
  exact_mod_cast a.prim.hi_le_height

lemma active_rate : g.active.Rate g.toll := by
  refine ⟨.ins _ _ g.lin,fun i => ?_,g.small _⟩
  change safe (Wrd.ins _ _ _) () ≤ _
  refine (safe_height _).trans ?_
  simpa [Run.toll] using (g.c.times.monotone' (show 1 ≤ g.p by linarith [g.rate]) i)

lemma spare_rate : g.spareWord.Rate g.toll := by
  refine ⟨Double.ctrl_Y _ g.lin,fun i => ?_,g.small _⟩
  change safe (Double.Y _ _) () ≤ _
  refine (safe_height _).trans ?_
  rw [Double.margin_Y]
  simpa [Run.toll] using g.c.times.monotone' g.rate i

lemma send : CanSend b.bump.u (fun _ => false) g.spareWord.word :=
  (CanSend.ins Double.plus (Double.lin_cb g.c.lin)).mul
    (CanSend.ins Double.plus (Double.lin_cd g.c.lin))

lemma unique_pos (i) : Nonempty (Unique (g.spareWord.word i).ι) :=
  ⟨Unique.mk' (Unit × Unit)⟩

lemma still_active : Still g.active.fabric :=
  Ferry.quiet_isQuiet _ _ hop

lemma quiet_spare : g.spareWord.fabric.Quiet :=
  Ferry.quiet_isQuiet _ _

lemma still_joint : Still g.joint :=
  ((show Still _ from g.quiet_spare hop).reaxis _).times (g.still_active.reaxis _)

variable [R.World] {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n)
    {B A Y W : Walls α Unit} {D : Walls α Ax}
    (cb : Cabin M B Y A D)

include cb

lemma front :
    Channel C B g.active.fabric [] () :=
  ⟨unaryInstrument (g.active.boot C cb.allowsB), g.still_active⟩

lemma arch :
    Channel C D g.joint [g.S] x :=
  ⟨g.e.edge C g.c cb.allowsD,g.still_joint⟩

def stage : Tier (pair b) (.ordinary R) B D := cb.next g.gift.fits root

lemma level : Flat (g.stage cb) :=
  flat cb.upstairs g.gift.fits

lemma copies : ExpLin b.bump.u (fun i => ((g.stage cb).n i : ℝ)) :=
  g.gift.small.congr fun _ => congrArg (Nat.cast (R:=ℝ)) (one_mul _).symm

variable (space : Space M D W)
    (seedZ : SpareSeed (.ordinary R) C W g.spareWord g.retHeight g.P g.P')
include space seedZ

lemma opens :
    g.lane.Opens (g.arch C cb).ready (g.stage cb) keys := by
  obtain ⟨_,⟨E,rfl,deal,near,_⟩,hε⟩ :=
    ((g.send.deal R (g.copies cb) (g.retHeight + 2*g.P.val + 1)).and
      (tiny.le (UnitScale.exp g.c.lin))).exists
  exact g.lane.extension (g.arch C cb).ready
    ⟨_,(g.front C cb).ready⟩ (fun _ _ => rfl) _
    (g.active_rate.paid M) g.spare_rate g.output space deal near (g.runway E hε) seedZ

variable (seedY : Nonempty (Germ.Cert (g.spareWord.boot C cb.allowsY)
    g.spareWord.baton g.spare g.coin g.P g.P))
include seedY

lemma detour :
    Detour ((g.front C cb).lens root g.J g.start)
      ((g.arch C cb).lens (g.stage cb) g.J g.Z)
      ((g.front C cb).lens root g.J g.stop)
      (root.hop g.active.fabric g.move.ride) := by
  have price : Pass (f:=g.spareWord) (g.spareWord.boot C cb.allowsY)
      g.gift.n g.spare g.spare' g.coin g.H g.P g.finalMark :=
    ⟨g.lightPlot,g.shift_spare,rfl,g.unique_pos,g.quiet_spare,g.pay,seedY⟩
  have h := passage (g.active.ready C cb.allowsA) (g.arch C cb).ready cb
    (Splice.outer _ _ _ _) g.gift.fits root g.move.le price
    g.start_rect g.stop_rect g.land (g.opens C cb space seedZ)
  exact Detour.revise h
    ((g.front C cb).port root (solo g.X) _)
    ((g.arch C cb).port (g.stage cb) (g.lane.enter keys) _)
    ((g.front C cb).port root (solo g.X) _)

lemma win
    (epi : Epi (Germ.read R B g.c.dual g.hi g.mid))
    (seed : ((g.e.edge C g.c cb.allowsD).glass (g.c.initial g.r g.e.v₀)).Seed
      g.short'_mid g.long') (q : Germ.Boot C b.bump B g.c.dual) :
    (((unaryInstrument q).glass g.lo).map hazy).Seed g.short_mid g.long :=
  (g.front C cb).seed (d:=g.start) (d':=g.stop) (u:=g.Z) (S:=g.J)
    (g.arch C cb) g.raise g.raise_edge g.raise_stop
    _ g.move.le (g.level cb) g.shift g.shift_hi
    g.short_fee g.long_fee g.short_mid g.short'_mid
    (g.short'_mid.trans g.mid_long') g.mid_long' (le_refl g.long')
    epi seed (g.detour C cb space seedZ seedY)

end Game
end BSD.P4.Response

end OAI.NumberTheory.BirchSwinnertonDyer
