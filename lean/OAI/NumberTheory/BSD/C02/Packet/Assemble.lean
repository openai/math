module

public import OAI.NumberTheory.BSD.C02.Packet.API
public import OAI.NumberTheory.BSD.C02.Courier.Supply

import OAI.NumberTheory.BSD.C02.Packet.Terminal
import OAI.NumberTheory.BSD.C02.Packet.ScoreArena
import OAI.NumberTheory.BSD.C02.Packet.Desk.Plant
import OAI.NumberTheory.BSD.C02.Packet.Primer
import OAI.NumberTheory.BSD.C02.Packet.Export

/-!
# Assembly of packet supply

Pick fixed prices and get low (physical) arenas compatible with them.
Lift these arenas to the score language with its expansion to physical
plans. Thus obtain a desk setup. Desk worlds are limits of physical
arena readings; thus cart absorption at desks is eventually available.

Use starting and splitting in this setup, and issue physical packets. By
the funding argument these are usable together, with terminal expenses
even for observations with extra private symbols; and cart absorption
gives the physical meaning of wafer tags.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Packet

open RankCircuits hiding Config
open Spectrum hiding Arena Arenas
open DeskTheory Filter Topology Mill Mill.BuildDesk

variable {K : NF} {C : LowCost K} {k : Kit (liftCost C)} {α : Type}
variable {v : K.Pl}

/-! ## Station word norms -/

def Reads [Timbre] (A : Arena C v.2) :=
  ∀ {Ω α : Type} [Finite Ω] [Nonempty Ω] [Finite α] (x : Plan K Ω) (f : Ω → α),
    x.Valid → x.Holds 0 f →
    ∃ h : (enc v.2 x).Retains 0 (Bell.pullAlg _ f), ∀ w,
      ((enc v.2 x).world 0 _ h).N w = A.N x 0 0 (w.map f)

/-- Low meter on physical plans with exposure of visible symbol at zero. -/
def traceSlip (A : Arena C v.2) (a : Slip K) (t : Tick)
    (w : Word scene (Cp v.1) a.X) : ℝ :=
  A.N (a.cfg t) 0 0 (w.map (a.port t))

lemma Reads.freedom [Timbre] [RunFacts] {A : Arena C v.2} (r : Reads A)
    {a : Slip K} {w : World scene v.1 a.X}
    (h : Tendsto (traceSlip A a) endF (𝓝 w.N))
    {D : Cart v.1 a.X} (g : D.Persists 0 w) :
    cartFree a v D := by
  intro ε hε
  filter_upwards [h.eventually (g ε hε)] with t mark
  obtain ⟨hold,eq⟩ := r (a.cfg t) (a.port t) (a.valid t) (a.holds t)
  rw [Cart.run_pull]
  exact mark _ _ hold (funext eq)

lemma traceIssue (A : Arena C v.2) (d : Station (liftCost C) α) (t : Tick) :
    (d.reel.bare t).signal (liftArena A) 0 d.reel.port =
      traceSlip A (issue d) t := by
  funext w
  change (liftArena A).N (d.reel.shot t).cfg 0 0 (w.map d.reel.port) = _
  rw [liftArena_N, Word.map_map]
  rfl

def Broadcast [Timbre] (k : Kit (liftCost C)) :=
  ∀ {α : Type} [Finite α] (d : Desk k.setup α)
    (v : K.Pl) (D : Cart v.1 α),
    D.Persists 0 (d.world v) → cartFree (issue (Kit.st d)) v D

lemma kit [Timbre] [RunFacts] [WAPI]
    (a : ∀ v : K.Pl, Arena C v.2)
    (r : ∀ v, Reads (a v)) :
    ∃ k : Kit (liftCost C), Laws k.setup ∧ Broadcast k := by
  let b v := liftArena (a v)
  let k : Kit (liftCost C) :=
    { lab := fun
        | none => simpleLab (liftCost C) .cold
        | some v => hotLab (b v)
      world := fun d v => d.ready.world (b v) }
  let E : Estate k :=
    ⟨b, fun _ => rfl, fun d v => (Kit.st d).ready.watches (b v)⟩
  refine ⟨k, @Laws.mk _ _ _ _ _ E.probing E.grading E.angular E.sensors, ?_⟩
  intro α _ d v D g
  refine Reads.freedom (r v) (a := issue (Kit.st d)) (w := d.world v) ?_ g
  exact ((E.see d v).lim.comp tendsto_clock).congr'
    (Eventually.of_forall (traceIssue (a v) (Kit.st d)))

/-! ## Issuing physical packets -/

variable {r : Request K} {L : Slot}

def sendBatch (w : Wafer k.setup r L) : Batch L r where
  toSlip := issue (Kit.st w.desk)
  y := w.lane
  inj := w.inj
  mem i x := r.mem_brick.mp (w.mem x i)

lemma sendRate (w : Wafer k.setup r L) : w.rate = (sendBatch w).rate :=
  congrArg (· / _) (Kit.H_eq w.desk id)

lemma sendWeight (w : Wafer k.setup r L) : w.weight = (sendBatch w).weight :=
  congrArg (· / _) (Kit.ht_eq w.desk)

lemma sendTag [Timbre] [SenseFacts] [Laws k.setup] (b : Broadcast k)
    {j : Job K} {i : j.I} {w : Wafer k.setup j.req L} (h : Hued j i w) :
    (sendBatch w).Tagged cartFree (j.sector i) := by
  have := w.desk.finite
  exact {
    digit := fun l v f n {u} hu hs => b w.desk v _ ((h l).digits v f n hu hs)
    branch := fun l v {u} hu hs => b w.desk v _ ((h l).branches v hu hs)
  }

lemma library [Timbre] [SenseFacts] [WAPI] [Laws k.setup]
    (b : Broadcast k) (ex : C.Exact)
    {c : Constants} (start : Starting k.setup c) :
    Nonempty (Library c C.coldQuote C.finQuote cartFree) := by
  refine ⟨⟨Funded C, fun h => funded_stack h, fun h => h.certificate ex, ?_⟩⟩
  intro I _ j
  obtain ⟨L,prod⟩ := all_wafers start j
  refine ⟨L, ?_⟩
  intro i
  obtain ⟨w,t,e,h⟩ := prod i
  exact ⟨fun u => sendBatch (w u), {
    tagged := fun u => sendTag b (t u)
    cap := fun _ => issue_funded _
    yield := e.trans_eq (Finset.sum_congr rfl fun u _ => sendRate (w u))
    weight := (Finset.sum_congr rfl fun u _ => (sendWeight (w u)).symm).trans_le h.le
  }⟩

/-! ## Supply -/

lemma reading [Timbre] [ArenaSupply] (R : Rot.PF K) (hf : C.finQuote = R.finQuote)
    (v : K.Pl) :
    ∃ a : Arena C v.2, Reads a := by
  refine ArenaSupply.get C v.2 (R.market v (R.whole v)) ?_
  exact fun x _ => congrArg (fun f : K.Pl → Quote K => (f v).cost x) hf

public theorem supply [Timbre] [RunFacts] [SenseFacts] [ArenaSupply] [Chime.Result] :
    Supply := by
  obtain ⟨w,c,start⟩ := primer
  constructor
  refine ⟨c, ?_⟩
  intro K R
  obtain ⟨C,ex,cold,fin⟩ := Chime.Result.exists_costs R
  rw [← cold, ← fin]
  choose a r using reading R fin
  obtain ⟨k,l,b⟩ := kit a r
  exact library b ex (start K k.setup l)

end OAI.NumberTheory.BSD.C02.Packet
