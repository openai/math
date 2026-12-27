module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Backend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Emit

/-!
# Reading the payload and finishing

* Expose width sums, via one last (deterministic) log extension.
* Obtain visibility of payload fields at tier cost.
* Emit the plate mixture realizing the weighted sum of final devices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

open Rows RowAPI
variable {p : Params} {S : Shape p.rLo} {P Z : Type} {a : ISA S.Slot Z}
variable {b : Board} {c : ℕ}

namespace Backend
variable {Ω : Type} {m : Log p Ω} {n : Ω → Device S P a} (k : Backend m n)
variable [Fintype P] [Finite Z]

section
variable (e : Ω → p.OutExp)
variable [Fintype m.V] [Fintype S.AR]

/-- Visibility given public device description + width sums. -/
lemma read (sm : Manageable b S)
    (sv : Nat.card m.V ≤ b.W 16430)
    (sz : Nat.card Z ≤ b.H)
    (sp : Nat.card P ≤ b.W 16430)
    (sc : Nat.card p.Port ≤ b.H) :
    Reads (b.tier 100)
      (fun ω => (((e ω).1, gridCode (n ω).g, rows p.Low (n ω).dock), width (n ω)))
      (fun ω => (e ω, k.pay.visible ω)) := by
  let z := Source.of b
    (fun ω => (((e ω).1, gridCode (n ω).g, rows p.Low (n ω).dock), width (n ω)))
  change z.Got 100 _
  have exp : z.Got 0 e := Tests.weaken z.input.fst.fst.reads fun _ h =>
    ⟨fun ω k _ hs => by rcases hs with ⟨_,hs,rfl⟩; exact h ω k _ hs, fun _ => id⟩
  have grid : z.HasGrid 0 (fun ω => (n ω).g) := ⟨sm,z.input.fst.snd.fst⟩
  have dock := z.input.fst.snd.snd
  obtain ⟨_,_,_,_⟩ := sm
  have ht (d : Channels S Z) :
      z.Reg 64 (fun ω r => (k.target (n ω) r d).1) ∧
      z.Reg 64 (fun ω r => (k.target (n ω) r d).2) := by
    rcases d with _|(s|v)
    · exact ⟨(z.static _).up,(z.static _).up⟩
    · have ha := z.address p.Low (fun r : S.CR => Rows.pair r 0)
      have he := (grid.inc (z.static (fun _ => s)) ha).snd
      exact ⟨(he.rows.map (fun t => some (Sum.inl (Sum.inr t)))).up, he.lanes.up⟩
    · have inj := fun ω => (n ω).dock_inj
      have sh := fun ω => (n ω).dock_shift
      have hr := (dock.backRow inj sh).reindex (Prod.mk v)
      have hl := (dock.backDispl inj sh).reindex (Prod.mk v)
      exact ⟨(hr.map (Option.map Sum.inr)).up,hl.up⟩
  have href : z.Got 67 (fun ω r i => Payload.rank (k.pay.ref ω r i)) :=
    Source.Got.inner (t := 66) fun i =>
      (ht (k.channel i)).1.number Payload.rank fun _ => (Fin.isLt _).le.trans (by board_size)
  have hshift : z.Got 67 (fun ω r i => Payload.rank (k.pay.shift ω r i)) :=
    Source.Got.inner (t := 66) fun i =>
      (ht (k.channel i)).2.number Payload.rank fun _ => (Fin.isLt _).le.trans (by board_size)
  exact (exp.pair (z.input.snd.pair (href.pair hshift))).up

end

variable (b c m n)

/-- Overall bounds for closing a device family. Counts include
a final deterministic log extension exposing width sums. -/
structure Closing : Prop where
  tasks : (Nat.card m.V + 2 * Nat.card S.CR) * p.q * hpow p.n (15/100) ≤ p.T * p.P
  traffic (ω) :
    2^(p.s+5) *
      ((Nat.card m.V + 2 * Nat.card S.CR) * (p.portCount * (p.q * memBits p)) +
        2 * (n ω).volume) ≤ p.T * p.P
  tags : Nat.card m.H + 1 < 2^p.headerBits
  channels : 2 * S.d + Nat.card Z + 1 ≤ p.portCount
  mem : memBits p ≤ p.wordMax
  width (ω e) : (n ω).w e ≤ p.wordMax
  wordStat : p.wordMax ≤ p.statMax
  room : PlateRoom p b
  size : Manageable b S
  logs : Nat.card m.V ≤ b.W 16420
  pins : Nat.card P ≤ b.W 16420
  budget : 4 * (c + b.tier 110) ≤ p.compressCost


variable {b c m n} {j : Ω → p.InExp}
variable (q : Closing b c m n) (cached : m.Cached (fun ω => (n ω).key))

omit [Fintype P] [Finite Z] in
include q cached in
lemma Closing.summarize {α : Type} [View α] {x : Ω → α}
    (h : m.Cert b c j x) :
    ∃ m', m.Added id m' Unit S.CR ∧
      m'.Cert b (c+b.tier 6) j (fun ω => (x ω,Backend.width (n ω))) := by
  obtain ⟨ptr,sh,hk⟩ := cached
  let s : m.Scan S.Cell Unit Unit :=
    ⟨fun _ _ => (), fun _ _ => ptr, fun _ _ _ => rfl, fun _ _ => sh⟩
  let stat (ω : Ω) (v : S.Cell) (j : Fin S.d) := (n ω).w (j,v)
  have sz := q.size
  have log := q.logs
  have port := q.room.port
  have ch := q.channels
  obtain ⟨_,_,_,_⟩ := sz
  have feas : Log.Feasible s (Source.of b x) 0 := by
    refine ⟨⟨?_,?_⟩,by board_size,by board_size,by board_size,by board_size,
      by board_size,?_⟩
    · exact (Source.of b x).static (fun _ => ())
    · exact fun _ => (Source.of b x).address p.Low (fun r => ptr (pair r 0))
    · simp
      have := S.dpos
      omega
  obtain ⟨m',added,cert⟩ := h.append_stats feas stat (by
    intro ω ω' v v' _ _ read
    funext i
    exact ((n ω).width v (false,i)).symm.trans
      ((congrArg (fun k => a.width k (false,i)) (hk ω ω' v v' (read ()))).trans
       ((n ω').width v' (false,i)))) (fun _ _ _ => (q.width ..).trans q.wordStat)
      (by rw [Nat.card_fin]; omega)
  exact ⟨m',added,cert.map (Wired.id.fst.pair
    (Wired.pi fun i : S.AR => (Wired.id.snd.app i.2).app i.1))⟩

omit [Fintype P] [Finite Z] in
include q in
lemma Closing.limits {m' : Log p Ω} (h : m.Added id m' Unit S.CR) :
    Limits m' n := by
  have r : Nat.card (m'.V ⊕ S.CR) = Nat.card m.V + 2 * Nat.card S.CR := by
    rw [Nat.card_sum,h.rows,two_mul,Nat.add_assoc]
  exact {
    tasks := by unfold Payload.SmallTasks; rw [r]; exact q.tasks
    tags := by rw [h.tags]; simpa using q.tags
    cap := q.mem
    width := q.width
    cost := fun ω => by unfold Payload.logCost; rw [r]; exact q.traffic _
  }

include q cached in
theorem Closing.finish [Fintype Ω] {e : Ω → p.OutExp}
    (h : m.Cert b c j
      (fun ω => ((e ω).1, gridCode (n ω).g, rows p.Low (n ω).dock))) :
    AsMixture
      (fun i y => ∑ ω, if j ω = i then 2^(e ω).1 * (n ω).eval (words p y) else 0) := by
  have cache := cached
  obtain ⟨m',added,cert⟩ := q.summarize cached h
  have ch := q.channels
  obtain ⟨be⟩ := Backend.get (n := n) (added.keeps cache) (by
    rw [card_option,Nat.card_sum,Nat.card_prod,Nat.card_fin,
      show Nat.card Bool = 2 by simp]; exact ch)
  let := Fintype.ofFinite S.CR
  let := Fintype.ofFinite S.AR
  let := Fintype.ofFinite m'.V
  have ps := q.room.port
  have port : p.portCount ≤ b.H := by simpa [Params.Port] using ps
  obtain ⟨_,_,_,_⟩ := q.size
  have pins := q.pins
  have lv : Nat.card m'.V ≤ b.W 16430 := by rw [added.rows]; have := q.logs; board_size
  have pub := cert.then_read (be.read e q.size lv (by omega) (by board_size) ps)
  have ok : be.pay.Ready b (c + b.tier 6 + b.tier 100) := by
    refine ⟨be.valid (q.limits added), q.room,
      ⟨by board_size, by board_size, by board_size⟩, ?_, be.var_count⟩
    refine le_trans (Nat.mul_le_mul_left _ ?_) q.budget
    rw [Nat.add_assoc c,Nat.add_assoc c]
    exact Nat.add_le_add_left (((Nat.add_le_add_right (b.tier_add _ _) _).trans
      (b.tier_add _ _)).trans (b.tier_mono (by decide))) _
  simpa only [show ∀ ω y, be.pay.eval ω y = _ from
    fun ω y => be.eval ω y (q.width ω)] using ok.emit pub

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Backend
