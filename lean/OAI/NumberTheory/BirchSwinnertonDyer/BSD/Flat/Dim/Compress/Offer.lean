module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Plan

/-!
# Offer stage

Run one trial per occurrence. Read widths via near old keys.
Save the piece and collect statistics; recover the cheaper placement,
the power so far and the keep-test.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical
open Rows RowAPI

variable {p : Params} {m : Motif} {S : Shape p.rLo} {f : Frame m S} {P Z : Type}
variable {a : ISA S.Slot Z} {k : Book m}
variable {b : Board} {Ω : Type}

def Bid.info (v : Bid f P a k) (t : ℤ) :=
  (v.n.brief t, rows p.Low v.l.which, routingCode v.r)


/-! ## Choosing routing -/
namespace Source
variable {s : Source b Ω} {pick : Ω → Bool}
variable (hp : s.Got 5 pick)
include hp

lemma Got.chooseGrid (sz : Manageable b S) {g : Bool → Ω → Grid S}
    (hg : ∀ i, s.Got 0 (fun ω => gridCode (g i ω))) :
    s.Got 9 (fun ω => gridCode (g (pick ω) ω)) := by
  have a i : s.HasGrid 0 (g i) := ⟨sz,hg i⟩
  obtain ⟨_,_,_,_⟩ := sz
  exact (hp.chooseReg (fun i => (a i).bases)).got.zip
    (hp.chooseReg (fun i => (a i).offsets)).got

lemma Got.chooseRouting (d : Desk b f) {r : Bool → Ω → Routing f}
    (hr : ∀ i, s.Got 0 (fun ω => routingCode (r i ω))) :
    s.Got 20 (fun ω => routingCode (r (pick ω) ω)) := by
  have grid := hp.chooseGrid d.dst (fun i => (hr i).fst)
  rcases d with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩
  have mv := hp.chooseRows (fun i => (hr i).snd.fst)
  have loc := hp.chooseRows (fun i => (hr i).snd.snd.fst)
  have byp := hp.chooseRows (fun i => (hr i).snd.snd.snd.fst)
  have bank := hp.chooseRows (fun i => (hr i).snd.snd.snd.snd)
  exact (grid.pair (mv.pair (loc.pair (byp.pair bank)))).up
end Source


/-! ## Occurrence trial -/

namespace Job
variable (v : Job f P a)

def badge (o : f.Occ) : m.Badge S := fun d => Grid.slot (v.l.which (d,o))
def near (o : f.Occ) (d : m.D) := v.n.g.place (v.l.which (d,o))

lemma badge_shift (o : f.Occ) (u : p.Low) :
    v.badge (shift o u) = v.badge o := by
  funext d
  exact (congrArg Grid.slot (v.l.which_shift (d,o) u)).trans rfl

lemma near_shift (d : m.D) : ShiftEq p.Low (fun o => v.near o d) :=
  (v.n.g.shift_place.comp v.l.which_shift).comp (f:=Prod.mk d) (fun _ _ => rfl)

lemma from_near (o : f.Occ) (d : m.D) :
    a.width (v.n.key (v.near o d)) (v.badge o d) = v.dem o d :=
  v.n.width_place _
end Job


namespace Plan
variable {c C K K' : ℕ} {r : Plan Ω f P a k} (q : r.Ready b C K K')
variable {l : Log p Ω} (ptr : S.Cell → l.V × p.Low) (sh : ShiftEq p.Low ptr)

def scan (r : Plan Ω f P a k) : l.Scan f.Occ (m.Badge S) m.D where
  tag ω := (r.job ω).badge
  addr ω d o := ptr ((r.job ω).near o d)
  tag_shift _ := Job.badge_shift _
  addr_shift _ _ := sh.comp (Job.near_shift _ _)

lemma piece_find {x y} (h : x = y) (u : (k.page x).Choice) :
    ∃ v, (⟨x,u⟩ : k.Piece) = ⟨y,v⟩ := by subst y; exact ⟨_,rfl⟩

lemma scan_local (mem : ∀ ω ω' x x', l.mem ω (ptr x) = l.mem ω' (ptr x') →
    (r.n ω).key x = (r.n ω').key x') : (r.scan ptr sh).Local r.offer := by
  intro ω ω' o o' _ tag gets u
  have same : (r.job ω).dem o = (r.job ω').dem o' := funext fun d =>
    (Job.from_near _ _ d).symm.trans ((congrArg₂ a.width (mem _ _ _ _ (gets d))
      (congrFun tag d)).trans (Job.from_near ..))
  obtain ⟨v,h⟩ := piece_find same u
  exact ⟨v,h,congrArg (Book.Piece.stats · f) h⟩

lemma offer_inj (ω o) : Function.Injective (r.offer.val ω o) := by
  intro x y h; cases h; rfl

include q in
lemma Ready.feasible (sv : Nat.card l.V ≤ b.L) :
    Log.Feasible (r.scan ptr sh) (Source.of b r.startInfo) 64 := by
  let s := Source.of b r.startInfo
  have grid : s.HasGrid 0 (fun ω => (r.job ω).n.g) :=
    ⟨q.permit.desk.src,s.input.fst.snd.fst⟩
  obtain ⟨⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_⟩ := q.permit
  have inc (d : m.D) := s.input.snd.fst.reps.reindex (Prod.mk d)
  refine ⟨⟨?_,?_⟩,by board_size, by board_size, sv, by board_size, by board_size,q.permit.offer⟩
  · apply Source.Reg.bundle (t := 61)
    intro d
    exact ((inc d).fst.pair (inc d).snd.fst).up
  · exact fun d => ((grid.place (inc d)).map ptr sh).up

def replies (r : Plan Ω f P a k) (v : r.Offer) :=
  (r.startInfo v.1, r.offer.totals p v)

include q in
lemma Ready.offers {j : Ω → p.InExp}
    (sv : Nat.card l.V ≤ b.L)
    (h : l.Cert b c j r.startInfo) (cache : l.Cached (fun ω => (r.n ω).key)) :
    ∃ l', l.Added (fun v : r.Offer => v.1) l' (m.Badge S) f.O ∧
      l'.Cached (fun v => (r.bid v).piece) ∧
      l'.Cert b (c+b.tier 70) (fun v => j v.1) r.replies := by
  obtain ⟨ptr,sh,mem⟩ := cache
  exact h.append r.offer (q.feasible ptr sh sv) (scan_local ptr sh mem) offer_inj
    (q.pieces.up q.mem) (fun _ _ _ _ => q.stats _ ⟨_,_,_,rfl⟩ _)
    (le_trans (by simp [Book.Counters]) q.permit.six)


/-! ## Reading aggregate statistics -/

def count (r : Plan Ω f P a k) (t : Book.Counters) (v : r.Offer) :=
  ∑ o, ((r.bid v).piece o).stats f t

lemma loss_eq (v : r.Offer) (i : Bool) :
    r.count (.inr (.inl i)) v = (r.bid v).loss i := by
  rw [Bid.loss,Fintype.sum_prod_type_right]
  rfl

lemma power_eq (v : r.Offer) :
    (r.count (.inr (.inr false)) v : ℤ) - r.count (.inr (.inr true)) v =
      (r.bid v).power := by
  rw [count,count,Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
  suffices ∀ x : ℤ, (x.toNat : ℤ) - (-x).toNat = x from
    Finset.sum_congr rfl fun _ _ => this _
  omega

include q

lemma Ready.count (t : Book.Counters) :
    (Source.of b r.replies).Coin 1 3 (r.count t) := by
  have rows := q.permit.desk.rows
  have low := q.permit.desk.src.low
  exact ((Source.of b r.replies).input.snd.each (Wired.id.app t)).sumRows
    (p := p) (a := fun v o => ((r.bid v).piece o).stats f t)
    (fun _ _ => (q.stats _ ⟨_,_,_,rfl⟩ t).trans_lt q.permit.stat)

lemma Ready.pick :
    (Source.of b r.replies).Got 5 (fun v => (r.bid v).pick) := by
  have cost (i : Bool) :
      (Source.of b r.replies).Coin 1 3 (fun v => (r.bid v).loss i) :=
    (q.count _).cong (fun v _ => loss_eq v i)
  exact (((cost true).lt (cost false)).app ()).up

lemma Ready.ok :
    (Source.of b r.replies).Got 10 (fun v => decide (r.OK v)) := by
  let s := Source.of b r.replies
  have one (i : Bool) : s.Got 5
      (fun v (_ : Unit) => decide (r.B * (r.bid v).charge i ≤ r.X)) :=
    ((s.fixedCoin q.rate).mul (q.count (.inl i))).le (s.fixedCoin q.budget)
  refine (((one false).binary (one true) (· && ·)).app ()).up.cong ?_
  intro v
  apply Bool.eq_iff_iff.mpr
  simp [OK,Bid.Kept]

lemma Ready.subtotal :
    (Source.of b r.replies).Pay 10 4 r.subtotal := by
  have e := (Source.of b r.replies).input.fst.fst.fst.pay_cap
    (fun _ => (q.power _).trans_eq b.cap_one.symm)
  have d := Source.Pay.diff (q.count (.inr (.inr false))) (q.count (.inr (.inr true)))
  exact (e.add (d.cong power_eq)).up

lemma Ready.info :
    (Source.of b r.replies).Got 24 (fun v => (r.bid v).info (r.subtotal v)) := by
  have st := (Source.of b r.replies).input.fst
  have routing := q.pick.chooseRouting q.permit.desk (fun i => st.snd.snd.app i)
  exact ((q.subtotal.got.pair st.fst.snd).pair (st.snd.fst.pair routing)).up


end Plan


/-! ## End of offer stage -/

namespace Log

/-- State ready for a merge. -/
structure Mid (l : Log p Ω) (b : Board) (c : ℕ) (j : Ω → p.InExp)
    (v : Ω → Bid f P a k) (e : Ω → ℤ) : Prop where
  cert : l.Cert b c j (fun ω => (v ω).info (e ω))
  old : l.Cached (fun ω => (v ω).n.key)
  pieces : l.Cached (fun ω => (v ω).piece)
  bound (ω) : (e ω).natAbs < b.cap 4
end Log

namespace Plan
variable {c C K K' : ℕ} {r : Plan Ω f P a k} (q : r.Ready b C K K')
include q

lemma Ready.middle {l : Log p Ω} {j : Ω → p.InExp}
    (sv : Nat.card l.V ≤ b.L)
    (h : l.Cert b c j r.startInfo) (cache : l.Cached (fun ω => (r.n ω).key)) :
    ∃ l', l.Added (fun v : r.Chosen => v.1.1) l' (m.Badge S) f.O ∧
      l'.Mid b (c+b.tier 80) (fun v => j v.1.1) (fun v => r.bid v.1) (fun v => r.subtotal v.1) := by
  obtain ⟨l',added,pieces,cert⟩ := q.offers sv h cache
  have cut := cert.cut r.OK q.ok
  refine ⟨_,⟨added.tags,added.rows,fun h => l'.keeps_pull _ (added.keeps h)⟩,
    ((cut.then_read (q.info.reads.pull _)).mono ?_),
    l'.keeps_pull _ (added.keeps cache), l'.keeps_pull _ pieces, fun _ => q.subtotal.bound _⟩
  rw [Nat.add_assoc c,Nat.add_assoc c]
  exact Nat.add_le_add_left (((Nat.add_le_add_right (b.tier_add _ _) _).trans
    (b.tier_add _ _)).trans (b.tier_mono (by decide))) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Plan
