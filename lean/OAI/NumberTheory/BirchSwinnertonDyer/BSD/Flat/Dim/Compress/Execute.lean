module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Panel

/-!
# Merge stage and execution

On each destination cell we query the cache at the source parts.
Together with the public masks this determines the merging recipe.
Independently choose the digit; save the resulting key. Total the
digit power and update public data.

`Plan.Ready.execute` combines the stages.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical
open Rows RowAPI

variable {p : Params} {m : Motif} {S : Shape p.rLo} {f : Frame m S} {P Z : Type}
variable {a : ISA S.Slot Z} {k : Book m}
variable {b : Board} {Ω : Type}


/-! ## Recipe from mask and key reads -/

namespace Bid
variable (v : Bid f P a k)

lemma recipe_mask (x : f.dst.Cell) (r : f.Seat) :
    (v.shop.recipe x).panel r =
      if (v.mask x r).1
      then some (v.key (v.source r x), (v.mask x r).2.2)
      else none := by
  split
  · rename_i h
    have pos : v.shop.pos (v.source r x) = (r,x) :=
      pad_spec v.shop.inj v.r.pos_shift _ h
    have := v.shop.recipe_pos (v.source r x)
    rw [pos] at this
    exact this
  · rename_i h
    exact v.shop.recipe_absent (absent_spec v.shop.inj v.r.pos_shift _ h)

private lemma ext {r t : Workshop.Recipe f.dst f.Seat (k.parts a)}
    (h : r.panel = t.panel) : r = t := by
  cases r; cases t; cases h; rfl

lemma recipe_eq (w : Bid f P a k) (x y : f.dst.Cell)
    (hm : v.mask x = w.mask y)
    (hk : ∀ r, v.key (v.source r x) = w.key (w.source r y)) :
    v.shop.recipe x = w.shop.recipe y :=
  ext (funext fun r => by rw [recipe_mask,recipe_mask,hm,hk])

end Bid

namespace Log
variable {c : ℕ} {l : Log p Ω} {j : Ω → p.InExp} {v : Ω → Bid f P a k} {e : Ω → ℤ}

lemma Mid.key_ptr (h : l.Mid b c j v e) :
    ∃ ptr : f.Part → l.V × p.Low, ShiftEq p.Low ptr ∧
      (∀ ω ω' x y, f.point x = f.point y →
        l.mem ω (ptr x) = l.mem ω' (ptr y) → (v ω).key x = (v ω').key y) := by
  obtain ⟨g,sg,hg⟩ := h.old
  obtain ⟨t,st,ht⟩ := h.pieces
  refine ⟨Sum.elim g (fun r => t r.2), ?_, ?_⟩
  · rintro (x|x)
    · exact sg _
    · exact st _
  · rintro ω ω' (x|⟨pt,x⟩) (y|⟨pt',y⟩) p m
    · exact congrArg Sum.inl (hg _ _ _ _ m)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (congrArg₂ Prod.mk (Option.some.inj p) (ht _ _ _ _ m))


def mergeScan (v : Ω → Bid f P a k)
    (ptr : f.Part → l.V × p.Low) (sh : ShiftEq p.Low ptr) :
    l.Scan f.dst.Cell f.Mask f.Seat where
  tag ω := (v ω).mask
  addr ω r x := ptr ((v ω).source r x)
  tag_shift _ := Bid.mask_shift _
  addr_shift _ _ := sh.comp (Bid.source_shift _ _)

lemma Mid.scan (h : l.Mid b c j v e)
    (sv : Nat.card l.V ≤ b.L) (q : Permit b f P Z) :
    ∃ s : l.Scan f.dst.Cell f.Mask f.Seat,
      Feasible s (Source.of b (fun ω => (v ω).info (e ω))) 136 ∧
      ∀ ω ω' x y, s.tag ω x = s.tag ω' y → (∀ r, s.get ω x r = s.get ω' y r) →
        (v ω).shop.recipe x = (v ω').shop.recipe y := by
  obtain ⟨ptr,sh,hp⟩ := h.key_ptr
  let z := Source.of b (fun ω => (v ω).info (e ω))
  have view : BoardView z v e := ⟨q.desk,z.input⟩
  obtain ⟨⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_⟩ := q
  refine ⟨mergeScan v ptr sh, ⟨⟨view.mask, fun r => ((view.source r).map ptr sh).up⟩,
      by board_size, by board_size, sv, by board_size, by board_size, by assumption⟩,
    fun ω ω' x y tag read => Bid.recipe_eq _ _ _ _ tag fun r => hp _ _ _ _ ?_ (read r)⟩
  exact congrArg (fun t : f.SlotTag => t.2.1) (congrFun tag r)
end Log

/-! ## Merge trial and support bound -/

namespace Plan
variable (r : Plan Ω f P a k)

def merge : Trial r.Chosen f.dst.Cell (f.code a k r.h).Key Unit where
  Choice _ _ := Fin (r.h+1)
  val t x i := ((r.bid t.1).shop.recipe x, i)
  stat _ _ i _ := i.val

/-- Small domain covering all part keys seen in the merge. -/
abbrev Entry := Device.keys r.n ⊕ m.P × r.offer.range

def entry : r.Entry → (k.parts a).Key :=
  Sum.map Subtype.val (Prod.map id Subtype.val)

lemma covers_entry (t : r.Chosen) (x : f.Part) :
    ∃ u, r.entry u = (r.bid t.1).key x := by
  rcases x with v|⟨pt,o⟩
  · exact ⟨.inl ⟨_,t.1.1,v,rfl⟩,rfl⟩
  · exact ⟨.inr (pt,⟨_,t.1.1,o,t.1.2 o,rfl⟩),rfl⟩

def recipe (data : f.Seat → Option (r.Entry × f.Panel)) :
    Workshop.Recipe f.dst f.Seat (k.parts a) :=
  ⟨fun s => (data s).map (Prod.map r.entry id)⟩

lemma covers_recipe (t : r.Chosen) (x : f.dst.Cell) :
    ∃ data, r.recipe data = (r.bid t.1).shop.recipe x := by
  let v := r.bid t.1
  have per (s : f.Seat) : ∃ z : Option (r.Entry × f.Panel),
      z.map (Prod.map r.entry id) = (v.shop.recipe x).panel s := by
    rw [Bid.recipe_mask]
    split
    · obtain ⟨e,h⟩ := r.covers_entry t (v.source s x)
      exact ⟨some (e,_), congrArg (fun k => some (k,_)) h⟩
    · exact ⟨none,rfl⟩
  choose data hd using per
  exact ⟨data,Bid.ext (funext hd)⟩

def middleInfo (t : r.Chosen) :=
  (r.bid t.1).info (r.subtotal t.1)

def merged (v : r.Next) :=
  (r.middleInfo v.1, r.merge.totals p v)


variable {c C K K' : ℕ} {r} (q : r.Ready b C K K')
include q

lemma Ready.support : Support r.merge.range K' := by
  let := q.keys.finite.fintype
  let := q.pieces.finite.fintype
  have : Finite f.Panel := inferInstance
  refine Support.cover (Prod.map r.recipe id) ?_ ?_
  · rintro _ ⟨t,x,i,rfl⟩
    obtain ⟨data,h⟩ := r.covers_recipe t x
    exact ⟨(data,i), congrArg (·,i) h⟩
  · rw [Nat.card_prod,Nat.card_fin,Nat.card_fun,card_option,Nat.card_prod,Nat.card_sum,
      Nat.card_prod]
    refine le_trans ?_ q.cost
    unfold Frame.keyCost
    gcongr
    · exact q.keys.card
    · exact q.pieces.card

lemma Ready.nextKeys : Support (Device.keys r.out) K' :=
  q.support.mono (by rintro _ ⟨v,x,rfl⟩; exact ⟨v.1,x,v.2 x,rfl⟩)


/-! ## Merging -/

lemma Ready.merger {l : Log p r.Chosen} {j : r.Chosen → p.InExp}
    (sv : Nat.card l.V ≤ b.L)
    (h : l.Mid b c j (fun t => r.bid t.1) (fun t => r.subtotal t.1)) :
    ∃ l', l.Added (fun v : r.Next => v.1) l' f.Mask (Row p.Low f.dst.Cell) ∧
      l'.Cached (fun v => (r.out v).key) ∧
      l'.Cert b (c+b.tier 142) (fun v => j v.1) r.merged := by
  obtain ⟨s,feas,locality⟩ := h.scan sv q.permit
  have : Finite f.Panel := inferInstance
  refine h.cert.append r.merge feas ?_ ?_ (q.support.up q.newMem) ?_ ?_
  · intro t u x y _ tag read i
    exact ⟨i, congrArg (·, i) (locality t u x y tag read), rfl⟩
  · exact fun _ _ _ _ eq => congrArg Prod.snd eq
  · intro _ _ i _; exact le_trans (Nat.le_of_lt_succ (Fin.isLt i)) q.merge_stat
  · exact le_trans (by simp) q.permit.six

lemma Ready.total :
    (Source.of b r.merged).Pay 10 10 r.total := by
  let z := Source.of b r.merged
  have pre := z.input.fst.fst.fst.pay_cap (fun _ => q.subtotal.bound _)
  obtain ⟨_,_,_,_⟩ := q.permit.desk.dst
  have digit := (z.input.snd.each (Wired.id.app ())).sumRows
    (p:=p) (a := fun (v : r.Next) x => (v.2 x).val)
    (fun v x => (le_trans (Nat.le_of_lt_succ (v.2 x).isLt) q.merge_stat).trans_lt q.permit.stat)
  exact (pre.add (Source.Pay.nat digit)).up.cong (fun _ => add_assoc ..)

variable [Finite P] [Finite Z]

lemma Ready.output :
    (Source.of b r.merged).Got 60 (fun v => (r.out v).brief (r.total v)) := by
  let z := Source.of b r.merged
  have view : BoardView z (fun v => r.bid v.1.1) (fun v => r.subtotal v.1.1) :=
    ⟨q.permit.desk,z.input.fst⟩
  have pin := q.permit.pins
  exact (q.total.got.pair (view.routing_output (by board_size) q.permit.slots)).up


/-- Complete trace of a step. -/
theorem Ready.execute {l : Log p Ω} {j : Ω → p.InExp}
    (sv : Nat.card l.V ≤ b.W 16450)
    (h : l.Plays b c j r.n r.e) :
    ∃ l', r.Execution b l l' j c C K' := by
  obtain ⟨l₁,a₁,h₁⟩ := q.start (by board_size) h
  have probes := q.probe_rows
  have rows := q.permit.desk.rows
  obtain ⟨l₂,a₂,h₂⟩ := q.middle (by rw [a₁.rows]; board_size) h₁ (a₁.keeps h.cache)
  obtain ⟨l₃,a₃,cache,cert⟩ := q.merger (by rw [a₂.rows,a₁.rows]; board_size) h₂
  refine ⟨l₃, ⟨(cert.then_got q.output).mono ?_,cache⟩, ?_,
    by rw [a₃.rows,a₂.rows,a₁.rows], q.nextKeys,q.total.bound⟩
  · simp only [Nat.add_assoc]
    apply Nat.add_le_add_left
    exact ((Nat.add_le_add_left
      ((Nat.add_le_add_left (b.tier_add ..) _).trans (b.tier_add ..)) _).trans
      (b.tier_add ..)).trans (b.tier_mono (by omega))
  · rw [a₃.tags,a₂.tags,a₁.tags]
    have := q.probe_tag
    have := q.permit.desk.badge
    have := q.permit.desk.mask
    omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Plan
