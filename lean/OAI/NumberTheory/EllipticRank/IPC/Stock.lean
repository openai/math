module

public import OAI.NumberTheory.EllipticRank.IPC.Draw
public import OAI.NumberTheory.EllipticRank.Inv.API.WalletSlots

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {a b : D.Box} {r : Finset E.Root} {l m : P.Lot} {S T : D.Stage}

def stock (a : D.Box) (s : P.W.Slot) := (a.filter (fun x => x.slot = s)).card

lemma stock_sum (a : D.Box) (s) :
    stock a s = ∑ x ∈ a, if x.slot = s then 1 else 0 := by simp [stock]

lemma stock_mono (h : a ⊆ b) (s) : stock a s ≤ stock b s :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma stock_union (d : Disjoint a b) (s) :
    stock (a ∪ b) s = stock a s + stock b s := by
  rw [stock_sum,stock_sum,stock_sum,Finset.sum_union d]

lemma stock_sdiff (h : b ⊆ a) (s) :
    stock (a \ b) s + stock b s = stock a s := by
  rw [← stock_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset h]

lemma stock_zero {s} : stock a s = 0 ↔ ∀ x ∈ a, x.slot ≠ s := by simp [stock]

def wanted (l : P.Lot) (s : P.W.Slot) := ∑ i, if l.slot i = s then 1 else (0 : ℕ)

lemma wanted_key (l : P.Lot) (t) : wanted l (.key t) = needs l t := rfl

lemma wanted_count (l : P.Lot) (s) :
    wanted l s = Fintype.card {i // l.slot i = s} := by simp [wanted, Fintype.card_subtype]

lemma wanted_zero {s} (h : ∀ i, l.slot i ≠ s) : wanted l s = 0 := by simp [wanted,h]

lemma Draw.stock_box (x : D.Draw l) (s) : stock x.box s = wanted l s := by
  rw [stock_sum,x.sum_box]; rfl

lemma inject_draw (h : ∀ s, wanted l s ≤ stock a s) :
    ∃ x : D.Draw l, x.box ⊆ a := by
  let lot (s) := a.filter (fun x => x.slot = s)
  have g (s) : Fintype.card {i // l.slot i = s} ≤ Fintype.card (lot s) := by
    rw [← wanted_count,Fintype.card_coe]; exact h s
  let f (s) := Classical.choice (Function.Embedding.nonempty_of_card_le (g s))
  let p (s : P.W.Slot) (i : l.I) (e : l.slot i = s) := (f s ⟨i,e⟩).val
  let z (i) := p _ i rfl
  have zg (i) : z i ∈ a ∧ (z i).slot = l.slot i :=
    Finset.mem_filter.mp (f _ ⟨i,rfl⟩).property
  have za (i s) (e : l.slot i = s) : z i = p s i e := by cases e; rfl
  choose q qe using fun i => (z i).by_slot (zg i).2
  have qi : Function.Injective fun i => (q i).ticket := by
    intro i j e
    have d : z i = z j := (qe i).trans (e.trans (qe j).symm)
    have eq : l.slot i = l.slot j := congrArg Ticket.slot e
    rw [za i _ eq] at d
    exact congrArg Subtype.val ((f _).injective (Subtype.ext d))
  let x : D.Draw l := ⟨q,qi⟩
  exact ⟨x,x.sub_iff.mpr (fun i => show (q i).ticket ∈ a from qe i ▸ (zg i).1)⟩

lemma supply_one_many (D : Expedition E P) (r : Finset E.Root) {s : P.W.Slot}
    (f : ¬ owned s) (n : ℕ) : ∃ a : D.Box, Supply r a ∧ stock a s = n := by
  obtain ⟨u,rfl⟩ := not_owned_iff.mp f
  induction n with
  | zero => exact ⟨∅,.empty,by simp [stock]⟩
  | succ n ih =>
    obtain ⟨a,h,q⟩ := ih
    obtain ⟨x,m⟩ := Seat.exists_fresh (D.raw u) (r ∪ sites a)
    rw [Finset.mem_union,not_or] at m
    let z := (D.buy u x).ticket
    have d : Disjoint (sites a) (sites {z}) := by
      rw [sites_singleton, Finset.disjoint_singleton_right]; exact m.2
    exact ⟨_,h.union (.single ⟨u,x,rfl⟩ m.1) d,by
      rw [stock_union (box_dis d),q,stock_sum]
      rw [Finset.sum_singleton, ite_eq_left (by rfl)]⟩

lemma supply_many (D : Expedition E P) (r : Finset E.Root) (z : P.W.Slot → ℕ)
    (t : Finset P.W.Slot) :
    ∃ a : D.Box, Supply r a ∧ ∀ s ∈ t, ¬ owned s → z s ≤ stock a s := by
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,.empty,by simp⟩
  | @insert s _ _ ih =>
    obtain ⟨a,h,g⟩ := ih
    by_cases f : owned s
    · refine ⟨a,h,?_⟩; simpa [f] using g

    obtain ⟨b,k,q⟩ := D.supply_one_many (r ∪ sites a) f (z s)
    refine ⟨_,h.union (k.mono Finset.subset_union_left) (k.dis.mono_left Finset.subset_union_right),?_⟩
    intro i m u
    rcases Finset.mem_insert.mp m with rfl|v
    · exact q.ge.trans (stock_mono Finset.subset_union_right _)
    · exact (g i v u).trans (stock_mono Finset.subset_union_left _)

/-- Enough owned stock for a lot. -/
def Enough (a : D.Box) (l : P.Lot) :=
  ∀ t : P.Port, ¬ t.Native → needs l t ≤ stock a (.key t)

lemma enough_iff : Enough a l ↔ ∀ s, owned s → wanted l s ≤ stock a s := by
  refine ⟨?_,fun h t => h (.key t)⟩
  rintro h (t|_) o
  · exact h t o
  · cases o

lemma Draw.enough (x : D.Draw l) (h : x.box ⊆ a) : Enough a l :=
  fun t _ => (x.stock_box (.key t)).ge.trans (stock_mono h _)

lemma Enough.draw (g : Enough a l) (r : Finset E.Root) :
    ∃ (b : D.Box) (x : D.Draw l), Supply r b ∧ x.box ⊆ a ∪ b := by
  obtain ⟨b,h,q⟩ := D.supply_many r (wanted l) (Finset.univ.image l.slot)
  have st (s) : wanted l s ≤ stock (a ∪ b) s := by
    by_cases f : owned s
    · exact (enough_iff.mp g _ f).trans (stock_mono Finset.subset_union_left _)

    by_cases m : s ∈ Finset.univ.image l.slot
    · exact (q _ m f).trans (stock_mono Finset.subset_union_right _)
    · rw [wanted_zero (by simpa using m)]; exact Nat.zero_le _
  obtain ⟨x,w⟩ := inject_draw st
  exact ⟨b,x,h,w⟩

lemma Enough.after (g : Enough a (l.prod m)) (x : D.Draw l) (sub : x.box ⊆ a) :
    Enough (a \ x.box) m := by
  intro t nt
  have h := g t nt
  rw [needs_prod, ← stock_sdiff sub, x.stock_box, wanted_key] at h
  omega

lemma Supply.stock {s : P.W.Slot} (h : Supply r a) (o : owned s) : stock a s = 0 :=
  stock_zero.mpr fun _ m e => (h.fresh _ m).free (e.symm ▸ o)

namespace Stage

lemma Opens.shelf (o : S.Opens T) {t : P.Port} (nt : ¬ t.Native) :
    T.shelf t = S.shelf t := by
  obtain ⟨b,h,rfl⟩ := o
  change stock (S.box ∪ b) _ = stock S.box _
  rw [← Finset.union_sdiff_self_eq_union,stock_union Finset.disjoint_sdiff,
    (h.sub Finset.sdiff_subset).stock (s := .key t) nt,add_zero]

lemma Opens.enough (o : S.Opens T) : Enough T.box l ↔ Enough S.box l :=
  ⟨fun g t n => (g t n).trans (o.shelf n).le,
   fun g t n => (g t n).trans (o.shelf n).ge⟩

lemma availability :
    (∃ (T : D.Stage) (x : D.Draw l), S.Opens T ∧ x.box ⊆ T.box) ↔ Enough S.box l := by
  constructor
  · rintro ⟨_,x,o,h⟩; exact o.enough.mp (x.enough h)
  · intro g
    obtain ⟨a,x,h,m⟩ := g.draw S.τ.roots
    exact ⟨_,x,S.opens h,m⟩

lemma Opens.bridge {U : D.Stage} (o : S.Opens T) (p : S.Opens U) (g : Enough S.box l) :
    ∃ (V : D.Stage) (x : D.Draw l), S.Opens V ∧ x.box ⊆ V.box ∧
      (∃ W, T.Opens W ∧ V.Opens W) ∧ (∃ W, U.Opens W ∧ V.Opens W) := by
  obtain ⟨b,x,h,m⟩ := g.draw (T.τ.roots ∪ U.τ.roots)
  have t := h.mono Finset.subset_union_left
  have k {T : D.Stage} (o : S.Opens T) (j : Supply T.τ.roots b) :
      ∃ W, T.Opens W ∧ (S.plus b).Opens W := by
    refine ⟨_,T.opens j,?_⟩
    obtain ⟨a,i,rfl⟩ := o
    rw [plus_comm]
    exact opens _ (S.add_supply i (j.dis.mono_left (right_sub ..)).symm)
  exact ⟨_,x,S.opens (t.mono o.roots),m,k o t,k p (h.mono Finset.subset_union_right)⟩

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
