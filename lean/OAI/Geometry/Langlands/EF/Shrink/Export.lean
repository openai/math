module

public import OAI.Geometry.Langlands.EF.Shrink.Basket.Operations
public import OAI.Geometry.Langlands.EF.Shrink.ShapeAPI

/-!
# Degree criteria for exporting arcs locally
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

variable {d k : ℕ}

namespace Basket

/-- Export directed edges (objects of A) on vertices (B) in degree n. -/
structure Export (A B : Basket d k) (n : ℕ) (src dst : ∀ G, A.Obj G → B.Obj G) where
  rot (G) : Equiv.Perm (B.Obj G × Fin n)
  release (G) : A.Obj G ↪ B.Obj G × Fin n
  rsrc (G x) : (release G x).1 = src G x
  rdst (G x) : (rot G (release G x)).1 = dst G x
  reach_rot : (B.prod (Fin n)).Reach (B.prod (Fin n)) (fun G y => rot G y)
  reach_release : A.Reach (B.prod (Fin n)) (fun G x => release G x)

variable {A B : Basket d k} {n : ℕ} {src dst : ∀ G, A.Obj G → B.Obj G}

/-- If in- and out-degrees agree, number fibers into the same slots and
complete locally (unused slots loop). -/
theorem Export.balanced (hs : A.Reach B src) (hd : A.Reach B dst)
    (eq : ∀ G y, A.size B src G y = A.size B dst G y)
    (bound : ∀ G y, A.size B src G y ≤ n) :
    Nonempty (A.Export B n src dst) := by
  have bound' := fun G y => (eq G y).symm.le.trans (bound G y)
  have out := hs.pair (hs.numbering.slot_here bound)
  have inn := hd.pair (hd.numbering.slot_here bound')
  obtain ⟨rot, reach, hrot⟩ := out.complete inn (hs.numbering.slot_inj bound)
    (hd.numbering.slot_inj bound') (by
      intro G
      ext ⟨y, i⟩
      simp only [Set.mem_range, Prod.mk.injEq, Numbering.mem_slot, eq])
  exact ⟨⟨rot, (fun G => ⟨_, hs.numbering.slot_inj bound G⟩), fun _ _ => rfl,
      (fun G x => congrArg Prod.fst (hrot G x)), reach, out⟩⟩

theorem size_eq_sum {G : Base d k} [DecidableEq (B.Obj G)] (y : B.Obj G) :
    A.size B src G y = ∑ x, if src G x = y then 1 else 0 := by
  simp [size, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]

/-- Weighted form convenient for charging endpoint counts. -/
theorem Export.test (hs : A.Reach B src) (hd : A.Reach B dst)
    (h : ∀ G (f : B.Obj G → ℕ),
      (∑ x, f (src G x)) = ∑ x, f (dst G x) ∧
      (∑ x, f (src G x)) ≤ n * ∑ y, f y) :
    Nonempty (A.Export B n src dst) := by
  classical
  apply balanced hs hd
  · intro G y
    rw [size_eq_sum, size_eq_sum]
    exact (h G (fun z => if z = y then 1 else 0)).1
  · intro G y
    rw [size_eq_sum]
    simpa using (h G (fun z => if z = y then 1 else 0)).2

theorem size_sum {f : ∀ G, A.Obj G → B.Obj G} {g : ∀ G, A.Obj G → B.Obj G}
    (G) (y : B.Obj G) :
    (A.sum A).size B (fun H => Sum.elim (f H) (g H)) G y =
      A.size B f G y + A.size B g G y := by
  classical
  simp only [size_eq_sum]
  rw [Fintype.sum_sum_type]
  rfl

/-- Alternatively, bound *total* degree, without requiring balance.
First add the reverse edges, then take only the original edges. -/
theorem Export.total (hs : A.Reach B src) (hd : A.Reach B dst)
    (bound : ∀ G y, A.size B src G y + A.size B dst G y ≤ n) :
    Nonempty (A.Export B n src dst) := by
  obtain ⟨e⟩ := Export.balanced (n := n) (hs.sumElim hd) (hd.sumElim hs)
    (fun G y => by rw [size_sum, size_sum, add_comm])
    (fun G y => by rw [size_sum]; exact bound G y)
  exact ⟨⟨e.rot, (fun G => Function.Embedding.inl.trans (e.release G)),
    (fun G x => e.rsrc G (.inl x)), (fun G x => e.rdst G (.inl x)),
    e.reach_rot, e.reach_release.comp (A.reach_inl A)⟩⟩

end Basket

namespace Pattern
variable {s n : ℕ}

/-- Placement part, before supplying arcs. -/
structure Layout (pat : Pattern d k) (out : Basket d k) where
  send (b : Bool) (G : Base d k) : G.Old → out.Obj G
  place (b : Bool) (G : Base d k) : pat.Node G → out.Obj G
  key_bound : Fintype.card out.Key ≤ 2 ^ k
  internal (b G e) : pat.keep b e = false →
    place b G (pat.sport e false) = place b G (pat.sport e true)
  reach_send (b) : (Basket.old d k).Reach out (send b)
  reach_place (b) : pat.nodes.Reach out (place b)

namespace Layout
variable {pat : Pattern d k} {out : Basket d k} (L : pat.Layout out)

def endpt (b side : Bool) (G) (e : pat.Kept b G) : out.Obj G :=
  L.place b G (pat.sport (pat.forget e) side)

theorem reach_endpt (b side : Bool) : (pat.kept b).Reach out (L.endpt b side) :=
  (L.reach_place b).comp ((pat.reach_sport side).comp (pat.reach_forget b))

def Fits (n : ℕ) : Prop :=
  ∀ b : Bool, Nonempty <|
    (pat.kept b).Export out n (L.endpt b false) (L.endpt b true)

def tally (b side : Bool) (G) (f : out.Obj G → ℕ) :=
  ∑ e, f (L.endpt b side G e)

theorem fits_test (h : ∀ b G f,
    L.tally b false G f = L.tally b true G f ∧ L.tally b false G f ≤ n * ∑ y, f y) :
    L.Fits n :=
  fun b => Basket.Export.test (L.reach_endpt b _) (L.reach_endpt b _) (h b)

theorem tally_eq (b side : Bool) (G) (f : out.Obj G → ℕ) :
    L.tally b side G f = ∑ t : pat.events.Obj G, ∑ e : (pat.kind t).Sup,
      if (pat.kind t).keep b e then f (L.place b G ⟨t, (pat.kind t).sport e side⟩)
      else 0 := by
  unfold tally
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype _ (p := fun e => (pat.kind t).keep b e = true) (by simp)]
  rfl

def finish (fit : L.Fits n) (s_pos : 0 < s)
    (chain : ∀ G, pat.Dem G ≃ G.OldArc × Fin s)
    (reach_chain : pat.demands.Reach ((Basket.oldArc d k).prod (Fin s))
      (fun G e => chain G e))
    (meet : Bool → ∀ G : Base d k, G.OldArc × Fin (s + 1) → out.Obj G)
    (reach_meet : ∀ b, ((Basket.oldArc d k).prod (Fin (s + 1))).Reach out (meet b))
    (first : ∀ b G e, meet b G (e, 0) = L.send b G e.1)
    (last : ∀ b G e, meet b G (e, Fin.last s) = L.send b G (G.oldRot e).1)
    (dsrc : ∀ b G e, L.place b G (pat.dport e false) =
      meet b G ((chain G e).1, (chain G e).2.castSucc))
    (ddst : ∀ b G e, L.place b G (pat.dport e true) =
      meet b G ((chain G e).1, (chain G e).2.succ)) : Shape d k n s :=
  let e b := Classical.choice (fit b)
  { L with
    pat, out, s_pos, chain, reach_chain, meet, reach_meet, first, last, dsrc, ddst
    rot := fun b => (e b).rot
    release := fun b => (e b).release
    reach_rot := fun b => (e b).reach_rot
    reach_release := fun b => (e b).reach_release
    rsrc := fun b => (e b).rsrc
    rdst := fun b => (e b).rdst }

open Basket in
def single (fit : L.Fits n)
    (chain : ∀ G, pat.Dem G ≃ G.OldArc)
    (reach : pat.demands.Reach (Basket.oldArc d k) (fun G e => chain G e))
    (dsrc : ∀ b G e, L.place b G (pat.dport e false) = L.send b G (chain G e).1)
    (ddst : ∀ b G e, L.place b G (pat.dport e true) = L.send b G (G.oldRot (chain G e)).1) :
    Shape d k n 1 :=
  L.finish fit Nat.zero_lt_one
    (fun G => (chain G).trans (Equiv.prodUnique _ (Fin 1)).symm)
    (reach.pair (.const _ 0))
    (fun b G x => if x.2 = 0 then L.send b G x.1.1 else L.send b G (G.oldRot x.1).1)
    (fun b => by
      have atArc := (oldArc d k).reach_fst (Fin 2)
      have src := (L.reach_send b).comp ((old d k).reach_fst (Fin d))
      exact Reach.ite (((oldArc d k).here_snd (Fin 2)).map (· = 0))
        (src.comp atArc) (src.comp ((reach_oldRot d k).comp atArc)))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) dsrc ddst

end Layout
end Pattern

end OAI.Geometry.Langlands.EF.Shrink
