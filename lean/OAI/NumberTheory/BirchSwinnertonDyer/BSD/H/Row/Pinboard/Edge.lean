module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Histogram

/-!
# Degree one and the pencil evaluator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open Pulse Mat
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {P Q R P' Q' : Slot} {A B C D : Shape J}
  {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}

open Sheet Strip

/-- Sheet in degree one. -/
abbrev edge {x : I → Mat A B K} (h : r.Sound F G x) : Sheet r I 1 :=
  ⟨F,G,fun s => x (s.color ()),⟨fun _ => h.at_i _⟩⟩

theorem edge_one {x : I → Mat A B K} (h : r.Sound F G x) :
    (supply r I).deg (edge h).cl = 1 := by change Fintype.card (1 : Slot) = 1; simp

namespace Score

variable (q : Score r I)

def price (F : Col m A) (G : Col m B) (x : I → Mat A B K) :=
  if h : r.Sound F G x then q (edge h).cl else 0

theorem price_eq {x} (h : r.Sound F G x) : q.price F G x = q (edge h).cl :=
  _root_.dite_eq_left h

def tune : r.Tune I where
  price := q.price
  nonneg _ _ _ := by unfold price; split; exact q.nn _; exact le_rfl
  mono h a b := by
    rw [q.price_eq h, q.price_eq ((h.right b).left a)]
    exact q.mono (cut.mpr (.plain a b (fun _ => rfl)))
  bidi h k := by
    rw [q.price_eq h,q.price_eq k,q.price_eq (h.bidi k)]
    exact q.stair_eq (.of (edge h) (edge k))
  cross := by
    intro _ _ _ _ _ _ _ _ _ _ h k
    rw [q.price_eq k,q.price_eq (h.cross k)]
    change q (withOld h (edge k)).cl = _
    rw [withOld_cl,q.mul,q.old (.get h)]
  tri h a b c d e := by
    rw [q.price_eq h,q.price_eq ((h.right b).left a),q.price_eq ((h.right d).left c), add_comm]
    let y : Tile (edge h) := ⟨_,_,_,_,c,d⟩
    let z : Tile (edge h) := ⟨_,_,_,_,a,b⟩
    exact q.triangle (show Tile.gap y z from fun _ => e _)

theorem tune_price {x} (h : r.Sound F G x) :
    q.tune.price F G x = q (edge h).cl := q.price_eq h

end Score

/-- Every variable accessible, up to an invertible scalar. -/
def Opens (F : Col m A) (G : Col m B) (x : I → Mat A B K) :=
  ∀ i : I, ∃ u v t, (root m).Free F u ∧ G.Free (root m) v ∧
    ∀ j, u ◆ x j ◆ v = if j=i then m.cash t • 1 else 0

private theorem stitch_eq (s : Stitch I 1) (i : I) :
    s = Stitch.line (fun _ => i) ↔ s.color () = i := by
  constructor
  · rintro rfl; rfl
  intro h
  ext a
  · exact Subsingleton.elim ..
  · cases a; exact h

theorem opens_make [Finite I] {x : I → Mat A B K} (hx : r.Sound F G x)
    (o : Opens F G x) (s : Strip r I) : Make (edge hx).cl s := by
  refine make (g:=(edge hx).cl) (edge_one hx) ?_ s
  intro i
  obtain ⟨u,v,t,a,b,e⟩ := o i
  let w := edge ((hx.right b).left a)
  have hw : Make (edge hx).cl w.cl :=
    ((supply r I).reach_gen (edge_one hx)).mono (cut.mpr (.plain a b (fun _ => rfl)))
  have c := r.finite_unit.smul (m.pays_cash t).inv
  have : (withOld c w).cl = (leaf r i).cl := by
    refine perm _ _ (.refl _) (.refl _) _ _ (Col.free_unitL _ _) (Col.free_unitL _ _) ?_
    intro s
    simp [w,e,stitch_eq]
    split
    · rw [kron_smul,mm_smul,← mul_smul,(m.pays_cash _).inv_mul]
      simp
    · simp
  rw [← this,withOld_cl]
  exact ((supply r I).reach_price (Priced.get c)).mul hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard
