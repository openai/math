module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Run
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Time
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Trim

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open Coins Tally

variable {v} {m : ℤˢ} {mx : FitsZ G m} {n : ℕˢ} {I : NSA.Obj.{0}} [Testable I]
variable [Testable (Coins n)]
variable {a b : ℕˢ → I → I} {x : I → ℤˢ → V.Sector}
variable {y : ℕˢ → I → Coins n → ℤˢ → V.Sector}

theorem trail_bill (mn : G.Mod n) (h : v.Trail mx a b x y)
    (cx : ∀ i, v.clean (x i)) (t) (k : t ≤ n) (i) :
    ravg (fun s => v.bill (mx.add mx) (y t i s) m) ≤ₐ[H.res G.v] 0 := by
  let cap := mx.add mx
  let f t i s := v.bill cap (y t i s) m
  have ly : Legal y := h.leg
  have lf : Legal f := by legal
  refine descend_max v.fine mn (f := fun t i => ravg (f t i)) ?_ ?_ t k i
  · intro j; focus_sum; intro s
    exact clean.bill (x := y 0 j s) (by rw [h.zero]; exact cx _) _ (by legal) _
  · intro j l u p hp
    have e : ravg (f (j+1) u) + ravg (fun s => f (j+1) u (flip j s)) ≤ₐ[H.res G.v]
        ravg (f j (a j u)) + ravg (f j (b j u)) := by
      focus_sum
      intro s
      unfold f
      rw [h.step j l, h.step j l, h.flip j l.le, h.flip j l.le, bit_flip s l]
      exact bill_round mx (h.ready ..) (h.ready ..) (choices ..)
    rw [ravg_reindex _ (by legal) (flip_bij j) (by legal)] at e
    trop only [e,hp (a j u),hp (b j u)]

open Classical

theorem safe (mn : G.Mod n) (h : v.Trail mx a b x y)
    (cx : ∀ i, v.clean (x i)) :
    ∃ ok : ℕˢ → I → Coins n → Prop, Legal ok ∧
      (∀ t i, ravg (fun s => if ok t i s then 0 else (1 : G.R)) = 0) ∧
      ∀ t i s, ok t i s → v.clean (y (min t n) i s) := by
  have := stamp_test mn
  let cap := mx.add mx
  have ly : Legal y := h.leg
  obtain ⟨o,lo,e,r⟩ := typical (f := fun (p : HFin (n+1) ×ᵢ I) s =>
    v.bill cap (y (hval (ifst p)) (isnd p) s) m) (by legal)
    (fun _ _ => v.bill_nonneg cap (by legal) m) v.fine
    (fun p => trail_bill mn h cx _ (by standardize; omega) _)
  refine ⟨fun t i => o (ipair (stamp n t) i), by legal,fun _ _ => r _,fun t i s k =>
    (h.ready _ i s).clean_of cap (le_add_of_nonneg_right mx.nn) ?_⟩
  simpa using e _ s k

end OAI.NumberTheory.RankCircuits.XTR.Vertical
