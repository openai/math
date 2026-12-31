module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Book.Retained
import OAI.NumberTheory.Langlands.Profit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Best
import OAI.NumberTheory.Langlands.CutTilt.CutTiltNear

/-!
# Stability of profits

All tilts with retained references have profits unchanged by
restriction, and by lifts (assuming a ceiling).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type}
variable {W : WireSys C} [W.Complete] {A B : C} {T : Trial S I W}

namespace Book

variable {b : Book T}

/-- Closure from reference cuts is enough. -/
theorem Retained.closure_read {p : W.pred A} (hp : b.Retained p) :
    p ∈ closure (Set.range b.read) := by
  refine closure_mono ?_ hp
  rintro _ ⟨q, rfl⟩
  exact ⟨.direct q, rfl⟩

namespace Best

variable (h : b.Best)

theorem denseRange_ref : DenseRange (h.ref (A := A)) := by
  apply Dense.mono _ h.denseRange_keep
  rintro _ ⟨q, rfl⟩
  exact ⟨.direct q, rfl⟩

theorem map_ref (J : CutTilt (Ref S I A)) :
    (J.refMap h.ref).refMap h.retained.incl.app = J.refMap b.read :=
  (J.refMap_comp ..).symm

theorem offer_eq_score (q : Ask S I A) :
    h.price.offer q.bid (CutTilt.refMap q.refs h.ref) (h.keep q) = b.score q.query := by
  unfold Pricing.offer
  rw [← h.retained.incl.bonus_app, h.map_ref, h.incl_keep]
  rfl

/-- Retention preserves profit. -/
theorem profit_eq (x : S.sym A) (J : CutTilt (h.retained.sys.pred A)) :
    (h.price.tilt x J).profit =
      (T.price.tilt x (J.refMap h.retained.incl.app)).profit := by
  apply h.price.profit_eq_closure T.price _ _ h.ref _ _ (fun r _ => h.denseRange_ref r.2)
  intro K
  refine le_antisymm (T.price.restrict_profit_le _ _ _) ?_
  rw [h.map_ref]
  intro t
  apply h.test_profit _ _ _ _ (h.retained.sys.mass A ^ 2)
  intro q hx hk ht
  rw [← h.offer_eq_score, ← hx, ← hk, ← ht]
  exact (h.rat_keep q).offer_le ..

include h in
theorem retained_ge (x : S.sym A) (J : CutTilt (W.pred A)) (hJ : J.Uses b.Retained)
    (t : ℝ) : b.Retained ((T.price.tilt x J).hn.ge t) := by
  obtain ⟨K, rfl⟩ := J.exists_refMap_eq h.retained.incl.app
    (fun r hr => ⟨⟨r.2, hJ r hr⟩, rfl⟩)
  rw [← T.price.restrict_hn _ _ _ (h.profit_eq x K)]
  exact h.retained.incl_mem _

end Best

variable {V : WireSys C} [V.Complete] {T' : Trial S I V}
  (b : Book T) {f : W.Emb V} (hf : T.IsLift T' f)

def lift : Book T' where
  pick q := f (b.pick q)
  mem_pick q := hf.mem (b.mem_pick q)

theorem read_lift :
    (b.lift hf).read (A := A) = f.app ∘ b.read := by
  funext r
  symm
  cases r with
  | seed i => exact hf.seed i
  | direct => rfl
  | pre g q => exact f.app_pre g (b.get q)
  | cyl q A => exact f.app_cyl A (b.get q)

theorem score_le_lift : b.score ≤ (b.lift hf).score := by
  intro q
  have hp : (b.lift hf).pick q = f (b.pick q) := rfl
  rw [score, score, tilt, tilt, Pricing.offer, Pricing.offer, b.read_lift hf,
    CutTilt.refMap_comp, hp, f.rk_app, f.bonus_app]
  refine add_le_add ?_ le_rfl
  rw [← EReal.coe_le_coe_iff,
    (T.rational (b.mem_pick q)).coe_pay,
    (T'.rational (hf.mem (b.mem_pick q))).coe_pay]
  exact hf.degree _ (b.mem_pick q)

end Book

namespace Ceiling
variable {Ω : Type 1} {W : Ω → WireSys C} [∀ t, (W t).Complete]
variable {T : ∀ t, Trial S I (W t)} {t : Ω} {b : Book (T t)}

variable (h : Ceiling T b.score)
include h

theorem optimal : b.Best := h.best rfl

theorem stable (p : Pivot (T t) B) (hp : p.tilt.Uses b.Retained) :
    Stable T p := by
  intro t' f hf
  symm
  apply (T t).price.profit_eq_closure (T t').price f p.label b.read _ p.tilt
    (fun r hr => (hp r hr).closure_read)
  intro K
  have eq := h.score_eq (b.score_le_lift hf)
  rw [← K.refMap_comp, ← b.read_lift hf]
  exact h.optimal.eq_profit (h.best eq) eq.symm _ _

end Ceiling
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
