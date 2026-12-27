module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Prediction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Watch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Meaning

/-! # Sentry: retaining center chamber support

To follow a fixed-window word *backwards* from a chamber-supported
output, every last same-center step preserves chamber support on its
input. For removals this uses the anchor semantics. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rope

open Relay hiding Step
open SharedCat

variable {P : Config} {C : Type*} [Category* C] {X : Sys P C}

variable [Preadditive C] {l : X.Laws} {a b : Test P}
variable (F : Expansion l) (ep : F.Epic)
include ep

private lemma removal {j r} (c : a.center = b.center)
    (e : Adds j a.face b.face) (hr : r ∈ a.face) (f : X.obj b ⟶ X.obj a)
    (w : F.anchor e hr ≫ F.eval a le_rfl = F.eval b le_rfl ≫ f) :
    X.watch b ≫ f ≫ X.watch a = f ≫ X.watch a := by
  have := ep b
  have u : IsSector a.face a.watch := sector_chamber ..
  have v := IsSector.Icc e.mem (e.subset hr) P.lo (P.T-20)
  have t : IsSector b.face b.watch := sector_chamber ..
  unfold Sys.watch
  rw [← cancel_epi (F.eval b le_rfl), ← F.sector_eval_assoc t,
    ← reassoc_of% w, ← F.sector_eval u, ← reassoc_of% (F.sector_anchor e hr u),
    ← reassoc_of% (F.support_anchor e hr),
    ← reassoc_of% ((F.sector _).inter (u.mono e.subset) v)]
  exact (F.sector _).comp_of_superset_assoc ((u.mono e.subset).inter v) t (by
    rintro x ⟨h,k⟩
    unfold Test.watch
    rw [← c]
    exact chamber_add h e (.inl ((h.2 _ hr).le.trans_lt (sub_pos.mp
      (lt_of_lt_of_le (by norm_num) (P.min_le.trans k.1)))))) _

@[reassoc] lemma step_watch (e : Step P a b) (c : a.center = b.center) :
    X.watch a ≫ X.step e ≫ X.watch b = X.step e ≫ X.watch b := by
  have u : IsSector a.face a.watch := sector_chamber ..
  have t : IsSector b.face b.watch := sector_chamber ..
  have comm {a : Test P} {s} (hs : IsSector a.face s) :
      X.cut a a.watch ≫ X.cut a s ≫ X.cut a a.watch = X.cut a s ≫ X.cut a a.watch := by
    have w : IsSector a.face a.watch := sector_chamber ..
    change (l.proj a).cut _ ≫ (l.proj a).cut _ ≫ (l.proj a).cut _ = _
    rw [(l.proj a).commute_assoc w hs,(l.proj a).idem w]
    rfl
  cases e with
  | direct j h =>
    have d : Adds j b.face a.face := ⟨h.fresh, by rw [h.face]; exact Finset.mem_insert⟩
    exact removal F ep c.symm d b.mem _ (F.anchor_eval d _ _ rfl h)
  | branch j r k h =>
    have d : Adds j b.face a.face := ⟨h.fresh, by rw [h.face]; exact Finset.mem_insert⟩
    exact removal F ep c.symm d h.attach.1 _ (Impl.anchor_branch F d _ _ h)
  | arr h =>
    unfold Sys.watch
    rw [Sys.step, ← l.arr_cut_assoc h u]
    congr 1
    exact (l.proj _).comp_of_superset t (u.mono h.1) fun x hx =>
      chamber_restrict (by rw [c]; exact hx) h.1 a.mem
  | cut _ hs => exact comm hs
  | inv s h =>
    have := ep a
    have : Epi (X.arr h.le) := epi_of_epi_fac (F.eval_arr h.face.ge h.le)
    unfold Sys.watch
    have w : a.watch = b.watch := by rw [Test.watch, Test.watch, c, h.face]
    rw [Sys.step, ← cancel_epi (X.arr h.le), w, l.arr_cut_assoc h.le t, l.arr_inv_assoc]
    exact comm h.sector

end BSD.P4.Rope

end OAI.NumberTheory.BirchSwinnertonDyer
