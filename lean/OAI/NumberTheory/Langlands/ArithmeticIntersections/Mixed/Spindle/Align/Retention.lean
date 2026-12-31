module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Align
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Closes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.MapAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Map.MapCell
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ETransportAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Source
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Emitter tape retention for aligned spindles
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Align

open scoped Ac
open Arith

variable {R : Arith}

noncomputable section

open Filter

variable {U : Arith} {m : Arith.Map R U} {s : Spindle R} {t : Spindle U}
  {K S S' : Set GField} {r r' : ℝ} {A : Palettes R} {A' : Palettes U}
  (e : Align m s t K)

def arrow (P : PrimePlaces R) (Q : PrimePlaces U) (r r') :
    ETape.TArrow ((s.complete P r).map m Q) (t.complete Q r') :=
  fun w => if h : 0 ≤ w then (e.iso w h).hom else 0

theorem arrow_eq (P Q r r') {w} (hw : 0 ≤ w) :
    e.arrow P Q r r' w = (e.iso w hw).hom := dite_eq_left hw

/-- The canonical map of the completed tapes. -/
def lift (P : PrimePlaces R) (Q : PrimePlaces U) (r r') :
    ETape.Map ((s.complete P r).map m Q) (t.complete Q r') :=
  ETape.extendMap _ _ (e.arrow P Q r r')

theorem lift_T (P Q r r') {w} (hw : 0 ≤ w) :
    (e.lift P Q r r').T w = (e.iso w hw).hom := e.arrow_eq _ _ _ _ hw

variable [ETape.MapTheory] [ETape.TransportAPI] [Coherent R] [Coherent U]


/-- Integral isomorphism retaining slots, eval, radices, inclusions and colors.
By `ETape.MapTheory.cross` this also respects tape crossings. -/
theorem retention (hs : s.Closes A S r) (ht : t.Closes A' S' r')
    (bot : ⊥ ∈ K) (hm : m.Strong)
    (hp : ∀ p, m.place (A.P.place p) = A'.P.place p) :
    let f := e.lift A.P A'.P r r'
    f.Valid ∧ f.IsIso ∧ ∀ F, F ∈ K → F ∈ S → F ∈ S' →
      f.Retains (s.color A.P r F) (t.color A'.P r' F) := by
  let g := e.arrow A.P A'.P r r'
  intro f
  have he {F} (hF : F ∈ K) {w} (hw : 0 ≤ w) (b) :
      (f.TG w).push (m.g.sub (s.slot w F b)) = t.slot w F b := by
    rw [ETape.Map.TG, e.lift_T _ _ _ _ hw]
    exact e.slot hw hF b
  have matches_ : g.Matches := by
    intro B
    filter_upwards [eventually_ge_atTop 0] with w hw
    rw [ETape.evG_map, ← m.exactG.sub_range, hs.ev _ hw, ht.ev _ hw]
    exact he bot hw B.profile
  have hr : g.Respects := by
    intro p u w hu huw
    unfold g
    rw [e.arrow_eq _ _ _ _ hu, e.arrow_eq _ _ _ _ (hu.trans huw)]
    exact e.rad (hop p hu huw)
  have hmap := hs.valid.toLaws.map hm hp
  have hf : f.Valid :=
    ETape.MapTheory.extend_valid ht.valid.places hmap ht.valid.toLaws (matches_.carries hr)
  have hi : f.T.IsIso := by
    intro w hw
    rw [e.lift_T _ _ _ _ hw]
    exact IsoA.hom_isIso _
  refine ⟨hf, hf.isIso ht.valid.places hmap ht.valid.toLaws hi matches_,
    fun F hF hS hS' => hf.retains hs.valid.toLaws ht.valid.toLaws
      (hs.color hS) (ht.color hS') fun B Z => ?_⟩
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [hs.cell_ev _ _ hS hw, ht.cell_ev _ _ hS' hw]
  exact he hF hw _

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Align
