import OAI.Geometry.ExoticSphere.SlotActions.VertexActions
import OAI.Geometry.Skein.TorusSlopes.LayerIsotopies
import OAI.Geometry.Skein.WritheShift

/-!
Oriented layers in a slot specify the geometric representatives and their weights.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotActions

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Charge.Collar Skein.TorusSlopes Manifold.TorusGluing

inductive WordTree where
| eye
| spoke (t : TorusMatrix) (pos : t.det = 1) (b : Bool)
| tensor (r s : WordTree)

namespace WordTree

def axis : Bool → TorusLabel
| true => firstSlope
| false => -firstSlope

def slopes : WordTree → List TorusLabel
| .eye => []
| .spoke t _ b => [transform t (axis b)]
| .tensor r s => r.slopes ++ s.slopes

abbrev wt (s : WordTree) : TorusLabel := s.slopes.sum

lemma of_valid {ps} (hp : OrderedSlopes.Valid ps) : ∃ w : WordTree, w.slopes = ps := by
  induction ps with
  | nil => exact ⟨eye, rfl⟩
  | cons p ps ih =>
    obtain ⟨t, h, e⟩ := (hp p (by simp)).turn
    obtain ⟨w, k⟩ := ih (fun q m => hp q (by simp [m]))
    exact ⟨WordTree.tensor (spoke t h true) w, List.cons.injEq .. |>.mpr ⟨e, k⟩⟩

def generatedBy {g : SlotCategories} (e : SlotOperations g) (x : Bool → g.slots) :
    WordTree → g.slots
| .eye => g.slotUnit
| .spoke t _ b => (e.turn t).obj (x b)
| .tensor r s => e.tensor.obj₂ (generatedBy e x r) (generatedBy e x s)

lemma generatedByBalancedAt_all (p : SlotSystem) {x}
    (h : ∀ b a, p.gradedTensor.BalancedAt a (x b)) (w : WordTree) (a) :
    p.gradedTensor.BalancedAt a (w.generatedBy p.toSlotOperations x) := by
  induction w with
  | eye => exact p.gradedTensor.unit_balancedAt _
  | spoke t _ b => exact p.turn_balancedAt_all t (h b) _
  | tensor _ _ hr hs => exact hr.tensor hs

end WordTree

structure ChargeLabels (S : Morita.BundledCategory) where
  assigned : TorusLabel → List TorusLabel → ℤ → S → Prop
  valid {b ps k x} : assigned b ps k x → OrderedSlopes.Valid ps
  shift {b ps k x y d} : assigned b ps k x → S.ShiftedIso x y (AnnularWords.writheShift d) →
    assigned b ps (k + 2*d) y

namespace ChargeLabels
variable {S T : Morita.BundledCategory} (c : ChargeLabels S)

def HasLabel (b : TorusLabel) (ps : List TorusLabel) (x : S) : Prop := ∃ k, c.assigned b ps k x

abbrev NeutralLabel (ps : List TorusLabel) (x : S) : Prop := c.assigned 0 ps 0 x

def Uniq : Prop :=
  ∀ ⦃b ps k l x y⦄, c.assigned b ps k x → c.assigned b ps l y →
    ∃ d : ℤ, (b = 0 → k + 2*d = l) ∧ Nonempty (S.ShiftedIso x y (AnnularWords.writheShift d))

variable {b : TorusLabel} {ps : List TorusLabel} {k : ℤ} {x y : S}

lemma isomorphic (hx : c.assigned b ps k x) (h : S.Isomorphic x y) : c.assigned b ps k y := by
  simpa using c.shift (d := 0) hx h.some.change

lemma hasLabel (h : c.assigned b ps k x) : c.HasLabel b ps x := ⟨_, h⟩

variable {c}

lemma HasLabel.valid (h : c.HasLabel b ps x) : OrderedSlopes.Valid ps :=
  h.elim (fun _ => c.valid)

lemma HasLabel.isomorphic (h : c.HasLabel b ps x) (e : S.Isomorphic x y) : c.HasLabel b ps y :=
  h.elim (fun _ hk => ⟨_, c.isomorphic hk e⟩)

lemma HasLabel.shift (h : c.HasLabel b ps x) {d} (e : S.ShiftedIso x y
      (AnnularWords.writheShift d)) :
    c.HasLabel b ps y :=
  h.elim (fun _ hk => ⟨_, c.shift hk e⟩)

lemma Uniq.change (u : c.Uniq) (hx : c.HasLabel b ps x) (hy : c.HasLabel b ps y) :
    ∃ d, Nonempty (S.ShiftedIso x y (AnnularWords.writheShift d)) := by
  obtain ⟨_, h⟩ := hx
  obtain ⟨_, k⟩ := hy
  obtain ⟨_, _, t⟩ := u h k
  exact ⟨_, t⟩

lemma Uniq.isomorphic (u : c.Uniq) (hx : c.assigned 0 ps k x) (hy : c.assigned 0 ps k y) :
    S.Isomorphic x y := by
  obtain ⟨d, h, ⟨t⟩⟩ := u hx hy
  obtain rfl : d = 0 := by specialize h rfl; omega
  exact ⟨t.iso⟩

def pulled (c : ChargeLabels S) (f : T ⥤ₕ S) : ChargeLabels T where
  assigned b ps k x := c.assigned b ps k (f.obj x)
  valid := c.valid
  shift h e := c.shift h (e.map f)

lemma Uniq.pulled (u : c.Uniq) {f : T ⥤ₕ S} (ff : f.underlying.FullyFaithful) :
    (c.pulled f).Uniq := by
  intro _ _ _ _ _ _ hx hy
  obtain ⟨d, h, ⟨e⟩⟩ := u hx hy
  exact ⟨_, h, ⟨e.lift ff⟩⟩

def sent (c : ChargeLabels S) (f : S ⥤ₕ T) (h : S.Shift) : ChargeLabels T where
  assigned b ps k x := ∃ z, c.assigned b ps k z ∧ T.Isomorphic (f.obj z) x
  valid h := c.valid h.choose_spec.1
  shift := by
    rintro _ _ _ _ y d ⟨z, hz, hzx⟩ e
    have g := h.iso (AnnularWords.writheShift d) z
    refine ⟨_, c.shift hz g, ?_⟩
    have r := ((g.map f).symm.trans hzx.some.change).trans e
    rw [zero_add, add_neg_cancel] at r
    exact ⟨r.iso⟩

lemma Uniq.sent (u : c.Uniq) (f : S ⥤ₕ T) (h : S.Shift) : (c.sent f h).Uniq := by
  rintro _ _ _ _ _ _ ⟨x, hx, l⟩ ⟨y, hy, r⟩
  obtain ⟨d, h, ⟨e⟩⟩ := u hx hy
  have g := (l.some.symm.change.trans (e.map f)).trans r.some.change
  rw [zero_add, add_zero] at g
  exact ⟨_, h, ⟨g⟩⟩

/-- Oriented turn of a list (for negative determinant also reverse order). -/
def swung (t : TorusMatrix) (ps : List TorusLabel) : List TorusLabel :=
  if t.det = 1 then ps.map (transform t) else (ps.map (transform t)).reverse

structure Compatible (c : ChargeLabels S) (vac : S) (pair : S → S → S)
    (turn : TorusMatrix → S → S) :
    Prop where
  eye : c.NeutralLabel [] vac
  turn (t : TorusMatrix) {b ps k x} : c.assigned b ps k x →
    c.assigned (transform t b) (swung t ps) k (turn t x)
  stack {b b' ps ps' x y} :
    c.HasLabel b ps x → c.HasLabel b' ps' y → c.HasLabel (b + b') (ps ++ ps') (pair x y)
  neutralLabel {ps ps' k k' x y} :
    c.assigned 0 ps k x → c.assigned 0 ps' k' y →
    c.assigned 0 (ps ++ ps') (k + k') (pair x y)

abbrev CompatibleSlotOperations {g : SlotCategories} (c : ChargeLabels g.slots)
    (e : SlotOperations g) :=
  c.Compatible g.slotUnit e.tensor.obj₂ (fun t => (e.turn t).obj)

lemma Compatible.hasLabel_turn {v s u} (p : c.Compatible v s u) (t) (hx : c.HasLabel b ps x) :
    c.HasLabel (transform t b) (swung t ps) (u t x) :=
  hx.elim (fun _ hk => ⟨_, p.turn t hk⟩)

lemma Compatible.pulled {v s u} (p : c.Compatible v s u) (f : T ⥤ₕ S) {v' s' u'}
    (hv : S.Isomorphic (f.obj v') v)
    (hs : ∀ x y, S.Isomorphic (f.obj (s' x y)) (s (f.obj x) (f.obj y)))
    (hu : ∀ t x, S.Isomorphic (f.obj (u' t x)) (u t (f.obj x))) :
    (c.pulled f).Compatible v' s' u' where
  eye := c.isomorphic p.eye hv.symm
  turn t {_ _ _ _} hx := c.isomorphic (p.turn t hx) (hu ..).symm
  stack hx hy := (p.stack hx hy).isomorphic (hs ..).symm
  neutralLabel hx hy := c.isomorphic (p.neutralLabel hx hy) (hs ..).symm

lemma Compatible.sent {g : SlotCategories} {e : SlotOperations g} {v s u} (p : c.Compatible v s u)
    (f : S ⥤ₕ g.slots) (h : S.Shift)
    (hv : g.slots.Isomorphic (f.obj v) g.slotUnit)
    (hs : ∀ x y, g.slots.Isomorphic (f.obj (s x y)) (e.tensor.obj₂ (f.obj x) (f.obj y)))
    (hu : ∀ t x, g.slots.Isomorphic (f.obj (u t x)) ((e.turn t).obj (f.obj x))) :

    (c.sent f h).CompatibleSlotOperations e where
  eye := ⟨_, p.eye, hv⟩
  turn := by
    rintro t _ _ _ _ ⟨x, hx, l⟩
    exact ⟨_, p.turn t hx, (hu ..).trans (l.map _)⟩
  stack := by
    rintro _ _ _ _ _ _ ⟨_, x, hx, l⟩ ⟨_, y, hy, r⟩
    obtain ⟨k, hk⟩ := p.stack (c.hasLabel hx) (c.hasLabel hy)
    exact ⟨_, _, hk, (hs ..).trans (e.tensor.isomorphic l r)⟩
  neutralLabel := by
    rintro _ _ _ _ _ _ ⟨x, hx, l⟩ ⟨y, hy, r⟩
    exact ⟨_, p.neutralLabel hx hy, (hs ..).trans (e.tensor.isomorphic l r)⟩

lemma Compatible.generatedBy {g : SlotCategories} {c : ChargeLabels g.slots} {e : SlotOperations g}
    (p : c.CompatibleSlotOperations e)
    {x : Bool → g.slots} (ax : ∀ b, c.HasLabel (WordTree.axis b) [WordTree.axis b] (x b))
    (w : WordTree) :
    c.HasLabel w.wt w.slopes (w.generatedBy e x) := by
  induction w with
  | eye => exact c.hasLabel p.eye
  | spoke t _ b =>
    simpa [WordTree.generatedBy, WordTree.wt, WordTree.slopes, swung] using p.hasLabel_turn t (ax b)
  | tensor r s hr hs =>
    simpa [WordTree.generatedBy, WordTree.wt, WordTree.slopes] using p.stack hr hs

end ChargeLabels

end SlotActions

end

end OAI.Geometry.ExoticSphere
