module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Circuit
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Transport circuits
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Circuit

open Finset

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M] {I J : Type*}

/-- Map into a slice. May increase the set of tests. -/
structure Maps (C : Circuit L I) (D : Circuit M J) (f : LatticeHom L M) (r : I → J) : Prop where
  entry (i) : End.Lifts f (C.pair i).entry.op (D.pair (r i)).entry.op
  ret (i) : End.Lifts f (C.pair i).ret.op (D.pair (r i)).ret.op
  fix (j) : j ∉ Set.range r → ∀ x, (D.pair j).op.Fix (f x)
  top (j) : j ∉ Set.range r → f ⊤ ≤ (D.pair j).ret.A

namespace Maps

variable {C : Circuit L I} {D : Circuit M J} {f : LatticeHom L M}
  {r : I → J} (h : Maps C D f r)
include h

lemma op (i) : End.Lifts f (C.pair i).op (D.pair (r i)).op :=
  (h.ret i).mul (h.entry i)

lemma dom [DecidableEq J] (s : Finset I) :
    f (C.dom s) = f ⊥ ⊔ (D.dom (s.image r) ⊓ f ⊤) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [dom_empty, image_empty, dom_empty, top_inf_eq,
      sup_eq_right.mpr (OrderHomClass.monotone f bot_le)]
  | @insert i s _ ih =>
    have hbot := (End.fix_bot _).map (h.ret i)
    have htop := (End.fix_top _).map (h.ret i)
    rw [dom_insert, image_insert, dom_insert, inf_assoc,
      ← Proj.img_eq _ (C.ret_dom ..), h.ret, ih,
      End.img_sup, ← sup_assoc, sup_eq_left.mpr hbot, Proj.img_eq _
        ((D.ret_dom ..).inf htop)]

variable [Fintype I] [Fintype J]

lemma good : System.From C.sys D.sys f where
  fix {x} hx j := by
    by_cases hj : j ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hj; exact (hx i).map (h.op i)
    · exact h.fix j hj x
  dom := by
    classical
    suffices D.dom (univ.image r) ⊓ f ⊤ = D.sys.dom ⊓ f ⊤ by
      rw [← this]
      exact h.dom _
    refine le_antisymm (le_inf (D.le_domain.mpr fun j => ?_) inf_le_right)
      (inf_le_inf_right _ (D.dom_le _))
    by_cases hj : j ∈ Set.range r
    · exact D.le_dom.mp inf_le_left j (by obtain ⟨i,rfl⟩ := hj; simp)
    · exact inf_le_right.trans (h.top j hj)

/-- Induced map on stable lattices. -/
def lift : LatticeHom C.sys.Stable D.sys.Stable := h.good.lift

lemma img (i) (x) : h.lift ((C.sys.test i).img x) = h.lift ⊥ ⊔ (D.sys.test (r i)).img (h.lift x) :=
  h.good.lift_img (h.op i) x

end Maps

/-- Bounded transport with fresh tests. -/
structure Pads (C : Circuit L I) (D : Circuit M J) (f : BoundedLatticeHom L M)
    (r : I → J) : Prop where
  entry_A (i) : f (C.pair i).entry.A = (D.pair (r i)).entry.A
  entry_K (i) : f (C.pair i).entry.K = (D.pair (r i)).entry.K
  ret_A (i) : f (C.pair i).ret.A = (D.pair (r i)).ret.A
  ret_K (i) : f (C.pair i).ret.K = (D.pair (r i)).ret.K
  splits (j) : j ∉ Set.range r → ∀ x, (D.pair j).Splits (f x)

noncomputable section

open Classical in
/-- New tests. -/
def fresh [Fintype J] (r : I → J) : Finset J := univ.filter fun j => j ∉ Set.range r

lemma mem_fresh [Fintype J] {r : I → J} {j} : j ∈ fresh r ↔ j ∉ Set.range r := by
  classical
  simp [fresh]

namespace Pads

variable {C : Circuit L I} {D : Circuit M J} {f : BoundedLatticeHom L M}
  {r : I → J} [Fintype J] (h : Pads C D f r)
include h

/-- Image, restricted to new domains. -/
def restrict : LatticeHom L M where
  toFun x := D.dom (fresh r) ⊓ f x
  map_inf' x y := by rw [map_inf, inf_inf_inf_comm _ (f x), inf_idem]
  map_sup' x y := by
    rw [map_sup]
    exact D.dom_inf_sup _ (fun j hj => (h.splits _ (mem_fresh.mp hj) x).2)
      (fun j hj => (h.splits _ (mem_fresh.mp hj) y).2)

lemma restrict_eq (x) : h.restrict x = D.dom (fresh r) ⊓ f x := rfl

lemma bot : h.restrict ⊥ = ⊥ := by rw [restrict_eq, map_bot, inf_bot_eq]
lemma top : h.restrict ⊤ = D.dom (fresh r) := by rw [restrict_eq, map_top, inf_top_eq]

lemma maps : Maps C D h.restrict r := by
  have s (i) : (D.pair (r i)).Splits (h.restrict ⊤) := by
    rw [h.top]
    exact D.splits_dom fun m => mem_fresh.mp m ⟨i,rfl⟩
  exact {
    entry i := Proj.lifts _ _ _ (s i).1
      (by rw [bot, top, restrict_eq, h.entry_A, bot_sup_eq, inf_comm])
      (by rw [bot, top, restrict_eq, h.entry_K, bot_sup_eq, inf_comm])
    ret i := Proj.lifts _ _ _ (s i).2
      (by rw [bot, top, restrict_eq, h.ret_A, bot_sup_eq, inf_comm])
      (by rw [bot, top, restrict_eq, h.ret_K, bot_sup_eq, inf_comm])
    fix j hj x := (D.fix_dom ..).inf (h.splits j hj x).fix
    top j hj := h.top.le.trans (D.le_dom.mp le_rfl j (mem_fresh.mpr hj)) }

variable [Fintype I]

lemma val (x) : (h.maps.lift x).val = h.restrict x.val := by
  have e := h.maps.good.restore x
  rw [h.bot, bot_sup_eq] at e
  exact e

lemma lift_atCut {x} (hx : C.sys.Fixed x) :
    (h.maps.lift (C.sys.atCut x hx)).val = D.sys.dom ⊓ f x := by
  rw [Maps.lift, System.From.lift_atCut, System.val_atCut, restrict_eq, ← inf_assoc,
    inf_eq_left.mpr (D.dom_le _)]

/-- Padding lift. -/
def lift : BoundedLatticeHom C.sys.Stable D.sys.Stable where
  __ := h.maps.lift
  map_bot' := System.Stable.ext ((h.val _).trans h.bot)
  map_top' := by
    change h.maps.lift ⊤ = _
    ext
    rw [Maps.lift, System.From.lift_top, System.val_atCut, top, System.val_top,
      inf_eq_left.mpr (D.dom_le _)]

lemma img (i) (x) :
    h.lift ((C.sys.test i).img x) = (D.sys.test (r i)).img (h.lift x) := by
  have e : h.maps.lift ⊥ = ⊥ := map_bot h.lift
  exact (h.maps.img i x).trans (by rw [e,bot_sup_eq]; rfl)

end Pads
end
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Circuit
