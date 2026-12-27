module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap
public import Mathlib.Data.List.Perm.Basic

/-!
# Stamps and stripes

A stamp authorizes movement between two slots, e.g. an increase
or tail. A stripe is the shape of
a short exact sequence on cutting (given regularity).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot

variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {x y z : T} {ps qs rs : List (Cut T)} {p q r : Cut T}

/-- Formal movement between slots with the indicated top twists. -/
structure Stamp (x : T) (ps : List (Cut T)) (y : T) (qs : List (Cut T)) : Prop where
  le : x ≤ y
  covers : ∀ p ∈ ps, ∃ q ∈ qs, (q:T) ≤ (p:T) + (y - x)

namespace Stamp

omit [IsOrderedAddMonoid T] in
theorem nil (h : x ≤ y) : Stamp x [] y qs := ⟨h,by simp⟩

theorem sub (h : ps ⊆ qs) (l : x ≤ y) : Stamp x ps y qs :=
  ⟨l,fun p hp => ⟨p,h hp,le_add_of_nonneg_right (sub_nonneg.mpr l)⟩⟩

theorem inc (l : x ≤ y) : Stamp x ps y ps := .sub (fun _ => id) l

theorem refl (x : T) (ps) : Stamp x ps x ps := .inc le_rfl

theorem trans (h : Stamp x ps y qs) (k : Stamp y qs z rs) :
    Stamp x ps z rs := by
  refine ⟨h.le.trans k.le,fun p hp => ?_⟩
  obtain ⟨q,hq,l⟩ := h.covers _ hp
  obtain ⟨r,hr,l'⟩ := k.covers _ hq
  refine ⟨r,hr, l'.trans <| (add_le_add_left l _).trans ?_⟩
  rw [add_assoc,add_comm (y-x),sub_add_sub_cancel]

omit [IsOrderedAddMonoid T] in
theorem cons (h : Stamp x ps y qs) (l : (q:T) ≤ (p:T)+(y-x)) :
    Stamp x (p::ps) y (q::qs) := by
  refine ⟨h.le,fun a ha => ?_⟩
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨q,List.mem_cons_self,l⟩
  obtain ⟨b,hb,e⟩ := h.covers _ ha
  exact ⟨b,List.mem_cons_of_mem _ hb,e⟩

theorem append (h : Stamp x ps y qs) (rs) :
    Stamp x (ps++rs) y (qs++rs) := by
  refine ⟨h.le,fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨b,hb,e⟩ := h.covers _ ha
    exact ⟨b,List.mem_append.mpr (.inl hb),e⟩
  · exact ⟨a,List.mem_append.mpr (.inr ha),le_add_of_nonneg_right (sub_nonneg.mpr h.le)⟩

theorem map (h : Stamp x ps y qs) (f : TMap T U) :
    Stamp (f x) (ps.map f.cut) (f y) (qs.map f.cut) := by
  refine ⟨f.monotone h.le,fun _ ha' => ?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨b,hb,e⟩ := h.covers _ ha
  refine ⟨f.cut b, List.mem_map_of_mem hb, ?_⟩
  rw [f.sub_apply,f.coe_cut,f.coe_cut, ← map_add]
  exact f.lin.monotone' e


end Stamp

/-- Shape of the SES for a restriction or a tail,
up to reordering. The three terms are `(x,ps)`, `(y,qs)`, `(y,rs)`. -/
inductive Stripe (x y : T) : List (Cut T) → List (Cut T) → List (Cut T) → Prop
  | cut {s p} : x + (p : Cut T) = y → Stripe x y s s (p::s)
  | tail {s p q r} : x + (q : Cut T) = y → p + q = r → Stripe x y (p::s) (r::s) (q::s)
  | perm {a b c a' b' c'} : Stripe x y a b c →
    a.Perm a' → b.Perm b' → c.Perm c' → Stripe x y a' b' c'

namespace Stripe

theorem fst (h : Stripe x y ps qs rs) : Stamp x ps y qs := by
  induction h with
  | @cut s p e => exact .inc (e ▸ le_add_of_nonneg_right p.prop)
  | @tail s p q r e f =>
    subst y r
    exact .cons (.inc (le_add_of_nonneg_right q.prop)) (by rw [add_sub_cancel_left]; exact le_rfl)
  | perm _ ha hb hc ih =>
    exact (Stamp.trans (.sub ha.symm.subset le_rfl) ih).trans (.sub hb.subset le_rfl)

theorem snd (h : Stripe x y ps qs rs) : Stamp y qs y rs := by
  induction h with
  | cut => exact .sub (List.subset_cons_of_subset _ (fun _ => id)) le_rfl
  | @tail s p q r e f =>
    subst r
    exact .cons (.refl _ _) (by rw [sub_self,add_zero]; exact le_add_of_nonneg_left p.prop)
  | perm _ ha hb hc ih =>
    exact (Stamp.trans (.sub hb.symm.subset le_rfl) ih).trans (.sub hc.subset le_rfl)

theorem append (h : Stripe x y ps qs rs) (s) :
    Stripe x y (ps++s) (qs++s) (rs++s) := by
  induction h with
  | cut e => exact .cut e
  | tail e f => exact .tail e f
  | perm _ ha hb hc ih =>
    exact .perm ih (ha.append_right _) (hb.append_right _) (hc.append_right _)

theorem map (h : Stripe x y ps qs rs) (f : TMap T U) :
    Stripe (f x) (f y) (ps.map f.cut) (qs.map f.cut) (rs.map f.cut) := by
  induction h with
  | cut e => exact .cut (by rw [f.coe_cut, ← f.add,e])
  | tail e g => exact .tail (by rw [f.coe_cut, ← f.add,e]) (by rw [← map_add,g])
  | perm _ ha hb hc ih => exact .perm ih (ha.map _) (hb.map _) (hc.map _)

end Stripe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot
