module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArrowClass

/-!
# Bounded generic arrows

The wide subcategory; universal rendering functor.
-/

@[expose] public section
noncomputable section

/-!
## Bounded generic arrows for directed prices

Bundles as objects, generic arrows that are integral up to an effective twist.
For each designated place v separately, we require such a witness split at v
(Path plus difference of two away twists).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Bundle

/-- Bounded for the set W of places. -/
structure InBounds (W : Set R.Place) (A B : R.Bundle) (f : Mor A.gen B.gen) : Prop where
  effective : ∃ D, 0 ≤ D ∧ A.Budget B f D
  split : ∀ v ∈ W, ∃ D a, 0 ≤ D ∧ A.Budget B f D ∧ D.Split v a

variable {W : Set R.Place} {A B C H : R.Bundle} {f g : Mor A.gen B.gen}

theorem Integral.inBounds (h : A.Integral B f) : InBounds W A B f :=
  ⟨⟨0, le_rfl, h.budget⟩, fun _ _ => ⟨0, 0, le_rfl, h.budget, Twist.split_zero⟩⟩

private theorem zip {C₁ C₂ : R.Bundle} {g : Mor C.gen H.gen} {k : Mor C₁.gen C₂.gen}
    (hf : InBounds W A B f) (hg : InBounds W C H g)
    (h : ∀ {D E}, 0 ≤ D → 0 ≤ E → A.Budget B f D → C.Budget H g E →
      C₁.Budget C₂ k (D + E)) :
    InBounds W C₁ C₂ k where
  effective := by
    obtain ⟨_, d, p⟩ := hf.effective
    obtain ⟨_, e, q⟩ := hg.effective
    exact ⟨_, add_nonneg d e, h d e p q⟩
  split v hv := by
    obtain ⟨_, _, d, p, s⟩ := hf.split v hv
    obtain ⟨_, _, e, q, t⟩ := hg.split v hv
    exact ⟨_, _, add_nonneg d e, h d e p q, s.add t⟩

theorem InBounds.add (hf : InBounds W A B f) (hg : InBounds W A B g) :
    InBounds W A B (f + g) :=
  zip hf hg fun d e p q =>
    (p.mono (le_add_of_nonneg_right e)).add (q.mono (le_add_of_nonneg_left d))

theorem InBounds.seq {g : Mor B.gen C.gen} (hf : InBounds W A B f) (hg : InBounds W B C g) :
    InBounds W A C (f ≫ₐ g) :=
  zip hf hg fun _ _ p q => p.seq q

theorem InBounds.tensor {g : Mor C.gen H.gen} (hf : InBounds W A B f) (hg : InBounds W C H g) :
    InBounds W (A.tensor C) (B.tensor H) (f ⊗ₐ g) :=
  zip hf hg fun _ _ p q => p.tensor q

end Bundle

variable (R) in
def bound (W : Set R.Place) : ArrowClass R where
  allows := Bundle.InBounds W
  integral _ _ _ := Bundle.Integral.inBounds
  seq _ _ _ _ _ := Bundle.InBounds.seq
  add _ _ _ _ := Bundle.InBounds.add
  tensor _ _ _ _ _ _ := Bundle.InBounds.tensor

variable (R) in
abbrev boundCat (W : Set R.Place) : Ac := (R.bound W).cat

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-!
## Rendering generic arrows in other categories

Given an additive interpretation of integral arrows, extend it to those
generic arrows whose budgets can be opened in this interpretation. This
is a simple localization. We formulate it by the left-to-right integral
square property of the rendered arrow.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {R : Arith} {K : Ac.{0}} (J : AF R.B K)

namespace Rendering

variable (A B : R.Bundle)

def read : Mor A.obj B.obj → Mor (J A.inB) (J B.inB) := J.map

variable {A B} {C : R.Bundle}

theorem read_seq (f : Mor A.obj B.obj) (g : Mor B.obj C.obj) :
    read J A C (f ≫ₐ g) = read J A B f ≫ₐ read J B C g :=
  J.map_seq f g

theorem iso {f : Mor A.obj B.obj} (h : f.IsIso) : (read J A B f).IsIso :=
  J.map_isIso h

structure Opens (D : R.Twist) : Prop where
  nonneg : 0 ≤ D
  iso (A : R.Bundle) : (read J A (A.twist D) (A.grow nonneg)).IsIso

def Can (A B : R.Bundle) (f : Mor A.gen B.gen) : Prop :=
  ∃ D, Opens J D ∧ A.Budget B f D

def Works (A B : R.Bundle) (f : Mor A.gen B.gen) (g : Mor (J A.inB) (J B.inB)) : Prop :=
  ∀ (X : R.Bundle) (u : Mor B.obj X.obj) (v : Mor A.obj X.obj),
    f ≫ₐ B.map X u = A.map X v →
    g ≫ₐ read J B X u = read J A X v

def showArrow (A B : R.Bundle) (f : Mor A.gen B.gen) : Mor (J A.inB) (J B.inB) :=
  Classical.epsilon (Works J A B f)

variable {J} {D E : R.Twist}

theorem zero : Opens J 0 := ⟨le_rfl, fun A => iso _ A.grow_zero⟩

theorem Opens.add (d : Opens J D) (e : Opens J E) : Opens J (D + E) := by
  refine ⟨add_nonneg d.nonneg e.nonneg, fun A => ?_⟩
  obtain ⟨i, p⟩ := A.grow_add d.nonneg e.nonneg
  rw [p, read_seq J (B := A.twist D), read_seq J (B := ((A.twist D).twist E))]
  exact (d.iso _).seq ((e.iso _).seq (Rendering.iso _ i.hom_isIso))

variable {f f' : Mor A.gen B.gen}

theorem Can.works (h : Can J A B f) : Works J A B f (showArrow J A B f) := by
  obtain ⟨D, d, r⟩ := h
  refine Classical.epsilon_spec ⟨read J A (B.twist D) r.lift ≫ₐ (d.iso B).iso.inv, ?_⟩
  intro X u v hu
  have t := (B.integral_map X u).twist D
  have comm : u ≫ₐ X.grow d.nonneg = B.grow d.nonneg ≫ₐ t.lift := by
    apply B.map_injective (X.twist D)
    rw [B.map_seq X, B.map_seq (B.twist D), Bundle.map_grow, Bundle.map_grow,
      t.map_lift, Mor.aid_seq, Mor.seq_aid]
  have sq : v ≫ₐ X.grow d.nonneg = r.lift ≫ₐ t.lift := by
    apply A.map_injective (X.twist D)
    rw [A.map_seq X, A.map_seq (B.twist D), Bundle.map_grow, r.map_lift,
      t.map_lift, Mor.seq_aid]
    exact hu.symm
  apply (d.iso X).cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, ← read_seq, ← read_seq,
    comm, sq, read_seq J (B := B.twist D), read_seq J (B := B.twist D)]
  rw [← Mor.seq_assoc _ (read J _ _ (B.grow _)),
    show _ ≫ₐ read J _ _ (B.grow _) = aid _ from (d.iso B).iso.inv_hom,
    Mor.aid_seq]

theorem post_grow (d : Opens J D) (h : A.Budget B f D) :
    showArrow J A B f ≫ₐ read J B (B.twist D) (B.grow d.nonneg) =
      read J A (B.twist D) h.lift :=
  (Can.works ⟨D, d, h⟩) _ _ _ (by rw [h.map_lift, Bundle.map_grow, Mor.seq_aid])

variable (J) in
theorem can_integral (u : Mor A.obj B.obj) : Can J A B (A.map B u) :=
  ⟨0, zero, (A.integral_map B u).budget⟩

variable (J) in
theorem showArrow_integral (u : Mor A.obj B.obj) :
    showArrow J A B (A.map B u) = read J A B u := by
  have h := (can_integral (A := A) (B := B) J u).works B (aid _) u
    (by rw [Bundle.map_aid, Mor.seq_aid])
  rwa [show read J B B (aid _) = aid _ from J.map_aid _, Mor.seq_aid] at h

theorem showArrow_add (h : Can J A B f) (h' : Can J A B f') :
    showArrow J A B (f + f') = showArrow J A B f + showArrow J A B f' := by
  obtain ⟨D, d, r⟩ := h
  obtain ⟨E, e, s⟩ := h'
  have p := r.mono (le_add_of_nonneg_right e.nonneg)
  have q := s.mono (le_add_of_nonneg_left d.nonneg)
  apply ((d.add e).iso B).cancel_right.mp
  rw [Mor.add_seq, post_grow (d.add e) (p.add q),
    post_grow (d.add e) p, post_grow (d.add e) q]
  have eq : (p.add q).lift = p.lift + q.lift := by
    apply A.map_injective (B.twist _)
    rw [Bundle.map_add, p.map_lift, q.map_lift, (p.add q).map_lift]
  rw [eq]
  exact J.map_add _ _

variable {g : Mor B.gen C.gen}

theorem Can.seq (h : Can J A B f) (h' : Can J B C g) :
    Can J A C (f ≫ₐ g) := by
  obtain ⟨D, d, r⟩ := h
  obtain ⟨E, e, s⟩ := h'
  exact ⟨_, d.add e, r.seq s⟩

theorem showArrow_seq (h : Can J A B f) (h' : Can J B C g) :
    showArrow J A C (f ≫ₐ g) =
      showArrow J A B f ≫ₐ showArrow J B C g := by
  obtain ⟨D, d, r⟩ := h
  obtain ⟨E, e, s⟩ := h'
  have p := s.mono (le_add_of_nonneg_left d.nonneg)
  apply ((d.add e).iso C).cancel_right.mp
  rw [post_grow (d.add e) (r.seq s), Mor.seq_assoc, post_grow (d.add e) p]
  exact (Can.works ⟨D, d, r⟩ _ _ _ (by rw [p.map_lift, (r.seq s).map_lift])).symm

end Rendering
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-!
## Tensor compatibility of rendering
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Rendering
open scoped Ac

variable {R : Arith} {K : Ac.{0}} [Tensor K] (J : TFun R.B K)

abbrev prodIso (A B : R.Bundle) :
    IsoA (J A.inB ⊗ₒ J B.inB) (J (A.tensor B).inB) :=
  J.mul _ _

variable {A B C H : R.Bundle}

private theorem read_tensor (u : Mor A.obj B.obj) (v : Mor C.obj H.obj) :
    read J.toAF A B u ⊗ₐ read J.toAF C H v ≫ₐ (prodIso J B H).hom =
      (prodIso J A C).hom ≫ₐ read J.toAF (A.tensor C) (B.tensor H) (u ⊗ₐ v) :=
  J.mul_nat _ _

private theorem read_tensor_iso {u : Mor A.obj B.obj} {v : Mor C.obj H.obj}
    (hu : (read J.toAF A B u).IsIso) (hv : (read J.toAF C H v).IsIso) :
    (read J.toAF (A.tensor C) (B.tensor H) (u ⊗ₐ v)).IsIso := by
  apply Mor.IsIso.of_seq_right _ (prodIso J A C).hom_isIso
  rw [← read_tensor]
  exact (hu.iso.tensor hv.iso).hom_isIso.seq (prodIso J B H).hom_isIso

variable {f : Mor A.gen B.gen} {g : Mor C.gen H.gen}

theorem showArrow_tensor (h : Can J.toAF A B f) (h' : Can J.toAF C H g) :
    showArrow J.toAF A B f ⊗ₐ showArrow J.toAF C H g ≫ₐ (prodIso J B H).hom =
    (prodIso J A C).hom ≫ₐ
      showArrow J.toAF (A.tensor C) (B.tensor H) (f ⊗ₐ g) := by
  obtain ⟨D, d, r⟩ := h
  obtain ⟨E, e, s⟩ := h'
  have step : Can J.toAF (A.tensor C) (B.tensor H) (f ⊗ₐ g) := ⟨_, d.add e, r.tensor s⟩
  apply (read_tensor_iso J (d.iso B) (e.iso H)).cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc]
  rw [← read_tensor, ← Mor.seq_assoc, tMap_seq_tMap, post_grow d r, post_grow e s, read_tensor]
  rw [step.works _ _ (r.lift ⊗ₐ s.lift)]
  rw [Bundle.map_tensor, Bundle.map_tensor, r.map_lift, s.map_lift, Bundle.map_grow,
    Bundle.map_grow, tMap_seq_tMap, Mor.seq_aid, Mor.seq_aid]

def lift (S : ArrowClass R) (h : ∀ A B f, S.allows A B f → Can J.toAF A B f) :
    TFun S.cat K where
  obj X := J X
  map {X Y} f := showArrow J.toAF X Y f.1
  map_aid X := by
    change showArrow J.toAF X X (aid _) = _
    erw [← Bundle.map_aid X, showArrow_integral]
    exact J.map_aid _
  map_seq {_ _ _} f g := showArrow_seq (h _ _ _ f.2) (h _ _ _ g.2)
  map_add {_ _} f g := showArrow_add (h _ _ _ f.2) (h _ _ _ g.2)
  mul X Y := J.mul X Y
  unit := J.unit
  mul_nat {_ _ _ _} f g := showArrow_tensor J (h _ _ _ f.2) (h _ _ _ g.2)
  assoc A B C := by
    change _ ≫ₐ _ ≫ₐ showArrow J.toAF ((Bundle.tensor A B).tensor C)
      (Bundle.tensor A (Bundle.tensor B C)) (tAssoc _ _ _).hom = _
    rw [← Bundle.map_tAssoc_hom A B C, showArrow_integral]
    exact J.assoc A B C
  braid A B := by
    change _ ≫ₐ showArrow J.toAF (Bundle.tensor A B)
      (Bundle.tensor B A) (tBraid _ _).hom = _
    rw [← Bundle.map_tBraid_hom A B, showArrow_integral]
    exact J.braid A B
  lunit A := by
    change _ ≫ₐ _ ≫ₐ showArrow J.toAF (R.unit.tensor A) A (tLUnit _).hom = _
    erw [← Bundle.map_tLUnit_hom A, showArrow_integral]
    exact J.lunit A
  runit A := by
    change _ ≫ₐ _ ≫ₐ showArrow J.toAF (Bundle.tensor A R.unit) A (tRUnit _).hom = _
    erw [← Bundle.map_tRUnit_hom A, showArrow_integral]
    exact J.runit A

theorem lift_incl (S : ArrowClass R) (h : ∀ A B f, S.allows A B f → Can J.toAF A B f)
    {A B : R.B} (f : Mor A B) :
    (lift J S h).map (S.incl.map f) = J.map f :=
  showArrow_integral J.toAF (A := A) (B := B) f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Rendering
