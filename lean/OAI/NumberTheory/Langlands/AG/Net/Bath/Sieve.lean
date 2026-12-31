module

public import OAI.NumberTheory.Langlands.AG.Fluid.Mark

/-!
# Sieve of scalars; density of flat points
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid

namespace Net
variable {k : Type} [CommRing k] {A B C D : CommAlgCat.{0} k}

/-- Covering sieve of scalars. -/
structure Bath (A : CommAlgCat.{0} k) where
  dom {B : _} : (A ⟶ B) → Prop
  post {B C : _} {φ : A ⟶ B} (h : dom φ) (ψ : B ⟶ C) : dom (φ ≫ ψ)
  cover : FLocal A dom

namespace Bath

open Langlands

variable (s : Bath A)

abbrev Pt (B : CommAlgCat.{0} k) := {φ : A ⟶ B // s.dom φ}

def fluid : Fluid k where
  obj := s.Pt
  hom {B C} x y := {ψ : B ⟶ C // x.val ≫ ψ = y.val}
  id _ := ⟨𝟙 _, Category.comp_id _⟩
  comp f g := ⟨f.val ≫ g.val, by rw [← Category.assoc, f.property, g.property]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc ..)
  base := Subtype.val
  base_id _ := rfl
  base_comp _ _ := rfl

abbrev mark : Mark s.fluid where
  obj B := {x : s.Pt B // FF x.val}
  app x := x.val

def selector : s.mark.Selector := fun {_ _ i j} e =>
  IsPushout i.val.val j.val.val ⌊e.l⌋ₐ ⌊e.r⌋ₐ

variable {s} {x : s.Pt B} {y : s.Pt C}

lemma eqn (f : s.fluid.hom x y) : x.val ≫ ⌊f⌋ₐ = y.val := f.property

lemma ext {f g : s.fluid.hom x y} (e : ⌊f⌋ₐ = ⌊g⌋ₐ) : f = g := Subtype.ext e

def push (x : s.Pt B) (ψ : B ⟶ C) : s.Pt C := ⟨_, s.post x.property ψ⟩

def move (x : s.Pt B) (ψ : B ⟶ C) : s.fluid.hom x (push x ψ) := ⟨ψ, rfl⟩

private lemma cart (f : s.fluid.hom x y) : Cart f where
  lift ψ h e := ⟨⟨ψ, by rw [← eqn f, Category.assoc, e]; exact eqn h⟩, rfl, ext e⟩
  ext e _ := ext e

instance : Free s.fluid where
  move x ψ := ⟨_, move x ψ, rfl, cart _⟩
  all_cart := cart

lemma push_flat (h : FF x.val) {ψ : B ⟶ C} (g : FF ψ) : FF (push x ψ).val :=
  RingHom.Flat.comp h g

variable {i : s.mark.obj B} {j : s.mark.obj C}

lemma legs (e : Mark.Edge i j) (h : s.selector e) : FF ⌊e.l⌋ₐ ∧ FF ⌊e.r⌋ₐ := by
  unfold selector at h
  exact ⟨h.flip.ring_flat j.property, h.ring_flat i.property⟩

lemma edge (i : s.mark.obj B) (j : s.mark.obj C) :
    ∃ e : Mark.Edge i j, s.selector e := by
  have h := IsPushout.of_hasPushout i.val.val j.val.val
  exact ⟨⟨_, ⟨_, push_flat i.property (h.flip.ring_flat j.property)⟩,
    move _ _, ⟨_, h.w.symm⟩⟩, h⟩

lemma factor (e : Mark.Edge i j) (h : s.selector e) {z : s.Pt D}
    (a : s.fluid.hom i.val z) (b : s.fluid.hom j.val z) :
    ∃ u, e.l ≫ₐ u = a ∧ e.r ≫ₐ u = b := by
  unfold selector at h
  obtain ⟨ψ, l, r⟩ := h.exists_desc _ _ ((eqn a).trans (eqn b).symm)
  obtain ⟨u, rfl, q⟩ := (all_cart e.l).lift ψ a l
  exact ⟨u, q, ext r⟩

private lemma triangle_apex {x : s.Pt D} (f : s.fluid.hom x i.val) (g : s.fluid.hom x j.val)
    (h : FF ⌊g⌋ₐ) :
    ∃ (L : _) (z : s.mark.obj L)
      (u : s.fluid.hom i.val z.val) (v : s.fluid.hom j.val z.val),
      IsPushout ⌊f⌋ₐ ⌊g⌋ₐ ⌊u⌋ₐ ⌊v⌋ₐ := by
  have r := IsPushout.of_hasPushout ⌊f⌋ₐ ⌊g⌋ₐ
  let u := move i.val (pushout.inl ⌊f⌋ₐ ⌊g⌋ₐ)
  obtain ⟨v, e, -⟩ := (all_cart g).lift _ (f ≫ₐ u) r.w.symm
  exact ⟨_, ⟨_, push_flat i.property (r.flip.ring_flat h)⟩, u, v, by rw [e]; exact r⟩

lemma dense (s : Bath A) : s.mark.Dense s.selector where
  flat i φ h := ⟨⟨_, push_flat i.property h⟩, move _ _, rfl⟩
  seed := by
    intro B x
    change s.Pt B at x
    obtain ⟨c, h⟩ := s.cover.exists_cover
    refine ⟨c.base x.val, fun i _ φ => ?_⟩
    refine ⟨_, move x _, rfl, _, ⟨⟨_, h i⟩, c.flat i⟩,
      ⟨⟨pushout.inl (c.f i) x.val ≫ φ, ?_⟩⟩⟩
    exact pushout.condition_assoc φ
  span := by
    intro _ _ _ i j
    obtain ⟨e, h⟩ := edge i j
    exact fun a b => .of_forall fun _ _ _ _ => ⟨e, h, factor e h _ _⟩
  triangle := by
    intro _ _ _ _ i j m e d t _ hd ht _ a b c l mid r
    obtain ⟨L, z, u, v, h⟩ := triangle_apex (i := e.w) (j := d.w) e.r d.l (legs _ hd).1
    obtain ⟨w, wl, wr⟩ := factor t ht (e.l ≫ₐ u) (d.r ≫ₐ v)
    obtain ⟨ψ, pu, pv⟩ := h.exists_desc ⌊a⌋ₐ ⌊b⌋ₐ (congrArg s.fluid.base mid)
    apply FLocal.of_forall
    intro E φ
    refine ⟨L, z, ψ ≫ φ, u, v, w, by rw [← Category.assoc, pu],
      by rw [← Category.assoc, pv], ?_, wl.symm, ext h.w, wr.symm⟩
    have ql : ⌊t.l⌋ₐ ≫ ⌊w⌋ₐ = ⌊e.l⌋ₐ ≫ ⌊u⌋ₐ := congrArg s.fluid.base wl
    have qr : ⌊t.r⌋ₐ ≫ ⌊w⌋ₐ = ⌊d.r⌋ₐ ≫ ⌊v⌋ₐ := congrArg s.fluid.base wr
    rw [← Category.assoc]
    unfold selector at ht
    refine congrArg (· ≫ φ) (ht.hom_ext ?_ ?_)
    · rw [← Category.assoc, ql, Category.assoc, pu]
      exact congrArg s.fluid.base l
    · rw [← Category.assoc, qr, Category.assoc, pv]
      exact congrArg s.fluid.base r

end Bath
end Net
end OAI.NumberTheory.Langlands.AG
