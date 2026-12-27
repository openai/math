module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxCore

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.JetLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
# Constructing stalk transport

Lift the path to a realizing neighborhood. For independence,
pass to the pullback of two neighborhoods, which the path lifts
to directly from its lifts to them.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon.Box

variable {P X Y Z : Land}
  {f : Y ⟶ X} {g : Z ⟶ X} {a : P ⟶ Y} {b : P ⟶ Z}

private theorem compatible {x y x' y' : X.Pt} {s : Jet x y} {t : Jet x' y'}
    (h : s.Same t) :
    s.test = t.test ∧ s.scm ≍ t.scm ∧ s.left ≍ t.left ∧ s.right ≍ t.right := by
  obtain ⟨rfl, rfl, h⟩ := h
  cases h
  simp

private theorem common (pb : PB a b f g) {u v : P.Pt}
    (s : Jet (a u) (a v)) (t : Jet (b u) (b v))
    (h : (s.map f).Same (t.map g)) :
    Nonempty (Jet u v) := by
  obtain ⟨c, y, l, r, yl, yr, loc⟩ := s
  obtain ⟨d, z, l', r', zl, zr, _⟩ := t
  obtain ⟨e, w, el, er⟩ := compatible h
  change c = d at e
  subst d
  have : l = l' := eq_of_heq el
  have : r = r' := eq_of_heq er
  subst l' r'
  obtain ⟨m, ma, mb⟩ := pb.scm.exists_lift y z (eq_of_heq w)
  refine ⟨c, m, l, r, pb.scm.hom_ext ?_ ?_, pb.scm.hom_ext ?_ ?_, loc⟩
  · rw [Category.assoc, ma, yl, Land.apply_scm]
  · rw [Category.assoc, mb, zl, Land.apply_scm]
  · rw [Category.assoc, ma, yr, Land.apply_scm]
  · rw [Category.assoc, mb, zr, Land.apply_scm]

variable {A : Box X}

private theorem propagate {f g : Y ⟶ X} (e : f = g)
    {s t} (hs : A.Gl f s) (ht : A.Gl g t)
    {y z} (r : Jet y z) (hy : s y ≍ t y) :
    s z ≍ t z := by
  subst g
  exact hs.sep_eq ht (fun y => ∀ z, Jet y z → s z ≍ t z)
    (fun _ _ et h y => jet_ind_aux et y _ fun z _ => heq_of_eq (h z))
    y (eq_of_heq hy) z r

private theorem compare (hf : Et f) {s t} (hs : A.Gl f s) (ht : A.Gl g t)
    {y y' z z'} (r : Jet y y') (p : Jet z z')
    (h : (r.map f).Same (p.map g))
    (hy : s y ≍ t z) :
    s y' ≍ t z' := by
  obtain ⟨P, a, b, pb⟩ := hf.ft.pb g
  obtain ⟨u, rfl, rfl⟩ := pb.exists_pt _ _ h.src
  obtain ⟨v, rfl, rfl⟩ := pb.exists_pt _ _ h.tgt
  obtain ⟨q⟩ := common pb r p h
  exact propagate pb.w (hs.res a) (ht.res b) q hy

variable (A)

private theorem place (x : X.Pt) (α : A.stalk x) :
    ∀ y (p : Jet x y), ∃ β : A.stalk y,
      ∀ ⦃Y⦄ (f : Y ⟶ X) s, A.Gl f s → ∀ a b (r : Jet a b),
        p.Same (r.map f) → (α ≍ s a) → β ≍ s b := by
  induction x, α using germ_ind with
  | k f hf s hs a =>
    apply jet_ind_aux hf a
    exact fun b p => ⟨s b, fun _ _ _ ht _ _ r => compare hf hs ht p r⟩

section

variable (r : ∀ ⦃x y⦄, Jet x y → A.stalk x → A.stalk y)
  (h : ∀ ⦃Y⦄ (f : Y ⟶ X) s, A.Gl f s →
    ∀ a b (t : Jet a b), r (t.map f) (s a) = s b)

include h

private theorem addition (x) (α : A.stalk x) :
    ∀ β y (p : Jet x y), r p (α + β) = r p α + r p β := by
  induction x, α using germ_ind with
  | k f hf s hs a =>
    revert a
    refine A.realize f _ ?_
    intro Z g hg t ht b
    refine jet_ind_aux (hg.comp hf) b _ (fun c p => ?_)
    exact (h _ _ ((hs.res g).add ht) b c p).trans
      (congrArg₂ (· + ·) (h _ _ (hs.res g) b c p) (h _ _ ht b c p)).symm

private theorem unary (x) (α : A.stalk x) :
    ∀ y (p : Jet x y),
      (A.stalk y).d (r p α) = r p ((A.stalk x).d α) ∧
      ∀ i, (A.stalk y).part i (r p α) = r p ((A.stalk x).part i α) := by
  induction x, α using germ_ind with
  | k f hf s hs a =>
    apply jet_ind_aux hf a
    intro b p
    rw [h f s hs]
    exact ⟨(h f _ hs.d _ _ p).symm, fun i => (h f _ (hs.part i) _ _ p).symm⟩

end

public theorem flight_aux (A : Box X) :
    ∃ φ : ∀ ⦃x y⦄, Jet x y → (A.stalk x).Hom (A.stalk y),
      ∀ ⦃Y⦄ (f : Y ⟶ X) s, A.Gl f s →
        ∀ a b (t : Jet a b), φ (t.map f) (s a) = s b := by
  choose R h using place A
  let r ⦃x y⦄ (p : Jet x y) α := R x α y p
  have hr : ∀ ⦃Y⦄ (f : Y ⟶ X) s, A.Gl f s →
      ∀ a b (t : Jet a b), r (t.map f) (s a) = s b :=
    fun _ f s hs _ _ t => eq_of_heq (h _ _ _ _ f s hs _ _ t (.refl _) .rfl)
  let m {x y} (p : Jet x y) : A.stalk x →+ A.stalk y :=
    { toFun := r p
      map_add' := fun α β => addition A r hr x α β y p
      map_zero' := by simpa using addition A r hr x 0 0 y p }
  exact ⟨fun x y p => .mkZero (m p) (.of_part fun i α => (unary A r hr x α y p).2 i)
    (fun α => (unary A r hr x α y p).1), hr⟩

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
