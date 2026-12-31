module

public import OAI.NumberTheory.Langlands.Soft
public import OAI.NumberTheory.Langlands.DG.Mist
import OAI.NumberTheory.Langlands.PerformanceRuffle
import OAI.NumberTheory.Langlands.DG.GermFamily.Silence
public import OAI.CategoryTheory.Langlands.StaticAll.Static
import Mathlib.Data.DFinsupp.Encodable

/-!
# Diagonal into a countably complete mist is sealing-ready
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Mist

open CategoryTheory.Langlands

open _root_.CategoryTheory Filter

private def tag {Q : Graph} {i j : Q.Obj} : Q.Cell i j → Option (Q.edge i j)
  | .pt _ => none
  | .edge e => some e

private theorem edgeCount (Q : Graph) {i j : Q.Obj} (h : Countable (Q.edge i j)) :
    Countable (Q.shape.edge i j) := by
  have a : Function.Injective (tag (Q := Q) (i := i) (j := j)) := by
    rintro (_ | _) (_ | _) h <;> cases h <;> rfl
  have : Countable (Q.Cell i j) := a.countable
  exact inferInstanceAs (Countable (Π₀ _ : Q.Cell i j, ℚ))

private theorem littleSeq : seq.Little where
  obj := inferInstanceAs (Countable ℕ)
  edge i j := by
    have : Subsingleton (SeqEdge i j) := ⟨fun x y => by cases x; cases y; rfl⟩
    exact edgeCount seqGraph (inferInstanceAs (Countable (SeqEdge i j)))

private theorem littleTwr : twr.Little where
  obj := inferInstanceAs (Countable ℕ)
  edge i j := by
    have : Subsingleton (TwrEdge i j) := ⟨fun x y => by cases x; cases y; rfl⟩
    exact edgeCount twrGraph (inferInstanceAs (Countable (TwrEdge i j)))

variable (p : Mist) {D : DGCat.{0}} [Stable D]

def fluff {x y : D.Obj} (u : p.I → (x ≅ y)) :
    (p.melt D).ob x ≅ (p.melt D).ob y :=
  (p.mixIso (D := D) (x := x) (y := y) (fun i => acIso (u i))).untri

theorem fluff_square {x y x' y' : D.Obj}
    (a : p.I → (x ≅ x')) (b : p.I → (y ≅ y'))
    (f : x ⟶ y) (g : x' ⟶ y')
    (h : ∀ᶠ i in p.l, f ≫ (b i).hom = (a i).hom ≫ g) :
    (p.melt D).h.map f ≫ (p.fluff b).hom = (p.fluff a).hom ≫ (p.melt D).h.map g := by
  unfold melt
  rw [Strict.enh_h_map,Strict.enh_h_map]
  exact p.mixIso_square (D := D) (f := fun i => acIso (a i))
    (g := fun i => acIso (b i)) (a := f) (b := g) h

private theorem deFluff {x y : D.Obj} (u : (p.melt D).ob x ≅ (p.melt D).ob y) :
    ∃ a : p.I → (x ≅ y), (p.fluff a).hom = u.hom := by
  obtain ⟨a,h⟩ := p.surf_iso (D := D) (x := x) (y := y) (acIso u)
  exact ⟨fun i => IsoA.untri (C := D.triCat) (a i),h⟩

theorem soft : (p.melt D).Soft where
  conservative := by
    constructor
    intro x y f h
    unfold melt mist at h
    rw [Strict.enh_h_map, Strict.comp_h_map] at h
    obtain ⟨i,g⟩ := ((p.s D).reflect_iso _ h).exists
    rw [p.pack_const, p.peek] at g
    exact g
  nullSeq h := by
    rw [melt, Strict.enh_comp]
    exact (p.s D).diagonalSeq h
  nullTwr h := by
    rw [melt, Strict.enh_comp]
    exact (p.s D).diagonalTwr h
  seqReflect := by
    intros x y
    rw [melt, Strict.enh_comp, Strict.enh_comp]
    exact (p.s D).from_diagonal_post littleSeq
  twrReflect := by
    intros x y
    rw [melt, Strict.enh_comp, Strict.enh_comp]
    exact (p.s D).from_diagonal_post littleTwr
  square f g h b := by
    obtain ⟨c,k⟩ := deFluff p b
    choose a ha using fun i => h (c i)
    exact ⟨p.fluff a, by rw [← k]; exact p.fluff_square a c f g (.of_forall ha)⟩

private theorem ofBlend {x y : D.Obj} {f g : p.I → (x ⟶ y)} (e : p.blend f = p.blend g) :
    ∀ᶠ i in p.l, f i = g i :=
  p.of_mix (D := D) (x := x) (y := y) (f := f) (g := g) e

theorem meltStatic (F : D.Obj ⥤ D.Obj)
    (e : (p.melt D).h ≅ F ⋙ (p.melt D).h) : StaticAll F := by
  have := p.proper
  have := p.inter
  choose u t using fun x : D.Obj => deFluff p (x := x) (y := F.obj x) (e.app x)
  change ∀ x, p.blend (fun i => (u x i).hom) = e.hom.app x at t
  intro I _ _ _ z
  have h : ∀ᶠ i in p.l, ∀ a b : I, ∀ f : a ⟶ b,
      z.map f ≫ (u (z.obj b) i).hom = (u (z.obj a) i).hom ≫ F.map (z.map f) := by
    refine eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun b =>
      eventually_countable_forall.mpr fun f => ?_
    let w := z.map f
    have n : (p.melt D).h.map w ≫ e.hom.app _ = e.hom.app _ ≫ (p.melt D).h.map (F.map w) :=
      e.hom.naturality w
    unfold melt at n
    rw [Strict.enh_h_map, Strict.enh_h_map, ← t, ← t, blend_const, blend_const] at n
    erw [blend_comp, blend_comp] at n
    exact ofBlend p n
  obtain ⟨i,hi⟩ := h.exists
  exact ⟨NatIso.ofComponents (fun a => u (z.obj a) i) (fun f => hi _ _ f)⟩

end OAI.NumberTheory.Langlands.DG.Mist
