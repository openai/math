module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Hilbert

/-! # Reformulating the Hilbert unobstructedness test. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open SFT

variable {B A k : Type} [CommRing B] [CommRing A] [Field k] [IsLocalRing B]
    {s : Step B A k}

def TestFiber (s : Step B A k) {Y : SchFT B} {Z : SchFT k} (i : Z.X ⟶ Y.X) : Prop :=
  ∀ {U : SchFT A} [Flat U.π] (j : U.X ⟶ Y.X) [IsClosedImmersion j]
    (_ : j ≫ Y.π = U.π ≫ Sp.map s.q)
    (z : Cart (Sp.map s.r) Z U)
    (_ : z.hom ≫ j = i), Liftable s.q j

variable {R S : Type} [CommRing R] [CommRing S] {p : R →+* S}

lemma Liftable.pre {X X' : SchFT S} {Y : SchFT R} {i : X.X ⟶ Y.X}
    (h : Liftable p i) (e : X' ≅ X) : Liftable p (e.hom.hom ≫ i) := by
  obtain ⟨V,j,c,rfl,cl,fl⟩ := h
  exact ⟨V,j,((Cart.ofIso e).comp c).cast (Category.id_comp _), Category.assoc .., cl,fl⟩

lemma Liftable.post {X : SchFT S} {Y Y' : SchFT R} {i : X.X ⟶ Y.X}
    (h : Liftable p i) (e : Y ≅ Y') : Liftable p (i ≫ e.hom.hom) := by
  obtain ⟨V,j,c,rfl,cl,fl⟩ := h
  exact ⟨V,j ≫ e.hom,c,(Category.assoc ..).symm, by rw [comp_hom]; infer_instance,fl⟩

lemma unob {X : SchFT S} {Y : SchFT R} {i : X.X ⟶ Y.X}
    (h : ∀ {B A k : Type} [CommRing B] [CommRing A] [Field k] [IsArtinianRing B]
      [IsLocalRing B] [IsArtinianRing A] [IsLocalRing A]
      (s : Step B A k) (b : R →+* B) (a : S →+* k)
      (_ : Sp.map s.ρ ≫ Sp.map b = Sp.map a ≫ Sp.map p),
      ∃ (W : SchFT B) (g : Cart (Sp.map b) W Y)
        (Z : SchFT k) (f : Cart (Sp.map a) Z X) (d : Z.X ⟶ W.X),
        d ≫ W.π = Z.π ≫ Sp.map s.ρ ∧ d ≫ g.hom = f.hom ≫ i ∧ TestFiber s d) :
    Unobstructed p i := by
  intro B A k _ _ _ _ _ _ _ s b a sq W' g' U _ j _ w Z' z f' e
  obtain ⟨W,g,Z,f,d,w',r,t⟩ := h s b a (by rw [← Sp.map_comp,← Sp.map_comp,sq])
  let c := ((Cart.ofIso (f.iso f')).comp z).cast (Category.id_comp _)
  have v : (j ≫ (g'.iso g).hom.hom) ≫ W.π = U.π ≫ Sp.map s.q := by
    rw [Category.assoc,(g'.iso g).hom.over,w]
  have k := t _ v c (g.pb.hom_ext (by
      change (((f.iso f').hom.hom ≫ z.hom) ≫ _) ≫ _ = _
      simp only [Category.assoc, Cart.iso_hom,e,Cart.iso_hom_assoc,r])
    (by rw [Category.assoc,v, ← Category.assoc,c.over, Category.assoc,
      w',Step.ρ,Sp.map_comp]))
  simpa using k.post (g'.iso g).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
