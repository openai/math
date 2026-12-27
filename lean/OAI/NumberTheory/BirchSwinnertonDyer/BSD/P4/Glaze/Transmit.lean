module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Aria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Reed

/-!
# Tuning the Betti comparison

Follow the right leg of the zigzag. The mark after comparison
still has a relative cycle formula with the desired Betti lift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze

open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Common Strict Reverb Splice P3.Paired

/-- A mark at the bend represented there; follow both legs. -/
lemma across
    {J : Type} [Finite J] {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {φ : C ⥤ D} [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]
    {X E : Plumb J C} {X' E' : Plumb J D}
    (s : Seam φ X X') (i : s.Z ⟶ E) (j : X' ⟶ E') (g : (Plumb.map φ).obj E ⟶ E')
    (h : (Plumb.map φ).map i ≫ g = s.right ≫ j)
    {R : C} {b : R ⟶ E.B.X 0} {a : R ⟶ X.D.homology 1}
    (r : ∃ c, c ≫ homologyMap s.left.D 1 = a ∧ ∃ x, Writes (𝟭 C) i.rail x b c)
    {U : D} {b' : U ⟶ E'.B.X 0} (e : U ⟶ φ.obj R)
    (h' : b' = e ≫ φ.map b ≫ g.B.f 0) :
    ∃ y, Writes (𝟭 D) j.rail y b' (e ≫ φ.map a ≫ (s.cmp .D 1 le_rfl).hom) := by
  obtain ⟨c, rfl, x, hx⟩ := r
  have left : φ.map (homologyMap s.left.D 1) ≫ (s.cmp .D 1 le_rfl).hom =
      overH φ (Plumb.over φ s.right .D) 1 := s.via .D 1 le_rfl
  rw [φ.map_comp, assoc, left, h']
  exact ⟨_, ((hx.forward φ).over φ _ _ h).comp e⟩

open Opposite

variable {p : Nat.Primes} {S : Finset Nat.Primes}
variable {A D R₀ : Type*} [Category* A] [Abelian A] [Category* D] [Abelian D]
  [Category* R₀] [Preadditive R₀]
  {W : ModuleCat.{0} ℤ ⥤ A} {y : A ⥤ D}
  [W.Additive] [y.Additive] [y.Faithful]
  [HasCountableLimits A] [HasLimitsOfShape ℕᵒᵖ D]
  {σ : Signal S W y} {u : Spread p W}
  (π : Pact σ u)
  {L : Lantern R₀ S A}
  {Y : Primary} (m : Marking Y) (hp : p ∈ S)
  (f : Y.obj.Flow)
  {hY : Y.obj.Small S p} {hE : m.E.obj.Small S p}
  {P P' : Pair R₀ ℤ}
  (gY : Guide σ L hY P) (gE : Guide σ L hE P')

lemma transmits (w : P ⟶ P')
    (hh : gY.Square gE m.ι.hom w) {b} (hb : gE.Ink m b) :
    ∃ x, Writes (𝟭 A) (L.scene.map w).rail x b
      (u.root.hom ≫ u.U.map (bit ((Y.obj.sloop hY).kd 1 (m.xi f hp hY))) ≫
       ((gY.seam π).cmp .D 1 le_rfl).hom) :=
  across (gY.seam π)
    ((Plumb.ambient S _ (Ref.canon ℚ)).map (m.ι.hom.repS hY hE))
    _ (π.ev gE.track)
    (π.natural (T := gY.track) (T' := gE.track) _ _ _ (fun _ => L.cone_naturality ..) hh)
    (aria m hY hE f hp) _
    (Test.unique _ _ _ gE.conv.B _ (m.aural p) _ _ hb (π.point_B gE.track (m.aural p)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
