module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Boundary
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.ChartDense
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Grid

/-! The origin is a Cartier divisor. Same for relative graph divisors. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space CategoryTheory

variable (E : Curve) (A : Type) [CommRing A]

theorem cartier_sz : (E.X A).Cartier (E.sz A) := by
  intro R P
  obtain ⟨S,_,g,Q,hg,_,h,hz⟩ := reg_lift P
  exact ⟨S,Q,g,hg,h,isRegular_iff_mem_nonZeroDivisors.mpr hz⟩

theorem divisor_origin : Divisor (E.sz A) (E.origin A) where
  cartier := E.cartier_sz A
  injective _ _ _ _ := rfl
  image P := P.z_eq_zero.trans
    ⟨fun h => ⟨(),h.symm⟩, fun ⟨_,e⟩ => e.symm⟩

theorem cartier_sz_fst (Y : Space A) :
    ((E.X A).prod Y).Cartier ((fst _ _).comap (E.sz A)) := by
  rintro R ⟨P,y⟩
  obtain ⟨S,i,g,Q,hg,he,h,hz⟩ := reg_lift P
  exact ⟨S,(Q,Y.mapOne i y),g,hg, Prod.ext h (show Y.mapOne g (Y.mapOne i y) = y by
    rw [← mapOne_comp, he, mapOne_id]), isRegular_iff_mem_nonZeroDivisors.mpr hz⟩

variable {E A} [E.Smooth A]

theorem divisor_graph {Y : Space A} (p : Y ⟶ E.X A) :
    Divisor ((fst _ _ - snd _ _ ≫ p).comap (E.sz A)) (p.pair (𝟙 Y)) where
  cartier := by
    let Z := (E.X A).prod Y
    let e : Z ≅ Z :=
      { hom := (fst _ _ - snd _ _ ≫ p).pair (snd _ _)
        inv := (fst _ _ + snd _ _ ≫ p).pair (snd _ _)
        hom_inv_id := Hom.ext _ _ fun z => Prod.ext (sub_add_cancel z.1 (p z.2)) rfl
        inv_hom_id := Hom.ext _ _ fun z => Prod.ext (add_sub_cancel_right z.1 (p z.2)) rfl }
    exact (E.cartier_sz_fst A Y).iso e
  injective _ _ _ h := congrArg Prod.snd h
  image z := by
    rcases z with ⟨x,y⟩
    have iff : (x - p y).z = 0 ↔ x - p y = 0 := Proj.z_eq_zero _
    refine iff.trans (sub_eq_zero.trans ?_)
    constructor
    · rintro rfl
      exact ⟨_,rfl⟩
    · rintro ⟨y',h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl

theorem divisor_point (p : pt A ⟶ E.X A) :
    Divisor ((𝟙 _ - (E.X A).toPt ≫ p).comap (E.sz A)) p where
  cartier := by
    let e : E.X A ≅ E.X A :=
      { hom := 𝟙 _ - (E.X A).toPt ≫ p
        inv := 𝟙 _ + (E.X A).toPt ≫ p
        hom_inv_id := Hom.ext _ _ fun z => sub_add_cancel z (p ())
        inv_hom_id := Hom.ext _ _ fun z => add_sub_cancel_right z (p ()) }
    exact (E.cartier_sz A).iso e
  injective _ _ _ _ := rfl
  image x := by
    have iff : (x - p ()).z = 0 ↔ x - p () = 0 := Proj.z_eq_zero _
    exact iff.trans (sub_eq_zero.trans
      ⟨fun h => ⟨_,h.symm⟩, fun ⟨_,h⟩ => h.symm⟩)

end OAI.NumberTheory.BSD.RADCOM.Curve
