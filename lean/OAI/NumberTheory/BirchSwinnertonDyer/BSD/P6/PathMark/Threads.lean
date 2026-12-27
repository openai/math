module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Joist

/-!
Stitch on vertices and loops.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark

open BSD.Plate Dia Character

variable {S T : QP ℚ} {r s : ℕ} {d e : ℤ}

open Paint Joist
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']

namespace Character

open Rim

abbrev nod (X : C) : Tile (Rim X) :=
  ⟨0,(Functor.const _).obj ⟨X,𝟙 X⟩⟩

@[instance_reducible]
def drop (X : C) : Skirt C where
  D := of X
  tag _ := nod X
  degree _ := rfl
  fits _ := rfl

abbrev speck (X : C) : (drop X).D.Ink 0 := click.id

theorem spot_sample (X : C) :
    spot X = (drop X).sample 0 (speck X) := by
  rw [Skirt.sample_apply,hook_zero,Int.cast_one,one_smul,spot]
  exact congrArg _ (Subtype.ext (rice_single _).symm)

theorem drop_ends (X : C) : (drop X).ends = click.id :=
  Coda.ext _ _ (fun i => ((drop X).val_ends i).trans rfl)

variable {X : C} (e : X ≅ X)

abbrev ride : spring.Obj ⥤ C := loop e.hom (𝟙 X)

abbrev trip : Tile (Rim X) := crown ⟨1,traceEdge e⟩

theorem rake_trip :
    rake (trip e) =
      Word.single (turn e.hom (nod X)) - Word.single (turn (𝟙 X) (nod X)) := by
  rw [turn_id]
  change rake ⟨1,(trip e).p⟩ = _
  rw [rake]
  have h : (⟨0,pin (0:Fin 1) 1 ⋙ (trip e).p⟩ : Tile (Rim X)) =
      turn e.hom (nod X) :=
    heap_inj (weave _ (Category.comp_id e.hom).symm)
  simp
  rw [h]
  rfl

@[instance_reducible]
def lasso : Skirt C where
  D := spring.dia.map (ride e)
  tag
    | .src => trip e
    | .tgt _ => nod X
  degree
    | .src => rfl
    | .tgt _ => rfl
  fits
    | .src => (rake_trip e).symm
    | .tgt _ => rfl

theorem lasso_ends : (lasso e).ends = spring.coda :=
  Coda.ext _ _ (fun i => ((lasso e).val_ends i).trans (by cases i <;> rfl))

theorem lasso_skein :
    ((lasso e).skein 1 swing).val = edge e :=
  rice_single _

theorem spin_sample :
    spin e = (lasso e).sample 1 swing - (lasso (.refl X)).sample 1 swing := by
  rw [Skirt.sample_apply,Skirt.sample_apply,hook_one,Int.cast_one,one_smul,one_smul,
    ← map_sub,spin]
  apply congrArg _
  apply Subtype.ext
  exact congrArg₂ (· - ·) (lasso_skein _).symm (lasso_skein _).symm

theorem ride_refl (X : C) : ride (.refl X) = spring.cst X :=
  Functor.hext (fun i => by cases i <;> rfl)
    (fun i _ f => by cases f with | id => cases i <;> rfl | plus => rfl | minus => rfl)

end Character

namespace VRep.Rank

variable {F : VRep (still C S)} (g : F.Rank r)

theorem dress_spot (X : C) :
    g.dress (spot X) = g.chi (of X) ≫ᵐ M.top S := by
  rw [spot_sample,dress_sample,drop_ends,stitch,← Coda.pin_top]
  change (of S).id.m ≫ᵐ _ ≫ᵐ (of S).id.m ≫ᵐ _ = _
  rw [Hom.m_id,M.id_comp,M.id_comp]; rfl

variable {X : C} (e : X ≅ X)

theorem dress_lasso :
    g.dress ((lasso e).sample 1 swing) =
      (g.pre (ride e)).stitch swing spring.coda := by
  rw [dress_sample,lasso_ends]; rfl

theorem dress_spin :
    g.dress (spin e) = (g.pre (ride e)).stitch swing spring.coda := by
  rw [spin_sample,map_sub,dress_lasso,dress_lasso,ride_refl,sub_eq_self]
  exact stitch_constant (d:=1) swing spring.coda
    (g.pre ((Functor.const (Discrete Unit)).obj X)) one_ne_zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Rank
