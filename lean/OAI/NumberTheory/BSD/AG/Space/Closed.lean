module
public import OAI.NumberTheory.BSD.AG.Space.Affine

/-!
# Closed loci

Here these are subspaces defined by ordinary ideals of global functions.
Note that their image on test points need not itself be topologically
closed: it requires vanishing in the test ring, not just in the residue
field.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG
open Function

variable {X Y : Space} {R : LR}

theorem O.naturality (s : O X) {R T : LR} (i : R →+* T) (x : X R) :
    s.val (X.map (S := T) i x) = i (s.val x) := by
  have h := ((test x).apply_eval s (show Spec R T from i)).symm
  rw [Hom.eval_test] at h
  exact h

@[implicit_reducible] def closedPiece (I : Ideal (O X)) : Piece X where
  has x := ∀ s ∈ I, s.val x = 0
  stable {R T x} h i s hs := (s.naturality (T := T) i x).trans (by rw [h s hs,map_zero])

@[implicit_reducible] def zeroLocus (s : O X) : Piece X where
  has x := s.val x = 0
  stable {R T x} h i := (s.naturality (T := T) i x).trans (by rw [h,map_zero])

theorem Piece.ext {u v : Piece X}
    (h : ∀ {R : LR} (x : X R), u.has x ↔ v.has x) : u = v := by
  cases u; cases v; congr
  exact funext fun _ => funext fun x => propext (h x)


theorem closedPiece.has_iff {I : Ideal (O X)} {x : X R} :
    (closedPiece I).has x ↔ I ≤ RingHom.ker (O.eval x) :=
  ⟨fun h s hs => h s hs, fun h _ hs => h hs⟩

theorem zeroLocus_eq (s : O X) : zeroLocus s = closedPiece (Ideal.span {s}) :=
  Piece.ext fun x => ((closedPiece.has_iff (x := x) (I := Ideal.span {s})).trans (Ideal.span_singleton_le_iff_mem _)).symm

namespace closedPiece
variable (I : Ideal (O X))

theorem le_ker : I ≤ RingHom.ker (closedPiece I).incl.reg :=
  fun s hs => O.ext (Val.ext _ _ fun x => x.property s hs)

def reg : O X ⧸ I →+* O (closedPiece I).space :=
  Ideal.Quotient.lift _ _ (fun _ hs => le_ker I hs)

theorem reg_mk : (reg I).comp (Ideal.Quotient.mk I) = (closedPiece I).incl.reg := rfl

variable [Affine X]

private theorem repr :
    Affine (closedPiece I).space ∧ Bijective (reg I) := by
  have : Small.{0} (O X ⧸ I) :=
    small_of_surjective (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  apply Affine.of_repr
  intro T i
  obtain ⟨f,hf⟩ := Affine.reg_surjective (i.comp (Ideal.Quotient.mk I))
  have h {R} (x : T R) : (closedPiece I).has (f x) := by
    intro s hs
    change (f.reg s).val x = 0
    rw [hf,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hs,map_zero]
    rfl

  refine ⟨(closedPiece I).lift f h, RingHom.ext ?_,?_⟩
  · intro a
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun hf s
  · intro g hg
    apply (closedPiece I).isEmbedding_incl.cancel
    apply Affine.reg_injective
    change g.reg.comp (closedPiece I).incl.reg = f.reg
    change g.reg.comp (reg I) = _ at hg
    rw [← reg_mk,← RingHom.comp_assoc,hg,hf]

instance : Affine (closedPiece I).space := (repr I).1

theorem reg_bijective : Bijective (reg I) := (repr I).2

theorem surjective : Surjective (closedPiece I).incl.reg :=
  (reg_bijective I).2.comp Ideal.Quotient.mk_surjective

theorem ker : RingHom.ker (closedPiece I).incl.reg = I := by
  refine le_antisymm ?_ (le_ker I)
  intro s hs
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((reg_bijective I).1 (by rw [map_zero]; exact hs))

end closedPiece

@[implicit_reducible] def closedPiece.pull (f : Hom X Y) (I : Ideal (O Y)) :
    Hom (closedPiece (I.map f.reg)).space (closedPiece I).space :=
  (closedPiece I).lift (f.comp (closedPiece (I.map f.reg)).incl)
    (fun x s hs => x.property (f.reg s) (Ideal.mem_map_of_mem _ hs))

theorem closedPiece.cart (f : Hom X Y) (I : Ideal (O Y)) :
    Cart (closedPiece (I.map f.reg)).incl (closedPiece.pull f I) f (closedPiece I).incl :=
  Cart.of_point rfl
    (fun x y e =>
      have h : (closedPiece I).has (f x) := by rw [e]; exact y.property
      ⟨⟨x,has_iff.mpr (Ideal.map_le_iff_le_comap.mpr (fun s hs => h s hs))⟩,
       rfl,Subtype.ext e⟩)
    (fun _ _ e _ => Subtype.ext e)
    (fun _ h _ => h)

theorem closedPiece.isAff (I : Ideal (O X)) : (closedPiece I).incl.IsAff := by
  intro A _ f
  obtain ⟨_,he,_⟩ := (cart f I).unique_iso (FP.cart _ _)
  exact he.affine

namespace zeroLocus
variable (s : O X)


@[implicit_reducible] def pull (f : Hom X Y) (t : O Y) :
    Hom (zeroLocus (f.reg t)).space (zeroLocus t).space :=
  (zeroLocus t).lift (f.comp (zeroLocus (f.reg t)).incl)
    (fun x => x.property)

theorem cart (f : Hom X Y) (t : O Y) :
    Cart (zeroLocus (f.reg t)).incl (pull f t) f (zeroLocus t).incl :=
  Cart.of_point rfl
    (fun x y e =>
      have h : (zeroLocus t).has (f x) := by rw [e]; exact y.property
      ⟨⟨x,h⟩,rfl,Subtype.ext e⟩)
    (fun _ _ e _ => Subtype.ext e)
    (fun _ h _ => h)

theorem isAff : (zeroLocus s).incl.IsAff := by rw [zeroLocus_eq]; exact closedPiece.isAff _

variable [Affine X]

instance : Affine (zeroLocus s).space := Hom.IsAff.affine (isAff s)

theorem surjective : Surjective (zeroLocus s).incl.reg := by
  rw [zeroLocus_eq]
  exact closedPiece.surjective _

theorem ker : RingHom.ker (zeroLocus s).incl.reg = Ideal.span {s} := by
  rw [zeroLocus_eq,closedPiece.ker]

theorem reg_eq_zero_iff (t : O X) :
    (zeroLocus s).incl.reg t = 0 ↔ s ∣ t := by
  change t ∈ RingHom.ker (zeroLocus s).incl.reg ↔ _
  rw [ker,Ideal.mem_span_singleton]

end zeroLocus
end OAI.NumberTheory.BSD.AG
