module

public import OAI.NumberTheory.Langlands.ED.Mix.Template
public import OAI.NumberTheory.Langlands.ED.Mix.Grid
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.PencilBasic

/-! # Two-entry sequences, changing coordinates at the middle term -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith Mor
open scoped Ac

variable {R : Arith} {s : Scalar R} {X Y Z : R.B}

private def boolIso (X : R.B) : IsoA (bip X X) (repeatObj Bool X) where
  hom := bip.desc (bipro.incl (fun _ => X) false) (bipro.incl (fun _ => X) true)
  inv := bip.lift (bipro.proj _ false) (bipro.proj _ true)
  hom_inv := by
    apply bip.ext_out <;> apply bip.ext_in <;>
      simp [bipro.incl_proj_ne]
  inv_hom := by
    refine bipro.ext_out ?_
    rintro (_|_)
    · have h : bipro.incl (fun _ => X) false ≫ₐ bip.lift (bipro.proj _ false)
          (bipro.proj _ true) = bip.inl := by
        apply bip.ext_in <;> simp [bipro.incl_proj_ne]
      rw [← Mor.seq_assoc, h]
      simp
    · have h : bipro.incl (fun _ => X) true ≫ₐ bip.lift (bipro.proj _ false)
          (bipro.proj _ true) = bip.inr := by
        apply bip.ext_in <;> simp [bipro.incl_proj_ne]
      rw [← Mor.seq_assoc, h]
      simp

private theorem bool_short (hs : s.target.Effective)
    (f : Bool → Mor X Y) (g : Bool → Mor Y Z)
    (h : s.target.short (bip.lift (f false) (f true)) (bip.desc (g false) (g true))) :
    short (column f) (line g) := by
  change s.target.short _ _
  apply hs.iso h (.refl _) (boolIso _) (.refl _)
  · apply (boolIso _).inv_isIso.cancel_right.mp
    simp only [Mor.seq_assoc, IsoA.hom_inv, seq_aid]
    apply bip.ext_in <;> simp [column, boolIso]
  · apply bip.ext_out <;> simp [line, boolIso]

variable [Division] [PencilExtension.{0}] {d : Type} [Fintype d] {W V : Width d}
variable {A : Diagram d R.B}

theorem shape_short (hs : s.target.Effective) (ha : IsPencil s.target Set.univ A)
    {x : d → GaussRat} (h : W + twice x = V) (i : IsoA (A V) Y) :
    short
      (column fun b => A.map (inArrow x h b) ≫ₐ i.hom)
      (line fun b => i.inv ≫ₐ A.map (outArrow V x b)) := by
  subst V
  apply bool_short hs
  apply hs.iso_bip (ha.pencil_sq hs (Set.mem_univ W) x trivial trivial)
    (.refl _) i (.refl _)
  all_goals simp [inArrow, outArrow, Division.castArrow]
  rw [ha.neg trivial trivial]

theorem shape_hard (hs : s.target.Effective) (ha : IsPencil s.target Set.univ A)
    {x : d → GaussRat} (h : W + twice x = V) (i : IsoA (A V) Y) :
    hard (column fun b => A.map (inArrow x h b) ≫ₐ i.hom) := by
  have hb (X : R.B) : IsBundle (R.obj X) := Bundle.isBundle _
  exact (shape_short hs ha h i).satMono

end OAI.NumberTheory.Langlands.ED.Mix
