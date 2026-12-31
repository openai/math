module

public import OAI.NumberTheory.Langlands.ED.Family
public import OAI.NumberTheory.Langlands.ED.BoxBasic
public import OAI.NumberTheory.Langlands.ED.PencilPath
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFExact

/-!
# Extending arrows along box products
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {s : Scalar R}
variable [Division] {d e : Type} [Fintype d] [Fintype e]
variable {A B : Diagram d R.B} {H : Diagram e R.B}
variable {X Y : Diagram (d ⊕ e) R.B} {D E F : Set (Width d)}
variable (hx : IsPencil s.target (joint D Set.univ) X)
variable (hy : IsPencil s.target (joint D Set.univ) Y)
variable (i : Splitting (tensorBi R.B) E Set.univ A H X)
variable (j : Splitting (tensorBi R.B) F Set.univ B H Y)

variable [Division.Laws] [PencilExtension.{0}]
include hx hy in
public lemma extend_fix (hs : s.Valid) (hd : IsDomain D) (h : D ⊆ E) (k : D ⊆ F)
    {a} (ha : A.Natural B D a) :
    ∃ f, X.Natural Y (joint D Set.univ) f ∧ ∀ W (w : W ∈ D) V,
      Fits (i.iso (h w) trivial) (j.iso (k w) trivial)
        (f (W.sum V)) (a W ▷ₐ H V) := by
  let v (W) (w : W ∈ D) (V) (_ : V ∈ Set.univ) : Mor (X (W.sum V)) (Y (W.sum V)) :=
    (i.iso (h w) trivial).hom ≫ₐ a W ▷ₐ H V ≫ₐ (j.iso (k w) trivial).inv
  have hv (W w V) : Fits (i.iso (h w) trivial) (j.iso (k w) trivial)
      (v W w V trivial) (a W ▷ₐ H V) := by
    unfold Fits v
    erw [Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  obtain ⟨f,hf,c⟩ := joint_full hs.effective hd IsDomain.univ hx hy v (by
    intro W W' V V' w w' l l' x y
    refine ((i.fits (h w) (h w') l l' x y).seq (hv W' w' V')).eq_left ?_
    have t := (hv _ w _).seq (j.fits (k w) (k w') l l' x y)
    convert t using 1
    change ((A.map x) ⊗ₐ H.map y) ≫ₐ (a W' ⊗ₐ aid _) =
      (a W ⊗ₐ aid _) ≫ₐ (B.map x ⊗ₐ H.map y)
    rw [tMap_seq_tMap,tMap_seq_tMap,Mor.aid_seq,Mor.seq_aid,ha w w' x])
  exact ⟨f,hf,fun W w V => by rw [c W w V trivial]; exact hv W w V⟩

omit [Division] [Division.Laws] [PencilExtension] in
public lemma Fits.epic_back {C : Ac} [Abel C] {A B A' B' : C}
    {f : Mor A B} {g : Mor A' B'} {i j} (h : Fits i j f g) (k : g.Epic) :
    f.Epic := Mor.Epic.of_seq (h.symm.eq ▸ k.seq j.inv_epic : (i.inv ≫ₐ f).Epic)

include hy in
omit [Division.Laws] in
public lemma epic_fix (hs : s.Valid) (hd : Upper D) (h : D ⊆ E) (k : D ⊆ F)
    {a : ∀ W, Mor (A W) (B W)} (ha : ∀ W ∈ D, (R.obj.map (a W)).Epic)
    {f} (hf : X.Natural Y (joint D Set.univ) f)
    (e : ∀ W (w : W ∈ D) V, Fits (i.iso (h w) trivial) (j.iso (k w) trivial)
      (f (W.sum V)) (a W ▷ₐ H V)) :
    ∀ U ∈ joint D Set.univ, (R.obj.map (f U)).Epic := by
  intro U hu
  refine hy.epic_joint hs.effective hd Upper.univ ?_ hf ?_ hu
  · exact fun _ _ _ _ _ h => h
  · intro W w V _
    have : IsBundle (R.obj (H V)) := Bundle.isBundle _
    exact ((e W w V).map _).epic_back ((R.exact_right (R.obj (H V))).map_epic (ha W w))

end OAI.NumberTheory.Langlands.ED
