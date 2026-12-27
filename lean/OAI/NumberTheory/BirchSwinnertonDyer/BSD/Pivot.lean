module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy

/-!
# Maps from the reference paired complex

The lanes in their outgoing degree freely generate. Choosing generators
in another paired complex gives a cochain map `generate`.
For the evident generators (target complex on same lanes),
the components are lower triangular with diagonal (pivot,1).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD

variable {C : Type*} [Category C] [Preadditive C]

namespace BinSum

variable {A B X Y : C} (s : BinSum A B) (t : BinSum X Y)
    (a : A ⟶ X) (b : B ⟶ X) (c : A ⟶ Y) (d : B ⟶ Y)
    [IsIso a] [IsIso d]

theorem isIso_mat_upper : IsIso (s.mat t a b 0 d) := by
  refine ⟨t.mat s (inv a) (-(inv d ≫ b ≫ inv a)) 0 (inv d), ?_, ?_⟩ <;>
    simp [mat_mat]

theorem isIso_mat_lower : IsIso (s.mat t a 0 c d) := by
  refine ⟨t.mat s (inv a) 0 (-(inv a ≫ c ≫ inv d)) (inv d), ?_, ?_⟩ <;>
    simp [mat_mat]

end BinSum

namespace SumFrame
variable {A B X Y S T : C} (s : SumFrame A B S) (t : SumFrame X Y T)
    (a : A ⟶ X) (d : B ⟶ Y) {u : S ⟶ T}

theorem triangular
    (ha : s.inl ≫ u = a ≫ t.inl) (hd : u ≫ t.snd = s.snd ≫ d) :
    u = s.bin.mat t.bin a (s.inr ≫ u ≫ t.fst) 0 d := by
  apply s.hom_ext' <;> apply t.hom_ext <;> simp [hd]
  rw [← Category.assoc, ha]
  simp

theorem isIso_triangular [IsIso a] [IsIso d]
    (ha : s.inl ≫ u = a ≫ t.inl) (hd : u ≫ t.snd = s.snd ≫ d) :
    IsIso u := by
  rw [s.triangular t a d ha hd]
  exact BinSum.isIso_mat_upper ..

end SumFrame


namespace P3.Paired
open Blocks

variable {I : Type*} [AddCommGroup I] [One I]

section

variable {R : I → C} (s : Sums R) {K : CochainComplex C I}
  (f : ∀ i, R i ⟶ K.X i)

/-- Extend the generators `f`, term map. -/
def genMap (j : I) : (s j).pt ⟶ K.X j :=
  (s j).desc (f (j - 1) ≫ K.d (j - 1) j) (f j)

@[reassoc (attr := simp)]
theorem inl_genMap (j : I) :
    (s j).inl ≫ genMap s f j = f (j - 1) ≫ K.d (j - 1) j := by simp [genMap]

@[reassoc (attr := simp)]
theorem inr_genMap (j : I) : (s j).inr ≫ genMap s f j = f j := by simp [genMap]

@[reassoc]
theorem genMap_comm (i : I) :
    genMap s f i ≫ K.d i (i+1) = (basic R).d s i ≫ genMap s f (i+1) := by
  have h (i j : I) (e : i = j) (k : I) :
      eqToHom (congrArg R e) ≫ f j ≫ K.d j k = f i ≫ K.d i k := by subst j; simp
  apply (s i).hom_ext' <;> simp [d, block', h]

def generate :
    (basic R).complex' (basic_isDiff R) s ⟶ K :=
  CochainComplex.ofHom (genMap s f) (by intro i; rw [complex'_d]; exact genMap_comm ..)

@[simp] theorem generate_f (j : I) : (generate s f).f j = genMap s f j := rfl

end


namespace Pair

variable (X : Pair C I) (s : Sums X.R) (f : ∀ i, X.R i ⟶ (s i).pt)

def basis (j : I) : (s j).pt ⟶ (s j).pt :=
  genMap s (K := X.complex' s) f j

@[reassoc] theorem basis_comm (i : I) :
    X.basis s f i ≫ X.blocks.d s i = (basic X.R).d s i ≫ X.basis s f (i+1) := by
  rw [← X.complex'_d]
  exact genMap_comm s (K := X.complex' s) f i

@[reassoc] theorem inl_basis (j : I) :
    (s j).inl ≫ X.basis s f j =
      f (j-1) ≫ X.blocks.block' (sub_add_cancel _ _) rfl (sub_add_cancel _ _) (s (j-1)) (s j) := by
  rw [basis, inl_genMap, d_rel s (sub_add_cancel j 1)]

@[reassoc] theorem inr_basis (j : I) :
    (s j).inr ≫ X.basis s f j = f j := inr_genMap s (K := X.complex' s) f j

def pivot (j : I) : (s j).pt ⟶ (s j).pt :=
  X.basis s (fun i => (s i).inr) j

@[reassoc] theorem pivot_comm (i : I) :
    X.pivot s i ≫ X.blocks.d s i = (basic X.R).d s i ≫ X.pivot s (i+1) :=
  X.basis_comm ..

theorem pivot_eq (j : I) :
    X.pivot s j = (s j).mat (s j) (X.blocks.p (j-1)) 0
      (X.blocks.c (j-1) ≫ eqToHom (congrArg X.R (sub_add_cancel j 1))) (𝟙 _) := by
  apply (s j).hom_ext' <;> simp [pivot, inl_basis, inr_basis, block']


instance [∀ i, IsIso (X.blocks.p i)] (j : I) : IsIso (X.pivot s j) := by
  rw [pivot_eq]
  exact BinSum.isIso_mat_lower ..

@[simps! hom_f]
def pivotIso [∀ i, IsIso (X.blocks.p i)] :
    (basic X.R).complex' (basic_isDiff X.R) s ≅ X.complex' s :=
  HomologicalComplex.Hom.isoOfComponents (fun j => asIso (X.pivot s j)) (by
    intro i j e
    change i + 1 = j at e
    subst j
    rw [Blocks.complex'_d, X.complex'_d]
    exact X.pivot_comm ..)

end Pair
end BSD.P3.Paired

end OAI.NumberTheory.BirchSwinnertonDyer
