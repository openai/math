module

public import OAI.NumberTheory.BSD.C05.Grid.Raise.Rel
public import OAI.NumberTheory.BSD.C05.Grid.Raise.PTest
import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05
open ShaFiniteness Stage

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
  {ok : DFace ι → Prop} {C C' : Stage} {k : C.Scalars Kalg}
variable {X Y Z : Diagram M ι ok C}

namespace PTest

theorem lex_pi (τ : PTest M ι ok) {J : Type} [Finite J] {D : J → Diagram M ι ok C}
    (h : ∀ j, (τ.row (D j)).Lex) :
    (τ.row (Rep.pi D)).Lex := by
  refine TestRow.lex_of_family (fun j => τ.vertical (Rep.eval D j)) ?_ ?_ ?_ h
  · cases τ <;> exact Function.bijective_id
  · cases τ with
    | cut => exact Function.injective_id
    | pencil =>
      intro x y e
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun e j))
        (funext fun j => congrArg Prod.snd (congrFun e j))
  · cases τ <;> exact Function.injective_id

private theorem swap {A B C D : Type*} :
    Function.Bijective (fun x : (A × B) × (C × D) => ((x.1.1,x.2.1),(x.1.2,x.2.2))) := by
  let g := fun x : (A × C) × (B × D) => ((x.1.1,x.2.1),(x.1.2,x.2.2))
  exact Function.bijective_iff_has_inverse.mpr ⟨g, fun _ => rfl, fun _ => rfl⟩

theorem vertical_prod_iso (τ : PTest M ι ok) (X Y : Diagram M ι ok C) :
    ((τ.vertical (X.fst Y)).prod (τ.vertical (X.snd Y))).Iso := by
  constructor
  · cases τ <;> exact Function.bijective_id
  · cases τ with
    | cut => exact Function.bijective_id
    | pencil => exact swap
  · cases τ <;> exact Function.bijective_id

theorem lex_prod (τ : PTest M ι ok) (hX : (τ.row X).Lex) (hY : (τ.row Y).Lex) :
    (τ.row (X.prod Y)).Lex :=
  (τ.vertical_prod_iso ..).lex_iff.mpr (hX.prod hY)

theorem ldefect_prod (τ : PTest M ι ok) (X Y : Diagram M ι ok C) :
    (τ.row (X.prod Y)).ldefect = (τ.row X).ldefect + (τ.row Y).ldefect :=
  (τ.vertical_prod_iso ..).ldefect.trans TestRow.ldefect_prod

end PTest

namespace Rep

variable {m : ℝ}

theorem Pencils.of_iso (h : X.Pencils) (e : X ≅ᵣ Y) : Y.Pencils := by
  rw [pencils_iff_lex] at h ⊢
  exact fun τ p => (τ.lex_iff_of_iso e).mp (h τ p)

theorem Cutting.of_iso (h : X.Cutting) (e : X ≅ᵣ Y) : Y.Cutting := by
  rw [cutting_iff_lex] at h ⊢
  exact fun τ p => (τ.lex_iff_of_iso e).mp (h τ p)

theorem Reg.of_iso (h : X.Reg k) (e : X ≅ᵣ Y) : Y.Reg k :=
  ⟨h.rels.of_iso e, h.pencil.of_iso e, h.cut.of_iso e⟩

theorem Grid.of_iso (h : X.Grid k m) (e : X ≅ᵣ Y) : Y.Grid k m where
  toReg := h.toReg.of_iso e
  nonneg := h.nonneg
  vol f U := (e.app ⟨f, U⟩).vol_eq.symm.trans (h.vol f U)

variable {φ : X ⟶ᵣ Y} {ψ : Y ⟶ᵣ Z}

theorem Pencils.of_lexact (h : φ.LExact ψ) (hY : Y.Pencils) (hZ : Z.Pencils) :
    X.Pencils := by
  rw [pencils_iff_lex] at hY hZ ⊢
  exact fun τ p => τ.lex_of_lexact h (hY τ p) (hZ τ p)

theorem Pencils.ker (hY : Y.Pencils) (hZ : Z.Pencils) (ψ : Y ⟶ᵣ Z) :
    ψ.ker.sub.Pencils :=
  of_lexact (φ := ψ.ker.incl) (ψ := ψ) (fun i => (ψ.app i).lexact_ker) hY hZ

theorem Cutting.of_lexact (h : φ.LExact ψ) (hY : Y.Cutting) (hZ : Z.Cutting) :
    X.Cutting := by
  rw [cutting_iff_lex] at hY hZ ⊢
  exact fun τ p => τ.lex_of_lexact h (hY τ p) (hZ τ p)

theorem Cutting.ker (hY : Y.Cutting) (hZ : Z.Cutting) (ψ : Y ⟶ᵣ Z) :
    ψ.ker.sub.Cutting :=
  of_lexact (φ := ψ.ker.incl) (ψ := ψ) (fun i => (ψ.app i).lexact_ker) hY hZ

theorem Reg.of_lexact (h : φ.LExact ψ) (hY : Y.Reg k) (hZ : Z.Reg k) :
    X.Reg k :=
  ⟨hY.rels.of_injective h.left, Pencils.of_lexact h hY.pencil hZ.pencil,
    Cutting.of_lexact h hY.cut hZ.cut⟩

theorem Reg.ker (hY : Y.Reg k) (hZ : Z.Reg k) (ψ : Y ⟶ᵣ Z) :
    ψ.ker.sub.Reg k :=
  of_lexact (φ := ψ.ker.incl) (ψ := ψ) (fun i => (ψ.app i).lexact_ker) hY hZ

section Products
variable {J : Type} [Finite J] {D : J → Diagram M ι ok C}

theorem Pencils.pi (h : ∀ j, (D j).Pencils) : (pi D).Pencils := by
  rw [pencils_iff_lex]
  exact fun τ p => τ.lex_pi (fun j => pencils_iff_lex.mp (h j) τ p)

theorem Pencils.prod (hX : X.Pencils) (hY : Y.Pencils) : (X.prod Y).Pencils := by
  rw [pencils_iff_lex] at hX hY ⊢
  exact fun τ p => τ.lex_prod (hX τ p) (hY τ p)

theorem Cutting.pi (h : ∀ j, (D j).Cutting) : (pi D).Cutting := by
  rw [cutting_iff_lex]
  exact fun τ p => τ.lex_pi (fun j => cutting_iff_lex.mp (h j) τ p)

theorem Cutting.prod (hX : X.Cutting) (hY : Y.Cutting) : (X.prod Y).Cutting := by
  rw [cutting_iff_lex] at hX hY ⊢
  exact fun τ p => τ.lex_prod (hX τ p) (hY τ p)

theorem Reg.pi (h : ∀ j, (D j).Reg k) : (pi D).Reg k where
  rels := Rels.pi fun j => (h j).rels
  pencil := Pencils.pi fun j => (h j).pencil
  cut := Cutting.pi fun j => (h j).cut

theorem Reg.prod (hX : X.Reg k) (hY : Y.Reg k) : (X.prod Y).Reg k :=
  ⟨hX.rels.prod hY.rels, hX.pencil.prod hY.pencil, hX.cut.prod hY.cut⟩

end Products

theorem Grid.pi {J : Type} [Fintype J] {D : J → Diagram M ι ok C} {m : J → ℝ}
    (h : ∀ j, (D j).Grid k (m j)) :
    (pi D).Grid k (∑ j, m j) where
  toReg := Reg.pi fun j => (h j).toReg
  nonneg := Finset.sum_nonneg fun j _ => (h j).nonneg
  vol f W := by
    rw [Finset.sum_mul]
    exact (Obj.vol_pi (fun j => (D j).cell f W)).trans
      (Finset.sum_congr rfl fun j _ => (h j).vol f W)

theorem Pencils.post (hX : X.Pencils) (F : C.AddFun C') [F.LExact] :
    (X.post F).Pencils := by
  intro f a b h
  exact (hX f h).project F rfl rfl (X.op_run_post F f a) (X.op_run_post F f b)

theorem Cutting.post (hX : X.Cutting) (F : C.AddFun C') [F.LExact] :
    (X.post F).Cutting := by
  intro f g w t h U V e
  rw [op_run_post, res_post]
  exact F.map_lexact (hX f g h e)

theorem Reg.post (hX : X.Reg k) (F : C.AddFun C') [F.LExact] {k' : C'.Scalars Kalg}
    (hF : F.Linear k k') :
    (X.post F).Reg k' :=
  ⟨hX.rels.post F hF, hX.pencil.post F, hX.cut.post F⟩

end Rep
end OAI.NumberTheory.BSD.C05
