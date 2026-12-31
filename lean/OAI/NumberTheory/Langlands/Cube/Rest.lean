module

public import OAI.NumberTheory.Langlands.Cube.Total
public import OAI.NumberTheory.Langlands.DG.Cut
public import OAI.NumberTheory.Langlands.DG.Tri
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DG.CpxMatrix
import OAI.NumberTheory.Langlands.Cube.Sign
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

open CategoryTheory.Langlands

open _root_.CategoryTheory Limits DG

/-!
# Removing the initial edge on the first axis
-/

variable {n : ℕ}

/-- Endpoint of the initial edge. -/
abbrev foot (n) (b : Bool) : Vtx (n+1) := face 0 b ⊥

abbrev Rest (n) :=
  {s : Vtx (n+1) // s ≠ foot n false ∧ s ≠ foot n true}

abbrev restIdx (n) := Fidx.fin (Fintype.card (Rest n))

def restEquiv (n) : restIdx n ≃ Rest n := (Fintype.equivFin _).symm

namespace Rest

abbrev I := Fidx.sum .one .one

def l (n) : I → Vtx (n+1)
  | .inl _ => foot n false
  | .inr _ => foot n true

def r (n) (j : restIdx n) : Vtx (n+1) := (restEquiv n j).val

theorem level_false : level (foot n false) = 0 := by
  have := level_add_codim (foot n false)
  rw [foot,codim_face] at this
  simp [codim] at this
  exact this

theorem level_true : level (foot n true) = 1 := by
  rw [(face_step 0 ⊥).edge.level, level_false]

theorem ne : foot n false ≠ foot n true :=
  fun e => by have := congrArg level e; rw [level_false,level_true] at this; cases this

theorem ne' (i j) : r n j ≠ l n i := by
  rcases i with (_|_)
  exact (restEquiv n j).property.1
  exact (restEquiv n j).property.2

theorem bij : Function.Bijective (Sum.elim (l n) (r n)) := by
  constructor
  · rintro (i|i) (j|j) e
    · rcases i with (_|_) <;> rcases j with (_|_)
      · rfl
      · exact (ne e).elim
      · exact (ne e.symm).elim
      · rfl
    · exact (ne' _ _ e.symm).elim
    · exact (ne' _ _ e).elim
    · exact congrArg _ ((restEquiv n).injective (Subtype.ext e))
  · intro s
    by_cases h : s = foot n false
    · exact ⟨.inl (.inl ()), h.symm⟩
    by_cases h' : s = foot n true
    · exact ⟨.inl (.inr ()), h'.symm⟩
    obtain ⟨j,e⟩ := (restEquiv n).surjective ⟨s,h,h'⟩
    exact ⟨.inr j,congrArg Subtype.val e⟩

theorem footBot : foot n false = ⊥ := by
  symm
  apply eq_of_codim bot_le
  rw [foot,codim_face]
  simp [codim]

theorem closed (i j) : ¬ Edge (r n j) (l n i) := by
  intro e
  have w := e.level
  rcases i with (_|_)
  · rw [l,level_false] at w
    omega
  · rw [l,level_true] at w
    apply (restEquiv n j).property.1
    symm
    apply eq_of_codim (footBot.le.trans bot_le)
    change codim (foot n false) ≤ codim (r n j)
    have := level_add_codim (foot n false)
    have := level_add_codim (r n j)
    omega

end Rest

open Rest cpx

variable {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
  (X : Vtx (n+1) ⥤ C)

abbrev heel : X.obj (foot n false) ⟶ X.obj (foot n true) :=
  X.map ((link 0).app ⊥)

abbrev Rest.whole := regrade (tot X) (fun s => 2 - level s) (1-n) (by
  intro s
  rw [shift_tot]
  have := level_add_codim s
  omega)

abbrev Rest.cut : Cut (whole X) where
  I := I
  J := restIdx n
  l := l n
  r := r n
  bij := bij
  zero i j := delta_zero X (closed i j)

/-- Suffix switching to 2-level shifts, differentials unchanged. -/
@[instance_reducible]
def rest : (cpx C).Obj := (cut X).tail

theorem idx_rest : (rest X).idx = restIdx n := rfl
theorem cell_rest (i) : (rest X).cell i = X.obj (restEquiv n i) := rfl
theorem shift_rest (i) : (rest X).shift i = 2 - level (restEquiv n i).val := rfl
theorem d_rest (i j) : (rest X).d i j = delta X (restEquiv n i) (restEquiv n j) := rfl

namespace Rest

open Preadditive

private abbrev z := (tw.ι _).zmap (lin.z C (heel X))
private abbrev c := (tw.coneOf (z X)).obj

private def neg (x : C) : x ≅ x where
  hom := -𝟙 x
  inv := -𝟙 x
  hom_inv_id := by simp
  inv_hom_id := by simp

private def align : ∀ i, (c X).cell i ≅ (cut X).head.cell i
  | .inl _ => neg _
  | .inr _ => .refl _

omit [Linear ℚ C] in
private theorem front :
    delta X (foot n false) (foot n true) = heel X := by
  rw [delta_le X (face_step 0 ⊥).edge.le, sign_cross, ite_eq_left rfl, orient_zero, one_smul]
  congr 1

omit [Linear ℚ C] in
private theorem zd (s) : delta X s s = 0 :=
  delta_zero X (fun e => by have := e.codim; omega)

set_option backward.isDefEq.respectTransparency.types false in
private theorem iso : Nonempty (c X ≅ (cut X).head) := by
  refine ⟨permIso _ _ (.refl _) ?_ (align X) ?_⟩
  · rintro (_|_)
    · change 1 = 2 - (level (foot n false) : ℤ) - 1
      rw [level_false]; rfl
    · change 0 = 2 - (level (foot n true) : ℤ) - 1
      rw [level_true]; rfl
  · rintro (_|_) (_|_)
    · change _ ≫ (-delta X (foot n false) (foot n false)) = (-0) ≫ _
      rw [zd,neg_zero,neg_zero,comp_zero,zero_comp]
    · change (-𝟙 (X.obj (foot n false))) ≫ (-delta X (foot n false) (foot n true)) =
        heel X ≫ 𝟙 (X.obj (foot n true))
      rw [front]
      simp
    · change _ ≫ (-delta X (foot n true) (foot n false)) = 0 ≫ _
      rw [delta_zero X (not_edge_back _),neg_zero,comp_zero,zero_comp]
    · change _ ≫ (-delta X (foot n true) (foot n true)) = 0 ≫ _
      rw [zd,neg_zero,comp_zero,zero_comp]

private theorem tri : ∃ g : _ ⟶ (cut X).head, (cpx C).Tri ((ι C).map (heel X)) g :=
  ⟨_,z X,tw.coneOf _,(iso X).some,rfl,rfl⟩

end Rest

variable {D : TriCat}

/-- The suffix computes the cone on the initial edge if the total vanishes. -/
theorem tri_rest (F : (cpx C).Obj ⥤ D)
    (hf : TriCat.Exact (C := (cpx C).triCat) (D := D) F)
    (h : IsZero (F.obj (tot X))) :
    ∃ g : _ ⟶ F.obj (rest X), D.tri ((ι C ⋙ F).map (heel X)) g := by
  have z : IsZero (F.obj (whole X)) := by
    refine IsZero.of_iso ?_ (F.mapIso (regrade_iso ..).some)
    exact ((tw.shift (tot X) _).stable_iff (D.stable_zero.comap hf)).mpr h
  obtain ⟨_,t⟩ := Rest.tri X
  obtain ⟨f,_,t'⟩ := (cut X).tri
  have := (hf t').iso₁ z
  exact ⟨_,D.of_iso' (.refl _) (.refl _) (asIso (F.map f)) (hf t)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm⟩

end OAI.NumberTheory.Langlands.Cube
