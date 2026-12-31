module

public import OAI.NumberTheory.Langlands.DG.CpxMatrix

/-!
# Formal sums as complexes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.cpx

open CategoryTheory.Langlands

open _root_.CategoryTheory Preadditive Limits
universe u v
variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℚ C]
  {A B T : (cpx C).Obj}

variable {I J : Fidx}

/-- Formal sum of generators. -/
@[instance_reducible] def flat (X : I → C) : (cpx C).Obj :=
  tw.Frame.trivial ⟨I, X, fun _ => 0⟩

variable (X : I → C) (Y : J → C)

lemma chain_flat (f : ∀ i j, X i ⟶ Y j) : ChainMap (flat X) (flat Y) f where
  grade _ _ h := (h rfl).elim
  comm i j := by
    change ∑ k, f i k ≫ (0 : _ ⟶ Y j) = ∑ k, (0 : X i ⟶ _) ≫ f k j
    simp

/-- A matrix between formal sums. -/
def flatZ (f : ∀ i j, X i ⟶ Y j) : (cpx C).Z (flat X) (flat Y) :=
  z _ _ f (chain_flat X Y f)

def flatMap (f : ∀ i j, X i ⟶ Y j) : flat X ⟶ flat Y :=
  (cpx C).π (flatZ X Y f)

def flatInZ (i) : (cpx C).Z (single C (X i)) (flat X) :=
  flatZ (I := .one) (fun _ => X i) X (fun _ => col X i (𝟙 _))

def flatOutZ (i) : (cpx C).Z (flat X) (single C (X i)) :=
  flatZ X (J := .one) (fun _ => X i) (fun k _ => row X i (𝟙 _) k)

def flatIn (i) : (ι C).obj (X i) ⟶ flat X :=
  (cpx C).π (flatInZ X i)

def flatOut (i) : flat X ⟶ (ι C).obj (X i) :=
  (cpx C).π (flatOutZ X i)

lemma π_single {x y : C} (f : (cpx C).Z (single C x) (single C y)) :
    (cpx C).π f = (ι C).map (ent f () ()) := rfl

lemma ent_InZ (i k) : ent (flatInZ X i) () k = col X i (𝟙 _) k := rfl
lemma ent_OutZ (i k) : ent (flatOutZ X i) k () = row X i (𝟙 _) k := rfl

lemma ent_in_comp (f : (cpx C).Z (flat X) A) (i j) :
    ent ((cpx C).zcomp f (flatInZ X i)) () j = ent f i j :=
  (col_sum (𝟙 _) (fun k => ent f k j)).trans (Category.id_comp _)

lemma ent_comp_out (f : (cpx C).Z A (flat X)) (i j) :
    ent ((cpx C).zcomp (flatOutZ X j) f) i () = ent f i j :=
  (row_sum (ent f i) (𝟙 _)).trans (Category.comp_id _)

lemma flat_diag (i) : flatIn X i ≫ flatOut X i = 𝟙 _ := by
  have h := π_single ((cpx C).zcomp (flatOutZ X i) (flatInZ X i))
  rw [DGCat.π_zcomp, ent_in_comp, ent_OutZ, row_eq] at h
  exact h.trans ((ι C).map_id _)

lemma flat_off {i j} (w : i ≠ j) : flatIn X i ≫ flatOut X j = 0 := by
  have h := π_single ((cpx C).zcomp (flatOutZ X j) (flatInZ X i))
  rw [DGCat.π_zcomp, ent_in_comp, ent_OutZ, row_ne _ w.symm, Functor.map_zero] at h
  exact h

lemma flat_entry (f : ∀ i j, X i ⟶ Y j) (i j) :
    flatIn X i ≫ flatMap X Y f ≫ flatOut Y j = (ι C).map (f i j) := by
  have h := π_single ((cpx C).zcomp ((cpx C).zcomp (flatOutZ Y j) (flatZ X Y f)) (flatInZ X i))
  rw [DGCat.π_zcomp, DGCat.π_zcomp, ent_in_comp, ent_comp_out] at h
  exact h

lemma flat_total_z :
    ∑ i, (cpx C).zcomp (flatInZ X i) (flatOutZ X i) = (cpx C).zid _ := by
  refine ent_ext (fun (i j : I) => ?_)
  rw [ent_sum]
  have h (k) : ent ((cpx C).zcomp (flatInZ X k) (flatOutZ X k)) i j =
      row X k (𝟙 _) i ≫ col X k (𝟙 _) j :=
    Fintype.sum_unique (fun _ : Unit => _)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), h, row_eq, Category.id_comp]
  · obtain rfl | w := eq_or_ne i j
    · rw [col_eq, ent_zid]; rfl
    rw [col_ne _ w, ent_zid_zero w]
  intro k _ w
  rw [h, row_ne _ w, zero_comp]

lemma flat_total : ∑ i, flatOut X i ≫ flatIn X i = 𝟙 _ := by
  have t := congrArg (cpx C).π (flat_total_z X)
  simp only [map_sum, DGCat.π_zcomp, DGCat.π_zid] at t
  exact t

end OAI.NumberTheory.Langlands.DG.cpx
