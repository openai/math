module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitCube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Contraction of a countable cube by retractions

Every output component uses a finite prefix of the directions.
We include naturality on the nose. See `SplitCube.contraction`,
`SplitCube.h_π`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive Limits

namespace BSD.SharedCat.SplitCube

variable {C : Type*} [Category* C] [Preadditive C]

variable {X : Face → C} {I J : Face} {i : ℕ} {T : C}

lemma comp_g (R : SplitCube X) (x : Vec X T) {A : C} (f : A ⟶ T) (k : ℕ) (I : Face) :
    f ≫ R.g k x I = R.g k (fun J => f ≫ x J) I := by
  rw [g_apply_at, comp_sum, g_apply_at]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [comp_zero]
  · rw [Category.assoc]

section
variable [(cube ℕ).HasCochain C]
variable (F : Face ⥤ C) (R : SplitCube F.obj)

/-- Infinite contraction formula on cochains.
When F agrees with the insertions and we are in the unital case,
this is a homotopy from identity to zero. -/
def h (n m : ℤ) :
    ((cube ℕ).cochain F).X n ⟶ ((cube ℕ).cochain F).X m :=
  (cube ℕ).lift F m fun I _ => R.g n.toNat ((cube ℕ).π F n) I

lemma h_π {n m : ℤ} (hi : (cube ℕ).deg I = m) :
    R.h F n m ≫ (cube ℕ).π F m I =
      ∑ i ∈ Finset.range n.toNat,
        if p : i ∈ I then 0
        else (cube ℕ).π F n _ ≫ R.coeff (.of_notMem p) := by
  rw [h, Cell.lift_π _ _ _ _ hi, g_apply_at]

lemma h_zero {n m : ℤ} (ne : m+1 ≠ n) : R.h F n m = 0 := by
  refine (cube ℕ).π_ext F fun I hi => ?_
  rw [R.h_π F hi, zero_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  · rfl
  · rename_i hi'
    rw [Cell.π_zero, zero_comp]
    rw [cube_deg] at hi
    simpa [hi', hi] using ne

lemma h_π_stable {m n : ℤ} (eq : m+1 = n)
    (k : ℕ) (hk : n.toNat ≤ k) (I : Face) :
    R.h F n m ≫ (cube ℕ).π F m I =
      R.g k ((cube ℕ).π F n) I := by
  by_cases hi : (cube ℕ).deg I = m
  · rw [h, Cell.lift_π _ _ _ _ hi]
    rw [cube_deg] at hi
    exact g_stable _ _ (by omega) hk
  rw [Cell.π_zero _ _ hi, comp_zero, g_apply_at]
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  · rfl
  · rename_i hi'
    rw [Cell.π_zero, zero_comp]
    simpa [hi', ← eq] using hi

lemma h_comm (u : ∀ I, R.u I = 𝟙 _) (ins : @R.ins = @edges _ _ F)
    (m n o : ℤ) (e : m+1 = n) (e' : n+1 = o) :
    ((cube ℕ).cochain F).d n o ≫ R.h F o n +
      R.h F n m ≫ ((cube ℕ).cochain F).d m n =
        𝟙 (((cube ℕ).cochain F).X n) := by
  refine (cube ℕ).π_ext F fun I hi => ?_
  subst o n
  let n := m+1
  let k := (n+1).toNat
  have hk : (m+1).toNat ≤ k := by dsimp [k, n]; omega
  rw [add_comp, Category.assoc, Category.assoc, Cell.d_π, Cell.comp_δ,
      R.h_π_stable F rfl k le_rfl, R.comp_g, Category.id_comp]
  rw [funext ((cube ℕ).d_π F (m+1)),
      funext (R.h_π_stable F rfl k hk),
      ← D_edges, ← D_edges, ← ins, ← Pi.add_apply, g_D, Pi.sub_apply,
      diag_apply, diag_apply, u, R.zip_small, Category.comp_id,
      comp_zero, sub_zero]
  rw [cube_deg] at hi
  dsimp [k,n]; omega

/-- Contraction of cube cochains. Both proof parameters are by reflexivity
(with `fun _ => rfl` for `u`) when using `R := of ...`. -/
def contraction (u : ∀ I, R.u I = 𝟙 _) (ins : @R.ins = @edges _ _ F) :
    Homotopy (𝟙 ((cube ℕ).cochain F)) 0 where
  hom := R.h F
  zero _ _ := R.h_zero F
  comm n := by
    rw [dNext_eq _ (i' := n+1) rfl, prevD_eq _ (j' := n-1) (sub_add_cancel n 1),
        HomologicalComplex.zero_f_apply, add_zero,
        R.h_comm F u ins _ _ _ (sub_add_cancel n 1) rfl]
    rfl

end

variable {Y : Face → C}

/-- Agreement via given maps. -/
structure Inter (R : SplitCube X) (S : SplitCube Y) (f : ∀ I, X I ⟶ Y I) : Prop where
  u : ∀ I, R.u I ≫ f I = f I ≫ S.u I
  ins : ∀ {i I J} (e : Adds i I J), R.ins e ≫ f J = f I ≫ S.ins e
  rm : ∀ {i I J} (e : Adds i I J), R.rm e ≫ f I = f J ≫ S.rm e

namespace Inter
attribute [reassoc] u ins rm
variable {R : SplitCube X} {S : SplitCube Y}
    {f : ∀ I, X I ⟶ Y I} (a : Inter R S f)
include a

@[reassoc] lemma button (i : ℕ) (I : Face) :
    R.button i I ≫ f I = f I ≫ S.button i I := by
  unfold SplitCube.button
  split
  · rw [sub_comp, comp_sub, a.u, Category.assoc, a.ins, a.rm_assoc]
  · rw [zero_comp, comp_zero]

@[reassoc] lemma zip (k : ℕ) (I : Face) :
    R.zip k I ≫ f I = f I ≫ S.zip k I := by
  induction k with
  | zero => rw [zip_zero, zip_zero, a.u]
  | succ k ih =>
    rw [zip_succ, zip_succ, Category.assoc, a.button, ← Category.assoc, ih, Category.assoc]

@[reassoc] lemma coeff (e : Adds i I J) :
    R.coeff e ≫ f I = f J ≫ S.coeff e := by
  rw [SplitCube.coeff, SplitCube.coeff, zsmul_comp, comp_zsmul, Category.assoc,
      a.rm, a.zip_assoc]

end Inter

@[reassoc] lemma h_naturality [(cube ℕ).HasCochain C] {F G : Face ⥤ C}
    {R : SplitCube F.obj} {S : SplitCube G.obj} (f : F ⟶ G) (a : Inter R S f.app)
    (n m : ℤ) :
    R.h F n m ≫ ((cube ℕ).cochainMap f).f m =
      ((cube ℕ).cochainMap f).f n ≫ S.h G n m := by
  refine (cube ℕ).π_ext G fun I hi => ?_
  rw [Category.assoc, Cell.cochainMap_π, ← Category.assoc, R.h_π F hi, sum_comp,
      Category.assoc, S.h_π G hi, comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [zero_comp, comp_zero]
  · rw [Category.assoc, a.coeff, Cell.cochainMap_π_assoc]

variable {B : Type*} [Category* B]

@[instance_reducible] def map (G : C ⥤ B) (R : SplitCube X) :
    SplitCube (fun I => G.obj (X I)) where
  u I := G.map (R.u I)
  ins e := G.map (R.ins e)
  rm e := G.map (R.rm e)
  u_sq _ := by rw [← G.map_comp, R.u_sq]
  u_ins _ := by rw [← G.map_comp, R.u_ins]
  ins_u _ := by rw [← G.map_comp, R.ins_u]
  u_rm _ := by rw [← G.map_comp, R.u_rm]
  rm_u _ := by rw [← G.map_comp, R.rm_u]
  retract _ := by rw [← G.map_comp, R.retract]
  square e e' f f' := by rw [← G.map_comp, ← G.map_comp, R.square e e' f f']
  mixed e e' f f' := by rw [← G.map_comp, ← G.map_comp, R.mixed e e' f f']

variable [Preadditive B] (G : C ⥤ B) (R : SplitCube X) [G.Additive]

lemma map_button (i : ℕ) (I : Face) :
    G.map (R.button i I) = (R.map G).button i I := by
  unfold button
  split
  · rw [G.map_sub, G.map_comp]; rfl
  · rw [G.map_zero]

lemma map_zip (k : ℕ) (I : Face) :
    G.map (R.zip k I) = (R.map G).zip k I := by
  induction k with
  | zero => rw [zip_zero, zip_zero]; rfl
  | succ k ih => rw [zip_succ, zip_succ, G.map_comp, ih, R.map_button G]

lemma map_coeff (e : Adds i I J) : G.map (R.coeff e) = (R.map G).coeff e := by
  rw [coeff, coeff, G.map_zsmul, G.map_comp, R.map_zip G]
  rfl

end BSD.SharedCat.SplitCube

end OAI.NumberTheory.BirchSwinnertonDyer
