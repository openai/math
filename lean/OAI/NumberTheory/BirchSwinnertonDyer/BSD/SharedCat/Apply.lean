module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Monic

/-!
# Applying motions in a monic system
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.SharedCat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [IsDirectedOrder T] [Category* C] [Preadditive C]
  {F G H : T ⥤ C}

namespace Motion

open Classical in
/-- Read a motion from A to B. Only meaningful if the shift fee fits. -/
def app (x : Motion F G) (A B : T) : F.obj A ⟶ G.obj B :=
  if h : x.Admits (B - A) then
    (x.repr h).app A B (add_sub_cancel A B).le
  else 0

variable {A B A' B' D d : T}

lemma app_eq_repr (x : Motion F G) (h : x.Admits (B - A)) :
    x.app A B = (x.repr h).app A B (add_sub_cancel A B).le := by rw [app, _root_.dite_eq_left h]

variable [Sat.Monic G]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.motion_app (x : Sat F G d) (h : A + d ≤ B) :
    x.motion.app A B = x.app A B h := by
  rw [app_eq_repr _ ((admits_motion x).mono (le_sub_iff_add_le'.mpr h))]
  exact Sat.app_eq_of_motion (repr_motion ..) ..

lemma app_repr (x : Motion F G) (hx : x.Admits d) (h : A + d ≤ B) :
    x.app A B = (x.repr hx).app A B h := by
  rw [← Sat.motion_app, repr_motion]

variable {x y : Motion F G}

@[reassoc] lemma app_pre (hx : x.Admits (B - A)) (f : A' ⟶ A) :
    F.map f ≫ x.app A B = x.app A' B := by
  rw [app_eq_repr _ hx, Sat.pre]
  exact (app_repr _ hx _).symm

@[reassoc] lemma app_post (hx : x.Admits (B - A)) (f : B ⟶ B') :
    x.app A B ≫ G.map f = x.app A B' := by
  rw [app_eq_repr _ hx, Sat.post]
  exact (app_repr _ hx _).symm

lemma app_comp [Sat.Monic H] {z : Motion G H}
    (hx : x.Admits (B - A)) (hz : z.Admits (D - B)) :
    (x.comp z).app A D = x.app A B ≫ z.app B D := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨z, rfl⟩ := hz
  rw [← motion_comp, Sat.motion_app _ (by simp),
      Sat.motion_app _ (add_sub_cancel _ _).le, Sat.motion_app _ (add_sub_cancel _ _).le]
  exact Sat.comp_app ..

lemma app_mul {x y : Motion G G}
    (hx : x.Admits (D - B)) (hy : y.Admits (B - A)) :
    (x * y).app A D = y.app A B ≫ x.app B D :=
  app_comp hy hx

lemma app_one (h : A ≤ B) :
    (1 : Motion G G).app A B = G.map (homOfLE h) :=
  (Sat.id G).motion_app (by simpa using h)

@[simp] lemma app_zero :
    (0 : Motion F G).app A B = 0 := by
  rw [← motion_zero (d := B - A), Sat.motion_app _ (add_sub_cancel _ _).le]
  rfl

lemma app_add (hx : x.Admits (B - A)) (hy : y.Admits (B - A)) :
    (x + y).app A B = x.app A B + y.app A B := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  rw [← motion_add]
  simp only [Sat.motion_app _ (add_sub_cancel A B).le, Sat.add_app]

lemma app_neg (hx : x.Admits (B - A)) :
    (-x).app A B = -x.app A B := by
  rw [eq_neg_iff_add_eq_zero, ← app_add hx.neg hx, neg_add_cancel, app_zero]

lemma app_sub (hx : x.Admits (B - A)) (hy : y.Admits (B - A)) :
    (x - y).app A B = x.app A B - y.app A B := by
  rw [sub_eq_add_neg, app_add hx hy.neg, app_neg hy, sub_eq_add_neg]

lemma app_sum {ι : Type*} {v : ι → Motion F G} {s : Finset ι}
    (hv : ∀ i ∈ s, (v i).Admits (B - A)) :
    (∑ i ∈ s, v i).app A B = ∑ i ∈ s, (v i).app A B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs j hj := hv j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
        app_add (hv i (by simp)) (Admits.sum hs), ih hs]

lemma app_nsmul (hx : x.Admits (B - A)) (n : ℕ) :
    (n • x).app A B = n • x.app A B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, app_add (hx.nsmul _) hx, ih, succ_nsmul]

lemma app_zsmul (hx : x.Admits (B - A)) (n : ℤ) :
    (n • x).app A B = n • x.app A B := by
  cases n with
  | ofNat n => simp [app_nsmul hx]
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul]
    rw [app_neg (hx.nsmul _), app_nsmul hx]

end BSD.SharedCat.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
