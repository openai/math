module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Bi
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.SecBase

/-!
# Pair line API

See `Bi` for definitions. We add functoriality, evaluation,
and `row` (class with second variable fixed).
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S T U X Y : Scheme.{0}} {A B C D : AGp S}
  {s : X ⟶ S} {t : X ⟶ T} {u : T ⟶ S} {A' D' : AGp T}

namespace Bi

variable (P Q : Bi A D)

lemma eval_identity :
    P.eval (Sec.map (fst A D) (Sec.identity _))
      (Sec.map (snd A D) (Sec.identity _)) = P := by
  rw [eval, Sec.tup_fst_snd, Sec.identity_hom, Scheme.Hom.id_picMap]
  rfl

lemma ext {P Q : Bi A D}
    (h : ∀ {X : Scheme} {s : X ⟶ S} (x : Sec A s) (y : Sec D s),
      P.eval x y = Q.eval x y) : P = Q :=
  P.eval_identity.symm.trans ((h ..).trans Q.eval_identity)

lemma picMap_eval (x : Sec A s) (y : Sec D s)
    (f : Y ⟶ X) {s' : Y ⟶ S} (e : f ≫ s = s') :
    f.picMap (P.eval x y) = P.eval (Sec.pull f e x) (Sec.pull f e y) := by
  rw [eval, eval, Scheme.Hom.picMap_picMap, ← Sec.pull_tup, Sec.pull_hom]

@[simp]
lemma eval_pull (a : B ⟶ A) (d : C ⟶ D) (x : Sec B s) (y : Sec C s) :
    (P.pull a d).eval x y = P.eval (Sec.map a x) (Sec.map d y) := by
  rw [eval, eval, pull, Scheme.Hom.picMap_picMap, ← Sec.map_prodMap_tup, Sec.map_hom]

@[simp]
lemma eval_swap (y : Sec D s) (x : Sec A s) :
    P.swap.eval y x = P.eval x y := by
  rw [eval, eval, swap, Scheme.Hom.picMap_picMap, ← Sec.map_hom, Sec.map_pair,
    Sec.map_fst_tup, Sec.map_snd_tup]

lemma eval_base (a : Cart u A' A) (d : Cart u D' D)
    (e : t ≫ u = s) (x : Sec A' t) (y : Sec D' t) :
    (P.base a d).eval x y = P.eval (Sec.cart a e x) (Sec.cart d e y) := by
  rw [eval, eval, base, Scheme.Hom.picMap_picMap, ← Sec.cart_prod_tup, Sec.cart_hom]

@[simp]
lemma swap_swap : P.swap.swap = P := by
  apply ext; intros; rw [eval_swap, eval_swap]

lemma swap_base (a : Cart u A' A) (d : Cart u D' D) :
    (P.base a d).swap = P.swap.base d a := by
  apply ext
  intros
  rw [eval_swap, eval_base _ _ _ rfl, eval_base _ _ _ rfl, eval_swap]

@[simp]
lemma pull_id : P.pull (𝟙 _) (𝟙 _) = P := by
  apply ext
  intros; rw [eval_pull, Sec.map_id, Sec.map_id]

@[simp]
lemma base_id : P.base (.id _) (.id _) = P := by
  apply ext
  intros; rw [eval_base _ _ _ (Category.comp_id _), Sec.cart_id, Sec.cart_id]

lemma base_comp {A'' D'' : AGp U} {v : U ⟶ T} (a : Cart u A' A) (d : Cart u D' D)
    (b : Cart v A'' A') (c : Cart v D'' D') :
    P.base (b.comp a) (c.comp d) = (P.base a d).base b c := by
  apply ext
  intros
  rw [eval_base _ _ _ (Category.assoc ..).symm, eval_base _ _ _ rfl, eval_base _ _ _ rfl,
    Sec.cart_comp _ _ rfl rfl, Sec.cart_comp _ _ rfl rfl]

lemma base_cast (a : Cart u A' A) (d : Cart u D' D) {u' : T ⟶ S} (e : u = u') :
    P.base (a.cast e) (d.cast e) = P.base a d := by subst e; rfl

@[simp]
lemma eval_zero (x : Sec A s) (y : Sec D s) :
    (0 : Bi A D).eval x y = 0 := by simp only [eval, map_zero]

@[simp]
lemma eval_add (x : Sec A s) (y : Sec D s) :
    (P + Q).eval x y = P.eval x y + Q.eval x y := by simp only [eval, map_add]

@[simp]
lemma eval_neg (x : Sec A s) (y : Sec D s) :
    (-P).eval x y = -P.eval x y := by simp only [eval, map_neg]

@[simp]
lemma eval_sub (x : Sec A s) (y : Sec D s) :
    (P - Q).eval x y = P.eval x y - Q.eval x y := by simp only [eval, map_sub]

@[simp]
lemma eval_nsmul (n : ℕ) (x : Sec A s) (y : Sec D s) :
    (n • P).eval x y = n • P.eval x y := by simp only [eval, map_nsmul]

@[simp]
lemma eval_zsmul (n : ℤ) (x : Sec A s) (y : Sec D s) :
    (n • P).eval x y = n • P.eval x y := by simp only [eval, map_zsmul]

@[simp]
lemma eval_sum {ι : Type*} (t : Finset ι) (p : ι → Bi A D) (x : Sec A s) (y : Sec D s) :
    (∑ i ∈ t, p i).eval x y = ∑ i ∈ t, (p i).eval x y :=
  map_sum _ p t

/-- Fix the second variable. -/
def row (y : Sec D (𝟙 S)) : A.alg.X.Pic :=
  P.eval (Sec.identity A) (Sec.res A.alg.π y)

lemma picMap_row (x : Sec A s) (y : Sec D (𝟙 S)) :
    x.hom.picMap (P.row y) = P.eval x (Sec.res s y) := by
  rw [row, picMap_eval _ _ _ _ x.over, Sec.pull_identity, Sec.pull_res]

lemma row_base (a : Cart u A' A) (d : Cart u D' D) (y : Sec D (𝟙 S)) :
    (P.base a d).row (Sec.base d y) = a.alg.hom.picMap (P.row y) := by
  rw [row, eval_base _ _ _ rfl, Sec.cart_res_base, ← picMap_row,
    Sec.cart_hom, Sec.identity_hom, Category.id_comp]

lemma row_pull (a : B ⟶ A) (d : C ⟶ D) (y : Sec C (𝟙 S)) :
    (P.pull a d).row y = a.alg.hom.picMap (P.row (Sec.map d y)) := by
  rw [row, eval_pull, Sec.map_res, ← picMap_row, Sec.map_hom,
    Sec.identity_hom, Category.id_comp]

end Bi

namespace IsBi

variable {P : Bi A D} (h : IsBi A D P)

/-- Bundled morphism with second variable fixed. -/
def leftHom (h : IsBi A D P) (y : Sec D s) : Sec A s →+ X.Pic :=
  .mk' (fun x => P.eval x y) (fun _ _ => h.add_left ..)

def rightHom (h : IsBi A D P) (x : Sec A s) : Sec D s →+ X.Pic :=
  .mk' (P.eval x) (h.add_right x)

include h

lemma zero_left (y : Sec D s) :
    P.eval 0 y = 0 :=
  map_zero (h.leftHom y)

lemma zero_right (x : Sec A s) :
    P.eval x 0 = 0 :=
  map_zero (h.rightHom x)

lemma neg_left (x : Sec A s) (y : Sec D s) :
    P.eval (-x) y = -P.eval x y :=
  map_neg (h.leftHom y) x

lemma neg_right (x : Sec A s) (y : Sec D s) :
    P.eval x (-y) = -P.eval x y :=
  map_neg (h.rightHom x) y

lemma sub_left (x x' : Sec A s) (y : Sec D s) :
    P.eval (x - x') y = P.eval x y - P.eval x' y :=
  map_sub (h.leftHom y) x x'

lemma sub_right (x : Sec A s) (y y' : Sec D s) :
    P.eval x (y - y') = P.eval x y - P.eval x y' :=
  map_sub (h.rightHom x) y y'

lemma nsmul_left (n : ℕ) (x : Sec A s) (y : Sec D s) :
    P.eval (n • x) y = n • P.eval x y :=
  map_nsmul (h.leftHom y) n x

lemma nsmul_right (n : ℕ) (x : Sec A s) (y : Sec D s) :
    P.eval x (n • y) = n • P.eval x y :=
  map_nsmul (h.rightHom x) n y

lemma zsmul_left (n : ℤ) (x : Sec A s) (y : Sec D s) :
    P.eval (n • x) y = n • P.eval x y :=
  map_zsmul (h.leftHom y) n x

lemma zsmul_right (n : ℤ) (x : Sec A s) (y : Sec D s) :
    P.eval x (n • y) = n • P.eval x y :=
  map_zsmul (h.rightHom x) n y

lemma row_add (y z : Sec D (𝟙 S)) :
    P.row (y+z) = P.row y + P.row z := by
  simp only [Bi.row, map_add, h.add_right]

def rowHom (h : IsBi A D P) : Sec D (𝟙 S) →+ A.alg.X.Pic :=
  .mk' (P.row) h.row_add

@[simp] lemma rowHom_apply (y : Sec D (𝟙 S)) : h.rowHom y = P.row y := rfl

lemma row_zero : P.row 0 = 0 := map_zero h.rowHom

lemma row_nsmul (n : ℕ) (y : Sec D (𝟙 S)) :
    P.row (n • y) = n • P.row y := map_nsmul h.rowHom ..

lemma swap : IsBi D A P.swap where
  add_left x x' y := by simp only [Bi.eval_swap, h.add_right]
  add_right x y y' := by simp only [Bi.eval_swap, h.add_left]

lemma pull (a : B ⟶ A) (d : C ⟶ D) : IsBi B C (P.pull a d) where
  add_left x x' y := by simp only [Bi.eval_pull, map_add, h.add_left]
  add_right x y y' := by simp only [Bi.eval_pull, map_add, h.add_right]

lemma base (a : Cart u A' A) (d : Cart u D' D) : IsBi A' D' (P.base a d) where
  add_left x x' y := by
    simp only [Bi.eval_base _ _ _ rfl, map_add, h.add_left]
  add_right x y y' := by
    simp only [Bi.eval_base _ _ _ rfl, map_add, h.add_right]

end IsBi
end OAI.NumberTheory.Transcendence.AGp
