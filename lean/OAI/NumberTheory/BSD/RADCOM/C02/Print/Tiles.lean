module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Deck
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Goal
import OAI.NumberTheory.BSD.RADCOM.C02.PP.MatBasic
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

/-!
# The deck tiles

The left tile uses layoutless arrays with phantom layout; the right
uses arrays on rows augmented by the layout letters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print.Table
open Stamp OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.HeckeWeil.G PP Filter Layout
open scoped Classical

variable {I : Type 1} (K : Type) [Field K] [CharZero K] {S : Setup K I}
    {A B C E : Rows I}

/-! ## Rational mat transport -/

def castMat (f : Mat A B) : RowsMat K A B :=
  fun i => (f i).map (Rat.castHom K)

theorem cast_apply (f : Mat A B) (i b a) : castMat K f i b a = (f i b a : K) := rfl

theorem cast_id : castMat K (Mat.id (A := A)) = fun _ => 1 := by
  ext
  simp [cast_apply, Matrix.one_apply, apply_ite Rat.cast]

theorem cast_comp (f : Mat B C) (g : Mat A B) :
    castMat K (f ⋄ g) = fun i => castMat K f i * castMat K g i := by
  ext
  simp [cast_apply, Matrix.mul_apply]

theorem cast_prod (f : Mat A C) (g : Mat B E) :
    castMat K (f ⊡ g) = (castMat K f).prod (castMat K g) := by
  ext
  simp [cast_apply, Mat.prod_apply, RowsMat.prod]

theorem cast_add (f g : Mat A B) : castMat K (f + g) = castMat K f + castMat K g := by
  ext
  simp [cast_apply]

theorem cast_zero : castMat K (0 : Mat A B) = 0 := by ext; simp [cast_apply]

theorem cast_smul (f : Mat A B) (q : ℚ) :
    castMat K (q • f) = fun i => (q : K) • castMat K f i := by
  ext
  simp [cast_apply]

theorem cast_send (f : ∀ i, A i → B i) :
    castMat K (.send f) = sendMat K f := by
  ext
  simp [cast_apply, Mat.send_apply, sendMat, apply_ite Rat.cast]

theorem cast_gate (g : A.Gate B) :
    castMat K (.gate g) = gateMat K g :=
  cast_send ..

variable {K}

theorem cast_small (S : Setup K I) (f : Mat A B) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in S.u, ∀ b a, (S.C i).scalar (castMat K f i b a) ≤ ↑c := by
  obtain ⟨n, hn, h⟩ := f.bounded
  filter_upwards [S.rat ((n : ℚ)⁻¹) c hc] with i hi b a
  obtain ⟨z, hz⟩ := (h i b a).out
  have eq : f i b a = (n : ℚ)⁻¹ * (z : ℚ) := by rw [hz, inv_mul_cancel_left₀ (by positivity)]
  rw [cast_apply, eq, Rat.cast_mul, Rat.cast_intCast, Tariff.scalar_mul]
  have hz' : (S.C i).scalar (z : K) ≤ 0 :=
    (S.C i).scalar_nonpos.mpr (((S.C i).ultra (S.na i)).apply_intCast_le_one (by simp) (map_one _) (by simp))
  exact (add_le_add hi hz').trans_eq (add_zero _)

variable (T : Table S)

def act (f : Mat A B) (x : T.X A) : T.X B := T.push (castMat K f) x

lemma act_id (x : T.X A) : T.act .id x = x := by rw [act, cast_id, T.push_id]

lemma act_comp (f : Mat B C) (g : Mat A B) (x : T.X A) :
    T.act (f ⋄ g) x = T.act f (T.act g x) := by rw [act, cast_comp, T.push_comp]; rfl

lemma act_add (f g : Mat A B) (x : T.X A) :
    T.act (f+g) x ≤ T.act f x ⊔ T.act g x := by rw [act, cast_add]; exact T.push_add ..

lemma act_zero (x : T.X A) (y : T.X B) : T.act 0 x ≤ y := by
  rw [act, cast_zero]; exact T.push_zero ..

lemma act_scalar (q : ℚ) (x : T.X A) : T.act (q • Mat.id) x ≤ x := by
  rw [act, cast_smul, cast_id]
  exact T.push_rat ..

lemma act_o (f : Mat A B) : T.act f (T.X A).o ≤ (T.X B).o :=
  T.push_o (cast_small S f)

lemma act_prod (f : Mat A C) (g : Mat B E) (x : T.X A) (y : T.X B) :
    T.act (f ⊡ g) (T.prod x y) = T.prod (T.act f x) (T.act g y) := by
  rw [act, cast_prod, ← T.prod_push]
  rfl

lemma act_gate (g : A.Gate B) (x : T.X A) : T.act (.gate g) x = T.perm g x := by
  rw [act, cast_gate, T.push_gate]

lemma perm_act (g : A.Gate B) (h : C.Gate E) (m : Mat A C) (n : Mat B E)
    (e : ∀ i c a, m i c a = n i (h i c) (g i a)) (x : T.X A) :
    T.perm h (T.act m x) = T.act n (T.perm g x) :=
  T.perm_push g h _ _ (fun i c a => congrArg Rat.cast (e i c a)) x

/-! ## Left tile -/

@[instance_reducible]
def left (τ : Type) : Tile I τ where
  plate A _ := T.X A
  push := T.act
  rel _ x := x
  ten := T.prod
  push_id := T.act_id
  push_comp := T.act_comp
  push_lift _ := T.push_lift _
  push_sup _ := T.push_sup _
  push_add := T.act_add
  push_scalar := T.act_scalar
  push_zero := T.act_zero
  push_o f _ := T.act_o f
  rel_id _ := rfl
  rel_trans _ _ _ := rfl
  rel_lift _ _ _ := rfl
  rel_sup _ _ _ := rfl
  rel_o _ _ _ _ := rfl
  rel_push _ _ _ := rfl
  unit x := (T.act_gate ..).trans (T.prod_runit x)
  swap x y := (T.act_gate ..).trans (T.prod_swap x y)
  assoc x y z := (T.act_gate ..).trans (T.prod_assoc x y z)
  lift_ten := T.lift_prod
  ten_lift := T.prod_lift
  sup_ten := T.sup_prod
  ten_sup := T.prod_sup
  ten_o _ _ _ _ := T.prod_o
  push_ten := T.act_prod
  rel_ten _ _ _ _ := rfl

/-! ## The right tile -/

variable {τ : Type} (D : Decor τ) {L M N : Layout τ}

abbrev Y (A : Rows I) (L : Layout τ) := T.X (D.rows A L)

def aug (g : A.Gate B) (r : Hom L M) : (D.rows A L).Gate (D.rows B M) :=
  g.prod (fun _ => r.relabel _)

def actY (f : Mat A B) (x : T.Y D A L) : T.Y D B L :=
  T.act (f ⊡ Mat.id) x

def rel (r : Hom L M) (x : T.Y D A L) : T.Y D A M :=
  T.perm (aug D (.refl _) r) x

def ten (x : T.Y D A L) (y : T.Y D B M) : T.Y D (A.prod B) (L ++ₗ M) :=
  T.perm (zip D A B L M) (T.prod x y)

variable {D}

lemma actY_gate (g : A.Gate B) (x : T.Y D A L) :
    T.actY D (.gate g) x = T.perm (aug D g (.refl L)) x := by
  rw [← T.act_gate, aug, Mat.gate_prod]
  rfl

lemma rel_gate (g : A.Gate B) (r : Hom L M) (x : T.Y D A L) :
    T.rel D r (T.actY D (.gate g) x) = T.perm (aug D g r) x := by
  rw [rel, T.actY_gate, ← T.perm_trans]
  rfl

lemma actY_comp (f : Mat B C) (g : Mat A B) (x : T.Y D A L) :
    T.actY D (f ⋄ g) x = T.actY D f (T.actY D g x) := by
  simp only [actY, ← T.act_comp, Mat.prod_comp_prod, Mat.id_comp]

lemma smul_prod (q : ℚ) (f : Mat A C) (g : Mat B E) :
    (q • f) ⊡ g = q • (f ⊡ g) := by ext; simp [Mat.prod_apply, mul_assoc]

lemma actY_scalar (q : ℚ) (x : T.Y D A L) : T.actY D (q • Mat.id) x ≤ x := by
  rw [actY, smul_prod, Mat.id_prod_id]
  exact T.act_scalar ..

lemma rel_trans (r : Hom L M) (s : Hom M N) (x : T.Y D A L) :
    T.rel D (r.trans s) x = T.rel D s (T.rel D r x) := by
  unfold rel aug
  rw [← T.perm_trans, Hom.relabel_trans]
  rfl

lemma rel_actY (r : Hom L M) (f : Mat A B) (x : T.Y D A L) :
    T.rel D r (T.actY D f x) = T.actY D f (T.rel D r x) := by
  apply T.perm_act
  rintro i ⟨b,j⟩ ⟨a,k⟩
  simp [Mat.prod_apply, Matrix.one_apply, aug, Rows.Gate.prod, Rows.Gate.refl]

lemma ten_rel {L' M'} (r : Hom L L') (s : Hom M M')
    (x : T.Y D A L) (y : T.Y D B M) :
    T.rel D (r.append s) (T.ten D x y) = T.ten D (T.rel D r x) (T.rel D s y) := by
  unfold rel ten
  rw [T.prod_perm, ← T.perm_trans, ← T.perm_trans]
  congr 1
  funext i
  apply Equiv.ext
  rintro ⟨⟨a,j⟩,⟨b,k⟩⟩
  exact Prod.ext rfl (Hom.relabel_append ..)

lemma actY_ten (f : Mat A C) (g : Mat B E) (x : T.Y D A L) (y : T.Y D B M) :
    T.actY D (f ⊡ g) (T.ten D x y) = T.ten D (T.actY D f x) (T.actY D g y) := by
  symm
  unfold ten actY
  rw [← T.act_prod]
  apply T.perm_act
  rintro i ⟨⟨c,t⟩,⟨d,u⟩⟩ ⟨⟨a,v⟩,⟨b,w⟩⟩
  simp [Mat.prod_apply, Matrix.one_apply, zip, ite_and]
  split_ifs <;> rfl

lemma ten_swap (x : T.Y D A L) (y : T.Y D B M) :
    T.rel D (.swap L M) (T.actY D (.gate (.swap A B)) (T.ten D x y)) = T.ten D y x := by
  rw [T.rel_gate, ten, ten, ← T.prod_swap, ← T.perm_trans, ← T.perm_trans]
  congr 1
  funext i
  apply Equiv.ext
  rintro ⟨⟨a,j⟩,⟨b,k⟩⟩
  exact Prod.ext rfl (Hom.relabel_swap ..)

lemma prod_perm_left (g : A.Gate C) (x : T.X A) (y : T.X B) :
    T.prod (T.perm g x) y = T.perm (g.prod (.refl B)) (T.prod x y) := by
  rw [← T.prod_perm, T.perm_refl]

lemma prod_perm_right (g : B.Gate E) (x : T.X A) (y : T.X B) :
    T.prod x (T.perm g y) = T.perm ((Rows.Gate.refl A).prod g) (T.prod x y) := by
  rw [← T.prod_perm, T.perm_refl]

lemma ten_assoc (x : T.Y D A L) (y : T.Y D B M) (z : T.Y D C N) :
    T.rel D (.assoc L M N) (T.actY D (.gate (.assoc A B C))
      (T.ten D (T.ten D x y) z)) = T.ten D x (T.ten D y z) := by
  rw [T.rel_gate]
  unfold ten
  rw [T.prod_perm_left, T.prod_perm_right, ← T.prod_assoc]
  simp only [← T.perm_trans]
  congr 1
  funext i
  apply Equiv.ext
  rintro ⟨⟨⟨a,j⟩,⟨b,k⟩⟩,⟨c,l⟩⟩
  exact Prod.ext rfl (Hom.relabel_assoc ..)

lemma ten_unit (x : T.Y D A L) :
    T.rel D (.right L) (T.actY D (.gate (.runit A))
      (T.ten D x (T.Y D (.unit I) empty).o)) = x := by
  let g : (Rows.unit I).Gate (D.rows (.unit I) empty) :=
    fun _ => (Equiv.prodUnique Unit (D.Let empty)).symm
  rw [T.rel_gate, ten, ← T.perm_o g, T.prod_perm_right, ← T.perm_trans, ← T.perm_trans]
  exact T.prod_runit x

variable (D)

@[instance_reducible]
def right : Tile I τ where
  plate := T.Y D
  push := T.actY D
  rel := T.rel D
  ten := T.ten D
  push_id x := by rw [actY, Mat.id_prod_id, T.act_id]
  push_comp := T.actY_comp
  push_lift _ := T.push_lift _
  push_sup _ := T.push_sup _
  push_add f g x := by rw [actY, Mat.add_prod]; exact T.act_add ..
  push_scalar := T.actY_scalar
  push_zero x y := by rw [actY, Mat.zero_prod]; exact T.act_zero ..
  push_o _ _ := T.act_o _
  rel_id x := T.perm_refl x
  rel_trans := T.rel_trans
  rel_lift _ := T.perm_lift _
  rel_sup _ := T.perm_sup _
  rel_o _ _ _ _ := T.perm_o _
  rel_push := T.rel_actY
  unit := T.ten_unit
  swap := T.ten_swap
  assoc := T.ten_assoc
  lift_ten x y t := by rw [ten, T.lift_prod, T.perm_lift]; rfl
  ten_lift x y t := by rw [ten, T.prod_lift, T.perm_lift]; rfl
  sup_ten x x' y := by rw [ten, T.sup_prod, T.perm_sup]; rfl
  ten_sup x y y' := by rw [ten, T.prod_sup, T.perm_sup]; rfl
  ten_o _ _ _ _ := by rw [ten, T.prod_o, T.perm_o]
  push_ten := T.actY_ten
  rel_ten := T.ten_rel

/-! ## Slot compatibility -/

variable (P : Slots)

lemma stk_act (x : P → T.X A) :
    T.stk P x = Finset.univ.sup' Finset.univ_nonempty
      (fun j => T.act (.slot P j) (x j)) := by
  simp only [act, Mat.slot, cast_send, T.stk_eq, slotMat]

lemma left_stack (L : Layout τ) (x : P → T.X A) :
    (T.left τ).stack P (L := L) x = T.stk P x :=
  (T.stk_act P x).symm

lemma mix_act (g : P.GLQ) (x : T.X (copies P A)) :
    T.mix P g x = T.act (.mix P g) x := by
  rw [act, Mat.mix, cast_prod, cast_id, T.mix_eq]
  rfl

lemma left_mix (L : Layout τ) (g : P.GLQ) (x : T.X (copies P A)) :
    (T.left τ).mix P g (L := L) x = T.mix P g x :=
  (T.mix_act P g x).symm

lemma perm_act_out (h : C.Gate E) (m : Mat A C) (n : Mat A E)
    (e : ∀ i c a, m i c a = n i (h i c) a) (x : T.X A) :
    T.perm h (T.act m x) = T.act n x := by
  rw [T.perm_act (.refl A) h m n e, T.perm_refl]

lemma right_stack (x : P → T.Y D A L) :
    (T.right D).stack P x = T.perm (shuffle D P A L) (T.stk P x) := by
  symm
  rw [T.stk_act, T.perm_sup', Tile.stack]
  refine Finset.sup'_congr _ rfl (fun j _ => T.perm_act_out _ _ (Mat.slot P j ⊡ Mat.id) ?_ _)
  rintro i ⟨k,b,t⟩ ⟨a,u⟩
  simp [Mat.slot, Mat.prod_apply, Mat.send_apply, Matrix.one_apply, shuffle, ite_and]
  split_ifs <;> simp_all

lemma right_mix (g : P.GLQ) (x : T.Y D (copies P A) L) :
    (T.right D).mix P g x =
      T.perm (shuffle D P A L) (T.mix P g (T.perm (shuffle D P A L).symm x)) := by
  symm
  refine (congrArg _ (T.mix_act P g _)).trans
    ((T.perm_act (shuffle D P A L) _ _ (Mat.mix P g ⊡ Mat.id) ?_ _).trans ?_)
  · rintro i ⟨k,b,t⟩ ⟨j,a,u⟩
    simp [Mat.mix, Mat.prod_apply, Matrix.one_apply, shuffle, ite_and]
    split_ifs <;> simp_all
  · rw [T.perm_cancel']
    rfl

end OAI.NumberTheory.BSD.RADCOM.Print.Table
