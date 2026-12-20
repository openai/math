module
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Stroke
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Good
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-! # Flattening molds -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph
open OAI.NumberTheory.HeckeWeil AR G
open Sheet Filter
open scoped Topology

open scoped Classical
variable {X Y Z T : Mold} {n m k : ℕ} {W : Coh} {F : NF}

namespace Glyph

@[instance_reducible] def lane : Mold → Slots :=
  Mold.rec (.of Unit) (.of Unit) (fun _ _ _ => .of Unit)
    (fun _ _ I J => .of (I ⊕ J))
    (fun _ _ I J => .of (I × J))

structure Form (X : Mold) (n : ℕ) : Prop where
  basic : X.Basic
  grade : X.grade = n

namespace Form

lemma of (a : X.Basic) : Form X X.grade := ⟨a,rfl⟩
lemma one : Form 1 0 := of Mold.basic_one

lemma add (a : Form X n) (b : Form Y n) : Form (X+Y) n :=
  ⟨a.basic.add b.basic (a.grade.trans b.grade.symm), a.grade⟩

lemma mul (a : Form X n) (b : Form Y m) (h : n + m = k) : Form (X*Y) k :=
  ⟨a.basic.mul b.basic, by simp [a.grade,b.grade,h]⟩

lemma left (a : Form (X+Y) n) : Form X n := ⟨a.basic.1,a.grade⟩
lemma right (a : Form (X+Y) n) : Form Y n :=
  ⟨a.basic.2.1,a.basic.2.2.symm.trans a.grade⟩

def raw : (X : Mold) → ∀ {n}, Form X n → ∀ D, Ix (lane X) n D ≃ X.ix D :=
  Mold.rec
    (by intro n a D; obtain rfl := a.grade; exact Equiv.prodPUnit Unit)
    (by intro n a D; obtain rfl := a.grade
        exact (Equiv.punitProd _).trans (Equiv.prodPUnit _))
    (fun _ _ _ {_} a => False.elim a.basic)
    (fun _ _ x y {_} a D => (Equiv.sumProdDistrib ..).trans
      (Equiv.sumCongr (x a.left D) (y a.right D)))
    (fun X Y x y {_} a D =>
      (Equiv.prodCongr (Equiv.refl _) (zip X.grade Y.grade _ a.grade D).symm).trans <|
      (Equiv.prodProdProdComm ..).trans <|
      Equiv.prodCongr (x (of a.basic.1) D) (y (of a.basic.2) D))

def coord (a : Form X n) (D) : Ix (lane X) n D ≃ X.ix D := raw X a D

lemma coord_left (a : Form (X+Y) n) (D i x) :
    a.coord D (Sum.inl i,x) = Sum.inl (a.left.coord D (i,x)) := rfl

lemma coord_right (a : Form (X+Y) n) (D i x) :
    a.coord D (Sum.inr i,x) = Sum.inr (a.right.coord D (i,x)) := rfl

lemma coord_mul (a : Form X n) (b : Form Y m) (h : n + m = k) (D i j x y) :
    (a.mul b h).coord D ((i,j), zip n m k h D (x,y)) =
      (a.coord D (i,x), b.coord D (j,y)) := by
  obtain rfl := a.grade
  obtain rfl := b.grade
  generalize hm : zip _ _ _ h D (x,y) = z
  apply congrArg (fun p => (a.coord D (i,p.1), b.coord D (j,p.2)))
    ((zip _ _ _ h D).symm_apply_eq.mpr hm.symm)

end Form

def tile (a : Form X n) (b : Form Y n) (A : X.Mat Y) (i : lane Y) (j : lane X) : Bar n :=
  fun D => (A D).submatrix (fun r => b.coord D (i,r)) (fun s => a.coord D (j,s))

variable (a : Form X n) (b : Form Y n)

lemma tile_add (A B : X.Mat Y) (i j) :
    tile a b (A+B) i j = tile a b A i j + tile a b B i j := rfl

lemma tile_comp (c : Form Z n) (A : X.Mat Y) (B : Y.Mat Z) (i j) :
    tile a c (B.comp A) i j = ∑ l, tile b c B i l * tile a b A l j := by
  ext D r s
  simp only [Finset.sum_apply, Matrix.sum_apply, tile, Mold.Mat.comp, Matrix.submatrix_apply,
    Pi.mul_apply, Matrix.mul_apply]
  rw [← (b.coord D).sum_comp, Fintype.sum_prod_type]

lemma tile_ten (c : Form Z m) (d : Form T m) (h : n + m = k)
    (A : X.Mat Y) (B : Z.Mat T) (i j p q) :
    tile (a.mul c h) (b.mul d h) (A.ten B) (i,p) (j,q) =
      kron h (tile a b A i j) (tile c d B p q) := by
  ext D r s
  obtain ⟨⟨u,v⟩,rfl⟩ := (zip n m k h D).surjective r
  obtain ⟨⟨x,y⟩,rfl⟩ := (zip n m k h D).surjective s
  rw [kron_entry, tile, Matrix.submatrix_apply, Form.coord_mul, Form.coord_mul]
  rfl

open Budget

lemma tile_ore {A : X.Mat Y} (p : A.Prim F) (i j) : Ore F (tile a b A i j) :=
  ⟨ent_submatrix p.based .., ent_submatrix (whole_entries.mpr p.integral) ..,
    ent_submatrix p.paid.choose_spec.paid ..⟩

lemma tile_fee {A : X.Mat Y} {h : ℝ} (p : Pays (h • Bill.atRP none) (entries A)) (i j) :
    PaysFee (tile a b A i j) h :=
  ent_submatrix p _ _

lemma forms {A : X.Mat Y} (p : A.Prim F) :
    ∃ n, Form X n ∧ Form Y n :=
  ⟨X.grade, .of p.src, ⟨p.tgt,p.grade.symm⟩⟩

end Glyph

namespace Stencil
open Glyph

variable (S : Stencil W F)

def rack : ∀ X, W.C.Stack (lane X) :=
  Mold.rec (.single 1) (.single S.B) (fun _ _ _ => .single 1)
    (fun _ _ x y => x.plus y) (fun _ _ x y => x.tensor y)

lemma rack_part (a : Form X n) (i) : (S.rack X).part i = S.B ^ n := by
  induction X generalizing n with
  | one => rw [show n = 0 from a.grade.symm, pow_zero]; rfl
  | block => rw [← a.grade, Mold.grade_block, pow_one]; rfl
  | atom => exact False.elim a.basic
  | add X Y x y =>
    rcases i with i | i
    · exact x a.left i
    · exact y a.right i
  | mul X Y x y =>
    rw [show n = X.grade + Y.grade from a.grade.symm, pow_add, ← x (.of a.basic.1) i.1,
      ← y (.of a.basic.2) i.2]
    rfl

def obj (X : Mold) := (S.rack X).total

def deck (X : Mold) := (S.rack X).map W.η

lemma deck_part (a : Form X n) (i) : (S.deck X).part i = S.X n :=
  congrArg W.η.ob (S.rack_part a i)

variable [W.Strict]

lemma deck_mul (X Y) : S.deck (X*Y) = (S.deck X).tensor (S.deck Y) :=
  W.η.map_tensor (S.rack X) (S.rack Y)

lemma deck_one : S.deck 1 = .single 1 := by
  change (Stack.single 1).map W.η = Stack.single 1
  apply Stack.ext_inc
  · simp [Map.ob_one]
  · exact W.η.ob_one
  · funext i; simp [Map.arr_idT,Map.ob_one]

lemma deck_add (X Y) : S.deck (X+Y) = (S.deck X).plus (S.deck Y) := by
  let s := S.rack X; let t := S.rack Y
  change (s.plus t).map W.η = (s.map W.η).plus (t.map W.η)
  apply Stack.ext_inc
  · funext i; cases i <;> rfl
  · exact W.η.ob_plusT ..
  · funext i
    cases i <;> simp [Map.arr_compT,Map.arr_inlT,Map.arr_inrT]

/-! ## Reading tiles -/

def cast (A : X.Mat Y) : W.G.Arr :=
  if p : Form X X.grade ∧ Form Y X.grade then
    (S.deck X).mat (S.deck Y) fun i j => S.stroke (tile p.1 p.2 A i j)
  else (S.deck X).total.zero (S.deck Y).total

lemma cast_on (A : X.Mat Y) : S.cast A :ₒ (S.deck X).total ⟶ (S.deck Y).total := by
  unfold cast; split <;> simp

variable (a : Form X n) (b : Form Y n)

lemma cast_form (A : X.Mat Y) :
    S.cast A = (S.deck X).mat (S.deck Y) (fun i j => S.stroke (tile a b A i j)) := by
  obtain rfl := a.grade
  exact dite_eq_left ⟨a,b⟩

lemma tile_on (A : X.Mat Y) (i j) :
    S.stroke (tile a b A i j) :ₒ (S.deck X).part j ⟶ (S.deck Y).part i := by
  rw [S.deck_part a, S.deck_part b]
  exact S.stroke_on _

lemma cast_eq (A : X.Mat Y) (f : W.G.Arr)
    (h : f :ₒ (S.deck X).total ⟶ (S.deck Y).total) :
    S.cast A = f ↔ ∀ i j, (S.deck Y).pr i ⊚ f ⊚ (S.deck X).inc j =
      S.stroke (tile a b A i j) := by
  rw [S.cast_form a b, eq_comm, Stack.eq_mat_iff _ _ (S.tile_on a b A) h]

lemma cast_tile (A : X.Mat Y) :
    ∀ i j, (S.deck Y).pr i ⊚ S.cast A ⊚ (S.deck X).inc j = S.stroke (tile a b A i j) :=
  (S.cast_eq a b A _ (S.cast_on A)).mp rfl

lemma cast_add {A B : X.Mat Y} (p : A.Prim F) (q : B.Prim F) :
    S.cast (A+B) = S.cast A + S.cast B := by
  obtain ⟨_,a,b⟩ := forms p
  rw [S.cast_form a b, S.cast_form a b, S.cast_form a b, ← Stack.mat_add]
  · congr 1
    funext i j
    rw [tile_add, S.stroke_add (tile_ore a b p i j) (tile_ore a b q i j)]
  exact fun i j => (S.stroke_on _).par (S.stroke_on _)

lemma cast_comp {A : X.Mat Y} {B : Y.Mat Z} (q : B.Prim F) (p : A.Prim F) :
    S.cast (B.comp A) = S.cast B ⊚ S.cast A := by
  obtain ⟨k,a,b⟩ := forms p
  have c : Form Z k := ⟨q.tgt,q.grade.symm.trans b.grade⟩
  rw [S.cast_form a c, S.cast_form b c, S.cast_form a b,
    Stack.mat_comp_mat _ _ _ _ (S.tile_on a b A)]
  congr 1
  funext i j
  rw [tile_comp a b, S.deck_part a, S.deck_part c, S.stroke_sum, ← Ob.sumAll_eq]
  · exact Ob.sumAll_congr _ _ fun l =>
      S.stroke_mul (tile_ore b c q i l) (tile_ore a b p l j)
  exact fun l => (tile_ore b c q i l).mul (tile_ore a b p l j)

lemma cast_ten {A : X.Mat Y} {B : Z.Mat T} (p : A.Prim F) (q : B.Prim F) :
    S.cast (A.ten B) = S.cast A * S.cast B := by
  obtain ⟨_,a,b⟩ := forms p
  obtain ⟨_,c,d⟩ := forms q
  rw [S.cast_eq (a.mul c rfl) (b.mul d rfl), S.deck_mul, S.deck_mul]
  · rintro ⟨i,k⟩ ⟨j,l⟩
    rw [tile_ten a b c d rfl, Stack.tensor_inc, Stack.tensor_pr,
      ← Arr.comp_mul_comp, ← Arr.comp_mul_comp,
      S.cast_tile a b, S.cast_tile c d,
      S.stroke_kron _ (tile_ore a b p i j) (tile_ore c d q k l)]
    all_goals simp [(S.cast_on _).src,(S.cast_on _).tgt]
  · rw [S.deck_mul, S.deck_mul]
    exact (S.cast_on A).mul (S.cast_on B)

/-! ## Structural maps -/

private lemma cast_perm (e : (D : ℕ) → X.ix D ≃ Y.ix D)
    (tot : (S.deck X).total = (S.deck Y).total) (f : lane X → lane Y)
    (lit : ∀ j D x, e D (a.coord D (j,x)) = b.coord D (f j,x))
    (cat : ∀ j, (S.deck X).inc j = (S.deck Y).inc (f j)) :
    S.cast (Mold.Mat.perm e) = (S.deck Y).total.id := by
  refine (S.cast_eq a b _ _ (by simp [tot])).mpr fun i j => ?_
  have t : tile a b (Mold.Mat.perm e) i j = if i = f j then 1 else 0 := by
    ext D x y
    simp only [tile, Mold.Mat.perm, Matrix.submatrix_apply, id_eq,
      a.basic.id_eq_one, Pi.one_apply, Matrix.one_apply, Equiv.symm_apply_eq,
      lit, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs <;> simp_all [Matrix.one_apply]
  rw [cat, Arr.id_comp (by simp), t]
  split
  · subst i; rw [Stack.pr_inc, S.deck_part b, S.stroke_one]
  · rw [Stack.pr_inc_ne _ ‹_›, S.deck_part b, S.deck_part b, S.stroke_zero]

lemma cast_id (x : X.Basic) :
    S.cast X.id = (S.deck X).total.id :=
  S.cast_perm (.of x) (.of x) (fun _ => .refl _) rfl id (fun _ _ _ => rfl) (fun _ => rfl)

lemma cast_lunit (x : X.Basic) :
    S.cast X.lunit = (S.deck X).total.id := by
  have a := Form.of x
  have h := Nat.zero_add X.grade
  refine S.cast_perm (Form.one.mul a h) a _ (by simp [S.deck_mul,S.deck_one])
    (fun i => i.2) ?_ ?_
  · rintro ⟨i,j⟩ D x'
    have e := Form.coord_mul Form.one a h D i j () x'
    rw [zip_left] at e
    rw [e]
    rfl
  · intro; simp only [S.deck_mul, S.deck_one, Stack.tensor_inc, Stack.single_inc]
    rw [Ob.id_one]; simp

lemma cast_runit (x : X.Basic) :
    S.cast X.runit = (S.deck X).total.id := by
  have a := Form.of x
  refine S.cast_perm (a.mul Form.one (Nat.add_zero _)) a _ (by simp [S.deck_mul,S.deck_one])
    (fun i => i.1) ?_ ?_
  · rintro ⟨i,j⟩ D x'
    have e := Form.coord_mul a Form.one (Nat.add_zero _) D i j x' ()
    rw [zip_right] at e
    rw [e]
    rfl
  · intro; simp only [S.deck_mul, S.deck_one, Stack.tensor_inc, Stack.single_inc]
    rw [Ob.id_one]; simp

lemma cast_assoc (x : X.Basic) (y : Y.Basic) (z : Z.Basic) :
    S.cast (X.assoc Y Z) =
      ((S.deck X).total * (S.deck Y).total * (S.deck Z).total).id := by
  have a := Form.of x; have b := Form.of y; have c := Form.of z
  have h := Nat.add_assoc X.grade Y.grade Z.grade
  refine (S.cast_perm ((a.mul b rfl).mul c h) (a.mul (b.mul c rfl) rfl) _
    (by simp [S.deck_mul,mul_assoc]) (fun p => (p.1.1,(p.1.2,p.2))) ?_ ?_).trans
      (by simp [S.deck_mul,mul_assoc])
  · rintro ⟨⟨i,j⟩,l⟩ D w
    obtain ⟨⟨u,z⟩,rfl⟩ := (zip _ _ _ h D).surjective w
    obtain ⟨⟨v,w⟩,rfl⟩ := (zip X.grade Y.grade _ rfl D).surjective u
    rw [Form.coord_mul (a.mul b rfl) c h, Form.coord_mul a b rfl,
      zip_assoc rfl (show Y.grade + Z.grade = _ from rfl) h,
      Form.coord_mul a (b.mul c rfl) rfl, Form.coord_mul b c rfl]
    rfl
  · simp [S.deck_mul,mul_assoc]

private lemma tile_swap (c : Form Z m) (h : n + m = k) (h' : m + n = k)
    (i : lane (Z*X)) (p : lane X) (q : lane Z) :
    tile (a.mul c h) (c.mul a h') (X.swap Z) i (p,q) =
      if i = (q,p) then braid h else 0 := by
  ext D x y
  obtain ⟨⟨u,v⟩,rfl⟩ := (zip n m k h D).surjective y
  simp only [tile, Mold.swap, Mold.Mat.perm, Matrix.submatrix_apply, id_eq,
    (a.basic.mul c.basic).id_eq_one, Pi.one_apply, Matrix.one_apply,
    Equiv.symm_apply_eq]
  rw [Form.coord_mul a c h]
  change (if _ = ((c.coord D) (q,v), (a.coord D) (p,u)) then _ else _) = _
  erw [← Form.coord_mul c a h']
  refine (ite_cond_congr (propext ((c.mul a h').coord D).apply_eq_iff_eq)).trans ?_
  simp only [Prod.mk.injEq]
  by_cases e : i = (q,p) <;> simp [e, braid, twist_zip]

lemma cast_swap (x : X.Basic) (y : Y.Basic) :
    S.cast (X.swap Y) = (S.deck X).total.swap (S.deck Y).total := by
  have a := Form.of x; have b := Form.of y
  have h := Nat.add_comm Y.grade X.grade
  refine (S.cast_eq (a.mul b rfl) (b.mul a h) _ _ (by simp [S.deck_mul])).mpr ?_
  rintro i ⟨p,q⟩
  have e : (S.deck X).total.swap (S.deck Y).total ⊚ (S.deck (X*Y)).inc (p,q) =
      (S.deck (Y*X)).inc (q,p) ⊚ (S.X X.grade).swap (S.X Y.grade) := by
    rw [S.deck_mul, S.deck_mul, Stack.tensor_inc, Stack.tensor_inc]
    apply Ob.swap_nat_on
    · simp [S.deck_part a]
    · simp [S.deck_part b]
  rw [tile_swap a b rfl h, e, ← Arr.comp_assoc]
  split
  · subst i
    rw [Stack.pr_inc, S.stroke_braid, S.deck_part (b.mul a h), ← h,
      S.X_join, Arr.id_comp (by simp)]
  · rw [Stack.pr_inc_ne _ ‹_›, Arr.zero_comp, Ob.src_swap,
      S.deck_part (b.mul a h), S.stroke_zero, S.X_join]

lemma cast_fst (x : X.Basic) (y : Y.Basic) (h : X.grade = Y.grade) :
    S.cast (X.fst Y) = (S.deck X).total.fst (S.deck Y).total := by
  have a := Form.of x
  have b : Form Y X.grade := ⟨y,h.symm⟩
  refine (S.cast_eq (a.add b) a _ _ (by simp [S.deck_add])).mpr ?_
  rw [S.deck_add]
  rintro i (j|j)
  · change _ = S.stroke (tile a a X.id i j)
    rw [← S.cast_tile, S.cast_id a.basic, Stack.plus_inc, Sum.elim_inl]
    rw [← Arr.comp_assoc (f := (S.deck X).inc j), Ob.fst_inl]
  · change _ = S.stroke (0 : Bar X.grade)
    rw [S.stroke_zero, Stack.plus_inc, Sum.elim_inr,
      ← Arr.comp_assoc (f := (S.deck Y).inc j), Ob.fst_inr, Arr.zero_comp, Arr.comp_zero]
    simp [S.deck_part a,S.deck_part b]

lemma cast_snd (x : X.Basic) (y : Y.Basic) (h : X.grade = Y.grade) :
    S.cast (X.snd Y) = (S.deck X).total.snd (S.deck Y).total := by
  have a := Form.of x
  have b : Form Y X.grade := ⟨y,h.symm⟩
  refine (S.cast_eq (a.add b) b _ _ (by simp [S.deck_add])).mpr ?_
  rw [S.deck_add]
  rintro i (j|j)
  · change _ = S.stroke (0 : Bar X.grade)
    rw [S.stroke_zero, Stack.plus_inc, Sum.elim_inl,
      ← Arr.comp_assoc (f := (S.deck X).inc j), Ob.snd_inl, Arr.zero_comp, Arr.comp_zero]
    simp [S.deck_part a,S.deck_part b]
  · change _ = S.stroke (tile b b Y.id i j)
    rw [← S.cast_tile, S.cast_id b.basic, Stack.plus_inc, Sum.elim_inr]
    rw [← Arr.comp_assoc (f := (S.deck Y).inc j), Ob.snd_inr]

lemma cast_zero : S.cast (0 : X.Mat Y) = (S.deck X).total.zero (S.deck Y).total := by
  by_cases p : Form X X.grade ∧ Form Y X.grade
  · refine (S.cast_eq p.1 p.2 _ _ (by simp)).mpr fun i j => ?_
    change _ = S.stroke (0 : Bar X.grade)
    rw [S.stroke_zero, Arr.zero_comp, Arr.comp_zero]
    simp [S.deck_part p.1,S.deck_part p.2]
  exact dite_eq_right p

end Stencil
end OAI.NumberTheory.BSD.RADCOM.Graph
