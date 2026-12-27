module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.On


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped _root_.Matrix Kronecker
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive

namespace Cups
open _root_.Matrix Matrix
variable {R : Type*} [CommRing R]

private def cup (R X Y : Type*) [CommRing R] [DecidableEq X] [DecidableEq Y] :
    Matrix (Y × X × Y) X R :=
  .of fun ⟨j,i,k⟩ a => if j = k then if i = a then 1 else 0 else 0

private def cap (R X Y : Type*) [CommRing R] [DecidableEq X] [DecidableEq Y] :
    Matrix Y (X × X × Y) R :=
  .of fun b ⟨j,i,k⟩ => if b = k then if j = i then 1 else 0 else 0

variable {X Y I J K : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private theorem mul_cup (A : Matrix J Y R) (B : Matrix I X R) (C : Matrix K Y R)
    (j : J) (i : I) (k : K) (a : X) :
    ((A ⊗ₖ (B ⊗ₖ C)) * cup R X Y) (j,i,k) a = (A * Cᵀ) j k * B i a := by
  simp [mul_apply, Fintype.sum_prod_type, cup, mul_ite, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm (B i a), _root_.mul_assoc]

omit [Fintype Y] in
private theorem cup_mul (B : Matrix X I R) (j : Y) (i : X) (k : Y) (a : I) :
    (cup R X Y * B) (j,i,k) a = (1 : Matrix Y Y R) j k * B i a := by
  by_cases h : j = k <;> simp [mul_apply, cup, h, ite_mul, one_apply]

private theorem cap_mul (A : Matrix X J R) (B : Matrix X I R) (C : Matrix Y K R)
    (b : Y) (j : J) (i : I) (k : K) :
    (cap R X Y * (A ⊗ₖ (B ⊗ₖ C))) b (j,i,k) = (Aᵀ * B) j i * C b k := by
  simp [mul_apply, Fintype.sum_prod_type, cap, ite_mul, Finset.sum_mul, _root_.mul_assoc]

omit [Fintype X] in
private theorem mul_cap (C : Matrix K Y R) (b : K) (j i : X) (k : Y) :
    (C * cap R X Y) b (j,i,k) = (1 : Matrix X X R) j i * C b k := by
  by_cases h : j = i <;> simp [mul_apply, cap, h, mul_ite, one_apply]

private theorem snake : cap R X X * cup R X X = 1 := by
  apply Matrix.ext
  intro i j
  simp [mul_apply, Fintype.sum_prod_type, cap, cup, one_apply]

omit [Fintype X] [Fintype Y] in
private theorem cast_cup : (cup ℤ X Y).castInt R = cup R X Y := by
  ext; simp [cup]

omit [Fintype X] [Fintype Y] in
private theorem cast_cap : (cap ℤ X Y).castInt R = cap R X Y := by
  ext; simp [cap]

private theorem cup_natural (A : Matrix Y Y R) (B : Matrix X X R) (C : Matrix Y Y R)
    (h : A * Cᵀ = 1) :
    (A ⊗ₖ (B ⊗ₖ C)) * (cup ℤ X Y).castInt R = (cup ℤ X Y).castInt R * B := by
  rw [cast_cup]
  apply Matrix.ext
  rintro ⟨j,i,k⟩ a
  rw [mul_cup, cup_mul, h]

private theorem cap_natural (A : Matrix X X R) (B : Matrix X X R) (C : Matrix Y Y R)
    (h : Aᵀ * B = 1) :
    C * (cap ℤ X Y).castInt R = (cap ℤ X Y).castInt R * (A ⊗ₖ (B ⊗ₖ C)) := by
  rw [cast_cap]
  apply Matrix.ext
  rintro b ⟨j,i,k⟩
  rw [cap_mul, mul_cap, h]

section
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

private theorem cup_beta (f : Matrix Z Y R) :
    (f ⊗ₖ (1 : Matrix (X × Y) (X × Y) R)) * cup R X Y =
      (1 ⊗ₖ (1 ⊗ₖ fᵀ)) * cup R X Z := by
  apply Matrix.ext
  rintro ⟨j,i,k⟩ a
  rw [← one_kronecker_one,mul_cup, mul_cup, transpose_one, transpose_transpose, Matrix.one_mul, Matrix.mul_one]

private theorem cap_gamma (f : Matrix Z Y R) :
    cap R X Z * (1 ⊗ₖ (1 ⊗ₖ f)) = f * cap R X Y := by
  apply Matrix.ext
  rintro b ⟨j,i,k⟩
  rw [cap_mul, mul_cap, transpose_one, Matrix.one_mul]

end

end Cups
open Cups


private abbrev form (x y : UW) := x.dual * y.dual

private def co (x y : UW) :
    x.dual.coeff ⟶ (y * form x y).coeff :=
  ⟨cup ℤ x.ι y.ι, by
    intro ℓ g
    refine cup_natural (y.coeff.act ℓ g) (x.dual.coeff.act ℓ g)
      (y.dual.coeff.act ℓ g) ?_
    rw [WW.coeff_act_dual, Matrix.transpose_transpose,
      ← map_mul, mul_inv_cancel, map_one]⟩

private def ev (x y : UW) :
    (x * form x y).coeff ⟶ y.dual.coeff :=
  ⟨cap ℤ x.ι y.ι, by
    intro ℓ g
    refine cap_natural (x.coeff.act ℓ g) (x.dual.coeff.act ℓ g)
      (y.dual.coeff.act ℓ g) ?_
    rw [WW.coeff_act_dual, ← Matrix.transpose_mul,
      ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]⟩

namespace Cups
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [Fintype C] [DecidableEq C]
  {i : Matrix B A ℤ} {p : Matrix C B ℤ}

private theorem axes {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : Matrix Y X ℤ) (g : Matrix C B ℤ) :
    (f ⊗ₖ 1) * (1 ⊗ₖ g) = (1 ⊗ₖ g) * (f ⊗ₖ 1) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

private theorem first (d : Matrix.Splitting i p) :
    iᵀ * cap ℤ A B * (d.r ⊗ₖ (1 : Matrix (A × B) (A × B) ℤ)) * cup ℤ A B = 1 := by
  rw [← cap_gamma, Matrix.mul_assoc (cap ℤ A A), ← axes, Matrix.mul_assoc, Matrix.mul_assoc,
    ← cup_beta, ← Matrix.mul_assoc (d.r ⊗ₖ 1), ← Matrix.mul_kronecker_mul,d.ri,
    Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, snake]

private theorem second (d : Matrix.Splitting i p) :
    iᵀ * cap ℤ A B * (d.r ⊗ₖ (1 : Matrix (A × B) (A × B) ℤ)) * ((1 : Matrix B B ℤ) ⊗ₖ ((1 : Matrix A A ℤ) ⊗ₖ pᵀ)) = 0 := by
  rw [Matrix.mul_assoc, axes, ← Matrix.mul_assoc, Matrix.mul_assoc iᵀ,
    cap_gamma, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
    d.zero, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul]

end Cups

variable {a b c : UW}

private def thru (s : Rod a b c) (x : UW) :
    (x * form a c).coeff ⟶ (x * form a b).coeff :=
  Coeff.Hom.tensor (𝟙 x.coeff) (Coeff.Hom.tensor (𝟙 a.dual.coeff) s.dual.i)

/-- The matrices leave a short calculation on abstract words in V. -/
private structure Fold
    {a b c A B C A' B' C' : UW}
    (t : Rod a b c)
    (s : Rod A B C)
    (s' : Rod A' B' C') where
  u : c.coeff ⟶ B.coeff
  v : c.coeff ⟶ C'.coeff
  thru : B'.coeff ⟶ B.coeff
  endmap : C'.coeff ⟶ C.coeff
  d : Matrix.Splitting s.i.matrix s.p.matrix
  ev : A.coeff ⟶ b.coeff
  one : t.p.matrix * ev.matrix * d.r * u.matrix = 1
  zero : t.p.matrix * ev.matrix * d.r * thru.matrix = 0
  push : s.p.matrix * u.matrix = endmap.matrix * v.matrix
  slide : s.p.matrix * thru.matrix = endmap.matrix * s'.p.matrix

private def folding (s : Rod a b c) (d : Matrix.Splitting s.i.matrix s.p.matrix) :
    Fold s.dual (s.times (form a b)) (s.times (form a c)) where
  u := co a b
  v := co a c
  thru := thru s b
  endmap := thru s c
  d := d.kroneckerOne _
  ev := ev a b
  one := first d
  zero := second d
  push := cup_beta s.p.matrix
  slide := axes _ _

open P2 Log

variable {R : Realization} [R.World] {A B C A' B' C' : UW}
  {t : Rod a b c} {s : Rod A B C} {s' : Rod A' B' C'}

private lemma Fold.target (f : Fold t s s') (q : Test R) (fit : q.Fits s)
    (h : q.reel C'.ι ⟶ q.reel B'.ι) (lift : q.Opens s' h) :
    q.Opens t
      ((q.mat f.u.matrix - q.mat f.v.matrix ≫ h ≫ q.mat f.thru.matrix) ≫
        q.mat f.d.r ≫ q.mat f.ev.matrix) := by
  intro X x k
  constructor
  · obtain ⟨ok,recov⟩ := lift _ (k.map C' f.v)
    rw [← assoc, ← assoc]
    refine Test.In.map ((fit.returnLeft f.d ?_ ?_).1) b f.ev
    · rw [comp_sub, ← assoc, ← assoc]
      exact (k.map B f.u).sub (ok.map B f.thru)
    · rw [assoc,sub_comp,assoc,assoc,q.mat_comp,q.mat_comp,f.push,f.slide,
          ← q.mat_comp,← q.mat_comp,comp_sub]
      repeat rw [← assoc]
      rw [recov,sub_self]
  · simp only [assoc,q.mat_comp,sub_comp,← Matrix.mul_assoc,f.one,f.zero,q.mat_one,q.mat_zero,
      comp_zero,sub_zero]
    exact comp_id _

variable {α : Type} {r : Reel α}

private lemma Fold.turn (f : Fold t s s') (fit : s.Fit R α r) (l : s'.Lift R α r) :
    t.Lift R α r := by
  obtain ⟨h,o,u⟩ := l
  refine ⟨fun j =>
    (r.mat R f.u.matrix j - r.mat R f.v.matrix j ≫ h j ≫ r.mat R f.thru.matrix j) ≫
    r.mat R f.d.r j ≫ r.mat R f.ev.matrix j, ?_, ?_⟩
  · exact ((r.mat_tidy ..).sub ((r.mat_tidy ..).comp (o.comp (r.mat_tidy ..)))).comp
      ((r.mat_tidy ..).comp (r.mat_tidy ..))
  · intro j p n
    simp only [Functor.map_comp,Functor.map_sub]
    exact f.target _ (fit j p n) _ (u j p n)

public lemma turn (s : Rod a b c)
    (fit : (s.times (a.dual * b.dual)).Fit R α r)
    (l : (s.times (a.dual * c.dual)).Lift R α r) :
    s.dual.Lift R α r :=
  (folding s s.split.some).turn fit l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
