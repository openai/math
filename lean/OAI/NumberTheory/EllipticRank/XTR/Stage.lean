module
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.EllipticRank.XTR.Stage.Tactic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Stage
open Classical
variable {X Y : V.Flag} {s : Stage X Y}
variable {A B : V.Flag} {f g : Fn} {a b : V.Sub} {p q : Pred}

@[xderive] theorem Eval.over (h : s.Eval A f) (k : s.Eval B g) :
    s.Val (A.over B) (fun x y => max (f x y - g x y) 0) := by
  rw [Flag.over_eq]
  exact ((h.sup k).tr.sub k.tr).congr _ (by intros; trop)

@[xderive] theorem Eval.d₁ (h : s.Eval A f) (k : s.Eval B g) :
    s.Val (A.d₁ B) (fun x y => |f x y - g x y|) := by
  unfold Flag.d₁
  exact ((h.over k).add (k.over h)).congr _ (by intros; trop)

@[xderive] theorem Eval.owe (h : s.Eval A f) (k : s.Eval B g) {a t} (m : Scalar a t) :
    s.Val (A.owe B a) (fun x y => max (f x y + t - g x y) 0) := by
  rw [m.2,Flag.owe_eq _ _ m.1]
  exact (h.shift ..).over k

@[xderive] theorem Eval.d (h : s.Eval A f) (k : s.Eval B g) :
    s.Val (A.d B ^ 2) (fun x y => (f x y - g x y)^2) := by
  rw [Flag.d_sq_pair]
  exact (((h.pair h).add (k.pair k)).sub ((h.pair k).mul_l (scalar_default _))).congr _
    (by intros; simp; ring)

@[xderive] theorem Eval.norm (h : s.Eval A f) :
    s.Val (A.norm ^ 2) (fun x y => (f x y)^2) := by
  rw [← Flag.d_zero]
  exact (h.d (.zero _)).congr _ (by simp)

@[xderive] theorem Eval.tail (h : s.Eval A f) (k : s.Eval B g) {a t} (m : Scalar a t) :
    s.Val (A.tail B a ^ 2) (fun x y => max (f x y + t - g x y) 0 ^ 2) := by
  have e : A.tail B a = (A.shift t m.1 ⊔ B).d B := by
    rw [Flag.d, Flag.finePt_sup, Flag.finePt_shift,m.2]; rfl
  rw [e]
  apply (((h.shift ..).sup k).d k).congr
  intro x y
  congr 1; trop

example : X.d Y ^ 2 = X.pair X + Y.pair Y - 2 * X.pair Y := by
  stage X Y
  intro x y mx my
  ring

example (t) (m : G.Mod t) (hx : X.box t) (hy : Y.box t) :
    |(X + Y).tr| ≤ 2 * (G.res' t m * V.dim) := by
  stage X Y [hx,hy]
  intros
  trop

example : (X.cut 1).leak (Y.cut 0) ≤ X.owe Y 0 := by
  stage X Y
  intros
  split_ifs with h
  · trop
  · trop

@[xderive] theorem Scalar.add {a b : G.R} {t u} (m : Scalar a t) (n : Scalar b u) :
    Scalar (a + b) (t + u) := by
  refine ⟨m.1.add n.1,?_⟩
  rw [Scale.res_add m.1 n.1,m.2,n.2]

@[xderive] theorem Scalar.sub {a b : G.R} {t u} (m : Scalar a t) (n : Scalar b u) :
    Scalar (a - b) (t - u) := by
  refine ⟨m.1.sub n.1,?_⟩
  rw [Scale.res_sub m.1 n.1,m.2,n.2]

@[xderive] theorem Scalar.mul {a b : G.R} {t u} (m : Scalar a t) (n : Scalar b u) :
    Scalar (a * b) (t * u) := by
  refine ⟨m.1.mul n.1,?_⟩
  rw [Scale.res_mul m.1 n.1,m.2,n.2]

@[xderive] theorem Scalar.max {a b : G.R} {t u} (m : Scalar a t) (n : Scalar b u) :
    Scalar (max a b) (max t u) := by
  refine ⟨m.1.max n.1,?_⟩
  rw [Scale.res_max m.1 n.1,m.2,n.2]

@[xderive] theorem Scalar.min {a b : G.R} {t u} (m : Scalar a t) (n : Scalar b u) :
    Scalar (min a b) (min t u) := by
  refine ⟨m.1.min n.1,?_⟩
  rw [Scale.res_min m.1 n.1,m.2,n.2]

@[xderive] theorem Scalar.pow {a : G.R} {t} (m : Scalar a t) (n : ℕ) :
    Scalar (a ^ n) (t ^ n) := by
  refine ⟨m.1.pow _,?_⟩
  rw [Scale.res_pow m.1,m.2]

@[xderive] theorem Scalar.neg {a : G.R} {t} (m : Scalar a t) :
    Scalar (-a) (-t) := by
  refine ⟨m.1.neg,?_⟩
  rw [Scale.res_neg,m.2]

end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
