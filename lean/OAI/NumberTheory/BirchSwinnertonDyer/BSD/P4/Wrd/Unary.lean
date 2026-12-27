module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Baton
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl

/-!
# Unary matrices

Stable predicate: the integral matrix acts at fee zero on unary words
(all occurrences at a single vertex). Genuine PMat-coordinate matrix,
not normalized signal. Use for operations on ribbons, incl Tate or
mixed words.

Implementation via global gate coefficient-atom operation in model stations.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped Kronecker

variable {L M I J : Type}

/-- A controlled family of unary matrices is available, uniformly:
in any light-budget window and model station,
after any pullback linear for the budget argument, the global
degree-zero fee operation works. -/
def UnaryCtrl (_u : I → ℝ) (x y : I → Wrd Unit)
    (_f : ∀ i, Matrix (y i).ι (x i).ι ℤ) : Prop := by
  exact Baton _u x y _f

/-- The unary matrix is available (as a fixed operation). -/
def Unary (x y : Wrd Unit) (f : Matrix y.ι x.ι ℤ) : Prop :=
  UnaryCtrl (0 : Unit → ℝ) (fun _ => x) (fun _ => y) (fun _ => f)

namespace UnaryCtrl

variable {u a b : I → ℝ} {x y z x' y' : I → Wrd Unit}
variable {f : ∀ i, Matrix (y i).ι (x i).ι ℤ}

lemma src (h : UnaryCtrl u x y f) : WrdCtrl u x := by
  exact (show Baton u x y f from h).1

lemma tgt (h : UnaryCtrl u x y f) : WrdCtrl u y := by
  exact (show Baton u x y f from h).2.1

lemma reindex (h : UnaryCtrl u x y f) (r : J → I) {v} (hr : Lin v (u ∘ r)) :
    UnaryCtrl v (fun j => x (r j)) (fun j => y (r j)) (fun j => f (r j)) := by
  exact Baton.reindex h r hr

lemma comp (h : UnaryCtrl u x y f) (r : J → I) :
    UnaryCtrl (fun j => u (r j)) (fun j => x (r j)) (fun j => y (r j)) (fun j => f (r j)) :=
  h.reindex r (.refl _)

lemma mono (h : UnaryCtrl u x y f) {v} (hu : Lin v u) : UnaryCtrl v x y f :=
  h.reindex id hu

lemma unary (h : UnaryCtrl u x y f) (i : I) : Unary (x i) (y i) (f i) :=
  h.reindex (fun _ => i) (.const ..)

lemma congr (h : UnaryCtrl u x y f) {g} (e : ∀ i, f i = g i) :
    UnaryCtrl u x y g := funext e ▸ h

lemma geo {x : WW L} {y : WW M} (g : Coeff.GeoMap x.coeff y.coeff) (ha : Lin u a) :
    UnaryCtrl u (fun i => x.focus () (a i)) (fun i => y.focus () (a i)) (fun _ => g.matrix) := by
  exact Baton.geo g ha

lemma hom {x : WW L} {y : WW M} (g : x.coeff ⟶ y.coeff) (ha : Lin u a) :
    UnaryCtrl u (fun i => x.focus () (a i)) (fun i => y.focus () (a i)) (fun _ => g.matrix) :=
  geo g.geo ha

lemma primary_geo {A B : Primary} (g : Coeff.GeoMap A.obj B.obj) (ha : Lin u a) :
    UnaryCtrl u (fun i => .ins (.plus A) () (a i)) (fun i => .ins (.plus B) () (a i))
      (fun _ => g.matrix) :=
  geo (x := .atom (.plus A) ()) (y := .atom (.plus B) ()) g ha

lemma primary {A B : Primary} (g : A.obj ⟶ B.obj) (ha : Lin u a) :
    UnaryCtrl u (fun i => .ins (.plus A) () (a i)) (fun i => .ins (.plus B) () (a i))
      (fun _ => g.matrix) :=
  primary_geo g.geo ha

lemma one (hx : WrdCtrl u x) : UnaryCtrl u x x (fun _ => 1) := by
  exact Baton.one hx

lemma mul {k} (h : UnaryCtrl u x y f) (j : UnaryCtrl u y z k) :
    UnaryCtrl u x z (fun i => k i * f i) := by
  exact Baton.mul h j

lemma tensor {k} (h : UnaryCtrl u x y f) (j : UnaryCtrl u x' y' k) :
    UnaryCtrl u (fun i => x i * x' i) (fun i => y i * y' i) (fun i => f i ⊗ₖ k i) := by
  exact Baton.tensor h j

lemma cutoff {l : Letter} (ha : Lin u a) (hb : Lin u b)
    (h : ∀ i, if l.neg then b i ≤ a i else a i ≤ b i) :
    UnaryCtrl u (fun i => .ins l () (a i)) (fun i => .ins l () (b i)) (fun _ => 1) := by
  exact Baton.cutoff ha hb h

end UnaryCtrl

namespace Unary

variable {x y z x' y' : Wrd Unit}
variable {f : Matrix y.ι x.ι ℤ}

lemma ctrl (h : Unary x y f) (u : I → ℝ) :
    UnaryCtrl u (fun _ => x) (fun _ => y) (fun _ => f) :=
  UnaryCtrl.reindex h (fun _ => ()) (.const ..)

lemma geo {x : WW L} {y : WW M} (g : Coeff.GeoMap x.coeff y.coeff) (c : ℝ) :
    Unary (x.focus () c) (y.focus () c) g.matrix :=
  UnaryCtrl.geo g (.const ..)

lemma one (x) : Unary x x 1 :=
  UnaryCtrl.one (.const ..)

lemma mul {k} (h : Unary x y f) (j : Unary y z k) : Unary x z (k*f) :=
  UnaryCtrl.mul h j

lemma tensor {k} (h : Unary x y f) (j : Unary x' y' k) :
    Unary (x*x') (y*y') (f ⊗ₖ k) :=
  UnaryCtrl.tensor h j

lemma cutoff {l : Letter} {a b : ℝ}
    (h : if l.neg then b ≤ a else a ≤ b) :
    Unary (.ins l () a) (.ins l () b) 1 :=
  UnaryCtrl.cutoff (.const ..) (.const ..) (fun _ => h)

lemma hom {x : WW L} {y : WW M} (g : x.coeff ⟶ y.coeff) (c : ℝ) :
    Unary (x.focus () c) (y.focus () c) g.matrix :=
  geo g.geo c

lemma primary_geo {A B : Primary} (g : Coeff.GeoMap A.obj B.obj) (c : ℝ) :
    Unary (.ins (.plus A) () c) (.ins (.plus B) () c) g.matrix :=
  geo (x := .atom (.plus A) ()) (y := .atom (.plus B) ()) g c

lemma primary {A B : Primary} (g : A.obj ⟶ B.obj) (c : ℝ) :
    Unary (.ins (.plus A) () c) (.ins (.plus B) () c) g.matrix :=
  primary_geo g.geo c

lemma base {a b : Shape} (f : Matrix b a ℤ) :
    Unary (.base a) (.base b) f :=
  hom (x := (.base a : WW Unit)) (y := (.base b : WW Unit))
    ⟨f,fun _ _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm⟩ 0

end Unary

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
