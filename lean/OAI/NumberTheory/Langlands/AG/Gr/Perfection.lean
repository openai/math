module

public import OAI.NumberTheory.Langlands.AG.Gr.Basic
public import OAI.NumberTheory.Langlands.AG.Space

/-!
# Perfection of groups and actions
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr

variable {k : Type} [CommRing k] {G H : Space k} [Gr G] [Gr H] {X Y : Space k}

section

variable {l : Type} [CommRing l] (σ : k →+* l)

instance instBaseChange : Gr (G.baseChange σ) where
  group A := inferInstanceAs (Group (G (restrictAlg σ A)))
  base_mul _ _ _ := base_mul ..

/-- Base change of an action. -/
def Ac.baseChange (a : Ac G X) : Ac (G.baseChange σ) (X.baseChange σ) where
  act := a.act
  one_act _ := a.one_act _
  mul_act _ _ _ := a.mul_act ..
  natural _ _ _ := a.natural ..

end

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

instance instStage : ∀ n : ℕ, Gr (G.rootStage p n)
  | 0 => ‹Gr G›
  | n+1 => letI := instStage n; instBaseChange (G := G.rootStage p n) _

lemma stepHom (n : ℕ) : IsHom (G.rootStep p n) where
  mul {A} _ _ := base_mul (rootProj p A) _ _

open Space

/-- Groups of points on the perfection. -/
@[instance_reducible]
def perfGroup (A : CommAlgCat.{0} k) : Group ((G.perfection p) A) where
  mul x y := ⟨fun n => x.val n * y.val n, fun n => by rw [(stepHom p n).mul, x.step, y.step]⟩

  one := ⟨fun _ => 1, fun n => (stepHom p n).one A⟩
  inv x := ⟨fun n => (x.val n)⁻¹, fun n => by rw [(stepHom p n).inv, x.step]⟩
  mul_assoc x y z := RootSeq.ext <| funext fun n => mul_assoc (x.val n) (y.val n) (z.val n)
  one_mul x := RootSeq.ext <| funext fun n => one_mul (x.val n)
  mul_one x := RootSeq.ext <| funext fun n => mul_one (x.val n)
  inv_mul_cancel x := RootSeq.ext <| funext fun n => inv_mul_cancel (x.val n)

instance : Gr (G.perfection p) where
  group := perfGroup p
  base_mul f x y := RootSeq.ext <| funext fun n => base_mul f (x.val n) (y.val n)

lemma perfection_piHom (n : ℕ) : IsHom (perfection.π p G n) := ⟨fun _ _ => rfl⟩
lemma perfection_projHom : IsHom (perfection.proj p G) := ⟨fun _ _ => rfl⟩

lemma IsHom.rootStage {f : G ⟶ H} (hf : IsHom f) (n : ℕ) :
    IsHom (f.rootStage p n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact ⟨fun x y => ih.mul x y⟩

lemma IsHom.perfection {f : G ⟶ H} (hf : IsHom f) :
    IsHom (f.perfection p) :=
  ⟨fun x y => RootSeq.ext <| funext fun n => (hf.rootStage p n).mul (x.val n) (y.val n)⟩

namespace Ac

/-- Action on a finite stage. -/
def rootStage (a : Ac G X) : ∀ n : ℕ, Ac (G.rootStage p n) (X.rootStage p n)
  | 0 => a
  | n+1 => (a.rootStage n).baseChange _

lemma step_act (a : Ac G X) {A : CommAlgCat.{0} k} (n : ℕ)
    (g : (G.rootStage p (n+1)) A) (x : (X.rootStage p (n+1)) A) :
    (X.rootStep p n).app ((a.rootStage p (n+1)).act g x) =
      (a.rootStage p n).act ((G.rootStep p n).app g) ((X.rootStep p n).app x) :=
  (a.rootStage p n).natural (rootProj p A) _ _

/-- Action on the perfection. -/
def perfection (a : Ac G X) : Ac (G.perfection p) (X.perfection p) where
  act g x := ⟨fun n => (a.rootStage p n).act (g.val n) (x.val n), fun _ => by
    rw [step_act, g.step, x.step]⟩
  one_act x := RootSeq.ext <| funext fun n => (a.rootStage p n).one_act (x.val n)
  mul_act g h x := RootSeq.ext <| funext fun n =>
    (a.rootStage p n).mul_act (g.val n) (h.val n) (x.val n)
  natural f g x := RootSeq.ext <| funext fun n =>
    (a.rootStage p n).natural f (g.val n) (x.val n)

lemma perfection_proj_act (a : Ac G X) {A : CommAlgCat.{0} k}
    (g : (G.perfection p) A) (x : (X.perfection p) A) :
    (Space.perfection.proj p _).app ((a.perfection p).act g x) =
      a.act ((Space.perfection.proj p _).app g) ((Space.perfection.proj p _).app x) := rfl

variable {a : Ac G X} {b : Ac G Y} {f : X ⟶ Y}

lemma Equivariant.rootStage (h : a.Equivariant b f) (n : ℕ) :
    (a.rootStage p n).Equivariant (b.rootStage p n) (f.rootStage p n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun _ g x => ih g x

lemma Equivariant.perfection (h : a.Equivariant b f) :
    (a.perfection p).Equivariant (b.perfection p) (f.perfection p) :=
  fun _ g x => RootSeq.ext <| funext fun n => h.rootStage p n (g.val n) (x.val n)

lemma Invariant.rootStage (h : a.Invariant f) (n : ℕ) :
    (a.rootStage p n).Invariant (f.rootStage p n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun _ g x => ih g x

lemma Invariant.perfection (h : a.Invariant f) :
    (a.perfection p).Invariant (f.perfection p) :=
  fun _ g x => RootSeq.ext <| funext fun n => h.rootStage p n (g.val n) (x.val n)

end OAI.NumberTheory.Langlands.AG.Gr.Ac
