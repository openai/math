module

public import OAI.NumberTheory.Langlands.DG.LinRich
public import OAI.NumberTheory.Langlands.DG.Left.RepTensor
public import OAI.NumberTheory.Langlands.DG.Bia

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}

open DGCat lin
open Module (Basis)

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
variable {B : Type} [Category.{0} B] [Preadditive B] [Linear ℚ B]

set_option backward.isDefEq.respectTransparency.types false in
private theorem leg_value {a a' : A} {b b' : B}
    (T : Enh (lin A) (lin B ⇉ vec)) (u : (lin B).y.obj (DGCat.Obj.op (C := lin B) b) ⟶ T.ob a)
    (f : a ⟶ a') (g : b ⟶ b') :
    H 0 (atV (leg T (i := a) u f) b') (extZero B b b' g) =
      H 0 ((T.ob a).h.map ((ι B).map g) ≫ atV (T.h.map ((ι A).map f)) b')
        (H 0 (atV u b) ((lin B).yId b)) := by
  rw [leg, atV_comp, H_comp, H_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    y_eval u (j := (b' : (lin B).Obj)) (extZero B b b' g)]
  rw [show add_zero (0:ℤ) = zero_add (0:ℤ) by rfl, appH_hom]
  rfl

def BasisOrbit {a a' : A} {b b' : B} (Y : vec.Obj)
    (φ : (a ⟶ a') → (b ⟶ b') → Y.H 0) : Prop :=
  Vec.Pure Y ∧ ∀ {I J : Type} (s : Basis I ℚ (a ⟶ a')) (t : Basis J ℚ (b ⟶ b')),
    ∃ v : Basis (I × J) ℚ (Y.H 0), ∀ i j, φ (s i) (t j) = v (i,j)

private def step {a : A} {b : B} (T : Enh (lin A) (lin B ⇉ vec))
    (x : ((T.ob a).ob b).H 0) (a' : A) (b' : B) (f : a ⟶ a') (g : b ⟶ b') :
    ((T.ob a').ob b').H 0 :=
  H 0 ((T.ob a).h.map ((ι B).map g) ≫ atV (T.h.map ((ι A).map f)) b') x

set_option backward.isDefEq.respectTransparency.types false in
private theorem step_unit (a : A) (b : B) (T : Enh (lin A) (lin B ⇉ vec))
    (x : ((T.ob a).ob b).H 0)
    (h : ∀ a' b', BasisOrbit _ (step (a := a) (b := b) T x a' b')) :
    ∃ u : (lin B).y.obj (Obj.op (C := lin B) b) ⟶ T.ob a,
      (focus _ a).Reflects (Y := T) u ∧ H 0 (atV u b) ((lin B).yId b) = x := by
  obtain ⟨u,e⟩ := ((lin B).y_rep b).desc (Z := T.ob a) x
  refine ⟨u, Free.reflects_rich ?_ (rich_vec.diag (lin B).bar), e⟩
  rw [free_iff_sums]
  intro a' I s
  rw [sums_atV]
  intro b'
  let t := Module.Free.chooseBasis ℚ (b ⟶ (b' : B))
  obtain ⟨v,k⟩ := (h a' b').2 s t
  refine Pure.sums (X := ((lin B).y.obj (Obj.op (C := lin B) b)).ob b') (lin.pure b b')
    (h a' b').1 (t.map (extZero B b b')) v ?_
  intro i j
  rw [Basis.map_apply, leg_value T u (s i) (t j), e]
  exact k i j

private theorem curry_walk {D E : DGCat.{0}} {C : DGCat} (T : Bia D E C)
    {a a' : D.Obj} {b b' : E.Obj} (f : a ⟶ a') (g : b ⟶ b') :
    let R := (curry D.bar E.bar C).obj T
    (R.ob a).h.map g ≫ atV (R.h.map f) b' = T.map f g := by
  obtain ⟨f,rfl⟩ := D.π_surjective f
  dsimp only
  rw [Obj.h_map_arm,atV_curry_arm]
  exact T.swap_map (D.π f) g

variable (T : Bia (lin A) (lin B) vec) (a : A) (b : B)
    (x : (T.obj a b).H 0)

def orbit (a' : A) (b' : B) (f : a ⟶ a') (g : b ⟶ b') :
    (T.obj a' b').H 0 :=
  H 0 (T.map ((ι A).map f) ((ι B).map g)) x

private theorem step_eq (a' : A) (b' : B) :
    step (a := a) (b := b) ((curry _ _ _).obj T) x a' b' = orbit T a b x a' b' := by
  funext f g
  exact congrArg (fun t => H 0 t x)
    (curry_walk T (a := (a : (lin A).Obj)) (a' := a') (b := b) (b' := b')
      ((ι A).map f) ((ι B).map g))

theorem rep_orbit (h : ∀ a' b', BasisOrbit _ (orbit T a b x a' b')) :
    Represents (K := (lin A).bar.tensor (lin B).bar) (a,b) T x := by
  obtain ⟨u,r,e⟩ := step_unit a b ((curry _ _ _).obj T) x (by
    intro a' b'; rw [step_eq]; exact h a' b')
  have v := rep_tensor (K := (lin A).bar) (a := a) (T := T) ((lin B).y_rep b) u r
  rw [e] at v
  exact v

end Left
end OAI.NumberTheory.Langlands.DG
