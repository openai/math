module

public import OAI.NumberTheory.BSD.C08.Pose.Iso
public import OAI.NumberTheory.BSD.C08.Pose.Pi
public import OAI.NumberTheory.BSD.C08.Pose.Strict

/-!
# Additive operations for bundle intervals

Projections `obj`, `fiber` commute definitionally.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {A : AC}

section
variable {B C D E X Y Z W : A.Bundle} (P : B.Pose X) (Q : C.Pose Y)

theorem isStrict : P.ι.IsStrict := P.strict

@[implicit_reducible] def prod : (B ×ᵦ C).Pose (X ×ᵦ Y) where
  bar := P.bar ×ᵦ Q.bar
  π := P.π.prodMap Q.π
  ι := P.ι.prodMap Q.ι
  surjective := (P.obj.prod Q.obj).surjective
  injective := (P.obj.prod Q.obj).injective
  strict := P.isStrict.prodMap Q.isStrict

theorem prod_obj : (P.prod Q).obj = P.obj.prod Q.obj := rfl
theorem prod_fiber : (P.prod Q).fiber = P.fiber.prod Q.fiber := rfl

theorem pre_prod (U : X.Cut) (V : Y.Cut) :
    (P.prod Q).pre (U.prod V) = (P.pre U).prod (Q.pre V) :=
  P.fiber.pre_prod Q.fiber U V

theorem prod_lo : (P.prod Q).lo = P.lo.prod Q.lo :=
  P.fiber.prod_lo Q.fiber

theorem prod_hi : (P.prod Q).hi = P.hi.prod Q.hi :=
  P.fiber.prod_hi Q.fiber

theorem Desc.fst : (P.prod Q).Desc P (B.fst C) (X.fst Y) :=
  ⟨Obj.Pose.Desc.fst P.fiber Q.fiber⟩

theorem Desc.snd : (P.prod Q).Desc Q (B.snd C) (X.snd Y) :=
  ⟨Obj.Pose.Desc.snd P.fiber Q.fiber⟩

theorem Desc.inl : P.Desc (P.prod Q) (B.inl C) (X.inl Y) :=
  ⟨Obj.Pose.Desc.inl P.fiber Q.fiber⟩

theorem Desc.inr : Q.Desc (P.prod Q) (B.inr C) (X.inr Y) :=
  ⟨Obj.Pose.Desc.inr P.fiber Q.fiber⟩

variable {P Q} {R : D.Pose Z} {S : E.Pose W}

theorem Desc.prod {f : B ⟶ᵦ C} {g : X ⟶ᵦ Y} {f' : B ⟶ᵦ D} {g' : X ⟶ᵦ Z}
    (d : P.Desc Q f g) (d' : P.Desc R f' g') :
    P.Desc (Q.prod R) (f.prod f') (g.prod g') :=
  ⟨d.fiber.prod d'.fiber⟩

theorem Desc.prodMap {f : B ⟶ᵦ C} {g : X ⟶ᵦ Y} {f' : D ⟶ᵦ E} {g' : Z ⟶ᵦ W}
    (d : P.Desc Q f g) (d' : R.Desc S f' g') :
    (P.prod R).Desc (Q.prod S) (f.prodMap f') (g.prodMap g') :=
  ⟨d.fiber.prodMap d'.fiber⟩

theorem Desc.of_inl_inr {f : B ×ᵦ C ⟶ᵦ D} {g : X ×ᵦ Y ⟶ᵦ Z}
    (h₁ : P.Desc R (f ∘ᵦ B.inl C) (g ∘ᵦ X.inl Y))
    (h₂ : Q.Desc R (f ∘ᵦ B.inr C) (g ∘ᵦ X.inr Y)) :
    (P.prod Q).Desc R f g :=
  ⟨Obj.Pose.Desc.of_inl_inr (f := f.fiber) (g := g.fiber)
    (P := P.fiber) (Q := Q.fiber) h₁.fiber h₂.fiber⟩

theorem DescIso.prod {e : B ≅ᵦ C} {u : X ≅ᵦ Y} {f : D ≅ᵦ E} {v : Z ≅ᵦ W}
    (d : P.DescIso Q e u) (d' : R.DescIso S f v) :
    (P.prod R).DescIso (Q.prod S) (e.prod f) (u.prod v) := by
  refine of_fiber (.of_iff fun a x => ?_)
  simp only [prod_fiber, Obj.Pose.prod_coin]
  exact and_congr (d.fiber.coin_iff a.1 x.1) (d'.fiber.coin_iff a.2 x.2)

end

variable {ι : Type} [Finite ι] {B X : ι → A.Bundle} (P : ∀ i, (B i).Pose (X i))

@[implicit_reducible] def pi : (Bundle.pi B).Pose (Bundle.pi X) where
  bar := Bundle.pi fun i => (P i).bar
  π := Hom.piMap fun i => (P i).π
  ι := Hom.piMap fun i => (P i).ι
  surjective := (Obj.Pose.pi fun i => (P i).obj).surjective
  injective := (Obj.Pose.pi fun i => (P i).obj).injective
  strict := Hom.IsStrict.piMap fun i => (P i).isStrict

theorem pi_obj : (pi P).obj = Obj.Pose.pi fun i => (P i).obj := rfl
theorem pi_fiber : (pi P).fiber = Obj.Pose.pi fun i => (P i).fiber := rfl

theorem pre_pi (U : ∀ i, (X i).Cut) :
    (pi P).pre (Obj.Cut.pi U) = Obj.Cut.pi fun i => (P i).pre (U i) :=
  Obj.Pose.pre_pi (fun i => (P i).fiber) U

theorem pi_lo : (pi P).lo = Obj.Cut.pi fun i => (P i).lo :=
  Obj.Pose.pi_lo (fun i => (P i).fiber)

theorem pi_hi : (pi P).hi = Obj.Cut.pi fun i => (P i).hi :=
  Obj.Pose.pi_hi (fun i => (P i).fiber)

theorem Desc.eval (i : ι) : (pi P).Desc (P i) (Bundle.eval B i) (Bundle.eval X i) :=
  ⟨Obj.Pose.Desc.eval (fun j => (P j).fiber) i⟩

theorem Desc.single [DecidableEq ι] (i : ι) :
    (P i).Desc (pi P) (Bundle.single B i) (Bundle.single X i) :=
  ⟨Obj.Pose.Desc.single (fun j => (P j).fiber) i⟩

variable {P} {D Z : A.Bundle} {R : D.Pose Z}

theorem Desc.pi {f : ∀ i, D ⟶ᵦ B i} {g : ∀ i, Z ⟶ᵦ X i}
    (d : ∀ i, R.Desc (P i) (f i) (g i)) :
    R.Desc (pi P) (Hom.pi f) (Hom.pi g) :=
  ⟨Obj.Pose.Desc.pi (fun i => (d i).fiber)⟩

theorem Desc.of_single [DecidableEq ι] {f : Bundle.pi B ⟶ᵦ D} {g : Bundle.pi X ⟶ᵦ Z}
    (d : ∀ i, (P i).Desc R (f ∘ᵦ Bundle.single B i) (g ∘ᵦ Bundle.single X i)) :
    (Pose.pi P).Desc R f g :=
  ⟨Obj.Pose.Desc.of_single (f := f.fiber) (g := g.fiber)
    (P := fun i => (P i).fiber) fun i => (d i).fiber⟩

variable {C Y : ι → A.Bundle} {Q : ∀ i, (C i).Pose (Y i)}

theorem Desc.piMap {f : ∀ i, B i ⟶ᵦ C i} {g : ∀ i, X i ⟶ᵦ Y i}
    (d : ∀ i, (P i).Desc (Q i) (f i) (g i)) :
    (Pose.pi P).Desc (Pose.pi Q) (Hom.piMap f) (Hom.piMap g) :=
  ⟨Obj.Pose.Desc.piMap (fun i => (d i).fiber)⟩

theorem DescIso.pi {e : ∀ i, B i ≅ᵦ C i} {u : ∀ i, X i ≅ᵦ Y i}
    (d : ∀ i, (P i).DescIso (Q i) (e i) (u i)) :
    (pi P).DescIso (pi Q) (Iso.pi e) (Iso.pi u) := by
  refine of_fiber (.of_iff fun a x => ?_)
  simp only [pi_fiber, Obj.Pose.pi_coin]
  exact forall_congr' fun i => (d i).fiber.coin_iff (a i) (x i)

end OAI.NumberTheory.BSD.AC.Bundle.Pose
