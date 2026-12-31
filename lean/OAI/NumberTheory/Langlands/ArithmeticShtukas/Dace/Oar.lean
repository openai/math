module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Yoke.PinFrame

/-!
# Oars for the yoke
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Emission CategoryTheory DG


variable {C T : Type} [SmallCategory C] [SmallCategory T]
variable {G H : Graph} {S : Signal G H}

abbrev Maps (X : Roll G T C) :=
  (i : G.Obj) → ∀ {t u}, (t ⟶ u) → (X.obj i t ⟶ X.obj i u)

abbrev Same {X : Roll G T C} (p : Maps X) : Prop :=
  ∀ i {t u} (f : t ⟶ u), X.live i t → X.live i u → p i f = X.map i f

variable {X : Roll G T C} {Y : Roll H T C}

def changeMaps {p : Maps X} {q : Maps Y} (hp : Same p) (hq : Same q)
    (w : S.Yoke X Y) :
    S.Yoke {X with map := p} {Y with map := q} where
  iso := w.iso
  natural x _ _ f a b c d := by
    change p x f ≫ _ = _ ≫ q _ f
    rw [hp _ _ a c,hq _ _ b d]
    exact w.natural ..
  isIso := w.isIso
  commute := w.commute

variable {U : G.Rep (T ⥤ C)} {V : H.Rep (T ⥤ C)}

theorem spun (w : S.Yoke X Y) (h : S.Full) (c : S.Carry U V)
    (g : Y.Frame V) (e : ∀ i t, X.live i t → Y.live (S.v i) t) :
    ∃ f : X.Frame U, ∀ i t a b,
      ((f.vertex i).iso t a).hom ≫ (w.iso i t a b).hom =
        (c.iso i).hom.app t ≫ ((g.vertex _).iso t b).hom := by
  let k := w.shift h c g
  have v i t (a : X.live i t) : (S.overlap X Y).live i t := ⟨a,e _ _ a⟩
  let f : X.Frame U := {
    vertex i := {
      iso t a := (k.vertex i).iso t (v _ _ a)
      naturality p a b := (k.vertex i).naturality p (v _ _ a) (v _ _ b)
    }
    naturality p t a b := k.naturality p t (v _ _ a) (v _ _ b)
  }
  refine ⟨f, fun i t a b => ?_⟩
  change (w.legIso c g i t ⟨a,b⟩).hom ≫ _ = _
  simp [Signal.Yoke.legIso]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
