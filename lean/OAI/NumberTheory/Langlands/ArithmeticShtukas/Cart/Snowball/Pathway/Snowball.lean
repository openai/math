module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball.Tumble
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball.Pathway.Planks

/-! # Epic sample square criterion -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball

open DG _root_.CategoryTheory Filter

set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications PIT Supply Lab Emporium

variable {I S K : Type} {U : UFrame I} {M : Machine (Σ _ : I, S)}
  {N : Machine (Σ _ : (Σ _ : I, S), K)}
  {D : Clippings U M (fun i => Sigma.mk i)}
  {A : Clippings U N (stack (S := S) (K := K))}
namespace Pathway


variable {F T : Type} [AddCommGroup F] [AddCommGroup T]
  {φ : F → Prop} {ψ : T → Prop} {m : (relief φ).Map (relief ψ)}
  {Ω : Checklist D A} (R : Pathway D A Ω) (p : Pins D)

variable {ι : Type} {L : Lab ι} {X Y : I → Venue L}
  {s : ∀ i, ((D.row i).grove.seeds φ).Rep (X i).C.Obj}
  {t : ∀ i, ((A.row i).grove.seeds ψ).Rep (Y i).C.Obj}
  {g : ∀ i, (X i).C ⟶ (Y i).C}
  (boards : ∀ᶠ i in U.f, Nonempty (Plank m Ω i ((s i).post (g i).h) (t i)))

abbrev feed {F : Type} [AddCommGroup F] (p : Pins D) (φ : F → Prop) :=
  p.clip.box (.id (relief φ))


include boards in
def drifts : Drifts ((R.walk p).box m)
    (fun i => (((D.lift φ i).fill (s i)).pre (feed p φ)).post (g i).h)
    (fun i => (A.lift ψ i).fill (t i)) U where
  ok i v :=
    Nonempty (Plank m Ω i ((s i).post (g i).h) (t i)) ∧ fits i (p.pebble v.1)
  eventually v := boards.and (p.pebble v.1).eligible
  iso {i v} h := R.fasten h.1.some (((D.lift φ i).gloss (s i)).post (g i).h)
    ((A.lift ψ i).gloss (t i)) (z := p.pebble v.1) h.2 v.2
  costs e := by
    cases e with
    | vertical z j =>
        exact Eventually.of_forall fun i hx _ =>
          R.upright hx.1.some (((D.lift φ i).gloss (s i)).post (g i).h)
            ((A.lift ψ i).gloss (t i)) (z := p.pebble z) hx.2 j
    | horizontal e d =>
        filter_upwards [R.adapted e] with i a hx _
        obtain ⟨l,h⟩ := a
        exact R.skate hx.1.some (((D.lift φ i).gloss (s i)).post (g i).h)
          ((A.lift ψ i).gloss (t i)) (e := e) l h d

open Venue

variable {B : Scene L} {W : Venue L}
  {src : (D.flat.grove.seeds φ).Map B.seed}
  {tgt : (A.flat.grove.seeds ψ).Rep W.C.Obj}
  {left : (center B).C ⟶ (mix U X).C} {right : W.C ⟶ (mix U Y).C}
  {f : (center B).C ⟶ W.C}

variable [BookLaw] [SealLaw] [Price.InitialAPI]

include boards in
theorem square
    (sx : D.Emulates (center B) (Catalog.family U X) ((gens B).pre src) s left)
    (ty : A.Emulates W (Catalog.family U Y) tgt t right)
    (cx : Crew U X) (cy : Crew U Y)
    (flat : Fare (center B) W f) (rows : ∀ᶠ i in U.f, Fare (X i) (Y i) (g i))
    (trim : Trim B) (bounded : ∃ n, W.P.Bench n)
    (dense : B.Dense .direct ((feed p φ).comp ((D.forget φ).comp src)))
    (account : Account R.bridge R.honors m
       ((((gens B).pre src).pre (putSparse _ _)).post f.h) tgt) :
    left ≫ mixMap U X Y g = f ≫ right :=
  tumble ⟨sx.toPassport, sx.issues.pre (feed p φ)⟩ ty cx cy flat rows trim bounded
    dense (R.drifts p boards) (by
      intro _
      have eq :
          (feed p φ).comp (D.forget φ) =
          (p.sparse.box (.id _)).comp (putSparse D.flat φ) := by
        unfold feed Clippings.forget putSparse
        rw [Graph.Map.box_comp,Graph.Map.box_comp]
        rfl
      have eq' :
          (feed p φ).comp ((D.forget φ).comp src) =
          ((p.sparse.box (.id _)).comp (putSparse D.flat φ)).comp src :=
        congrArg (·.comp src) eq
      rw [eq']
      exact R.snare p right.h account)

end Pathway
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball
