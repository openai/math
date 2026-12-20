module

public import OAI.NumberTheory.BSD.C08.Replace.Renewal
public import OAI.NumberTheory.BSD.C07.Persistence.TensorRight
public import OAI.NumberTheory.BSD.C08.Replace.Realized
public import OAI.NumberTheory.BSD.C08.Replace.Run
public import OAI.NumberTheory.BSD.C08.Ext.Lift

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {I : Type} {u : Ultrafilter I}
variable {R : Rot V G} {R' : Rot V' G} {S : AC.Strong A A'}
variable {T : AC.Transport u (fun _ => A) A'}
variable (K : ReSetting R R' S T)

open AC
namespace ReSetting

/-- The renewal realizes the bag comparisons. -/
structure Realizing {C X X' : I → A.Bundle} (c : I → ℝ)
    (P : ∀ i, (C i).Pose (X i)) (P' : ∀ i, (C i).Pose (X' i))
    {J} (l : T.Link X' J) (r : Renewal R R' (K.env.tensorRight J)) : Prop where
  integral {x : MObj R} {B k w} (h : x.masks.BagGood B k)
    {Y : I → A.Bundle} {Q : ∀ i, (x.bag B k (w+c i) ⊗ᵦ C i).Pose (Y i)}
    (q : ∀ i, x.LiftPos B k (w+c i) (.refl _) (P i) (Q i))
    {y} (m : T.Link Y y) {e}
    (real : K.Realized x B k w c (fun _ => .refl _) P' Q l.fiber m.fiber e) :
    ∃ b : y ≅ᵦ (r.obj x).bag B k w, e.trans b.fiber = (r.bagLink x B k w h).fiber.iso

structure Replacement : Prop where
  ui {c t} {C X X' : I → A.Bundle} {P : ∀ i, (C i).Pose (X i)} {P' : ∀ i, (C i).Pose (X' i)}
    (run : R.Run u c t P P')
    {x : MObj R} {B k w} {Y : I → A.Bundle}
    {Q : ∀ i, (x.bag B k (w+c i) ⊗ᵦ C i).Pose (Y i)}
    (q : ∀ i, x.LiftPos B k (w+c i) (.refl _) (P i) (Q i)) : UI u Y

  projection {c t} {C X X' : I → A.Bundle} {P : ∀ i, (C i).Pose (X i)}
    {P' : ∀ i, (C i).Pose (X' i)} (run : R.Run u c t P P')
    {x : MObj R} {B k w} {Y₀ Y : I → A.Bundle}
    {Q₀ : ∀ i, (x.bag B .full (w+c i) ⊗ᵦ C i).Pose (Y₀ i)}
    {Q : ∀ i, (x.bag B k (w+c i) ⊗ᵦ C i).Pose (Y i)}
    (q₀ : ∀ i, x.LiftPos B .full (w+c i) (.refl _) (P i) (Q₀ i))
    (q : ∀ i, x.LiftPos B k (w+c i) (.refl _) (P i) (Q i))
    {j} {l : T.G.Link (fun i => (X' i).fiber) j}
    {y₀ y} (m₀ : T.Link Y₀ y₀) (m : T.Link Y y) {e₀ e}
    (real₀ : K.Realized x B .full w c (fun _ => .refl _) P' Q₀ l m₀.fiber e₀)
    (real : K.Realized x B k w c (fun _ => .refl _) P' Q l m.fiber e) :
    ∃ f : y₀ ⟶ᵦ y, Function.Surjective f.obj ∧
      f.fiber ∘ₒ e₀.hom = e.hom ∘ₒ S.G.map (x.masks.bagProj B k w).fiber ⊗ₕ j.id

  renew {c} {C X X' : I → A.Bundle} {P : ∀ i, (C i).Pose (X i)}
    {P' : ∀ i, (C i).Pose (X' i)} (run : R.Run u c 0 P P') {J} (l : T.Link X' J) :
    ∃ r, K.Realizing c P P' l r

end ReSetting

class ReplacementAPI : Prop where
  replacement {A A' : AC} [A.Tensor] [A'.Tensor] [A.Ambient] [A'.Ambient]
    {pr} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G} {R : Rot V G} {R' : Rot V' G} [R.Rich]
    {I : Type} {u : Ultrafilter I} {T : AC.Transport u (fun _ => A) A'} [T.IsLimit]
    {S : Strong A A'} (K : ReSetting R R' S T) : K.Replacement

namespace ReSetting
export ReplacementAPI (replacement)
end ReSetting

end OAI.NumberTheory.BSD
