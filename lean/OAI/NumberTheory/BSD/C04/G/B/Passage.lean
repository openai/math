module

public import OAI.NumberTheory.BSD.C04.G.B.Base
public import OAI.NumberTheory.BSD.C04.RLim.FLim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G

open HeckeWeil.AR ShaFiniteness Filter

variable {N I : Type} {L : N → Type 1} {M : I → Type 1}
variable [∀ n, RankLat (L n)] [∀ i, RankLat (M i)]
variable {L' M' : Type 1} [RankLat L'] [RankLat M']

/-- Test family: all uniformly bounded (on filter) sequences depending only on
the base index. -/
abbrev IsTest (u : Ultrafilter I) (π : I → N) (f : ∀ n, F (L n)) : Prop :=
  RLim.FCapped u (fun i => f (π i))

variable (u : Ultrafilter I) (π : I → N)
variable (H : ∀ i, F (L (π i)) → F (M i)) (C : ∀ i, M i)
variable (Sp : (∀ n, F (L n)) → Prop)
variable (m : ℝ)
variable (r₁ : RLim u (fun _ => m) (fun i => L (π i)) L')
variable (r₂ : RLim u (fun i => m / len (C i)) (fun i => Set.Iic (C i)) M')

structure Passage where
  S : (∀ n, F (L n)) → F M'
  lim {f} : IsTest u π f →
    r₂.FLim (fun i => restr (C i) (H i (f (π i)))) (S f)
  cap {a b : ℝ} {f} :
    (∀ᶠ i in u, InCap a b (f (π i))) → InCap a b (S f)
  zero : S (fun _ => 0) = 0
  shift_eq {f} : IsTest u π f → ∀ a, S (fun n => shift (f n) a) = shift (S f) a
  dil_eq {f} : IsTest u π f → ∀ a, S (fun n => dil a (f n)) = dil a (S f)
  two {f g} : IsTest u π f → IsTest u π g →
    len (S f ⊓ 0) + gap (S g) 0 ≤
      len (r₁.flim (fun i => f (π i)) ⊔ r₁.flim (fun i => g (π i)))
  law {f} : IsTest u π f → Sp f →
    ∀ t, gap (S f) (anchor t) = gap (r₁.flim (fun i => f (π i))) (anchor t)
  sup_eq {f g} : IsTest u π f → Sp f → IsTest u π g → Sp g →
    S (fun n => f n ⊔ g n) = S f ⊔ S g

class PassageGap : Prop where
  obtain_passage
    {N I : Type} {L : N → Type 1} {M : I → Type 1}
    [∀ n, RankLat (L n)] [∀ i, RankLat (M i)]
    {L' M' : Type 1} [RankLat L'] [RankLat M']
    {u : Ultrafilter I} {π : I → N}
    {H : ∀ i, F (L (π i)) → F (M i)} {C : ∀ i, M i}
    {Sp : (∀ n, F (L n)) → Prop} {m : ℝ}
    (h : RestrictionOK u π H C Sp)
    (ht : ∀ᶠ i in u, total (L (π i)) = 1)
    (hl : ∀ᶠ i in u, IsLift (H i))
    (hp : ∀ᶠ i in u, 0 < len (C i))
    (hm : 0 < m)
    (r₁ : RLim u (fun _ => m) (fun i => L (π i)) L')
    (r₂ : RLim u (fun i => m / len (C i)) (fun i => Set.Iic (C i)) M') :
    Nonempty (Passage u π H C Sp m r₁ r₂)

end OAI.NumberTheory.BSD.C04.G
