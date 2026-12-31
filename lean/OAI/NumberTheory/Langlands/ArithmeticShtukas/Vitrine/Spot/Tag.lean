module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Spot.Spotlight

/-!
# Taking the slot route of the repetition

Applies at any witness of route on the label before relabeling
(so in particular that from ballast). Pin the **whole square**
data: same Burst; label; functor to actor; chosen charting for
the slots; battery transport isos themselves (all dependent
on each other). Thus e.g. adapters from these isos agree.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Spot

open scoped Ac
open LatticeModifications

open ArithmeticIntersections Arith Low Couture Place
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {W : Palace S} {p : Nat.Primes} {e : (W.B.prime p).Eval}
    (r : W.origin p e)

attribute [local instance] Vestibule.center

structure Tag (V : r.D.Burst) where
  G : TFun W.bg.N (W.venue p e).A.N
  label : r.D.Label G W.M0
  slot : (Slots.book W.Ω).Morphism V.D label.ρ
  move : W.M0.Transport V.K slot G

theorem board (V : r.D.Burst) (slot)
    (move : W.M0.Transport (ρ := r.l'.ρ) V.K slot
      ((TFun.id _).seq (W.venue p e).emb))
    (pull : ∀ {d} (hd : 0 < d), (V.amp hd).IsPull move (r.l'.amp hd)) :
    ∃ j : LampHouse.Route V r.l,
      (⟨_,r.l,j.slot,j.move⟩ : Tag r V) = ⟨_,r.l',slot,move⟩ := by
  obtain ⟨_, _, hp, eq⟩ := r.relabel (fun G l =>
    ∃ s, ∃ (m : W.M0.Transport (ρ := l.ρ) V.K s G),
      (∀ {d} (hd : 0 < d), (V.amp hd).IsPull m (l.amp hd)) ∧
      (⟨G,l,s,m⟩ : Tag r V) = ⟨_,r.l',slot,move⟩)
      ⟨_,_,pull,rfl⟩
  exact ⟨⟨_,_,hp⟩,eq⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Spot
