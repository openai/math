module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Mesa.Look
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Tempo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Flow

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Closure

/-!
# Assembling packet models
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter NumberField Thin Film
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

open Ridge

structure Arias : Prop where
  film : Film.Payloads


theorem arias : Arias := ⟨Film.payloads⟩

def PowerWorks (g : Grid) (p : ℕ) (hp : p = 2 ∨ p = 3) (C : ℝ) : Prop :=
  let q : Nat.Primes := ⟨p,by rcases hp with rfl|rfl <;> decide⟩
  letI : Fact q.val.Prime := ⟨q.prop⟩
  ∃ (e : ℕ) (u : 𝓞 g.F) (r : Glass.Ram q e u) (K : ℝ),
    Mesa.Playable ⟨g.frame,p,hp,e,r.pos,u⟩ K ∧ Mesa.margin g.d K ≤ C

lemma Arias.threshold (a : Arias) (g : Grid) :
    ∃ C, 1 ≤ C ∧ seedFee g ≤ C ∧ ∀ p hp, PowerWorks g p hp C := by
  have one p (hp : p = 2 ∨ p = 3) : ∀ᶠ C in atTop, PowerWorks g p hp C := by
    let q : Nat.Primes := ⟨p,by rcases hp with rfl|rfl <;> decide⟩
    have : Fact q.val.Prime := ⟨q.prop⟩
    obtain ⟨e,u,r⟩ := Glass.ram_exists g.F q
    obtain ⟨K,hk,k⟩ := a.film ⟨g.frame,p,hp,e,r.pos,u⟩
    exact (eventually_ge_atTop (Mesa.margin g.d K)).mono fun _ h =>
      ⟨e,u,r,K,⟨hk,@k⟩,h⟩
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (seedFee g),
    one 2 (.inl rfl),one 3 (.inr rfl)] with C h k h₂ h₃
  exact ⟨h,k,fun p hp => by rcases hp with rfl|rfl <;> assumption⟩

def Arias.rate (a : Arias) : Prices := fun g => (a.threshold g).choose

lemma Arias.lower (a : Arias) (g) : 1 ≤ a.rate g := (a.threshold g).choose_spec.1

variable [VerticalSystem] [SaveAPI] [DigitLaws]

def Arias.model (a : Arias) {V : Venue} (T : Teller V) (P : Palette) (o : Pole)
    (land : P.F ∈ V.fields) (acc : T.Access P)
    (hit : VerticalContact) (rain : Rain P.F) :
    Model P.d (a.rate P.toGrid) where
  pack := T.pack P o
  zero _ _ _ _ _ _ v := Teller.zero v
  weaken _ _ _ _ _ _ _ _ hy _ _ _ _ hm ha _ hb := Teller.weaken hy ha hb hm le_rfl
  ent_nonneg _ _ _ _ _ _ v _ hy := Teller.ent_nonneg v hy
  ent_le _ _ _ _ _ _ v _ hy := Teller.ent_le v hy
  harvest _ _ _ _ _ _ v _ hy := T.harvest P o land rain hit v hy
  exact_ent _ _ _ _ _ _ v _ hy _ := Teller.exact_ent v hy
  init _ _ _ _ v _ := T.init P o land acc (a.threshold _).choose_spec.2.1 v
  join _ _ _ _ _ _ v _ _ _ _ hy hz _ := Teller.join v hy hz
  split _ _ _ _ _ _ v _ hx _ := Teller.split v hx
  shrink _ _ _ _ _ _ v _ _ _ _ hs _ _ hy hz _ := Teller.shrink v hs hy hz
  plain := by
    intro M b g hm hb hg p i j n hp hi hj _
    obtain ⟨e,u,r,K,k,h⟩ := (a.threshold P.toGrid).choose_spec.2.2 p hp
    have : Fact p.Prime := ⟨by rcases hp with rfl|rfl <;> decide⟩
    let m : Mesa := ⟨P,o,M,hm,⟨p,by rcases hp with rfl|rfl <;> decide⟩,hp,e,r.pos,u⟩
    exact m.plain T land acc (m.look r) k ((le_max_left ..).trans h) hb hg hi hj
  marked := by
    intro M b g hm hb hg j hj
    obtain ⟨e,u,r,K,k,h⟩ := (a.threshold P.toGrid).choose_spec.2.2 2 (.inl rfl)
    let m : Mesa := ⟨P,o,M,hm,two,.inl rfl,e,r.pos,u⟩
    obtain ⟨t,-,pt⟩ := m.marked T land acc (m.look r) k h rfl hb hg hj
    exact ⟨t,pt⟩

lemma Arias.supply (a : Arias) (hit : VerticalContact) (rain : ∀ F, Rain F) :
    Supply a.rate := by
  intro V T P p h
  exact ⟨fun o => a.model T P o p h hit (rain _),fun _ => rfl⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
