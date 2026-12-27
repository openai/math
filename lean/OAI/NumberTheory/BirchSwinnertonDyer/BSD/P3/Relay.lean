module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.TowerRel

/-!
# Relay of phase actions along transactions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open CategoryTheory Limits _root_.MeasureTheory MeasureTheory
open SharedCat SharedCat.QSlot P2 Common.Hodge

variable {p : Nat.Primes}
variable {I J : Type} [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable {X : Sh I (Twist I (RefinedPole p) S) C}
variable {Y : Sh J (Twist J (RefinedPole p) S) D}
variable {F : C ⥤ D}
variable {τ : TMap (Twist I (RefinedPole p) S) (Twist J (RefinedPole p) S)}


namespace PhaseEvents

/-- Compatibility across a transaction carrying the event systems. -/
structure Relay (E : PhaseEvents p X) (E' : PhaseEvents p Y) (ι : I ↪ J)
    (R : Txn F τ X Y) : Prop where
  event (i : I) (s) : R.TowerRel (E.event i s) (E'.event (ι i) s)
  joint {K : Type} [Finite K] (a : K ↪ I) (s) :
    R.TowerRel (E.joint a s) (E'.joint (a.trans ι) s)

namespace Relay

variable {E : PhaseEvents p X} {E' : PhaseEvents p Y}
variable {ι : I ↪ J} {R : Txn F τ X Y}

lemma joint_eq (h : E.Relay E' ι R) {K : Type} [Finite K] (a : K ↪ I)
    {b : K ↪ J} (e : a.trans ι = b) (s) :
    R.TowerRel (E.joint a s) (E'.joint b s) := by
  subst b; exact h.joint _ _

lemma pair (h : E.Relay E' ι R) {i j : I} (hij : i ≠ j) (s) :
    R.TowerRel (E.pair hij s) (E'.pair (ι.injective.ne hij) s) := by
  have eq : (pairIndices hij).trans ι = pairIndices (ι.injective.ne hij) := by
    ext x; fin_cases x <;> rfl
  have ok s (hs : MeasurableSet s) :
      R.TowerRel (E.pair hij s) (E'.pair (ι.injective.ne hij) s) := by
    rw [pair_eq _ _ hs, pair_eq _ _ hs]
    exact (h.joint_eq _ eq _).widen _ _
  by_cases hs : MeasurableSet s
  · exact ok s hs
  · rw [Events.not_measurable _ hs, Events.not_measurable _ hs]
    simpa only [Events.empty] using ok _ MeasurableSet.empty

end Relay
end PhaseEvents

namespace PhaseActions

variable {n m : ℕ}

/-- Compatibility across a transaction carrying the phase actions.
Coefficient reduction allowed. -/
structure Relay (A : PhaseActions p n X) (B : PhaseActions p m Y) (ι : I ↪ J)
    (R : Txn F τ X Y) : Prop
    extends PhaseEvents.Relay A.toPhaseEvents B.toPhaseEvents ι R where
  le : m ≤ n
  actC_reduce (i : I) (x) : R.TowerRel (A.actC i x) (B.actC (ι i) (CA.reduce le x))


namespace Relay

variable {A : PhaseActions p n X} {B : PhaseActions p m Y}
variable {ι : I ↪ J} {R : Txn F τ X Y}

lemma act_reduce (h : A.Relay B ι R) (i : I) (b) :
    R.TowerRel (A.act i b) (B.act (ι i) (b.map (WInt.reduce h.le))) := by
  have := h.actC_reduce i (CA.simple b)
  rw [CA.reduce_simple, actC_simple, actC_simple] at this
  exact this

lemma scalar (h : A.Relay B ι R) (i : I) (x) :
    R.TowerRel (A.scalar i x) (B.scalar (ι i) x) := by
  have := h.act_reduce i (SimpleFunc.const _ (WInt.map p n x))
  simpa only [scalar_eq, SimpleFunc.map_const, WInt.reduce_map] using this

lemma actC {B : PhaseActions p n Y} (h : A.Relay B ι R) (i : I) (x) :
    R.TowerRel (A.actC i x) (B.actC (ι i) x) := by
  simpa only [CA.reduce_same] using h.actC_reduce i x

lemma act {B : PhaseActions p n Y} (h : A.Relay B ι R) (i : I) (b) :
    R.TowerRel (A.act i b) (B.act (ι i) b) := by
  simpa only [actC_simple] using h.actC i (CA.simple b)


end Relay

lemma relay_of_place [F.Additive]
    {A : PhaseActions p n X} {B : PhaseActions p m Y}
    {ι : I ↪ J} {R : Txn F τ X Y}
    {V : (i : I) → WindowActions p (TowerEnd X [window p i 1])}
    {W : (j : J) → WindowActions p (TowerEnd Y [window p j 1])}
    (h : m ≤ n)
    (ha : A.Rephased V) (hb : B.Rephased W)
    (he : A.toPhaseEvents.Relay B.toPhaseEvents ι R)
    (ht : ∀ i x, R.TowerRel ((V i).t x) ((W (ι i)).t x)) :
    A.Relay B ι R where
  toRelay := he
  le := h
  actC_reduce i x := by
    let U := (R.towerRing _ _).comap ((A.actC i).prod ((B.actC (ι i)).comp (CA.reduce h)))
    have iff (y) : y ∈ U ↔ R.TowerRel (A.actC i y) (B.actC (ι i) (CA.reduce h y)) := Iff.rfl
    intro qs rs u v l r T hT
    obtain ⟨k,hk⟩ := exists_exp i qs l
    obtain ⟨g,hg⟩ := exists_exp (ι i) rs r
    obtain ⟨y,hy,hd⟩ := CA.dense_place U (by
      intro z
      rw [iff, CA.reduce_atPlace, WInt.reduce_map, ha.place_eq, hb.place_eq]
      exact (ht i z).restrict _ _) (by
      intro s hs
      rw [iff, CA.reduce_indicator _ hs, A.actC_indicator _ hs, B.actC_indicator _ hs]
      exact he.event i s) x (max k g)
    have hd' := map_dvd (CA.reduce h) hd
    rw [map_pow, map_sub, CA.reduce_z] at hd'
    rw [A.actC_congr i qs l k hk ((pow_dvd_pow _ (le_max_left ..)).trans hd),
      B.actC_congr (ι i) rs r g hg ((pow_dvd_pow _ (le_max_right ..)).trans hd')]
    exact (iff y).mp hy u v l r hT

end PhaseActions
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
