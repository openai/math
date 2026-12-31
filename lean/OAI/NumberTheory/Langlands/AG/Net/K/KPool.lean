module

public import OAI.NumberTheory.Langlands.AG.Net.K.H
import OAI.NumberTheory.Langlands.AG.Net.K.Advance

/-!
# The stack axiom for perfect complexes

Given a deck, start the band at the top and advance down by
adding cells and killing relations. Finish using a projective
kernel at the bottom.
-/


open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex Function

namespace Net.K
variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {P Q R : BComplex A} {F : ModuleCat.{0} A} {s : Bath A}
  {φ : A ⟶ B} {ψ : B ⟶ C} {n : ℤ}

namespace Deck
variable (D : Deck s)

lemma blank {r : D.Sail P} (d : Key s)
    (v : P.Vanish n) (w : ∀ i, (D.obj (d.pt i)).Vanish n) :
    Bijective (r.band n) := by
  refine ⟨fun x y _ => (v x).trans (v y).symm, fun y =>
    ⟨0, (D.hw n).ext_key d fun i => (w i _).trans (w i _).symm⟩⟩

lemma bounds (d : Key s) :
    ∃ l u : ℤ, (∀ i, Base (D.obj (d.pt i)) l) ∧
      (∀ i j, u < j → (D.obj (d.pt i)).Vanish j) := by
  choose l u h using fun i => (D.obj (d.pt i)).bound
  obtain ⟨a, ha⟩ := (Set.finite_range l).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range u).bddAbove
  exact ⟨a, b, fun i j t => h i j (.inl (t.trans_le (ha ⟨i, rfl⟩))),
    fun i j t => vanishes (h i j (.inr (lt_of_le_of_lt (hb ⟨i, rfl⟩) t)))⟩

def Stage (n : ℤ) : Prop :=
  ∃ (P : BComplex A) (r : D.Sail P),
    P.IsPerf ∧ r.Reached n ∧ Base P n

lemma step : D.Stage n → D.Stage (n-1) := by
  rintro ⟨P, r, p, v, b⟩
  obtain ⟨d⟩ := s.key
  obtain ⟨Q, t, q, v, b, w⟩ := r.reach_surj p v b
  obtain ⟨F, g, h, sg⟩ := finite_cover (t.ker_fin q v w d).1
  obtain ⟨_, _, a, b, c, _⟩ := t.reach_next q v b w h g sg
  exact ⟨_, _, a, b, c⟩

lemma stage (n : ℤ) : D.Stage n := by
  obtain ⟨d⟩ := s.key
  obtain ⟨_, u, _, h⟩ := D.bounds d
  suffices ∀ m : ℕ, ∀ i, u ≤ i + m → D.Stage i from this (u-n).toNat n (by omega)
  intro m
  induction m with
  | zero =>
    intro i e
    refine ⟨single (ModuleCat.of A A) i, .nil, FiniteProjective.of_instances A A,
      fun j t => D.blank d (single_vanish _ _ _ t.ne') (fun k => h k _ (by omega)),
      Base.single⟩
  | succ m ih =>
    intro i e
    simpa using D.step (ih (i+1) (by omega))

lemma finished :
    ∃ (P : BComplex A) (r : D.Sail P),
      P.IsPerf ∧ ∀ i, Bijective (r.band i) := by
  obtain ⟨d⟩ := s.key
  obtain ⟨l, _, a, _⟩ := D.bounds d
  obtain ⟨P, r, p, v, b⟩ := D.stage l
  obtain ⟨Q, t, q, v, b, w⟩ := r.reach_surj p v b
  obtain ⟨R, z, y, v, _, h⟩ := t.reach_next (F := ModuleCat.of A (t.band l).ker)
    q v b w ((t.ker_fin q v w d).2 b a) LinearMap.id surjective_id
  refine ⟨R, z, y, fun i => ?_⟩
  rcases lt_or_ge i l with u|u
  · exact D.blank d (h injective_id _ u) fun j => (a j).van _ u
  exact v i (by omega)

lemma descent :
    ∃ (P : BComplex A) (r : D.Sail P),
      P.IsPerf ∧ ∀ {B} (x : s.Pt B), Cart (r.leg x) := by
  obtain ⟨d⟩ := s.key
  obtain ⟨P, r, p, h⟩ := D.finished
  have t i : Cart (r.leg (d.pt i)) := by
    refine cart_of_onH _ (base_launch _) (d.c.flat i) p (D.perf _) fun n => ?_
    have eq : onH (r.leg (d.pt i)) (base_launch _) n =
        ((D.hw n).leg (d.pt i)).comp (r.band n) :=
      LinearMap.ext fun u => (r.band_at _ _).symm
    rw [eq]
    exact ((D.hw n).key_bc d i).comp (IsBC.bijective_iff.mpr (h n))
  refine ⟨P, r, p, fun x => clearCart p (D.perf x) ⟨d.base x, ?_⟩⟩
  intro i C φ _
  let f := d.route x i ≫ₐ Bath.move _ φ
  let g := d.enter x i ≫ₐ Bath.move _ φ
  refine ⟨_, D.arr f, D.base f, D.cart f, ?_⟩
  rw [r.nat, ← r.nat g]
  exact (t i).comp (D.cart _)

end Deck

lemma exists_pool (k : Type) [CommRing k] :
    ∃ p : Pool (complexes k), ∀ {A : CommAlgCat.{0} k} (P : BComplex A),
      p.ok P ↔ P.IsPerf := by
  refine ⟨⟨fun P => BComplex.IsPerf P, fun p => K.move p, ?_, fun p => detect p,
      fun p => glue p, fun p q => clearCart p q⟩, fun _ => Iff.rfl⟩
  intro A p cov post h c
  let s : Bath A := ⟨p.dom, post, cov⟩
  let D : Deck s := {
    obj x := p.obj _ x.property
    arr f := p.map _ (Bath.eqn f) _ _
    base _ := p.base ..
    comp _ _ := p.comp ..
    perf _ := h ..
    cart _ := c .. }
  obtain ⟨P, r, q, t⟩ := D.descent
  exact ⟨P, q, ⟨⟨fun φ h => r.leg ⟨φ, h⟩, fun _ _ => rfl, fun _ _ => t _,
    fun ψ e h i => r.nat (x := ⟨_, h⟩) (y := ⟨_, i⟩) ⟨ψ, e⟩⟩⟩⟩

public def pool (k : Type) [CommRing k] : Pool (complexes k) := (exists_pool k).choose

public lemma ok_iff : (pool k).ok P ↔ P.IsPerf := (exists_pool k).choose_spec P

end Net.K
end OAI.NumberTheory.Langlands.AG
