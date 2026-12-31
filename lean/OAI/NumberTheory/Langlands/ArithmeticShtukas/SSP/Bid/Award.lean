module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid.Pay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid.Lift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid.Reading

/-!
# Winners of a race
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid

open Filter Topology Race

variable {Λ : Type} [Finite Λ] {E : RaceFrames} {H : Ac.{0}} [Tensor H]
  {Ω : Store.{0}} {V : Stock H Ω} {q : Race Λ E V}

private lemma ae_choose {I X : Type} [Nonempty X] {F : Filter I} {P : I → X → Prop}
    (h : ∀ᶠ i in F, ∃ x, P i x) :
    ∃ x : I → X, ∀ᶠ i in F, P i (x i) := by
  exact ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

public lemma candidate (h : q.Source) : ∃ x, q.Loud x := by
  obtain ⟨_, a, p, s⟩ := h
  have t : ∀ᶠ p in E.pF.f, ∃ x, (q p x).Loud a := by
    filter_upwards [s] with p hp
    obtain ⟨R, act, lim⟩ := hp
    obtain ⟨x, l⟩ := ae_choose (act.mono fun _ a => a.loud)
    exact ⟨fun i k => x k.1 i k.2, loud_limit (lim _) l⟩
  obtain ⟨x, l⟩ := ae_choose t
  exact ⟨(fun i j => x j.1 i j.2), a, p, l⟩

private lemma cup (s : q.Source) :
    ∃ K, ∀ᶠ p in E.pF.f, ∀ x y, Graded x y → Pay K (q p x) (q p y) := by
  obtain ⟨K, _, _, s⟩ := s
  refine ⟨K, ?_⟩
  filter_upwards [s] with p hp x y g
  obtain ⟨_, act, lim⟩ := hp
  exact pay_limit (lim x) (lim y) (act.mono fun k a => pays a (g.pull fun j => ⟨k, j⟩))

variable [Serre.Available.{0}] [Abel H] [Measured H] [TensorMeasured H]
  {Δ : Type} {D : UFrame Δ} {v : V.F.Scales 1}
  {t : Session (E.tableF D) V v}
  {P : Panel Λ (Shelf t.stock)} (m : Matches (t := t) q P)

omit [Serre.Available] in
private lemma last {J : E.prime → Prop} (j : ∀ᶠ p in E.pF.f, J p) :
    ∀ᶠ i in (E.headF D).f, J i.2.2 := by
  apply E.sF.eventually_bind.mpr
  exact Eventually.of_forall fun _ => D.eventually_bind.mpr (Eventually.of_forall fun _ => j)

include m

private lemma table (s : q.Source) :
    ∃ K, ∀ x y, Rowed t x y → Pay K (P.score x) (P.score y) := by
  obtain ⟨K, c⟩ := cup s
  refine ⟨K, fun x y h => ?_⟩
  obtain ⟨a, b, rfl, rfl, h⟩ := h
  exact pay_limit (m a) (m b) ((h.and (last c)).mono fun _ i => i.2 _ _ i.1)

private lemma loud {x : Λ → E.Field → Shelf V} (l : q.Loud x) :
    ∃ a, 0 < a ∧ (P.score (served t fun _ => x)).Loud a := by
  obtain ⟨a, p, l⟩ := l
  exact ⟨a, p, loud_limit (m (fun i j => x i ⟨j.1.2.2, j.2⟩)) (last l)⟩

private lemma still {y : Δ → Λ → E.Field → Shelf V} (l : q.Still D y) :
    (P.score (served t y)).2 = 0 := by
  apply silent_limit (m (fun i j => y j.1.2.1 i ⟨j.1.2.2, j.2⟩))
  apply E.sF.eventually_bind.mpr
  exact Eventually.of_forall fun _ => D.eventually_bind.mpr l

variable [V.Sound]

private lemma sameScore (s : q.Source) {x y : Λ → Shelf t.stock}
    (e : (wrap x).Same (wrap y)) : P.score x = P.score y := by
  obtain ⟨_, p⟩ := table m s
  obtain ⟨l, r⟩ := sameGraded e
  have h := p _ _ (rowGraded t l)
  exact h.eq (h.1.antisymm (p _ _ (rowGraded t r)).1)

variable {r : Session E.fieldF V v}
  {A : Ac.{0}} [Tensor A] {X : Stock A (Depot E.sF Ω)} [X.Sound]
  {g : Gate X t.stock} {core : Ω.Region}
  {p : Prize Λ g (fun i => i.1.1) core}

public lemma victory (s : q.Source) (n : q.Nominee r p)
    (c : ∃ k, P.Capped k) (reg : P.price.Regular)
    (e : g.Equalizes core P) : p.Pattern P := by
  obtain ⟨_, c⟩ := c
  obtain ⟨x, y, l, z, n⟩ := n
  obtain ⟨_, pos, b⟩ := loud m l
  refine ⟨_, norm_pos_iff.mp (pos.trans_le (read_loud c reg b)), ?_⟩
  intro σ
  obtain ⟨a, h, j, f, rw', same⟩ := n σ
  obtain ⟨_, pay⟩ := table m s
  have t₁ := (pay _ _ (rowStriped t rw')).eq (e _ _ h j f)
  have t₂ := sameScore m s same
  rw [read_eq c reg (t₁.symm.trans t₂)]
  split
  · rfl
  · exact read_zero c reg (still m z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid

public theorem award : BidAPI where
  loud := candidate
  wins s n _ c reg m e := victory m s n c reg e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid

