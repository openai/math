module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Cable
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap
import OAI.NumberTheory.Langlands.Score.Bounds

/-! Transfer of finite Gaussian samples along a cable. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Arith Separation MeasureTheory
open scoped Ac NNRat

section

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]
  (f : RankHom L M) (mass : rk (⊤ : M) = 1)

include mass

private theorem pos [CutOK L] : 0 < f.scale := by
  rw [f.rk_top_scale] at mass
  exact pos_of_mul_pos_left (mass.symm ▸ one_pos) (rk_nonneg _)

variable [CutOK L] [CutOK M]

private theorem law (x : Score L) : (f.mapScore x).law = x.nlaw := by
  rw [← f.nlaw_mapScore (pos f mass), Score.nlaw, mass, inv_one, ENNReal.ofReal_one, one_smul]

private theorem pair (x y : Score L) :
    (f.mapScore x).pairLaw (f.mapScore y) = x.npairLaw y := by
  rw [← f.npairLaw_mapScore (pos f mass), Score.npairLaw, mass, inv_one,
    ENNReal.ofReal_one, one_smul]

private theorem dist' (x y : Score L) :
    (f.mapScore x).d2 (f.mapScore y) = x.nd2 y := by
  rw [← f.nd2_mapScore (pos f mass), Score.nd2, mass, Real.sqrt_one, div_one]

end

variable {I : Type} {c : Clock I} {s : Snow c}
  {R : Arith} [Full R] [LengthComplete R.N]
  {J : Ribbon R.B} {E : R.N}

omit [LengthComplete R.N] in
private theorem pair_direct {X Y H : R.Bundle} (e : IsoA X.gen Y.gen)
    (x x' : BFlag (H.tensor X)) :
    (direct e x).pairLaw (direct e x') = x.pairLaw x' := by
  refine ((R.wireSys.rankIso ((IsoA.refl H.gen).tensor e)).pairLaw_mapScore x x').trans ?_
  rw [show (R.wireSys.rankIso _).scale = 1 from rfl, ENNReal.ofReal_one, one_smul]

namespace Cable
variable (cable : Cable s J E) {G : ∀ n, Finset (Gate s.L n)}
  {F : WordFamily s.L E} {ε : ℝ}
  (p : GoodFlags s.N ε G F)
  (a : ℚ≥0)

private def small (n : ℕ) : Score2 (Sb (copies (Words s.L n) E)) :=
  ⟨F n, (p.bounded n).l2⟩

open Classical in
private def dot : BFlag (port s J cable.H a) :=
  if h : ∃ n, s.Slot a n then (cable.feed h.choose_spec).mapScore2 (small p h.choose) else 0

omit [Full R] [LengthComplete R.N] in
private theorem size : rk (⊤ : (port s J cable.H a).Cut) = 1 :=
  (Sb.rk_top _).trans (cable.mass a)

variable {a}

private theorem atSlot {n} (w : s.Slot a n) :
    (dot cable p a).toScore = (cable.feed w).mapScore (F n) := by
  have h : ∃ n, s.Slot a n := ⟨_,w⟩
  obtain rfl : n = h.choose := w.unique h.choose_spec
  rw [dot, dite_eq_left h]
  rfl

private theorem ok {n} (w : s.Slot a n) (hn : n ≤ s.N) :
    Vapor (dot cable p a) n ε where
  lit t := by
    rw [atSlot cable p w]
    exact cable.lit w _
  law := by
    rw [atSlot cable p w, law _ (size cable a)]
    exact p.law n hn
  bound := by
    rw [Score2.dist_eq, atSlot cable p w, Score2.toScore_zero,
      ← (cable.feed w).mapScore_zero, dist' _ (size cable a), NNReal.coe_natCast]
    linarith only [(abs_le.mp (p.moment n hn)).2]

variable {q : Nozzle c} {n k : ℕ} (w : s.Socket q n k)

/-- Composed route through the gate. -/
private def route : RankHom (Sb (copies (Words s.L (n+k)) E)) (port s J cable.H (q.a+q.b)).Cut :=
  (cable.feed w.result).comp ((w.target.iso E).rankHom)

private theorem jump (mem : w.target ∈ G (n+k)) :
    dist (dot cable p (q.a+q.b)) ((route cable w).mapScore2 (small p _)) ≤ ε := by
  rw [Score2.dist_eq, atSlot cable p w.result]
  refine le_trans (le_of_eq ?_) (p.motion _ w.bound w.target mem)
  refine Eq.trans ?_ (dist' (cable.feed w.result) (size cable _) _ _)
  congr 1

private theorem drift (mem : w.target ∈ G (n+k))
    (x : BFlag (port s J cable.H (q.a+q.b)))
    (hx : x.toScore = (route cable w).mapScore (front F n k + back F n k)) :
    dist x (dot cable p (q.a+q.b)) ≤ 2 * ε := by
  rw [two_mul]
  refine (dist_triangle _ _ _).trans (add_le_add ?_ ((dist_comm ..).trans_le (jump cable p w mem)))
  rw [Score2.dist_eq, hx, RankHom.toScore_mapScore2, dist' _ (size cable _)]
  exact p.add n k w.bound

local notation "b" => glass c s.i J

private theorem emit (mem : w.target ∈ G (n+k)) :
    Drop (dot cable p q.a) (dot cable p q.b) (dot cable p (q.a+q.b)) n k (↑(n+k))
      (tap s.i J q) ε := by
  obtain ⟨e,tapEq,left,right⟩ := cable.works w
  let x := lhs (dot cable p q.a) (b q.b)
  let y := rhs (b q.a) (dot cable p q.b)
  have hx : (direct e x).toScore = (route cable w).mapScore (front F n k) := by
    refine Score.ext (funext fun t => ?_)
    dsimp only [direct, x, lhs]
    rw [WireSys.slide_ge, RankHom.toScore_mapScore2, atSlot cable p w.left]
    exact left ((F n).ge t)
  have hy : (direct e y).toScore = (route cable w).mapScore (back F n k) := by
    refine Score.ext (funext fun t => ?_)
    dsimp only [direct, y, rhs]
    rw [WireSys.slide_ge, RankHom.toScore_mapScore2, atSlot cable p w.right]
    exact right ((F k).ge t)
  refine ⟨ok cable p w.left ((Nat.le_add_right ..).trans w.bound),
    ok cable p w.right ((Nat.le_add_left ..).trans w.bound), ok cable p w.result w.bound,
    ?_, e, tapEq, ?_⟩
  · erw [← pair_direct e x y, hx, hy, pair _ (size cable _)]
    exact p.pair n k w.bound
  · refine drift cable p w mem _ ?_
    rw [show direct e (x+y) = direct e x + direct e y from R.wireSys.slide_add ..,
      Score2.toScore_add, hx, hy, RankHom.mapScore_add]

end Cable

private theorem slotVar {a n} (v : s.Slot a n) : slotsVar s.m a = n :=
  NNReal.eq (by push_cast [slotsVar]; exact v.count.symm)

public theorem CanSample.of_cable (h : HasCable) : CanSample := by
  intro I c s R _ _ J hJ S fit ε _ norm
  obtain ⟨G,card,mem⟩ := s.requests S
  obtain ⟨E,F,pos,p⟩ := norm G card
  obtain ⟨cable⟩ := h s hJ E pos
  let d : Dew c s.i J := ⟨cable.H, cable.dot p⟩
  refine ⟨d,fun q hq => ?_⟩
  obtain ⟨n,k,w⟩ := fit q hq
  rw [Damp,slotVar w.left, slotVar w.right, slotVar w.result]
  exact cable.emit p w (mem q hq w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
