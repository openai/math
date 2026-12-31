module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Harness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Traffic
import OAI.Probability.Langlands.Thermal

/-!
# Upper bound for local arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

open Arith _root_.MeasureTheory Filter
open scoped Ac NNReal _root_.Topology


namespace Loc

open Probability.Langlands

variable {R : Arith} [LocalSingAPI R] {v : R.Place} [v.Central] {A B : v.L}

lemma cap (e : v.Eval) (f : Mor A B) : Capped (v.singLaw e f) := by
  obtain ⟨c,hc⟩ := v.exists_hasBound f
  exact ⟨inferInstance,c,v.singLaw_ceiling e hc⟩

lemma moment (f : Mor A B) {d : ℝ} (hd : 0 < d) :
    Continuous (fun e => thermalZ (v.singLaw e f) d) := by
  obtain ⟨c,hc⟩ := v.exists_hasBound f
  have hm (e) : (v.singLaw e f).real Set.univ ≤ rk A := by
    rw [← Mor.aid_seq f]
    exact v.singLaw_mass_le ..
  exact continuous_iff_continuousAt.mpr (fun e =>
    tendsto_thermalZ hd (cap _ _) (fun _ => cap _ _)
      (fun x => (v.continuous_singCall f x).tendsto e)
      (hm e) hm (v.singLaw_ceiling e hc) (fun _ => v.singLaw_ceiling _ hc))

lemma quiet (e : v.Eval) {f : Mor A B} (h : v.HasBound f 0) :
    v.singCall e f 0 = 0 :=
  (v.hasBound_iff_singCall ..).mp h e

variable [SlopeTensor R]

def locals (e : v.Eval) : Harness (rk (v := v)) where
  nonneg _ := R.rank_nonneg _
  one := R.rank_unit
  F _ := Unit
  unit := ()
  pair _ _ := ()
  law _ _ := v.singLaw e
  finite _ _ _ := inferInstance
  identity _ := v.singLaw_aid e _
  zero _ _ := v.singLaw_zero e _ _
  tensor _ _ _ _ := v.singLaw_tensor e
  add _ _ := v.singCall_add e
  seq _ _ _ := v.singCall_seq e
  assoc {X Y Z} _ _ _ := quiet e (v.hasBound_atL (tAssoc (v.ofL X) (v.ofL Y) (v.ofL Z)).hom)

lemma Honors.gate {T : PairTest A B} (h : Honors T) (e : v.Eval) (f : Mor A B) (z : ℝ) :
    v.singCall e (T.eval f) z ≤
      Fintype.card T.L * (rk T.U * (rk T.Y * v.singCall e f z)) :=
  (locals e).gate T f () () () () () ()
    (fun l => quiet e (h.enter l)) (fun l => quiet e (h.exit l)) z

lemma Offer.upper {I : Type} {t : Timer I} {p : I → Shape} {g : Glass t v}
    {f : Mor A B} {T : Tests p A B} {u β ε : ℝ}
    (h : Offer g f T u β ε)
    (hp : ∀ i, Fintype.card (p i).pos = t.n i)
    {d : ℝ} (hd : 0 ≤ d) :
    ↑(u + d*(β-ε)) ≤ thermal (v.singLaw g.here f) d := by
  obtain ⟨δ,hδ,pass⟩ := h.gain
  refine h.traffic.consume g.pushProj (cap ..)
    (fun j => v.singLaw (g.term j) f)
    (fun j => v.singLaw (g.term j) (PairTest.powersMap p f (g.proj j)))
    (fun _ h => ((moment f h).tendsto _).comp g.converges)
    (fun _ => cap ..) ?_ hδ ?_ hd
  · intro j d _
    rw [← hp]
    exact (locals (g.term j)).moment _ () () f d
  · filter_upwards [pass, g.pushProj.eventually h.honors] with j hj k
    exact hj.trans (k.gate ..)

end Loc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair
