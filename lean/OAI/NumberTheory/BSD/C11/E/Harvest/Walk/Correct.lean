module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Push
import OAI.NumberTheory.RankCircuits.Cash

/-! Continue until near all faces of a unit cube with high probability. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E.Walk

open Filter Topology
open scoped Matrix

lemma Pack.App.fourth {P A B R : Pack} {ok} (h : P.App ok A B R)
    (ha : A.ae (fun z => z.1 = 0)) (hb : B.ae (fun z => z.1 = 0)) (j k : Fin 2) :
    R.fourth j k = P.fourth j k := by
  unfold Pack.fourth
  rw [h.law]
  refine P.congr fun z _ => ?_
  have hc : (if ok z then A else B).ae (fun z => z.1 = 0) := by split <;> assumption
  exact Pack.ident _ fun y hy => by rw [Prod.fst_add, hc y hy, add_zero]

lemma Pack.pot_le {P : Pack} (h : P.ae (Cube 1)) : P.pot ≤ 3 := by
  refine P.bound fun z hz => ?_
  calc
    _ ≤ ∑ _ : Fin 3, (1:ℝ) := Finset.sum_le_sum fun i _ => by cash only [h z hz i]
    _ = 3 := by norm_num

namespace Kit

def inside (K : Kit) (i : Fin 3) (z : Mark) : Bool := decide (|coef z.2 i| ≤ 1 - K.η)

variable {K : Kit} {r H c : ℝ}

/--
Correction invariant. We charge any accumulated statistic drift against the
increase of potential (=sum of squares of coordinates). The potential also
controls when we can stop.
-/
structure Correct (L : K.Log r H) (c : ℝ) where
  P : Pack
  reach : K.Reach P
  center : P.Centered
  cube : P.ae (Cube 1)
  fourth (i j : Fin 2) : P.fourth i j = L.P.fourth i j
  drift {s} : Adds s →
    |s P - s L.P| ≤ P.pot / c * ∑ i, |s (K.C i) / K.q|

namespace Correct

variable {L : K.Log r H}

lemma init (hc : 0 < c) : Nonempty (Correct L c) :=
  ⟨⟨L.P,L.reach,L.center,L.cube,fun _ _ => rfl,fun _ => by
    rw [sub_self, abs_zero]
    have := L.P.pot_nonneg
    exact mul_nonneg (div_nonneg this hc.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)⟩⟩

lemma next (M : Correct L c) (hs : K.Speed r H c) (hw : K.Works)
    (hc : 0 < c) (i : Fin 3) :
    ∃ M' : Correct L c,
      M.P.pot + M.P.prob (K.inside i) * (c*K.q) ≤ M'.P.pot := by
  let p := M.P.prob (K.inside i)
  have hp : 0 ≤ p := Pack.prob_nonneg ..
  have hq := hs.q_pos
  have hb := hs.d_blank i
  obtain ⟨R,hR,h⟩ := hw.correct i M.P (K.inside i) M.reach
  have inc {s} (hs' : Adds s) : s R = s M.P + p*s (K.C i) := by
    rw [hs'.inc h (hs.c_center i) hb.center, hs'.zero hb, mul_zero, add_zero]
  have grow : M.P.pot + p*(c*K.q) ≤ R.pot := by
    rw [inc Adds.pot]
    gcongr
    exact hs.c_gain i
  refine ⟨{
    P := R
    reach := hR
    center := h.center M.center (hs.c_center i) hb.center
    cube := ?_
    fourth := fun j k =>
      (h.fourth (fun z hz => (hs.c_ae i z hz).1)
        (fun z hz => by rw [hb.ae z hz]; rfl) j k).trans (M.fourth j k)
    drift := ?_
  }, grow⟩
  · refine h.ae fun z hz y hy j => ?_
    split at hy
    · rename_i hz'
      rw [Prod.snd_add, coef_add]
      by_cases he : j = i
      · subst j
        cash only [(hs.c_ae i y hy).2.1 i, of_decide_eq_true hz']
      rw [(hs.c_ae i y hy).2.2 j he, add_zero]
      exact M.cube z hz j
    · rw [hb.ae y hy, add_zero]
      exact M.cube z hz j
  · intro s hs'
    let e := ∑ j, |s (K.C j) / K.q|
    have he : 0 ≤ e := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hx : |s (K.C i)| ≤ e*K.q := by
      rw [← div_le_iff₀ hq, ← abs_of_pos hq, ← abs_div]
      exact Finset.single_le_sum (f := fun j => |s (K.C j) / K.q|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    calc
      _ ≤ |s M.P - s L.P| + p*|s (K.C i)| := by
        rw [inc hs', add_sub_right_comm]
        simpa only [abs_mul, abs_of_nonneg hp] using
          abs_add_le (s M.P - s L.P) (p*s (K.C i))
      _ ≤ M.P.pot/c * e + p*(e*K.q) :=
        add_le_add (M.drift hs') (mul_le_mul_of_nonneg_left hx hp)
      _ = (M.P.pot + p*(c*K.q)) / c * e := by field_simp
      _ ≤ R.pot / c * e := by gcongr

lemma stop (L : K.Log r H) (hs : K.Speed r H c) (hw : K.Works) (hc : 0 < c) :
    ∃ M : Correct L c, ∀ i, M.P.prob (K.inside i) ≤ K.η := by
  obtain ⟨M,hM⟩ := near_max (init hc) (fun M : Correct L c => M.P.pot)
    ⟨3,fun M => Pack.pot_le M.cube⟩ (mul_pos hs.η_pos (mul_pos hc hs.q_pos))
  refine ⟨M, fun i => ?_⟩
  obtain ⟨M',h'⟩ := M.next hs hw hc i
  cash only [h', hM M', mul_pos hc hs.q_pos]

end Correct

/-- Error against a target `y` of additive statistic `s`, expressed in terms
of its increment rates and the time step. -/
def err (K : Kit) (r c : ℝ) (s : Pack → ℝ) (y : ℝ) :=
  3/c * (∑ i, |s (K.C i) / K.q|) +
  (r * |s K.B / K.q| + (K.q * |s K.A / K.q| + |r * (s K.A / K.q) - y|))

lemma Correct.error {L : K.Log r H} (M : Correct L c) (ht : r-K.q < L.a*K.q)
    (hq : 0 < K.q) (hc : 0 < c) {s} (hs : Adds s) (y : ℝ) :
    |s M.P - y| ≤ K.err r c s y := by
  unfold err
  refine (abs_sub_le _ (s L.P) _).trans (add_le_add ?_ ?_)
  · exact (M.drift hs).trans (by
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      gcongr
      exact Pack.pot_le M.cube)
  refine (abs_sub_le _ (L.a * s K.A) _).trans (add_le_add ?_ ?_)
  · rw [L.record hs, add_sub_cancel_left]
    calc
      _ = (L.b * K.q) * |s K.B / K.q| := by
        rw [abs_mul, abs_div, abs_of_pos hq, abs_of_nonneg L.nonneg]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right L.le hq.le).trans L.time) (abs_nonneg _)
  refine (abs_sub_le _ (r * (s K.A / K.q)) _).trans (add_le_add ?_ le_rfl)
  cash only [hq, ht, L.time]

end Kit
end OAI.NumberTheory.BSD.C11.E.Walk
