module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Hull
public import OAI.NumberTheory.Langlands.Sq.SqSquare
import OAI.NumberTheory.Langlands.Sq.SqProdPi

/-!
# Reading across interval subquotients
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
open Cube
open scoped Ac

variable {n : ℕ}

variable {C : Ac} [Abel C]
open scoped ENNReal

lemma pull_length (ℓ : Length C ℝ≥0∞) {X Y} (q : Sq X Y) (S T : Sb Y) :
    ℓ.eGap (q.pull S) (q.pull T) = ℓ.eGap S T := by
  apply le_antisymm
  · rw [q.pull_eq,q.pull_eq]
    exact (ℓ.eGap_push ..).trans (ℓ.eGap_pull ..)
  · calc
      _ = ℓ.eGap (q.push (q.pull S)) (q.push (q.pull T)) := by rw [q.push_pull,q.push_pull]
      _ ≤ _ := by
        rw [q.push_eq, q.push_eq]
        exact (ℓ.eGap_push ..).trans (ℓ.eGap_pull ..)

namespace Arena

structure Glide (k : ℕ) (x y : Arena C n) where
  clip (v) : Ringed k v → Sq (x.obj v) (y.obj v)
  high (v) (pv) : (clip v pv).pull (y.hi v) = x.hi v
  low (v) (pv) : (clip v pv).pull (y.lo v) = x.lo v
  mate (v w) (pv pw) (g : Edge v w) :
    (clip v pv).Square (clip w pw) (x.edge v w g) (y.edge v w g)

variable {x y : Arena C n} {k : ℕ}

theorem Glide.gauge_length (c : Glide k x y) (ℓ : Length C ℝ≥0∞) (t) :
    ℓ (x.gauge k t) = ℓ (y.gauge k t) := by
  let up (l) (p : ∀ v : Layer n l, Ringed k v.val) : Sq (x.row l) (y.row l) :=
    Sq.prodPi fun v => c.clip v (p v)
  have d (l) (p q) : (up l p).Square (up (l+1) q) (diff _ x.edge l) (diff _ y.edge l) := by
    -- As in LatticeModifications.PIT.Layers
    refine Sq.prodPi_matrix _ _ fun w v => ?_
    by_cases g : Edge v.val w.val
    · rw [inc_edge g, inc_edge g]
      exact (c.mate _ _ _ _ g).zsmul _
    · rw [inc_zero g, inc_zero g]
      exact Sq.square_zero ..
  have any (t : Runway) (p q) :
      (up (t.src k) p).Square (up (t.tgt k) q) (x.arrow k t) (y.arrow k t) := by
    cases t with
    | mid => exact Sq.square_aid _
    | target => exact d _ _ _
    | source =>
      cases k
      · exact Sq.square_zero ..
      · exact d _ _ _
  let S := up _ (t.src_near k)
  let T := up _ (t.tgt_near k)
  have h : S.pull (y.upper _) = x.upper _ := by
    refine (Sq.prodPi_pull ..).trans (congrArg Sb.prodPi ?_)
    exact funext fun _ => c.high _ _
  have g : T.pull (y.lower _) = x.lower _ := by
    refine (Sq.prodPi_pull ..).trans (congrArg Sb.prodPi ?_)
    exact funext fun _ => c.low _ _
  have sq : S.Square T (x.arrow k t) (y.arrow k t) := any t _ _
  rw [gauge, gauge, length_defect, length_defect, ← pull_length ℓ T, sq.pull_push, ← g,
    h, ℓ.eGap_sup_left _ (T.lo_le_pull _)]

theorem Glide.cost (c : Glide k x y) (ℓ : Length C ℝ) :
    x.cost ℓ k = y.cost ℓ k := by
  refine congrArg shortage (funext fun t => ?_)
  exact (ENNReal.ofReal_eq_ofReal_iff (ℓ.nonneg _) (ℓ.nonneg _)).mp (c.gauge_length ℓ.en t)

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
