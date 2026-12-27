module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PhaseScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarProof

/-!
# Scalar laws

`Ready.exp_time` gives the effect of an allowed time shift on the exponential
phase. `Ready.saw_double` computes the square of a sawtooth phase when
the binary digit at the given depth is constant on the seam.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

lemma fits_allows (C : Context) (s : Finset ℝ) {t : ℝ} (h : Fits P (fun _ => t)) :
    (P.pm C s).Allows t := by
  obtain ⟨c,hc,g⟩ := h.size
  refine ⟨c,hc,fun i => ?_,fun i => (le_abs_self t).trans (g i)⟩
  change -_ * (if P.bi then P.roof i else 0) ≤ t
  split
  · rw [neg_mul, neg_le]; exact (neg_le_abs t).trans (g i)
  · rw [mul_zero]; exact h.pos (Bool.eq_false_iff.mpr ‹¬_›) i

lemma digit_allows (P : Rail u) (β : Bool) :
    (P.pm C s).Allows (β.toNat : ℝ) :=
  fits_allows _ _ (.const _ _ (fun _ => by positivity))

namespace Ready

open BSD.Depth
variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}
  {w : (hs.wx u).α → Wrd (hs.wx u).I} {ps : List (Cut (hs.wx u).T)}
variable {o b b' : I → ℝ} {j : I → ℕ}

lemma saw_head (h : Ready P e f (.saw o j))
    (hw : (hs.wx u).Valid w) (k : Forced e w ps) :
    (h.on hw k).push (Obj.change (P.pm C s).project) = (Sat.id _).relax h.charge_nonneg := by
  exact Proof.saw_head h hw k

lemma exp_time (h : Ready P e f (.exp b)) (h' : Ready P e f (.exp b'))
    {t} (ht : (P.pm C s).Allows t) (hb : ∀ i, b i + t = b' i)
    (hw : (hs.wx u).Valid w) (k : Forced e w ps) :
    (h.on hw k).append ((P.pm C s).timeSh _ ht) = h'.on hw k := by
  exact Proof.exp_time h h' ht hb hw k

lemma saw_double (h : Ready P e f (.saw o j)) (h' : Ready P e f (.saw o (j + 1)))
    (β : Bool) (hβ : ∀ i t, t ∈ (e.p i).times → (ClockFace.unit (o i)).digit (j i) t = β)
    (hw : (hs.wx u).Valid w) (k : Forced e w ps) :
    (h.on hw k).comp (h.on hw k) =
    ((h'.on hw k).append ((P.pm C s).timeSh _ (digit_allows P β))).relax
      (le_add_of_nonneg_right h.charge_nonneg) := by
  exact Proof.saw_double h h' β hβ hw k (digit_allows P β)

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
