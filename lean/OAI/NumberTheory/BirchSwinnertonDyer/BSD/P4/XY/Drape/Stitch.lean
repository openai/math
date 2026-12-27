module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine.Dimming
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Downscale

/-!
# Cropping and packet estimates

Given long and short inputs differing by a dark mixture (at the t scale),
and output with dim discrepancy from short: the cheap and ultra estimates
for long and output at the specified window sizes.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drape

open Bead _root_.CategoryTheory CategoryTheory P5.Lie Spine Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {B : Bead C} {r : B.Rail 1} {p : Nat.Primes}
  {I : Type} {n : I → ℕ} {k l q : ℕ}

local notation "S" => r.spine p
local notation "O" => C.R.lie p

private lemma hike_heavy {j j' : I → ℕ}
    (hj : Runs (.basic (pc ∘ n)) j) (hj' : Runs (.basic (pc ∘ n)) j') (h : ℝ) :
    (O).Heavy n (fun i => am (B.hike h (j i) (j' i))) :=
  (((B.nice_hike hj hj').am p).cheap n (.refl _)).heavy

private lemma fit {f} (h : (S).toll k l f) {j j'} (le : j ≤ j') :
    B.hike (r.height k) j j' ≫ r.slip k l j' f ≫ B.hike (r.height l) j' j =
      r.slip k l j f := by
  rw [← B.hike_crop (r.height l) j' le,hike_self,Category.id_comp,Rail.slip,
    B.skim_crop (r.toll_skims p h) le,← Category.assoc,hike_crop _ _ _ le,hike_self,Category.id_comp]

private lemma ultra {f : I → B.Blend} (h : (S).Dark (t ∘ n) q f)
    (le : k+q ≤ l) {j : ℕ → ℕ} (hj : Moderate pc (fun n => (j n : ℝ)))
    (mj : ∀ n, j n ≤ d (t n)) :
    (O).Ultra n (fun i => (S).over k l (j (n i)) (f i)) := by
  have dj : Runs (.basic (pc ∘ n)) (j ∘ n) :=
    (hj.comp n).scaled _
  have dt : Runs (.basic (pc ∘ n)) (d ∘ t ∘ n) :=
    ((moderate_d.comp t).mono moderate_t |>.comp n).scaled _
  refine (((hike_heavy (p := p) (B := B) dt dj (r.height l)).mul_ultra
      ((h.ultra _ _ le).shrink (fun i => le_t (n i)))).mul_heavy
      (hike_heavy (B := B) dj dt (r.height k))).eqn fun i => ?_
  have e := congrArg am (fit (h.toPace.toll le i) (mj (n i)))
  rw [am_comp, am_comp] at e
  exact e

variable {J : Type} {long short : I → J → B.Blend}
  (hs : ∀ j, (r.spine p).Pace (pc ∘ n) q (fun i => short i j))
  (hd : ∀ j, (r.spine p).Dark (t ∘ n) q (fun i => long i j - short i j))
  (le : k+q ≤ l)

include hs hd le

private lemma step (j i win) :
    (S).over k l win (long i j) =
      (S).over k l win (long i j - short i j) + (S).over k l win (short i j) := by
  rw [← over_add ((hd j).toPace.toll le i) ((hs j).toll le i), sub_add_cancel]

lemma cheap_X (j) :
    (O).Cheap n (fun i => (S).over k l (g (n i)) (long i j)) := by
  simp_rw [step hs hd le]
  exact (ultra (hd j) le moderate_g g_le_d_t).tiny.cheap.add
    (((hs j).pane moderate_g le).cheap n (.refl _))

lemma discrepancy [Fintype J] {R : J → ℝ} {y : I → B.Blend}
    (hm : (S).Dim n q 2 (fun i => miss (n i) R (short i) (y i))) :
    (O).Ultra n (fun i => (∑ j, R j • (S).over k l (d (n i)) (long i j)) -
      (scale (n i))⁻¹ • (S).over k l (d (n i)) (y i)) := by
  simp only [step hs hd le,smul_add,Finset.sum_add_distrib,add_sub_assoc]
  exact (Ops.Ultra.sum fun j _ =>
    (ultra (hd j) le moderate_d (fun _ => (d_le_g _).trans (g_le_d_t _))).rsmul
      (.const n (R j))).add (quiet hs hm le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drape
