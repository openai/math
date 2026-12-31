module

public import OAI.NumberTheory.Langlands.BlochKato.GroveBasic
import OAI.Probability.Langlands.CovarianceDiagonalization

/-!
# Grove add-ons

Core at scalar coordinates; total heat data.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open Filter
open scoped Topology

open Cal

def ballQ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℝ) : Cov.Point ι :=
  Cov.diag fun _ => t

lemma ballQ_zero (ι : Type) [Fintype ι] [DecidableEq ι] : ballQ 0 = (1 : Cov.Point ι) :=
  Cov.diag_zero

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c u v r : Rack E}

namespace Grove

def mass (G : Grove E) (a : Rack E) : ℝ := Fintype.card a.ι / G.n

lemma mass_join (G : Grove E) (j : Join a b c) :
    G.mass c = G.mass a + G.mass b := by
  unfold mass
  rw [← Fintype.card_congr j.equiv, Fintype.card_sum, Nat.cast_add, add_div]

def split (G : Grove E) (j : Join a b c) (x : G.X a) (t : ℝ) :=
  G.ins j x (ballQ t)

lemma Law.split_dist (H : G.Law) (j : Join a b c) (x y s t) :
    dist (G.split j x s) (G.split j y t)^2 = dist x y ^ 2 + (s-t)^2 * G.mass b := by
  rw [split, split, H.chart]
  unfold ballQ mass
  rw [Cov.dist_diag_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

structure Ready (G : Grove E) : Prop extends G.Law where
  dense (a : Rack E) : Dense (G.d a).dom


/-- Total heat in the Grove. -/
structure Heat (G : Grove E) where
  warm (a : Rack E) (x : G.X a) (u : ℝ) : G.X a

structure Heat.Law (F : G.Heat) (R : ℝ) : Prop where
  iso (a : Rack E) {u : ℝ} : 0 ≤ u → Isometry (F.warm a · u)
  move (a : Rack E) (x) {u : ℝ} : 0 ≤ u →
    dist (F.warm a x u) x ^ 2 = u^2 * (R + G.mass a)
  raises (a : Rack E) (i) {u : ℝ} : 0 ≤ u →
    Raises (side (G.d a) i) (side (G.d a) i) (F.warm a · u)
  split {a b c : Rack E} (j : Join a b c) (x t) {u : ℝ} : 0 ≤ u →
    F.warm c (G.split j x t) u = G.split j (F.warm a x u) (t-u)

end Grove
end OAI.NumberTheory.Langlands.BlochKato.SR
