module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Actor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall.Column
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Mask
import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Basic

/-!
# Dynamic wall credit from static actor caps

Any low-cost static cap of the total wall actor will do: multiplying its
columns by an arbitrary wire element preserves the pairwise actor
identities, allowing us to test the coefficients vanishing modulo the
wall.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED ED.Torsion Cap

variable {R U : Type} [CommRing R] [Algebra K0 R] [AddCommGroup U] [Lattice U]
variable {B : Budget R U} {w : Wall R}
variable [Division] [TorsionData] [Code.Phases] [Quartic] [Package]

def wallLoc (w : Wall R) := loc w.x + loc w.y + loc w.z

variable [ActorLaws]

private theorem wall_test
    (hx : Active w.x) (hy : Active w.y) (hz : Active w.z)
    (test : w.Column B)
    (t : DeckMod) (Q : Mat R) (caps : Caps Q (wallLoc w - tor R t))
    (I : Band) (hi : I.Pos) (p : U) (j : Vec) (r : R)
    (h : ∀ i, Q i j * r ∈ B.wire I p)
    (c : Vec → K0) (clean : c ⬝ᵥ coords 0 = 0) :
    ∑ i, c i • (Q i j * r) ∈ (w.shape B t).level I p 1 := by
  obtain ⟨η,rfl⟩ := red_surjective t
  obtain ⟨f,hf⟩ := ActorLaws.coords_basis
  refine test hi p f η _ h ?_ c ?_
  · intro i k
    rw [hf,hf]
    have rel := ActorLaws.rel w hx hy hz (a := -η) (Q := Q)
      (by rw [map_neg,map_neg,← sub_eq_add_neg]; exact caps) i k j
    unfold shift at rel
    intro a b hb
    rw [← mul_assoc, rel _ _ hb, mul_assoc]
  · simp only [hf]
    exact clean

open scoped Matrix

theorem wall_ground [B.Scalar]
    (hx : Active w.x) (hy : Active w.y) (hz : Active w.z)
    (test : w.Column B)
    (t : DeckMod) {p : U} (h : Under (cache B p) (wallLoc w - tor R t)) :
    Ground (w.shape B t) p (wallLoc w - tor R t) := by
  obtain ⟨O,hO⟩ := exists_ref 0
  obtain ⟨Q,caps,cost⟩ := h
  refine ⟨O.map (algebraMap K0 R),Q, ?_, caps, fun i j => cache_scalar _ (O i j), cost, ?_⟩
  · simpa only [map_zero] using hO.caps R
  intro i j
  rw [← Matrix.map_one (algebraMap K0 R), ← Matrix.map_sub, Matrix.mul_apply]
  constructor
  · exact sum_mem fun k _ => zero_add p ▸ cache_mul (cache_scalar _ _) (cost k j)
  intro I hi q y hy'
  simp only [Finset.sum_mul, smul_mul_assoc, Matrix.map_apply, ← Algebra.smul_def]
  refine wall_test hx hy hz test t Q caps I hi _ j y (fun k =>
    B.static_mul_mem_wire (cost k j).1 (cost k j).2 hy') _ ?_
  change ((1-O) *ᵥ coords 0) i = 0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hO.projects.mulVec, sub_self]
  rfl
  · exact map_sub _
  · exact map_zero _
  · exact map_one _

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
