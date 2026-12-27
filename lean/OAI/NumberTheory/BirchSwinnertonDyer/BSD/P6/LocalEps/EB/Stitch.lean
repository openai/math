module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Mates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ET
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Tau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Origin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Column
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.SeedProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Edge

/-!
# Putting the comparison together
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]


open Module Filter
open scoped BSD.ModuleTop

/-- Uniform boundary comparison for a representation (on an integral lattice)
and its Tate twist. Bottom frames matched with given rational frames; top
frames matched with each other via the `t`-comparison on vertical cokernels.
-/
theorem comparison_aux (c : Coord V) (L : V.ZLattice p) (hL : c.Mates L)
    (k : ℕ) {ι : Type} [Fintype ι] (u : Basis ι ℚ_[p] V.H1)
    (v : Basis ι ℚ_[p] (V.tateTwist p k).H1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (K : Base p) (b : K) (_ : ‖b‖ = B.radX p Band.d n)
      (D : ColumnDisc K b)
      (x : Basis ι K (c.cube (1 : K) 0).H1)
      (x' : Basis ι K ((c.twist k).cube (1 : K) 0).H1)
      {κ : Type} [Fintype κ]
      (y : Basis κ K (c.cube 1 b).H1)
      (y' : Basis κ K ((c.twist k).cube 1 b).H1),
      (c.cube (1 : K) 0).Pure → ((c.twist k).cube (1 : K) 0).Pure →
      (c.cube 1 b).Pure → ((c.twist k).cube 1 b).Pure →
      (∀ i, c.etEquiv 0 (by simp) (x i) = c.etLift K (u i)) →
      (∀ i, (c.twist k).etEquiv 0 (by simp) (x' i) = (c.twist k).etLift K (v i)) →
      (∀ i, c.toneVert k b le_rfl ((c.twist k).proj 1 b (y' i)) = c.proj 1 b (y i)) →
      |c.charge D 1 x y - (c.twist k).charge D 1 x' y' -
       ((L.tau u : ℝ) - (L.tateTwist k).tau v -
          k * Fintype.card c.ι * (Band.d.val * B.depth p))| ≤ ε := by
  have hL' : (c.twist k).Mates (L.tateTwist k) := hL
  obtain ⟨s⟩ := seed_exists hL.integral
  obtain ⟨s'⟩ := seed_exists hL'.integral
  obtain ⟨a⟩ := model_exists s (zeroBound p)
  obtain ⟨a'⟩ := model_exists s' (zeroBound p)
  obtain ⟨η,hη,hl,hl'⟩ := loss_small p (loss s s') (loss s' s) ε hε
  filter_upwards [sharp_event c hL.integral η hη, sharp_event _ hL'.integral η hη]
    with n hn hn'
  intro K b hr D x x' κ _ y y' hp hp' hq hq' hx hx' hmatch
  obtain ⟨hp0, t, he⟩ := column_bill D a u x y hp hq hx
  obtain ⟨hp0', t', he'⟩ := column_bill D a' v x' y' hp' hq' hx'
  rw [he, he', origin a hL hp0 u, origin a' hL' hp0' v]
  have h := tone_bound k t t' y y' hmatch (zero_lt_one.trans hη)
    (hn K b _ hr) (hn' K b _ hr) hl hl'
  rw [show ∀ r s a b c : ℝ, (r-a) - (s-b) - (r-s-c) = b-a+c from by intros; ring]
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
