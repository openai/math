module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.MPS

/-!
Patch tours with the extra variable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Brand Function
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset Primes} {τ : Branch p}
    {σ : RepMat Γ ι (PowerSeries (Λ p))} {v : ι → ℤ_[p]} {z : Γ → ι → PowerSeries (Λ p)}

open scoped MvPowerSeries.WithPiTopology

namespace Drift

variable {m n : Finset Tape} (d : Drift S τ σ v z)

abbrev BoardY (p : Primes) (m : Finset Tape) := PowerSeries (Board p m)

def aux (p : Primes) (m : Finset Tape) : G →* Board p m where
  toFun g := ∏ q ∈ m, helix p m q (dial p q g)
  map_one' := by simp
  map_mul' _ _ := by simp only [dial_mul, helix_add, Finset.prod_mul_distrib]

/-- Twist the family by auxiliary characters. -/
def sailY (_ : Drift S τ σ v z) (m : Finset Tape) : RepMat G ι (BoardY p m) :=
  twistM (pushC PowerSeries.C (aux p m))
    (pushM (PowerSeries.map MvPowerSeries.C) (blurM σ))

def costY (m : Finset Tape) (q : Tape) : BoardY p m :=
  (1 - twin p (d.sailY m) (frob q)⁻¹).det

theorem extY {f g : BoardY p m}
    (h : ∀ j, d.View j → evalY p (some j) _ f = evalY p (some j) _ g) : f = g :=
  evalY_ext p MPS.prime_p.ne_zero (d.view h)

theorem eval_none : pushM (evalY p none _) σ = lead d.slice τ := by
  rw [evalY_none, d.eval_rep]

section
variable {j : Option ℕ} {ρ : RepMat Γ ι ℤ_[p]}
    (he : pushM (evalY p j _) σ = lead ρ τ)
include he

theorem eval_sailY (m : Finset Tape) :
    pushM (evalY p j _) (d.sailY m) = sail ρ τ m := by
  ext g i k : 2
  have fr : evalY p j _ (σ (blur g) i k) = _ :=
    Matrix.ext_iff.mpr (DFunLike.congr_fun he (blur g)) i k
  simp only [sailY, pushM_apply, twistM_apply, pushC_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, map_mul, evalY_C, blurM_apply, ← map_evalY,
    fr, lead_apply, sail_apply, wind_apply, board_alg, coat_apply]
  rw [← mul_assoc, mul_comm (aux p m g)]
  rfl

theorem eval_entryY (m : Finset Tape) (g i k) :
    evalY p j _ (d.sailY m g i k) = sail ρ τ m g i k :=
  Matrix.ext_iff.mpr (DFunLike.congr_fun (d.eval_sailY he m) g) i k

theorem eval_costY (m q) :
    evalY p j _ (d.costY m q) = cost ρ τ m q := by
  rw [costY, RingHom.map_det, map_sub, map_one]
  change (1 - pushM (evalY p j _) (twin p (d.sailY m)) (frob q)⁻¹).det = _
  rw [pushM_twin, d.eval_sailY he]
  rfl

end

theorem drop_sailY (e : m ⊆ n) :
    pushM (PowerSeries.map (dropTo p e)) (d.sailY n) = d.sailY m := by
  ext g i k : 2
  apply d.extY
  intro j w
  rw [pushM_apply, Matrix.map_apply, ← map_evalY, d.eval_entryY w.eval_rep, d.eval_entryY w.eval_rep]
  exact Matrix.ext_iff.mpr (DFunLike.congr_fun (dropTo_sail w.rep τ e) g) i k

theorem trim_sailY (m : Finset Tape) :
    pushM (PowerSeries.map (trimTo p m)) (d.sailY m) = blurM σ := by
  ext g i k : 2
  apply evalY_ext p (lambda_ne p)
  apply d.view
  intro j w
  rw [pushM_apply, Matrix.map_apply, ← map_evalY, d.eval_entryY w.eval_rep]
  exact (Matrix.ext_iff.mpr (DFunLike.congr_fun (trimTo_sail w.rep τ m) g) i k).trans
    (Matrix.ext_iff.mpr (DFunLike.congr_fun w.eval_rep.symm (blur g)) i k)

set_option backward.isDefEq.respectTransparency true in
theorem thin_aux (hm : Mobile p m) : Thin (Board p m) (aux p m) := by
  -- As in Mobile.thin_coat.
  refine Thin.of_tendsto
    (w := fun i g => ∏ q ∈ m, helix p m q (teeth p (q i) g))
    (.of_forall fun i => continuous_finsetProd _ fun q _ =>
      ((lc_teeth p (q i)).comp (fun k => helix p m q k)).continuous) ?_
  exact fun g => tendsto_finsetProd _ (fun q hq =>
    (continuous_helix ..).continuousAt.tendsto.comp (tendsto_dial (hm.ret hq) g))

open IsLocalRing

theorem tourY (hm : Mobile p m) : Tour p (arena S m) (d.sailY m) := by
  refine ⟨hm.valid d.mem,
    ((Light.blurM d.ready.continuous).push _).twist_one
      ((thin_aux hm).map_ring PowerSeries.C) ?_, ?_⟩
  · intro g
    rw [pushC_apply, ← map_one (residue _), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact killed_max (φ := (trimTo p m).comp PowerSeries.constantCoeff) (by simp [aux])
  · intro q hq g hg
    ext i k : 1
    apply d.extY
    intro j w
    rw [d.eval_entryY w.eval_rep, (hm.tour_sail _ _ d.mem w.frame.ready).quiet q hq _ hg]
    simp [Matrix.one_apply]

end Drift

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
