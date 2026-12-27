module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Higher.Higher389
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Values
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.BridgeAI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.NoMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Ranks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair

/-!
# Bridge to the stand-alone higher-value statements
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Common Common.Cubic Comparator.Elliptic

private theorem at_int (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {m : ℕ} (hm : 2 ≤ m) : E.LSeries m = (ec E).L m := by
  apply LSeries_eq E
  rw [Complex.natCast_re]
  exact lt_of_lt_of_le (by norm_num : (3:ℝ)/2 < 2) (by exact_mod_cast hm)

theorem independent_spec : BSDSpec.Higher.Theorem := by
  intro b hb ι E m he hm hd
  have eq : (fun i => (E i).LSeries (m i)) = fun i => (ec (E i)).L (m i) :=
    funext fun i => at_int _ (hb.trans (hm i))
  rw [eq]
  exact values_independent hb (fun i => ec (E i)) m hm
    fun _ _ h e => (nomap_iff ..).mp (hd h e)

theorem determination_spec : BSDSpec.Higher.Determination := by
  intro E F m n hE hF hm hn
  rw [at_int E hm, at_int F hn, value_eq_iff _ _ hm hn, nomap_iff, not_not]
  rfl

open Three89

theorem example389_spec : BSDSpec.Higher.Example389 := by
  let d : Fin 3 → ℤ := ![1, -2, -4]
  have eq : ![BSDSpec.Three89.E, BSDSpec.Three89.F0, BSDSpec.Three89.F1] =
      fun i => W (d i) := by
    funext i
    fin_cases i <;> rfl
  have rk (i) : (C (d i)).rank = ![2, 0, 1] i := by
    fin_cases i
    · exact rankE
    · exact rankF0
    · exact rankF1
  unfold BSDSpec.Higher.Example389
  rw [eq]
  refine independent_spec 2 le_rfl (Fin 3 × {m : ℕ // 2 ≤ m})
    (fun i => W (d i.1)) (fun i => i.2.val)
    (fun i => inferInstance) (fun i => i.2.property) ?_
  rintro ⟨i,m⟩ ⟨j,n⟩ h e
  apply (nomap_iff ..).mpr
  intro his
  apply h
  refine Prod.ext ?_ (Subtype.ext e)
  change i = j
  have he : (C (d i)).rank = (C (d j)).rank := AV.rank_isogenous his
  rw [rk,rk] at he
  exact (by decide : Function.Injective ![(2:ℕ),0,1]) he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
