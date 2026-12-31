module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Award
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs

/-!
# Pale disk coasts
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

open Supply Cyc Nub Filter ArcRY

namespace Config

variable {F : Type} [Field F] [NumberField F] (g : Config F)
    {p : Nat.Primes} (l : g.setup.Scope p)
    {s : Stage g.d.N} {y : s.Packet}

lemma coast_pale {k : s.Packet → ℤ} {z : Pt p} (X : Col → g.clock.Color)
    (hk : ∀ j, j ≠ y → Real.log p ≤ v (Cyc.base p (k j))) (hz : Real.log p ≤ v z.val)
    (s') : g.PaleAt l (g.coast l y k z X) s' := by
  intro i
  change Pale (g.bay y k z i)
  rcases i with ((i|i)|i)
  · rw [bay_low]; exact pale_beta p
  · rw [bay_high]
    apply diskTag_deep
    by_cases e : s.pack i = y
    · rw [e,pts_self]; exact hz
    · rw [pts_ne _ _ _ e]; exact hk _ e
  · exact Fin.elim0 i

private lemma high {k : ℤ} (h : 0 ≤ k) : Real.log p ≤ v (Cyc.base p k) := by
  rw [v_base]
  exact le_mul_of_one_le_left (logpos p).le
    ((zpow_zero _).symm.le.trans (zpow_le_zpow_right₀ (one_lt_p p).le h))

lemma pale_tags {k} (hk : ∀ j, 0 ≤ k j) (i) : Pale (g.tags p k i) := by
  rcases i with i|i
  · change Pale (Coil.hue p (some (k i)))
    rw [← diskTag_base]
    exact diskTag_deep _ (high (hk i))
  · exact Fin.elim0 i

lemma plainLag_pale (X : Col → g.clock.Color) {k} (hk : ∀ j, 0 ≤ k j)
    (s') : g.PaleAt l (g.plainLag l k X) s' :=
  g.pale_tags (by rintro (j|j); exact le_rfl; exact hk j)

lemma coast_pale_lag {k : s.Packet → ℤ} {z : Pt p} (X : Col → g.clock.Color)
    (hk : ∀ j, j ≠ y → 0 ≤ k j) (hz : Real.log p ≤ v z.val)
    (s') : g.PaleAt l (g.coast l y k z X) s' :=
  g.coast_pale l X (fun j hj => high (hk j hj)) hz s'

lemma eventually_coast_pale {I : Type} {U : UFrame I} {k} {z : I → Pt p}
    (h : Distant U y k z) :
    ∀ᶠ i in U.f, ∀ X j, g.PaleAt l (g.coast l y (k i) (z i) X) j := by
  have high : ∀ᶠ i in U.f, ∀ j, j ≠ y → 0 ≤ k i j :=
    eventually_all.mpr fun j => eventually_all.mpr fun hj => tendsto_atTop.mp (h.high j hj) 0
  exact (high.and (tendsto_atTop.mp h.deep _)).mono fun _ h X => g.coast_pale_lag l X h.1 h.2

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
