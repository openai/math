module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KillsGeom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.LocalBC

/-!
# Components and certain base changes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Filter

variable {K : Type} [Field K] {m : ℤ}

lemma GS.kills_one_iff (G : GS K) [G.LocallyFiniteType] :
    G.Kills 1 ↔ G.GeomConnected := by
  refine ⟨fun h => ?_, fun _ => GS.kills_of_geomConnected _⟩
  exact h.geomConnected

namespace AV

variable [NumberField K] [Places K] {A : AV K} {v : FPlace K}

lemma KillsComponentAt.geomConnected (h : A.KillsComponentAt v 1) :
    (A.locAV v).special.GeomConnected := by
  exact (GS.kills_one_iff _).mp h

lemma KillsComponentAt.tamagawa_eq_one (h : A.KillsComponentAt v 1) :
    A.tamagawa v = 1 := by
  have := h.geomConnected
  let G := (A.locAV v).special
  let e := CategoryTheory.asIso G.neutralι
  exact AddSubgroup.index_eq_one.mpr <| AddMonoidHom.range_eq_top.mpr
    (GS.isoPt e _).surjective

lemma GoodAt.kills (h : A.GoodAt v) (m : ℤ) : A.KillsComponentAt v m := by
  have := h.good.isAV
  exact GS.kills_of_geomConnected m

lemma exists_killsComponents (A : AV K) :
    ∃ m : ℤ, m ≠ 0 ∧ A.KillsComponents m := by
  classical
  have h (v : FPlace K) : ∃ m : ℤ, m ≠ 0 ∧ A.KillsComponentAt v m := by
    exact GS.exists_kills _
  choose m hm hk using h
  have fin : {v | ¬ A.GoodAt v}.Finite := A.eventually_goodAt
  refine ⟨∏ v ∈ fin.toFinset, m v, Finset.prod_ne_zero_iff.mpr (fun v _ => hm v), ?_⟩
  intro v
  by_cases hv : A.GoodAt v
  · exact hv.kills _
  · exact (hk v).of_dvd (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.mpr hv))

lemma eventually_componentUnit (A : AV K) :
    ∀ᶠ p : Nat.Primes in cofinite, A.ComponentUnit p := by
  obtain ⟨m, hm, hk⟩ := A.exists_killsComponents
  have h : ∀ᶠ p : Nat.Primes in cofinite, m.natAbs < p.val := by
    rw [eventually_cofinite]
    simp only [not_lt]
    exact (Set.finite_Iic _).preimage Subtype.val_injective.injOn
  filter_upwards [h] with p hp
  refine ⟨m, fun hd => hp.not_ge (Nat.le_of_dvd (by omega) ?_), hk⟩
  simpa using (Int.natAbs_dvd_natAbs.mpr hd)

lemma ComponentUnit.not_dvd_tamagawa {p : ℕ} (h : A.ComponentUnit p) (hp : p.Prime)
    (v : FPlace K) : ¬ p ∣ A.tamagawa v := by
  obtain ⟨m, hm, h⟩ := h
  have := (h v).kills
  exact this.not_dvd hp hm _

variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

lemma KillsComponentAt.bc (w : FPlace L) (h : A.KillsComponentAt (w.below K) m)
    (hw : A.GoodAt (w.below K) ∨ w.ramificationIdx K = 1) :
    (A.bc (algebraMap K L)).KillsComponentAt w m := by
  exact A.kill_bc w h hw

lemma KillsComponents.bc (h : A.KillsComponents m) (hL : A.GoodRam L) :
    (A.bc (algebraMap K L)).KillsComponents m :=
  fun w => (h _).bc w (hL w)

lemma ComponentUnit.bc {p : ℕ} (h : A.ComponentUnit p) (hL : A.GoodRam L) :
    (A.bc (algebraMap K L)).ComponentUnit p := by
  obtain ⟨m, hm, h⟩ := h
  exact ⟨m, hm, h.bc hL⟩

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
