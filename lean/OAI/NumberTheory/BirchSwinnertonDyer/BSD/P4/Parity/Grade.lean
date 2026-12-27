module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Braced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Based
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import Mathlib.CategoryTheory.Limits.Shapes.PiProd

/-!
# Passing from summability to parity admissibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.CategoryTheory CategoryTheory Limits Probe SharedCat P3.Vol

local notation:max "Q" p:max => Frac.obj (some p)
local notation:max "η" p:max => Frac.ι (some p)

universe u
variable {P : Probe.{u}} [P.Saturated] {p : ℕ} {A : ℤ → P.RAb}

private lemma ready (h : Grade p A) (S : Finset ℤ)
    {J : Type} (i : J → ℤ) (hi : Function.Injective i)
    (r : ∀ j, i j ∉ S → IsZero (Q p (A (i j)))) :
    Adm p (∏ᶜ fun j => A (i j)) := by
  induction S using Finset.induction_on generalizing J with
  | empty =>
    have := hi.countable
    have eq (j : J) : (A (i j)).entropy = (kernel (η p (A (i j)))).entropy := by
      have := kernel.ι_of_zero ((r j (by simp)).eq_of_tgt (η p (A (i j))) 0)
      exact (RAb.entropy_iso (asIso (kernel.ι _))).symm
    apply Adm.of_finite
    change (∏ᶜ fun j => A (i j)).entropy ≠ ⊤
    let e : (∏ᶜ fun j => A (i j)) ≅ RAb.pi _ := limit.isoLimitCone ⟨_, RAb.piIsLimit _⟩
    rw [RAb.entropy_iso e, RAb.entropy_pi]
    simp_rw [eq]
    exact ne_top_of_le_ne_top h.summable
      (ENNReal.tsum_comp_le_tsum_of_injective hi (fun j => (kernel (η p (A j))).entropy))
  | @insert n S _ ih =>
    by_cases hn : ∃ j, i j = n
    · have : Unique {j // i j = n} := by
        refine ⟨⟨⟨hn.choose, hn.choose_spec⟩⟩, fun j => ?_⟩
        exact Subtype.ext (hi (j.2.trans hn.choose_spec.symm))
      let X (j : J) := A (i j)
      have a : Adm p (∏ᶜ fun j : {j // i j = n} => X j) :=
        (h.braced _).adm.iso (productUniqueIso (fun j : {j // i j = n} => X j)).symm
      have b : Adm p (∏ᶜ fun j : {j // i j ≠ n} => X j) :=
        ih (i ∘ Subtype.val) (hi.comp Subtype.val_injective)
          (fun j hj => r j (by simp only [Function.comp_apply] at hj; simp [hj, j.2]))
      exact (a.biprod b).iso (biprod.isoProd _ _ ≪≫
        (prodIsProd _ _).conePointUniqueUpToIso (Pi.binaryFanOfPropIsLimit X (fun j => i j = n)))
    · exact ih i hi fun j hj => r j (by simp [hj]; exact fun e => hn ⟨j, e⟩)

lemma Grade.sums (h : Grade p A) : Sums p A := by
  have r := Filter.mem_cofinite.mp h.tail
  intro i
  exact ready h r.toFinset (Subtype.val : Idx i → ℤ) Subtype.val_injective
    (fun j hj => by simpa using hj)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
