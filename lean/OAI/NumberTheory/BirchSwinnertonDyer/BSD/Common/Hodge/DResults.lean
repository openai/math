module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPotential

/-!
# Some core results on period modules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open CategoryTheory Module
open scoped BSD.ModuleTop Topology

variable {p : Nat.Primes} {k : Kind} {K : Base p}
  {V W : CRep ℚ_[p] (GalAbs K)} {lo hi lo' hi' : ℤ} {ι : Type*} [Fintype ι]

/-! ## Invariants and dimensions -/

lemma BDR.invariant (x : BDR p) (h : ∀ g : Gp p, g • x = x) :
    ∃ a : ℚ_[p], algebraMap _ _ a = x := by
  exact BDR.fixed (base p) h

lemma BDR.invariant_eventually (x : BDR p) (h : ∀ᶠ g : Gp p in 𝓝 1, g • x = x) :
    ∃ a : PadicAlgCl p, algebraMap _ _ a = x := by
  exact BDR.of_eventually_fixed x h

instance D.finite [Module.Finite ℚ_[p] V] : Module.Finite (k.coeff K) (D k K V) := by
  exact D.moduleFinite

-- More instances because (k.coeff K).carrier may reduce.
instance DR.finite [Module.Finite ℚ_[p] V] : Module.Finite K (DR K V) :=
  D.finite (k := .dr) (K := K) (V := V)

instance Cris.finite [Module.Finite ℚ_[p] V] : Module.Finite K.unr (Cris K V) :=
  D.finite (k := .cris) (K := K) (V := V)

instance ST.finite [Module.Finite ℚ_[p] V] : Module.Finite K.unr (ST K V) :=
  D.finite (k := .st) (K := K) (V := V)

instance D.finite_padic [Module.Finite ℚ_[p] V] : Module.Finite ℚ_[p] (D k K V) :=
  Module.Finite.trans (k.coeff K) _

lemma IsAdm.finrank_eq (h : IsAdm k K V) :
    finrank (k.coeff K) (D k K V) = finrank ℚ_[p] V := by
  exact h.finrank_D

lemma IsPotST.isDR (h : IsPotST K V) : IsDR K V := by
  exact h.dr

/-! ## Filtration -/

lemma DR.exists_adapted [Module.Finite ℚ_[p] V]
    (h : finrank K (DR K V) = Fintype.card ι) :
    ∃ (b : Basis ι K (DR K V)) (w : ι → ℤ), Adapted b w := by
  exact DR.adapted_exists h

namespace DR.Adapted

variable {b : Basis ι K (DR K V)} {w : ι → ℤ}

lemma totalWeight_eq (h : DR.Adapted b w) : totalWeight K V = ∑ i, w i := by
  exact h.totalWeight_sum

lemma sum_mem_fil_iff [Module.Finite ℚ_[p] V] (h : DR.Adapted b w) (a : ℤ) (c : ι → BDR p) :
    ∑ i, c i • (b i).val ∈ Periods.fil p V a ↔ ∀ i, c i ∈ BDR.fil p (a + w i) := by
  exact h.mem_fil_sum a c

end DR.Adapted

/-! ## Operations -/

lemma Weights.iso (h : Weights K V lo hi) (e : V ≅ W) : Weights K W lo hi := by
  exact h.of_iso e

lemma totalWeight_iso (e : V ≅ W) : totalWeight K V = totalWeight K W := by
  exact totalWeight_of_iso e

lemma IsAdm.prod (h : IsAdm k K V) (h' : IsAdm k K W) : IsAdm k K (V.prod W) := by
  exact h.prod_adm h'

lemma IsPotST.prod (h : IsPotST K V) (h' : IsPotST K W) : IsPotST K (V.prod W) := by
  exact h.prod_pot h'

section
variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
  [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]

lemma IsAdm.tensor (h : IsAdm k K V) (h' : IsAdm k K W) :
    IsAdm k K (V.tensor W) := by
  exact h.tensor_adm h'

lemma IsAdm.dual (h : IsAdm k K V) : IsAdm k K V.dual := by
  exact h.dual_adm

lemma IsPotST.tensor (h : IsPotST K V) (h' : IsPotST K W) :
    IsPotST K (V.tensor W) := by
  exact h.tensor_pot h'

lemma IsPotST.dual (h : IsPotST K V) : IsPotST K V.dual := by
  exact h.dual_pot
-- keep API stable
lemma Weights.prod {V W : CRep ℚ_[p] (GalAbs K)} {lo hi : ℤ}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]
    (h : Weights K V lo hi) (h' : Weights K W lo hi) :
    Weights K (V.prod W) lo hi := by
  exact h.prod_weights h'

lemma Weights.tensor (h : Weights K V lo hi) (h' : Weights K W lo' hi')
    (hV : IsDR K V) (hW : IsDR K W) :
    Weights K (V.tensor W) (lo + lo') (hi + hi') := by
  exact h.tensor_weights h' hV hW

lemma Weights.dual (h : Weights K V lo hi) (hV : IsDR K V) :
    Weights K V.dual (-hi) (-lo) := by
  exact h.dual_weights hV

end

/-! ## Examples -/

section
variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

lemma artin_isPotST_weights (h : (Set.range V.ρ).Finite) :
    IsPotST K V ∧ Weights K V 0 0 := by
  exact ⟨(of_artin h).1, (of_artin h).2.1⟩

lemma artin_isCris (h : (Set.range V.ρ).Finite) (hu : ∀ g ∈ localInertia K, V.ρ g = 1) :
    IsCris K V := by
  exact (of_artin h).2.2 (fun g hg => hu g hg)
-- keep API stable
omit [IsModuleTopology ℚ_[p] V] in
lemma tate_isCris_weights [IsModuleTopology ℚ_[p] V]
    (h : ∀ g, V.ρ g = algebraMap _ ℚ_[p] (cyc K p g).val • 1) :
    IsCris K V ∧ Weights K V 1 1 := by
  exact of_cyclotomic_action h

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
