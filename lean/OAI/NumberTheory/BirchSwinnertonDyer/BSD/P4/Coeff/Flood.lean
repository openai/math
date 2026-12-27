module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sloop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Knot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge

/-!
# Clean coefficients: index and magnitude

Here the local condition in degree one is maximal: apply
the contraction calculation with empty second block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
open Common
open Function

open Hodge
open scoped BSD.ModuleTop
open Module hiding Finite

variable {V : Coeff} (p : Nat.Primes)

local notation "K" => ℚ_[p]
local notation "M" => V.localRep p
local notation "W" => MatRep.V (V.localRep p)

namespace Clean
variable (g : V.Clean)
include g

lemma weight_bounds : ∃ hi,
    IsDR (base p) W ∧ Weights (base p) W 1 hi := by
  obtain ⟨hi, h⟩ := g.positive p
  rw [MatRep.drWeights_iff, MatRep.isDR_iff] at h
  exact ⟨hi, h.1.isDR, h.2⟩

lemma rigid_impl : V.Rigid p :=
  rigid_iff.mpr ⟨g.h0 p, g.dual p⟩

lemma bijective_impl : Bijective (V.dropExp p) := by
  obtain ⟨_, hd, hw⟩ := g.weight_bounds p
  have : Subsingleton ((W).tateDual p).invariants := g.dual p p
  exact (bkExp_bijective_pos hd (g.fixed p) Submodule.eq_bot_of_subsingleton hw
    (by decide)).comp (hw.mk_bijective (by decide))

lemma based_impl {κ : Type} [Finite κ] (v : Basis κ K (DR (base p) W)) :
    ZWeight.Based p (M).zInc.H1 (fun i => V.dropExp p (v i)) := by
  let := V.fg_latticeH1 p p
  exact ZWeight.based (M).zLattice.invertsP_H1
    (v.map (LinearEquiv.ofBijective _ (g.bijective_impl p)))

open Strict Ordinary ZWeight

variable {p}

local notation "R" => ℤ_[p]

lemma exp_onto : Surjective (V.bub p) :=
  fun y => by obtain ⟨x, rfl⟩ := (g.bijective_impl p).2 y; exact ⟨_, rfl⟩

lemma flow_impl : V.Flow where
  fixed := g.fixed
  h0 q := (g.rigid_impl q).h0
  skeletal q := skeletal_at q ((rigid_iff.mp (g.rigid_impl q)).2 q)

lemma sheet_top (q) : V.sheet p q = ⊤ := by
  by_cases h : q = p
  · subst q; rw [sheet_self, LinearMap.range_eq_top.mpr g.exp_onto]
  · have := (g.rigid_impl p).away h
    exact Subsingleton.elim ..

lemma pool_all : V.pool p = V.sDrops p := by
  refine le_antisymm inf_le_left (fun z hz => ⟨hz, (V.mem_dwells p z).mpr (fun q => ?_)⟩)
  let w : (V.matRep p).V.Z1 := ⟨z, hz.1⟩
  apply (V.mem_sponge p q ((V.matRep p).V.restZ1 (ratPlace q).loc w)).mpr
  rw [g.sheet_top]
  trivial

lemma rank : finrank K (V.tangent p) = Nat.card V.ι := by
  rw [(LinearEquiv.ofBijective _ ⟨(g.fixed p).bkExp_injective, g.exp_onto⟩).finrank_eq]
  exact ((g.rigid_impl p).local_rank p).trans (_root_.ite_eq_left rfl)

lemma frost_full : V.Frost p ↔ V.Full p := by
  rw [Frost, Full, g.pool_all, g.rank]

variable {S : Finset Nat.Primes}
variable {ι κ : Type} [Finite ι] [Finite κ]
variable {z : ι → GalAbs ℚ → V.ι → ℚ_[p]}


omit g in
private lemma empty {M₀ E : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup E] [Module K E] {v : M₀ →ₛₗ[algebraMap R K] E}
    {u : ι → E} (b : Based p v u) (w : Empty → E) :
    Based p v (Sum.elim u w) ∧ weight p v (Sum.elim u w) = weight p v u := by
  let e : (ι ⊕ Empty) ≃ ι := Equiv.sumEmpty ι _
  have : Sum.elim u w = u ∘ e := funext (by rintro (i|i); rfl; exact i.elim)
  rw [this]
  exact ⟨b.reindex e, b.weight_reindex e⟩

lemma tan_bij : Bijective (Tangent.mk (base p) W) := by
  exact Function.Bijective.of_comp_iff' ⟨(g.fixed p).bkExp_injective, g.exp_onto⟩ _ |>.mp
    (g.bijective_impl p)
lemma thaw_impl {δ : Nat.Primes → ℚ} (small : V.Small (insert p S) p)
    (hf : V.Frost p) (card : Nat.card ι = Nat.card V.ι)
    (hz : ∀ i, z i ∈ V.sDrops p) (hi : LinearIndependent K z)
    (v : Basis κ K (DR (base p) W))
    (he : p ∉ S → V.crys p = δ p) :
    V.thawIx S p z (Tangent.mk _ _ ∘ v) = V.drop δ S p z v := by
  have h := Finset.mem_insert_self p S
  have b := (g.rigid_impl p).based_impl h small (g.frost_full.mp hf) card hz hi
  have e : (if p ∈ S then 0 else (V.crys p).valuation) =
      (if p ∈ S then 0 else padicValRat p (δ p)) := by
    split_ifs with hx
    · rfl
    · rw [he hx, Padic.valuation_ratCast]
  have a : Based p (V.boatInc p) z :=
    (g.flow_impl.based_boat_iff small (card.trans g.rank.symm)).mpr
      ⟨hf, by rw [g.pool_all]; exact hz, hi⟩
  let t : Basis κ K (V.tangent p) := v.map (LinearEquiv.ofBijective _ g.tan_bij)
  have d : Based p (M).zInc.H1 (V.bub p ∘ t) := g.based_impl p v
  let w : Empty → GalAbs ℚ → V.ι → K := Empty.elim
  obtain ⟨d', wd⟩ := empty d (V.ell p ∘ w)
  have k := (g.rigid_impl p).contraction small g.flow_impl hf a t (fun i => i.elim) d'
  rw [V.Mag_eq_weight _ _ _ small, (empty b w).2, ← V.Mag_eq_weight _ _ _ small, toll, wd, e] at k
  change _ + V.thawIx S p z (Tangent.mk _ _ ∘ v) = V.feeP p v + _ - _ at k
  rw [drop]
  linarith

end Clean

namespace Flow
open ZWeight
variable {p} {S : Finset Nat.Primes}
variable (f : V.Flow)
include f

lemma le_impl (h : V.Small S p) : finrank K (V.tangent p) ≤ finrank K (V.pool p) := by
  rw [f.gap (Finset.mem_insert_self p S) (h.mono (Finset.subset_insert ..))]
  exact Nat.le_add_right ..

open Filter

lemma trim_spec_impl (h : V.Small S p) (hf : V.Frost p) :
    ∃ b c : ℕ, V.trim p = (b : ℤ) - c ∧
      ∀ᶠ k : ℕ in atTop,
        Nat.card (V.trip p k) = p.val ^ (k * finrank K (V.tangent p) + b) ∧
        Nat.card (V.knot p k) = p.val ^ c := by
  have hp := Finset.mem_insert_self p S
  have h' := h.mono (Finset.subset_insert p S)
  exact ⟨_, _, f.trim_eq hp h' hf, (f.eventual_trip hp h' hf).and (f.eventual_knot hp h')⟩

end Flow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
