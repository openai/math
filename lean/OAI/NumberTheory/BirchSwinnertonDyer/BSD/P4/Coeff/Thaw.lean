module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Flood

/-!
# The cocycle index API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common _root_.CategoryTheory CategoryTheory Function

open CategoryTheory Filter ZWeight Hodge
open Module hiding Finite

namespace Coeff

variable {V : Coeff} {p q : Nat.Primes} {S : Finset Nat.Primes}
variable {ι κ : Type}
  {z : ι → GalAbs ℚ → V.ι → ℚ_[p]} {t : κ → V.tangent p}

local notation "K" => ℚ_[p]
local notation "d" => Module.finrank ℚ_[p] (V.tangent p)

lemma skeletal_of_local (q : Nat.Primes)
    (h : Subsingleton ((V.atPrime q p).V.tateDual p).invariants) :
    V.Skeletal p := by
  exact skeletal_at q h

namespace Flow

variable (f : V.Flow)
include f

lemma finite_raft (hne : q ≠ p) : Finite (V.raft p q) := by
  exact (fun _ : V.Flow => V.finite_raft_of_ne hne) f

lemma based_raft [Finite κ] (t : Basis κ K (V.tangent p)) :
    Based p (V.raftInc p p) (V.bub p ∘ t) := by
  exact (fun _ : Finite κ => based_page (f.fixed p) t) inferInstance

lemma finite_pool (h : V.Small S p) : Module.Finite K (V.pool p) := by
  exact f.fg_pool h

lemma le_pool (h : V.Small S p) :
    d ≤ Module.finrank K (V.pool p) := by
  exact f.le_impl h

lemma trim_spec (h : V.Small S p) (hf : V.Frost p) :
    ∃ b c : ℕ, V.trim p = (b : ℤ) - c ∧
      ∀ᶠ k : ℕ in atTop,
        Nat.card (V.trip p k) = p.val ^ (k * d + b) ∧
        Nat.card (V.knot p k) = p.val ^ c := by
  exact f.trim_spec_impl h hf

lemma thaw_insert (h : V.Small (insert p S) p) (hq : q ∉ S) :
    V.thawIx (insert q S) p z t = V.thawIx S p z t +
      (if q = p then V.crys p else V.seep p q).valuation := by
  exact f.thaw_insert_impl h hq

lemma thaw_t [Fintype κ] [DecidableEq κ] (t u : Basis κ K (V.tangent p)) :
    V.thawIx S p z u = V.thawIx S p z t + (t.det u).valuation := by
  let D := t.toMatrix u
  have he (j) : (V.bub p ∘ u) j = ∑ i, D i j • (V.bub p ∘ t) i := by
    simp_rw [D, Basis.toMatrix_apply, comp_apply, ← map_smul, ← map_sum, t.sum_repr]
  rw [thawIx, thawIx, ((f.based_raft t).change_matrix D he (t.isUnit_det u).ne_zero).2,
    Basis.det_apply]
  abel

variable {Ω : Finset Nat.Primes}
  (h : V.Small Ω p) (hf : V.Frost p)
  (card : Nat.card ι = Module.finrank ℚ_[p] (V.tangent p))
  (hz : ∀ i, z i ∈ V.pool p) (hi : LinearIndependent ℚ_[p] z)
include h hf card hz hi

lemma based_boat [Finite ι] : Based p (V.boatInc p) z := by
  exact (f.based_boat_iff h card).mpr ⟨hf, hz, hi⟩

lemma thaw_z [Fintype ι] [DecidableEq ι] {w : ι → GalAbs ℚ → V.ι → K}
    (D : Matrix ι ι K) (hw : ∀ j, w j = ∑ i, D i j • z i) (hne : D.det ≠ 0) :
    V.thawIx S p w t = V.thawIx S p z t - D.det.valuation := by
  rw [thawIx, thawIx, ((f.based_boat h hf card hz hi).change_matrix D hw hne).2]
  abel

lemma thaw_scale [Fintype ι] (r : ι → K) (hr : ∀ i, r i ≠ 0) :
    V.thawIx S p (fun i => r i • z i) t = V.thawIx S p z t - (∏ i, r i).valuation := by
  rw [thawIx, thawIx, ((f.based_boat h hf card hz hi).scale r hr).2]
  abel

end Flow

namespace Clean

variable (g : V.Clean)
include g

lemma flow : V.Flow := by
  exact g.flow_impl

lemma sheet_eq (p q : Nat.Primes) : V.sheet p q = ⊤ := by
  exact g.sheet_top q

lemma pool_eq (p : Nat.Primes) : V.pool p = V.sDrops p := by
  exact g.pool_all

lemma frost_iff (p : Nat.Primes) : V.Frost p ↔ V.Full p := by
  exact g.frost_full

lemma thaw_eq [Finite ι] [Finite κ] {δ : Nat.Primes → ℚ} (h : V.Small (insert p S) p)
    (hf : V.Frost p) (card : Nat.card ι = Nat.card V.ι)
    (hz : ∀ i, z i ∈ V.sDrops p) (hi : LinearIndependent K z)
    (v : Basis κ K (DR (base p) (V.localRep p).V))
    (he : p ∉ S → V.crys p = δ p) :
    V.thawIx S p z (Tangent.mk _ _ ∘ v) = V.drop δ S p z v := by
  exact g.thaw_impl h hf card hz hi v he

end Clean
end Coeff
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
