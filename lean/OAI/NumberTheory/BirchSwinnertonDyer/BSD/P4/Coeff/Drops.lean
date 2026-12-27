module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.DropsRigid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Flood

/-!
# Positive samples: valuations and variation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
open Common
open Function
open ZWeight Hodge
open Module hiding Finite

variable {V : Coeff} {d : Nat.Primes → ℚ} {S : Finset Nat.Primes} {p q : Nat.Primes}

local notation "Γ" => GalAbs ℚ
local notation "K" => ℚ_[p]
local notation "E" => DR (base p) (MatRep.V (V.localRep p))

variable {ι κ : Type}
variable {z : ι → GalAbs ℚ → V.ι → ℚ_[p]}
  {v : κ → DR (base p) (V.localRep p).V}

lemma Clean.rigid (g : V.Clean) (p) : V.Rigid p := by
  exact g.rigid_impl p

lemma Clean.bijective_dropExp (g : V.Clean) (p) : Bijective (V.dropExp p) := by
  exact g.bijective_impl p

lemma Clean.based_dropExp (g : V.Clean) (v : Basis κ K E) [Finite κ] :
    Based p (V.localRep p).zInc.H1 (fun i => V.dropExp p (v i)) := by
  exact g.based_impl p v

lemma Clean.drop_v [Fintype κ] [DecidableEq κ] (g : V.Clean) (u v : Basis κ K E) :
    V.drop d S p z v = V.drop d S p z u + (u.det v).valuation := by
  let D := u.toMatrix v
  have hm (j) : V.dropExp p (v j) = ∑ i, D i j • V.dropExp p (u i) := by
    simp_rw [D, Basis.toMatrix_apply, ← map_smul, ← map_sum, u.sum_repr]
  have hc := (g.based_dropExp u).change_matrix D hm (u.isUnit_det v).ne_zero
  rw [drop, drop, feeP, feeP, hc.2, Basis.det_apply]
  abel

section
variable (g : V.Clean) (h : V.Falls d S) (hf : V.Full p) (card : Nat.card ι = Nat.card V.ι)
  (hz : ∀ i, z i ∈ V.sDrops p) (hi : LinearIndependent ℚ_[p] z)
include g h hf card hz hi

lemma Clean.drop_z [Fintype ι] [DecidableEq ι] {w : ι → Γ → V.ι → K}
    (D : Matrix ι ι K) (hw : ∀ j, w j = ∑ i, D i j • z i) (hne : D.det ≠ 0) :
    V.drop d S p w v = V.drop d S p z v - D.det.valuation := by
  have b := (g.rigid p).based (Finset.mem_insert_self ..) (h.small p) hf card hz hi
  rw [drop, drop, Mag_change _ b D hw hne]
  abel

lemma Clean.drop_scale [Fintype ι] (r : ι → K) (hr : ∀ i, r i ≠ 0) :
    V.drop d S p (fun i => r i • z i) v = V.drop d S p z v - (∏ i, r i).valuation := by
  have b := (g.rigid p).based (Finset.mem_insert_self ..) (h.small p) hf card hz hi
  rw [drop, drop, Mag_scale _ b r hr]
  abel

lemma Clean.drop_nsmul [Fintype ι] (r : ι → ℕ) (hr : ∀ i, r i ≠ 0) :
    V.drop d S p (fun i => r i • z i) v = V.drop d S p z v - padicValNat p (∏ i, r i) := by
  simpa only [Nat.cast_smul_eq_nsmul, ← Nat.cast_prod, Padic.valuation_natCast] using
    g.drop_scale h hf card hz hi (v:=v) (fun i => r i) (fun i => by exact_mod_cast hr i)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
