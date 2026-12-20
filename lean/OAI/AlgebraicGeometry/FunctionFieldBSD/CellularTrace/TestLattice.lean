module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.ShLattice
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Monodromy
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell
import OAI.NumberTheory.Transcendence.Deep.Et.OneTorsion

/-!
# Two lattices from coefficient spans

Ordinary H⁰ of a boundary, and regular test sheaves.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Function OAI.NumberTheory.Transcendence Deep
open ATower

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Scaling in ZMod, as in `Et.torsionFree_one`. -/
private lemma scale (n m : ℕ) (x : ZMod (ℓ^(n+m))) :
    inc ℓ n m ((ATower.base ℓ).map (Nat.le_add_right n m) x) = ℓ^m • x := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  rw [base_map_intCast, inc_intCast]
  simp [nsmul_eq_mul]

lemma lattice_zero (X : AlgebraicGeometry.Scheme.{0})
    (vanish : ∀ n, Subsingleton (Et.cohom (ZMod (ℓ^n)) X (-1)))
    [∀ n, Finite (Et.tower X ℓ 0 n)] :
    (Et.tower X ℓ 0).IsLattice := by
  refine IsLattice.of_ses fun n m => ?_
  have s := Et.shortExact_post X (inc_injective ℓ n m) (inc_exact ℓ n m) (base_surjective _ _)
  refine ⟨_, ?_, s.exact_mid 0, Et.post_surjective_zero X (base_surjective _ _), ?_⟩
  · change Injective ((Et.post X (inc ℓ n m)).H 0)
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (s.exact_left (show (-1:ℤ)+1=0 from rfl) x).mp hx
    have : y = 0 := (vanish m).allEq _ _
    rw [this, map_zero]
  · intro x
    have e : (inc ℓ n m).comp ((ATower.base ℓ).map (Nat.le_add_right n m)) =
        DistribSMul.toAddMonoidHom _ ((ℓ^m : ℕ) : ℤ) := by
      refine AddMonoidHom.ext fun z => ?_
      rw [AddMonoidHom.comp_apply, scale, ← Nat.cast_smul_eq_nsmul ℤ]
      rfl
    rw [Et.tower_map]
    change (Et.post X _).H 0 ((Et.post X _).H 0 _) = _
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Et.post_comp, e,
      Et.post_smul, Cx.smulMap_H_apply]
    exact Nat.cast_smul_eq_nsmul ℤ _ _

namespace Monodromy

variable {S : Site} {G : Type} [Group G] [Fintype G]
variable (m : Monodromy S G)

open FRep

def regPost {n k : ℕ} [NeZero n] [NeZero k] (f : ZMod n →+ ZMod k) :
    (m.obj (reg G n)).Hom (m.obj (reg G k)) :=
  m.map (.mk (AddMonoidHom.pi fun i => f.comp (Pi.evalAddMonoidHom _ i)) (fun _ _ => rfl))

abbrev regular (ℓ : ℕ) [Fact ℓ.Prime] : ShLattice S ℓ where
  F n := m.obj (reg G (ℓ^n))
  lisse _ := ⟨m.lisse _, fun _ => reg_zfree.kill⟩
  map le := m.regPost ((ATower.base ℓ).map le)
  id := AbSh.Hom.ext (funext fun _ => AddMonoidHom.ext fun _ => funext fun _ => (ATower.base ℓ).map_self _)
  comp a b := AbSh.Hom.ext (funext fun _ => AddMonoidHom.ext fun _ =>
    funext fun _ => (ATower.base ℓ).map_map a b _)
  ses n k := by
    refine ⟨m.regPost (inc ℓ n k), ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩, ?_⟩
    · exact Injective.piMap fun _ : G => inc_injective ℓ n k
    · intro x
      constructor
      · intro hx
        choose a ha using fun g => (inc_exact ℓ n k (x g)).mp (congrFun hx g)
        exact ⟨a, funext ha⟩
      · rintro ⟨y, rfl⟩
        exact funext fun g => (inc_exact ℓ n k _).mpr ⟨y g, rfl⟩
    · exact Surjective.piMap fun _ : G => base_surjective _ (Nat.le_add_left ..)
    · exact AbSh.Hom.ext (funext fun _ => AddMonoidHom.ext fun _ => funext fun _ => scale n k _)

end Monodromy
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
