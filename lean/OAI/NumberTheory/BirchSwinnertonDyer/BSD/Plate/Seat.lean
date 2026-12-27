module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields

/-!
# Stabilizer of a point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Filter
open scoped Topology

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Subgroup fixing the point. -/
def fixer (b : R →+* Qbar) : Subgroup (GalAbs ℚ) where
  carrier := {g | g.toAlgHom.toRingHom.comp b = b}
  mul_mem' {g h} hg hh := by
    change (g*h).toAlgHom.toRingHom.comp b = b
    change g.toAlgHom.toRingHom.comp (h.toAlgHom.toRingHom.comp b) = b
    exact (congrArg _ hh).trans hg
  one_mem' := rfl
  inv_mem' {g} hg := by
    change g⁻¹.toAlgHom.toRingHom.comp b = b
    ext x
    change g.symm (b x) = b x
    apply g.injective
    rw [g.apply_symm_apply]
    exact (DFunLike.congr_fun hg x).symm

theorem mem_fixer (b : R →+* Qbar) (g) :
    g ∈ fixer b ↔ g.toAlgHom.toRingHom.comp b = b := Iff.rfl

theorem fixer_le (a : R →+* S) (b : S →+* Qbar) :
    fixer b ≤ fixer (b.comp a) := by
  intro g hg
  exact congrArg (RingHom.comp · a) ((mem_fixer ..).mp hg)

@[simp] theorem fixer_rat (b : ℚ →+* Qbar) : fixer b = ⊤ := by
  exact top_unique fun _ _ => (mem_fixer ..).mpr (Subsingleton.elim ..)

@[simp] theorem fixer_id : fixer (.id Qbar) = ⊥ := by
  apply bot_unique
  intro g hg
  change g = 1
  ext x
  exact DFunLike.congr_fun ((mem_fixer ..).mp hg) x

/-- Used to specify where Galois equivariance is required:
both locally and on the entire stabilizer. -/
def seat (b : R →+* Qbar) : Filter (GalAbs ℚ) := 𝓝 1 ⊔ 𝓟 (fixer b)

theorem nhds_le_seat (b : R →+* Qbar) : 𝓝 1 ≤ seat b := le_sup_left

theorem fixer_le_seat (b : R →+* Qbar) : 𝓟 (fixer b) ≤ seat b := le_sup_right

theorem eventually_seat {b : R →+* Qbar} {p : GalAbs ℚ → Prop} :
    (∀ᶠ g in seat b, p g) ↔ (∀ᶠ g in 𝓝 1, p g) ∧ ∀ g ∈ fixer b, p g := by
  rw [seat,eventually_sup,eventually_principal]
  rfl

theorem seat_le (a : R →+* S) (b : S →+* Qbar) :
    seat b ≤ seat (b.comp a) :=
  sup_le_sup_left (principal_mono.mpr (fixer_le a b)) _

@[simp] theorem seat_rat (b : ℚ →+* Qbar) : seat b = ⊤ := by simp [seat]

@[simp] theorem seat_id : seat (.id Qbar) = 𝓝 1 := by
  simp [seat]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
