module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.TrackAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Snapshot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Test

/-!
# Words acting on primary towers

Matching the snapshots says exactly that the adic operator restricts
to the coil on the unit lattice.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Coil

open BSD P3 Probe Probe.RAb Vol Support SharedCat Viewport Track
open _root_.CategoryTheory CategoryTheory Limits Opposite

attribute [-simp] End.one_def End.mul_def
attribute [local instance] Abelian.hasFiniteBiproducts

variable (R : Realization) (p : Nat.Primes)

/-- Change between two models of reduction. -/
def modeIso : towerOf p R.W ≅ stock R p :=
  NatIso.ofComponents (fun n => mode R (p.val ^ n.unop)) (fun f =>
    restrict_mode R (pow_dvd_pow _ (leOfHom f.unop)))
def asTower : Coil R p ≃ (stock R p ⟶ stock R p) where
  toFun := cartridge
  invFun t := {
    entry := fun j => End.of (t.app (op j))
    red := fun {i j} h => by
      change End.asHom _ = _
      rw [← cancel_epi (R.trans (pow_dvd_pow p.val h)), R.trans_red']
      exact (t.naturality (homOfLE h).op).symm }
  left_inv _ := rfl
  right_inv _ := rfl

def perch : Coil R p ≃ (towerOf p R.W ⟶ towerOf p R.W) :=
  (asTower _ _).trans (Iso.homCongr (modeIso _ _).symm (modeIso _ _).symm)

/-- A coil is an operator on the completed lattice. -/
def perched : Coil R p ≃ (R.W.unit p ⟶ R.W.unit p) :=
  (perch _ _).trans (Equiv.ofBijective _ (atLimit_bijective _ _ _))

variable {R p}

@[reassoc]
lemma perch_mode (κ : Coil R p) (j : ℕ) :
    level p j (perch R p κ) ≫ (mode R _).hom = (mode R _).hom ≫ (κ.entry j).asHom := by
  change ((mode R _).hom ≫ (κ.entry j).asHom ≫ (mode R _).inv) ≫ _ = _
  simp
/-- Exact meaning of acting by a coil. -/
theorem acts_iff (κ : Coil R p) (f : Word R) : κ.Acts f ↔
    R.W.unitι p ≫ f.asHom.adic p = perched R p κ ≫ R.W.unitι p := by
  change _ ↔ Chart p f.asHom (perch R p κ)
  rw [chart_iff_redGraph p (fun _ => R.W)]
  refine forall_congr' fun j => ?_
  rw [snap_eq, picture, ← graphRel_naturality _ (perch_mode κ j),
      (Subobject.push_injective _).eq_iff, ← Track.photo_eq_graphRel]

theorem exists_acts_iff (p : Nat.Primes) (f : Word R) :
    (∃ κ : Coil R p, κ.Acts f) ↔
      ∃ b, R.W.unitι p ≫ f.asHom.adic p = b ≫ R.W.unitι p := by
  simp_rw [acts_iff]
  rw [← (perched R p).exists_congr_right]

/-- Projection to finite level. -/
def floor (R : Realization) (p : Nat.Primes) (j : ℕ) : R.W.unit p ⟶ R.Wmod (p.val ^ j) :=
  Adic.Hat.π p R.W.disc j ≫ (mode R _).hom

instance (j : ℕ) : Epi (floor R p j) := by unfold floor; infer_instance

@[reassoc]
lemma perched_floor (κ : Coil R p) (j : ℕ) :
    perched R p κ ≫ floor R p j = floor R p j ≫ (κ.entry j).asHom := by
  change atLimit p (perch R p κ) ≫ _ = _
  rw [floor, atLimit_π_assoc, perch_mode, Category.assoc]
variable {κ μ : Coil R p} {f g : Word R}

theorem Acts.comm (hf : κ.Acts f) (hg : μ.Acts g) (h : Commute f g) (j : ℕ) :
    Commute (κ.entry j) (μ.entry j) := by
  rw [acts_iff] at hf hg
  have s : perched R p μ ≫ perched R p κ = perched R p κ ≫ perched R p μ := by
    rw [← cancel_mono (R.W.unitι p), Category.assoc, Category.assoc,
      ← hf, ← hg, ← Category.assoc, ← Category.assoc, ← hf, ← hg,
      Category.assoc, Category.assoc, ← Lat.comp_adic, ← Lat.comp_adic,
      show g.asHom ≫ f.asHom = f.asHom ≫ g.asHom from h]
  change (μ.entry j).asHom ≫ _ = (κ.entry j).asHom ≫ _
  rw [← cancel_epi (floor R p j), ← perched_floor_assoc, ← perched_floor_assoc,
    ← perched_floor, ← perched_floor, ← Category.assoc, s, Category.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Coil
