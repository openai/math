module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop

/-!
# Periodic chamber fields

Simple packages used throughout the analysis on expansion chambers. `Cyclic` is the
gauge imposing an isotropic cube bound, spatial periodicity and time periodicity.
`Tube` is the corresponding field space with homogeneous spatial support constraint
(the field vanishes on the shop's subchamber). It makes no canonical-extension
requirement; useful both for solutions supported in the expanding chamber and as
test fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Micro

variable {E : Type} [NormedAddCommGroup E]

namespace Ground

def Cyclic (P : ℝ) (k : ℕ) : Gauge (Ground E) :=
  (Iso k univ).pullOn (fun u => u.Per univ ∧ Function.Periodic u P) id

variable {P : ℝ} {k j : ℕ} {u : Ground E}

theorem cyclic_valid [NormedSpace ℝ E] : (Cyclic (E := E) P k).Valid :=
  Iso_valid.pullOn
    ⟨fun _ _ => TPer.zero, fun _ => rfl⟩
    (fun _ _ h g => ⟨fun t ht => (h.1 t ht).add (g.1 t ht), h.2.add g.2⟩)
    (fun a _ h => ⟨fun t ht x n => congrArg (a • ·) (h.1 t ht x n),
      fun t => congrArg (a • ·) (h.2 t)⟩)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl)

theorem cyclic_mem :
    (Cyclic P k).mem u ↔ u.Per univ ∧ Function.Periodic u P ∧ (Iso k univ).mem u :=
  ⟨fun ⟨_, h, g⟩ => ⟨h.1, h.2, _, g⟩,
   fun ⟨a, b, _, c⟩ => ⟨_, ⟨a, b⟩, c⟩⟩

theorem cyclic_of_le {r : ℝ} (h : Cyclic P k u r) (hj : j ≤ k) : Cyclic P j u r :=
  ⟨h.1, Iso_of_le h.2 hj⟩

end Ground

open Ground
namespace Ha.Shop

structure Tube (c : Shop) (P : ℝ) (k : ℕ) (u : Ground E) : Prop where
  per : u.Per univ
  safe : ∀ t, c.Safe t (u t)
  periodic : Function.Periodic u P
  iso : (Iso k univ).mem u

/-- Tube gauge. -/
def tube (c : Shop) (P : ℝ) (k : ℕ) : Gauge (Ground E) :=
  (Cyclic P k).pullOn (fun u => ∀ t, c.Safe t (u t)) id

variable {c : Shop} {P : ℝ} {k j : ℕ} {u v : Ground E}

theorem Tube.cyclic (h : c.Tube P k u) : (Cyclic P k).mem u :=
  cyclic_mem.mpr ⟨h.per, h.periodic, h.iso⟩

theorem tube_valid [NormedSpace ℝ E] : (tube (E := E) c P k).Valid :=
  cyclic_valid.pullOn (fun _ => safe_zero)
    (fun _ _ h g t => (h t).add (g t))
    (fun a _ h t => (h t).smul a)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl)

theorem tube_mem : (c.tube P k).mem u ↔ c.Tube P k u :=
  ⟨fun ⟨_, h, g⟩ =>
    let ⟨hp, ht, hi⟩ := cyclic_mem.mp ⟨_, g⟩
    ⟨hp, h, ht, hi⟩,
   fun h =>
    let ⟨_, g⟩ := h.cyclic
    ⟨_, h.safe, g⟩⟩

theorem tube_of_le {r : ℝ} (h : c.tube P k u r) (hj : j ≤ k) : c.tube P j u r :=
  ⟨h.1, cyclic_of_le h.2 hj⟩

namespace Tube

theorem of_le (h : c.Tube P k u) (hj : j ≤ k) : c.Tube P j u :=
  { h with iso := h.iso.imp fun _ hu => Iso_of_le hu hj }

variable [NormedSpace ℝ E]

theorem zero : c.Tube P k (0 : Ground E) :=
  tube_mem.mp tube_valid.zero_mem

theorem add (hu : c.Tube P k u) (hv : c.Tube P k v) : c.Tube P k (u+v) :=
  tube_mem.mp (tube_valid.add_mem (tube_mem.mpr hu) (tube_mem.mpr hv))

theorem sub (hu : c.Tube P k u) (hv : c.Tube P k v) : c.Tube P k (u-v) :=
  tube_mem.mp (tube_valid.sub_mem (tube_mem.mpr hu) (tube_mem.mpr hv))

theorem smul (a : ℝ) (hu : c.Tube P k u) : c.Tube P k (a • u) :=
  tube_mem.mp (tube_valid.smul_mem a (tube_mem.mpr hu))

end Tube
end Ha.Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
