module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.ClosedSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Sub

/-!
# Kernel of a sheaf map to closed-supported coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf.Map

open Topology Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : CMap Y X} {B : Sheaf X} {C : Sheaf Y} {k : ℤ}

variable (p : B.Map f C k) (hf : IsClosedEmbedding f)

def closedKer : B.Sub where
  at_ x := ⨅ y, ⨅ e : x = f y, ((p y).composeRight (B.move e)).ker
  stable' {x w} good hx := by
    let U := interior {y | p y (w (f y)) = 0}
    have cl : IsClosed (f '' Uᶜ) :=
      hf.isClosedMap _ isOpen_interior.isClosed_compl
    have : x ∈ (f '' Uᶜ)ᶜ := by
      rintro ⟨y, hy, rfl⟩
      exact hy (mem_interior_iff_mem_nhds.mpr ((p.good good).eq_zero
        (DG.Sub.mem_iInf.mp (DG.Sub.mem_iInf.mp hx y) rfl)))
    filter_upwards [cl.isOpen_compl.mem_nhds this] with z hz
    refine DG.Sub.mem_iInf.mpr fun y => DG.Sub.mem_iInf.mpr fun e => ?_
    subst z
    have hy : y ∈ U := of_not_not (fun h => hz ⟨y, h, rfl⟩)
    have m := interior_subset hy
    exact m

lemma mem_closedKer {x t} :
    t ∈ p.closedKer hf x ↔ ∀ y (e : x = f y), p y (B.move e t) = 0 :=
  DG.Sub.mem_iInf.trans (forall_congr' fun _ => DG.Sub.mem_iInf)

lemma mem_closedKer_miss {x t} (hx : x ∉ Set.range f) :
    t ∈ p.closedKer hf x :=
  (p.mem_closedKer hf).mpr (fun y e => (hx ⟨y, e.symm⟩).elim)

lemma mem_closedKer_at (y t) : t ∈ p.closedKer hf (f y) ↔ p y t = 0 := by
  rw [mem_closedKer]
  refine ⟨fun h => h y rfl, fun h z e => ?_⟩
  obtain rfl := hf.injective e
  exact h


lemma closedKer_closedSES (surj : p.Surjective) :
    ClosedSES (p.closedKer hf).ι p where
  closed := hf
  surj := surj
  inj := (p.closedKer hf).injective_ι
  miss _ hx t := ⟨⟨t, p.mem_closedKer_miss hf hx⟩, rfl⟩
  exact y t := by
    rw [← p.mem_closedKer_at hf]
    exact ⟨fun h => ⟨⟨t,h⟩,rfl⟩, by rintro ⟨s,rfl⟩; exact s.property⟩

variable {R S : Type} [CommRing R] [CommRing S]
  [∀ x, Module R (B.stalk x)] [∀ y, Module S (C.stalk y)]

lemma Semilinear.linear_closedKer {p : B.Map f C k} {σ : R →+* S} (lin : p.Semilinear σ) :
    (p.closedKer hf).Linear R := by
  refine ⟨fun x => ⟨?_⟩⟩
  intro r t ht
  rw [mem_closedKer] at *
  intro y e
  rw [(B.move_linear _ e).map_smul, lin.map_smul, ht, smul_zero]

end Sheaf.Map
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
