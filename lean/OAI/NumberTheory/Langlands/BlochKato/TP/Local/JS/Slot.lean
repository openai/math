module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Speed
import OAI.NumberTheory.Langlands.BlochKato.TP.Cap

/-!
# Speed through a whole slot on sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio Function LinearMap

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {e : ℝ →+o D} {K : Set D} {d : D} {s t : ℝ}
  {p : ℕ} [Fact p.Prime] {l : Lit p F e}

/-- Action on sections. -/
def sing (l : Lit p F e) (seen : F.Seen e K d) :
    Light p →+* Module.End R ((F.slot K d).cycles 0) :=
  (DC.End.cyclesRing _ 0).comp (l.act seen)

def volume (l : Lit p F e) (K : Set D) (d : D) (ht : 0 ≤ t) :=
  sing l (K := insert (e t) K) (d := d) (F.seen_insert e ht)

omit [IsOrderedAddMonoid D] in
lemma sing_natural (l : Lit p F e) (seen : F.Seen e K d)
    {K' d'} (seen' : F.Seen e K' d') (le : d ≤ d') (i : F.To K d K' d')
    (a : Light p) :
    sing l seen' a ∘ₗ i.map.cycles 0 = i.map.cycles 0 ∘ₗ sing l seen a :=
  LinearMap.ext fun _ => Subtype.ext (l.natural _ _ le i _ _).symm

/-- Sector test for inclusion of z in a submodule. -/
lemma via_sector {V : Type} [AddCommGroup V] [Module R V]
    (ρ : Light p →+* Module.End R V) (f : Tone p) {z : V} {W : Submodule R V}
    (test : ∀ (U : Sector p) (r : Ray p), (∀ x ∈ U, f x = f r) → ρ U.ind z ∈ W) :
    z ∈ W := by
  obtain ⟨L,m,h⟩ := (Ray.step_iff _).mp f.step
  rw [← show (1 : Module.End R V) z = z from rfl, ← map_one ρ, ← Slab.sum_ind p L m, map_sum, LinearMap.sum_apply]
  exact W.sum_mem fun i _ => test _ i.sample (fun _ hx => h (Slab.mem_tile.mp hx))

lemma stops (speed : l.Speed) (K : Set D) (d : D) (ht : 0 ≤ t)
    (U : Sector p) {b : TiltO p} (hb : b ≠ 0) (slow : ∀ x ∈ U, t ≤ x.h * tv b) :
    volume l K d ht (U.ind * Light.teich b) = 0 := by
  change DC.End.cyclesRing _ _ (l.sat K d ht _) = _
  rw [speed.sat_send K d U b hb ht slow, map_zero]

lemma tone_stops (speed : l.Speed) (K : Set D) (d : D) (ht : 0 ≤ t)
    (f : Tone p) (nz : ∀ x, f x ≠ 0) (slow : ∀ x, t ≤ x.h * tv (f x)) :
    volume l K d ht (Light.lift f) = 0 := by
  refine LinearMap.ext fun z => via_sector (volume l K d ht) f (W := ⊥) fun U r eq => ?_
  rw [← Module.End.mul_apply, ← map_mul, Light.lift_piece eq,
    stops speed _ _ _ U (nz _) (fun x hx => by rw [← eq x hx]; exact slow _)]
  exact Submodule.zero_mem _

def Plenty (F : Fabric R D) (e : ℝ →+o D) (K : Set D) (d : D) : Prop :=
  ∀ ⦃u v⦄ (hu : 0 ≤ u) (hv : u ≤ v), Surjective ((F.shortenTo e K d hu hv).map.cycles 0)

lemma passes (speed : l.Speed) (reg : F.RadReg e K) (many : Plenty F e K d)
    (hs : 0 ≤ s) (k : s ≤ t)
    (U : Sector p) {b : TiltO p} (hb : b ≠ 0) (fast : ∀ x ∈ U, x.h * tv b ≤ s)
    {z} (hz : (F.shortenTo e K d hs k).map.cycles 0 z = 0) :
    volume l K d (hs.trans k) U.ind z ∈
      range (volume l K d (hs.trans k) (Light.teich b)) :=
  speed.sat_image_cycles reg 0 (fun h => many h) U b hb hs k fast z (congrArg Subtype.val hz)

lemma tone_passes (speed : l.Speed) (reg : F.RadReg e K) (many : Plenty F e K d)
    (hs : 0 ≤ s) (k : s ≤ t)
    (f : Tone p) (nz : ∀ x, f x ≠ 0) (fast : ∀ x, x.h * tv (f x) ≤ s) :
    ker ((F.shortenTo e K d hs k).map.cycles 0) ≤
      range (volume l K d (hs.trans k) (Light.lift f)) := by
  refine fun z hz => via_sector (volume l K d (hs.trans k)) f (fun U r eq => ?_)
  obtain ⟨w,hw⟩ := passes speed reg many hs k U (nz r)
    (fun x hx => by rw [← eq x hx]; exact fast _) (mem_ker.mp hz)
  refine ⟨volume l K d (hs.trans k) U.ind w, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, Light.lift_piece eq,
    map_mul, Module.End.mul_apply, hw, ← Module.End.mul_apply, ← map_mul, Sector.ind_mul_self]

lemma tone_kernel (speed : l.Speed) (reg : F.RadReg e K) (d : D)
    (hs : 0 ≤ s) (k : s ≤ t)
    (f : Tone p) (nz : ∀ x, f x ≠ 0) (fast : ∀ x, x.h * tv (f x) ≤ t-s) :
    ker (volume l K d (hs.trans k) (Light.lift f)) ≤
      ker ((F.shortenTo e K d hs k).map.cycles 0) := by
  refine fun z hz => via_sector (volume l K d (hs.trans k)) f (fun U r eq => ?_)
  let w := volume l K d (hs.trans k) U.ind z
  have hw : volume l K d (hs.trans k) (Light.teich (f r)) w = 0 := by
    unfold w
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, ← Light.lift_piece eq,
      map_mul, Module.End.mul_apply, mem_ker.mp hz, map_zero]
  have zero := speed.sat_ker reg U (f r) (nz _) hs k
    (fun x hx => by rw [← eq x hx]; exact fast _) w.val (congrArg Subtype.val hw)
  rw [← l.sat_nat (hs.trans k) _ le_rfl] at zero
  apply mem_ker.mpr
  have fix : volume l K d (hs.trans k) U.ind w = volume l K d (hs.trans k) U.ind z := by
    unfold w; rw [← Module.End.mul_apply, ← map_mul, Sector.ind_mul_self]
  rw [← fix]
  exact Subtype.ext zero

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
