module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Lyrics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Jacket

/-!
# The CM concert
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

open Duplex Brand
open PowerSeries
open scoped PowerSeries.WithPiTopology
variable {p : Primes}
local notation "L" => Λ p
local notation "Z" => ℤ_[p]
local notation "YZ" => PowerSeries Z
local notation "YL" => PowerSeries L

variable {τ : Branch p} {o : Gauge} {h : PowerSeries (Λ p)}
local notation "S₀" => arena p gConductor
local notation "ι" => algebraMap Z L

namespace Gift

section
variable {T : Tint (PowerSeries ℤ_[p])} (G : Gift τ T o h)

/-- The class at input pairing to one. -/
def z := sound τ (mouth (sign τ)) G.N

def storm : Drift S₀ τ (rep p (duo τ T)) (rod τ) G.z :=
  (G.forSound (mouth (sign τ))).choose

theorem slice_storm : G.storm.slice = rep p (point T none) :=
  (G.forSound _).choose_spec

theorem storm_vertical (hu : IsUnit (factor (point T none) o)) :
    G.storm.Vertical := by
  rw [Drift.Vertical, slice_storm]
  exact vertical hu _
end

variable (G : Gift τ (pearl p) o h) {b : ℤ_[p]}

def down (g : Γ) (i : refE.cofShape) := constantCoeff (G.z g i)

theorem gear :
    pushM constantCoeff (rep p (concert τ)) = refE.gear p (wind τ) := by
  rw [move_rep, slice, cyclic_rep]

theorem kato (ho : Axis p o) (hb : b ≠ 0) (he : constantCoeff h = ι b) :
    refE.Kato S₀ τ (vane (sign τ)) b G.down := by
  have hn := G.record.move constantCoeff
  rw [slice,he] at hn
  have hr := G.storm.relative.push (Tight.continuous constantCoeff)
  rw [gear] at hr

  have e : G.down = sound τ (mouth (sign τ)) (gMap constantCoeff ∘ G.N) :=
    funext fun g => funext fun i => tune_sound τ _ _ _ _ _
  rw [e]
  change Relative _ _ G.down at hr
  rw [e] at hr
  exact hn.kato ho.light.factor_ne hb hr

theorem jacket {v : Prop} (ho : Axis p o) (hb : b ≠ 0) (he : constantCoeff h = ι b)
    (hv : v → IsUnit b ∧ High p o) (G : Gift τ (pearl p) o h) :
    refE.Jacket τ v := by
  refine ⟨_,_,_,_,_,G.storm, fun u => ⟨(hv u).1, G.storm_vertical ?_⟩,
    fare τ, gear, G.kato ho hb he⟩
  rw [pearl_base]
  exact (hv u).2.gate

end Gift

variable (τ)

theorem jacket_soft : refE.Jacket τ False := by
  obtain ⟨o,ho⟩ := find_axis p
  obtain ⟨b,hb,h,he,⟨G⟩⟩ := ho.nonzero τ
  exact Gift.jacket ho hb he False.elim G

theorem jacket_hard (hp : Free p) : refE.Jacket τ True := by
  obtain ⟨o,ho⟩ := find_high hp
  obtain ⟨G⟩ := ho.unit_gift τ hp
  exact Gift.jacket ho.axis one_ne_zero (by rw [map_one,map_one]) (fun _ => ⟨isUnit_one,ho⟩) G

open Filter

theorem often_free : ∀ᶠ p : Primes in cofinite, Free p := by
  filter_upwards [Finset.eventually_cofinite_notMem (primes gConductor),
    eventually_cofinite_ne (⟨2,Nat.prime_two⟩ : Primes)] with p hd hp
  exact ⟨sound_iff.mpr ((mem_primes _).not.mp hd), fun e => hp (Subtype.ext e)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
