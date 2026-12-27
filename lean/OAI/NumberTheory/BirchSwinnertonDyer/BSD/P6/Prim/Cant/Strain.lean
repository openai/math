module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Key
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Aria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Drift.API

/-!
# Pressure implies two-variable primitivity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

open scoped West

open Duplex Brand
open PowerSeries
open scoped PowerSeries.WithPiTopology
variable {p : Primes}
local notation "L" => Λ p
local notation "Z" => ℤ_[p]
local notation "YZ" => PowerSeries Z
local notation "YL" => PowerSeries L


open Function
local notation "S₀" => arena p gConductor
local notation "J" => refE.cofShape

theorem arena_two : S₀ = {evenPrime,p} := by
  ext q
  rw [mem_arena, gConductor_ref, show 4 = 2^2 from rfl,
    sq, q.prop.dvd_mul, or_self, Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two,
    or_comm, Finset.mem_insert, Finset.mem_singleton]
  exact or_congr ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩ Iff.rfl

variable (τ : Branch p)

def wood {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    (σ : RepMat Γ refE.cofShape R) : Γ → J → R :=
  post σ (algebraMap Z R ∘ rod τ)

/-- Full presentation over the two-variable ring, attached to
a CM gift with multiplier one. -/
structure Strain (T : Tint YZ) (o : Gauge) where
  G : Gift τ T o 1
  D : Screen YL (Γ × J)
  model : Model S₀ (rep p (duo τ T)) D
  r : YL
  credit : D.Credit ![uncurry (wood τ (rep p (duo τ T))), uncurry G.z] r

variable {τ} {o : Gauge} {T : Tint (PowerSeries ℤ_[p])}

theorem strain_exists (G : Gift τ T o 1) (ht : IsUnit (factor (point T none) o)) :
    ∃ B : Strain τ T o, B.G = G := by
  obtain ⟨D,m⟩ := exists_model G.storm.mem G.storm.ready
  obtain ⟨r,hr⟩ := G.storm.credit (G.storm_vertical ht) m
  exact ⟨⟨G,D,m,r,hr⟩, rfl⟩

section
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R] [Tight R]
  (B : Strain τ T o) (f : PowerSeries (Λ p) →+* R)
  {σ : RepMat Γ refE.cofShape R} (e : pushM f (rep p (duo τ T)) = σ)
include e

theorem wood_map (g) : f ∘ wood τ (rep p (duo τ T)) g = wood τ σ g := by
  funext i
  rw [wood, comp_apply, Drift.map_post, e,
    show f ∘ algebraMap Z YL ∘ rod τ = algebraMap Z R ∘ rod τ from
      funext fun i => honors p f (rod τ i)]
  rfl

include B

theorem Strain.wood_relative : Relative S₀ σ (wood τ σ) := by
  rw [← funext (wood_map f e), ← e]
  exact B.G.storm.relative_post.push (Tight.continuous _)

theorem Strain.credit_map :
    (B.D.map f).Credit ![uncurry (wood τ σ), uncurry (fun g => f ∘ B.G.z g)] (f B.r) := by
  convert B.credit.map f using 1
  funext i
  fin_cases i
  · exact funext fun u => congrFun (wood_map f e u.1).symm u.2
  · rfl

end

variable (hp : p.val ≠ 2)

local notation "Part" χ:max => Strain τ (part hp τ χ) o

theorem part_exists (hr : betaMod p o.σ = gIU)
    {χ : Ch p} (hχ : χ.val gIU ≠ 1) : Nonempty (Part χ) := by
  obtain ⟨G⟩ := part_gift hp τ hr hχ
  obtain ⟨B,_⟩ := strain_exists G (lit hp τ hr hχ)
  exact ⟨B⟩

variable {hp} {χ : Ch p}

def singAria (B : Part χ) (hr : betaMod p o.σ = gIU) (hχ : χ.val gIU ≠ 1) : Aria hp χ where
  o := o
  rot := hr
  ρ := rep p (close hp τ χ)
  D := B.D.map bow
  model := by
    erw [← arena_two (p := p),close, ← move_rep]
    exact B.model.map _
  v := rod τ
  z g := bow ∘ B.G.z g
  postRel := by
    erw [← arena_two (p := p)]
    exact B.wood_relative bow (move_rep ..)
  zRel := by
    erw [← arena_two (p := p),close, ← move_rep]
    exact B.G.storm.relative.push (Tight.continuous _)
  h := bow B.r
  credit := B.credit_map _ (move_rep ..)
  Y R _ _ := pitchKey hp τ R
  move := pitch_map hp τ
  play := pitch_pos hp τ χ
  conj := pitch_arch hp τ χ
  unit := pitch_rod ..
  pitch := by
    intro u hu
    refine ⟨_,rent_unit hp τ hu hr hχ,rent_rotor hp τ hu hr,fun g => ?_⟩
    have hn : Record p o (close hp τ χ) 1 (gMap bow ∘ B.G.N) :=
      (map_one bow).symm ▸ B.G.record.move bow
    have e : bow ∘ B.G.z g = sound τ (mouth (sign τ)) (gMap bow ∘ B.G.N) g :=
      funext fun i => tune_sound ..
    rw [e,pitch_echo hn,← mul_smul_comm, hn.pitch hu]

/-- Pressure forces primitivity upstairs—on every indicated component
(with the given full model, gift and credit). Also models really have full
rank generic, a fortiori credit expresses the zeta volume on a determinant line.
-/
theorem Pressure.strain (h : Pressure hp)
    (hr : betaMod p o.σ = gIU)
    {b} (hb : Anchors p b) (hχ : On b χ)
    (B : Part χ) :
    B.D.volume ≠ ⊥ ∧ IsUnit B.r := by
  classical
  let F : ∀ i : {χ // On b χ}, Aria hp i.1 :=
    fun i => singAria ((part_exists (τ := τ) hp hr i.2.1).some) hr i.2.1
  have g := h b hb (Function.update F ⟨χ,hχ⟩ (singAria B hr hχ.1)) ⟨χ,hχ⟩
  rw [Function.update_self] at g
  change (B.D.map bow).volume ≠ ⊥ ∧ IsUnit (bow B.r) at g
  rw [Screen.volume_map] at g
  exact ⟨fun e => g.1 (by rw [e, Ideal.map_bot]), pull_unit g.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
