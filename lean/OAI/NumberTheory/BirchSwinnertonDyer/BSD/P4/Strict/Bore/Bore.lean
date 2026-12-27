module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Reed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Pilot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Transmit


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common _root_.CategoryTheory CategoryTheory Function

namespace Strict
open Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open SharedCat Probe Parity Landing Local Splice Exit Reflex Soundings
open Basin Reverb P3.Raw

namespace Bore

variable (B : Basin) {Ω : Finset Nat.Primes} (x : Guarded Ω)
  {p : Nat.Primes} (hp : p ∈ Ω)
  {Y : Primary} (y : Entry Ω Y)

local notation "T" => Torch B.toContext p
local notation "A" => zone (B.enter x y) p
local notation "v" => (Subtype.mk p hp : Ω)

abbrev small (hp : p ∈ Ω) (y : Entry Ω Y) : Y.obj.Small Ω p := Coeff.Small.of_good hp y

-- Fix choices once for all (variation would work equally).
def ampChoice (p : Nat.Primes) : Spread p (Sheet.base B.toContext).W :=
  (Reverb.spread ..).some

local notation "a" => ampChoice B p
local notation "φ" => Extend.U a

include x in
lemma two : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ Ω := by
  apply x.spaced.mem
  change Real.log (↑(2 : ℕ)) ≤ _
  norm_num
  refine (Real.log_le_sub_one_of_pos (by norm_num)).trans ?_
  nlinarith [T₀_large]

def pactChoice (x : Guarded Ω) (hp : p ∈ Ω) : Pact (B.echoSignal Ω) a :=
  (pact _ _ B.live hp (two x) a).some

def seam : Seam φ (Y.obj.sloop (small hp y)).X (A).plumb :=
  (B.pilot x hp y).seam (pactChoice B x hp)

lemma scale : Scale φ :=
  sheet_scale a

local notation "dawn" => seam B x hp y
local notation "s₀" => Y.obj.sloop (small hp y)
local notation "root" => Iso.hom (Reverb.Spread.root a)

variable (flow : Y.obj.Flow)
local notation "ξ" m:max => Marking.xi m flow hp (small hp y)

variable {I : Type} [Finite I] {b : Module.Basis I ℚ_[p] (Y.tangent p)}
  (ice : Iceberg Y p b)

local notation "ML" => Ordinary.atFin (Y.obj.repS (small hp y)) v

def spray (i : I) : T ⟶ ((A).plumb.L v).homology 1 :=
  root ≫ (φ).map (bit ((ML).cls1 (ice.sp i).z)) ≫ ((dawn).cmp (.L v) 1 le_rfl).hom

local notation "δ" => spray B x hp y ice

omit [Finite I] in
lemma sprays : Sprays B x hp y ice δ := by
  intro i
  obtain ⟨w, hw, e⟩ := (B.pilot x hp y).produce (pactChoice B x hp) hp
    (B.pilot_sortie x hp y v _) (ice.sp i)
  exact ⟨w, B.pilot_sprinkled x hp y _ hw, e⟩

variable {s : Press (zone (B.enter x y) p) ⟨p,hp⟩}
  {U : ∀ i, Slot p (((zone (B.enter x y) p).L ⟨p,hp⟩).complex.X i)}
  {R : CochainComplex B.R.sat.RAb ℤ} {c t : ℝ}
  {d : Seal ((zone (B.enter x y) p).L ⟨p,hp⟩).complex U R c t}
  {L : B.R.sat.RAb} {u : I → (Torch B.toContext p ⟶ L)}
  {f : Frac.obj (some p.val) L ⟶ Frac.obj (some p.val) ((F d).homology 1)}
  (h : Survey ice.n (spray B x hp y ice) s d u f)

local notation "O" => impose v (Lines.plumb A) (Press.compress s) (restrict d)
local notation "Q" => Frac.functor (some (p : ℕ)) (C := Probe.RAb B.R.sat)
local notation "𝒬" => CategoryTheory.Functor.obj Q

/-- Concrete calibration packet to which all the Dividers calculations
apply. -/
def calibrate : Dividers I s₀ v φ (A).plumb where
  toPike := ice.pike flow hp (small hp y)
  scale := scale B
  seam := dawn
  R := _
  q := s.compress
  qi := h.light.compress
  F := F d
  r := restrict d
  K := K s d
  link := (O).link (Exit.square s d).flip
  link_qi := (O).quasiIso_link _ (Exit.hCart s d h.coverage h.covers).flip
  low := h.low
  tf := h.tf
  promote bnd := h.promote bnd.moored bnd.tail
  braced := h.braced
  W := T
  L := L
  u := u
  iso := h.iso
  unit := Reverb.Spread.root a
  f := f
  sharp := h.sharp
  pitch i := by
    rw [ice.pike_probe]
    exact h.pitch i

local notation "cal" => calibrate B x hp y flow ice h

lemma holds (m : Marking Y) (e : Entry Ω m.E) (k : 𝒬 T ⟶ 𝒬 ((K s d).homology 1))
    (hk : Tied s d (B.archLift x hp y m e) k) :
    (cal).Holds (ξ m) k := by
  apply (cal).holds
  have hg : (cal).link ≫ (cal).S.kd = kd s d :=
    (O).link_kd (Exit.square s d).flip
  rw [hg]
  exact Glaze.Anchored.eq Q hk
    (Glaze.transmits (pactChoice B x hp) m hp flow _ _ _
      (B.pilot_square x hp y e m.ι) (B.pilot_ink x hp m e))

private lemma cancel_compact {m w u : ℤ} {νK νF lg : ℝ}
    (g : νK = -(↑(m - (w + u)) : ℝ) * lg + (νF - (w + (u : ℝ)) * lg)) :
    νK - νF = -(m : ℝ) * lg := by
  rw [g, Int.cast_sub, Int.cast_add]
  ring

include flow h

lemma depth : SoundDepth B x hp y b s d u f where
  gradeK := (cal).gradeK
  gradeF := (cal).gradeF
  based := (cal).charge.1
  frost := (flow.frost_iff hp (small hp y)).trans ((cal).detection 2).symm
  relates m e k t α r :=
    ((cal).relations (fun j => holds B x hp y flow ice h (m j) (e j) _ (t j)) α r).trans (xi_relation ..)
  square m e k t := by
    have al : (cal).Aligned (fun i => ξ (m i)) k :=
      fun i => holds B x hp y flow ice h (m i) (e i) _ (t i)
    have n (g : Solo p (K s d) k) :=
      And.intro ((flow.frost_iff hp (small hp y)).mpr (al.necessary g).1)
        (xi_indep _ _ _ _ (al.necessary g).2)
    have l fr li := al.global (ice.stamp flow hp (small hp y) m fr li)
    refine ⟨⟨n, ?_⟩, ?_⟩
    · rintro ⟨fr, li⟩
      have b₁ := (l fr li).1
      exact ⟨b₁.isIso, b₁.zero⟩
    · intro g
      obtain ⟨fr, li⟩ := n g
      obtain ⟨b₁, pr⟩ := l fr li
      exact ⟨b₁, cancel_compact pr⟩

omit flow h in
private lemma low {ν cok tail lg : ℝ} {w : ℤ}
    (g : ν = w * lg - cok - tail) (q : ℤ) :
    -(ν - q * lg) = (↑(q - w) : ℝ) * lg + cok + tail := by
  rw [g, Int.cast_sub]; ring

lemma lowKummer (S : Finset Nat.Primes) :
    -(nu ((F d).homology ·) f - Y.obj.credit p S * Real.log p) =
      Y.obj.buoyFee p S b p * Real.log p +
        (cokernel (cal).gp).entropy.toReal + drain ((F d).homology ·) := by
  rw [Coeff.buoyFee, ite_eq_left rfl]
  exact low (cal).lowKummer _

omit h

lemma promise : Promise B x hp y ice δ :=
  fun _ _ _ _ _ _ _ _ _ H => depth B x hp y flow ice H

lemma sound : ∃ δ', Sprays B x hp y ice δ' ∧ Promise B x hp y ice δ' :=
  ⟨_, sprays B x hp y ice, promise B x hp y flow ice⟩

end Bore
end Strict
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
