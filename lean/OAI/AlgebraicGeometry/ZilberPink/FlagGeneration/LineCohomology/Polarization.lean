module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.BettiPolarization

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Polarization on first cohomology
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

def day : Pairing (G.Index n) where
  Q := h.sky (Classical.ofNonempty)
  herm := h.sky_herm _
  isUnit := h.sky_unit _
  L := L.laurentComplex.limit

lemma day_eq (b) : h.day.Q = h.sky b := h.sky_flat _ _

local notation "U" => (L.page (place B b))
local notation "P" => Units.val (h.light b)

lemma dayH (x y) :
    h.day.h (star (P *ᵥ x)) (P *ᵥ y) = L.V.c.val * (U).cupForm x y := by
  change (star (star _)) ⬝ᵥ h.day.Q *ᵥ _ = _
  rw [star_star,h.day_eq b,h.sky_duet]

lemma flag_orth {i j} (e : j+i = L.V.w+2) (v) :
    star v ∈ h.flag b j ↔ ∀ u ∈ h.flag b i, h.day.h u v = 0 := by
  obtain ⟨x,e'⟩ := h.surj_light b (star v)
  have q (y) : h.day.h (P *ᵥ y) v = 0 ↔ (U).cupForm x y = 0 := by
    have s (a b) : star (h.day.h a b) = h.day.h b a := h.day.model.symm.eq a b
    rw [← star_eq_zero,s]
    conv_lhs => rw [← star_star v, ← e', h.dayH]
    exact L.V.c.isUnit.mul_right_eq_zero
  rw [← e', flag,mulVec_mem_push_iff (Units.isUnit _),
    (h.sound _).exact_orth (p := j) (q := i) e]
  exact ⟨fun a _ ⟨y,m,ey⟩ => ey ▸ (q y).mpr (a y m),
    fun a y m => (q y).mp (a _ ⟨y,m,rfl⟩)⟩

lemma flag_fits : FlagInterpolation.Fits h.day.L (h.flag b) :=
  (h.reg (place B b)).fits.push (h.light b).isUnit

lemma flag_day : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal h.day (L.V.w+1) (h.flag b) := by
  have fits := h.flag_fits (b := b)
  refine ⟨⟨fits.1,fits.lo,fits.hi,?_⟩,fun i => h.flag_orth (by omega)⟩
  intro i v m n k
  obtain ⟨x,m,rfl⟩ := m
  obtain ⟨y,o,e⟩ := (h.flag_orth (b := b) (i := i+1) (j := L.V.w+1-i)
    (by omega) _).mpr k
  have r := h.reg (place B b)
  obtain ⟨_,_,a,u⟩ := r.mem_F.mp m
  obtain ⟨_,_,d,w⟩ := r.mem_F.mp o
  rw [Pairing.model_h,h.day_eq b]
  exact (h.glow_sign e a.toCycle d.toCycle u w).2 _ a d (fun z => n (by rw [z,map_zero]))
