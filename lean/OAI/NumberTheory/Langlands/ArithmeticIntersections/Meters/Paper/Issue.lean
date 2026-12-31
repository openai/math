module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Paper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.RayWire

/-!
# The digit lattice of a single branch band
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit _root_.NumberField Measurements

namespace Paper

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (l : ℕ+)
variable (σ : K →+* Cp p) (q : ℕ)

local notation "T" => AinfOrder p K
local notation "A" => AinfC p
local notation "D" => OKMod K l

abbrev slit (d : ℝ) : Ideal T :=
  Measurements.Reading.slice p (AinfOrder.branch p σ 0 ^ q) d

def leaf (J : Ideal T) : Raw p (DA p D) :=
  Submodule.map ((inc p _).comp (mark p K l)) (J.restrictScalars A)

def surface (w : Sweep p) : DShell p D :=
  periodize w.lo fun u => leaf l (slit σ q (w.sharp u))

lemma leaf_top : leaf (p := p) (K := K) l ⊤ = std p _ := by
  apply le_antisymm
  · rintro _ ⟨x, -, rfl⟩; exact ⟨_,rfl⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := surj p K l x
    exact ⟨x,trivial,rfl⟩

variable [NumberField K] {L : Type} [Finite L]
open Measurements.Reading

omit [NumberField K] in
lemma hands (y : L → 𝓞 K) (z) :
    spanned p ((OKMod.mk K l) ∘ y) z =
    inc p _ (mark p K l (combine p (algebraMap (𝓞 K) T ∘ y) z)) := by
  classical
  apply DFunLike.congr_fun (g := ((inc p _).comp (mark p K l)).comp (combine p _)) _ z
  apply linear_ext
  intro i
  simp [spanned,mark_coe]

variable [ProfileAPI]

def drum (y : L → 𝓞 K) : Battery p L :=
  .one (.branch σ q (algebraMap (𝓞 K) T ∘ y)) (valid_branch ..)

theorem issue (y : L → 𝓞 K) (w : Sweep p)
    {k} (hk : (l:ℕ) = p^k) {a : ℚ} (ha : w.b*w.h ≤ a*Real.log p)
    (h : ((l:ℕ) : T) ∈ slit σ q (a * Real.log p)) :
    ∃ rs : List (Row p D), w.target rs = surface l σ q w ∧
      (drum σ q y).Routes (OKMod.mk K l ∘ y) rs (w.b*w.h) := by
  obtain ⟨rs,hr⟩ := branchRail p K l σ q hk h
  refine ⟨rs, ?_, ?_⟩
  · unfold Sweep.target surface
    apply congrArg
    funext u
    rw [field_at]
    have hd := (w.bound u).trans ha
    apply le_antisymm
    · intro z hz
      have sub : imageAt rs (w.sharp u) ≤ std p _ := by
        rw [imageAt, Sweep.field_eq]; exact inf_le_left
      obtain ⟨x,rfl⟩ := sub hz
      obtain ⟨x,rfl⟩ := surj p K l x
      exact ⟨x, (hr x _ hd).mp hz,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (hr x _ hd).mpr hx
  · intro z d _ hd hz
    rw [hands]
    exact (hr _ _ (hd.trans ha)).mpr (hz ())

end Paper
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
