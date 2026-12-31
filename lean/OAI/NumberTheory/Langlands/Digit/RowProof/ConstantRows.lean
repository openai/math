module

public import OAI.NumberTheory.Langlands.Digit.RowProof.ProfileDensity
import OAI.NumberTheory.Langlands.Digit.Sheet
import OAI.ArithmeticGeometry.Langlands.AinfAnnihilatorBound

/-!
# Exact row representation at rational depths

Modulo a fg lattice in the standard lattice, the image of the standard
lattice is small by coherence. Thus it embeds into a sum of rectangles
with parameters corresponding to any annihilating p-power for the label
and any nonnegative rational-depth lower bound on the lattice. Each rectangle also
embeds into (indeed equals) the corresponding cyclic digit modulo shift.
Now lift these maps to rows. Simultaneously testing the rows recovers exactly
our lattice. We use this in conjunction with the profile density result.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.RowProof

open ArithmeticGeometry.Langlands

open Function

variable (p : ℕ) [Fact p.Prime]

private lemma cell_sheet (k : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    ∃ f : (AinfC p ⧸ boxRect p k q) →ₗ[AinfC p] DA.Sheet p (ZMod (p^k)) (q * logP p),
      ∀ x, f x = 0 ↔ x = 0 := by
  let I := boxRect p k q
  let g := DA.thin p _ (q * logP p) ∘ₗ DA.ofCoeff p k
  have e (a : AinfC p) : g a = 0 ↔ a ∈ I := by
    unfold g
    rw [LinearMap.comp_apply]
    rw [DA.thin_eq_zero, shift_q, DA.ofCoeff_mem_qshift p hq]
  refine ⟨Submodule.liftQ I g (fun a ha => (e a).mpr ha), fun x => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I x
  exact (e a).trans (Submodule.Quotient.mk_eq_zero I).symm

variable [API] {p} {D : Type} [AddCommGroup D] [Finite D] [PPower p D]

lemma constantRows (k : ℕ) (hk : ∀ x : D, p^k • x = 0) (q : ℚ) (hq : 0 ≤ q) :
    ConstantRows p D k (q * logP p) := by
  intro V hV v
  let g := V.mkQ ∘ₗ inc p _
  have test (x : DA p D) : g x = 0 ↔ inc p _ x ∈ V :=
    Submodule.Quotient.mk_eq_zero _
  have small : BoxSmall p g.range :=
    Coherent.boxSmall hV.isLat v (Module.Finite.iff_fg.mp inferInstance)
  have bd : BoxBound p g.range k q := by
    constructor
    · rintro ⟨_, x, rfl⟩
      apply Subtype.ext
      change _ • g x = 0
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul, DA.nsmul_eq_zero p hk, map_zero]
    · rintro ⟨_, x, rfl⟩
      apply Subtype.ext
      change _ • g x = 0
      rw [← map_smul, test]
      exact hV.1 (qshift_le_shift le_rfl ((DA.inc_mem_qshift p hq _).mpr ⟨x, rfl⟩))
  obtain ⟨n, e, he⟩ := small.embed bd
  obtain ⟨s, hs⟩ := cell_sheet p k q hq
  let d (i : Fin n) := s ∘ₗ (LinearMap.proj i) ∘ₗ e ∘ₗ g.rangeRestrict
  choose f hf using fun i => DA.thin_lift p D (ZMod (p^k)) (d i)
  let r (i : Fin n) : Row p D := ⟨k, f i, fun _ => q * logP p⟩
  let rs := List.ofFn r
  refine ⟨rs, ?_, fun u => ?_⟩
  · intro r' hr'
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hr'
    exact ⟨rfl, fun _ => rfl⟩
  have mem (x : DA p D) (i : Fin n) :
      locMap (r i).f (inc p _ x) ∈ shift ((r i).depth u) (std p _) ↔
      e (g.rangeRestrict x) i = 0 := by
    change locMap (f i) (inc p _ x) ∈ shift (q * logP p) (std p _) ↔ _
    rw [locMap_inc, ← DA.thin_eq_zero, hf]
    exact hs _
  have all (x : DA p D) : inc p _ x ∈ V ↔ e (g.rangeRestrict x) = 0 := by
    rw [← test, show (0 : Fin n → _) = e 0 from (map_zero _).symm, he.eq_iff]
    rw [← Subtype.coe_inj]
    rfl
  apply le_antisymm
  · intro y hy
    obtain ⟨⟨x, rfl⟩, h⟩ := mem_rows_iff.mp hy
    exact (all x).mpr (funext fun i => (mem x i).mp (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  · intro y hy
    obtain ⟨x, rfl⟩ := (between_std_iff.mp hV).2 hy
    refine mem_rows_iff.mpr ⟨⟨x, rfl⟩, fun r' hr' => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr'
    exact (mem x i).mpr (congrFun ((all x).mp hy) i)

end OAI.NumberTheory.Langlands.Digit.RowProof
