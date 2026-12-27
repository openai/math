module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Extending and coarsening valuation rings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open IsLocalRing

namespace BSD.P4.Disk.Pairs

variable {C K F : Type} [Field C] [Field K] [Field F]

/-- Extension of a valuation ring. -/
def Above (O : ValuationSubring C) (V : ValuationSubring K) (g : C →+* K) : Prop :=
  ∀ x, g x ∈ V ↔ x ∈ O

/-- Extension with no negatives infinitesimally close to valuation zero. -/
structure Sharp (O : ValuationSubring C) (V : ValuationSubring K) (g : C →+* K) : Prop where
  above : Above O V g
  tight : ∀ x, (∀ a ∈ O.nonunits, g a * x ∈ V) → x ∈ V

variable {O : ValuationSubring C} {V : ValuationSubring K} {R : ValuationSubring F}
    {g : C →+* K}

lemma Above.maps (h : Above O V g) : ∀ x ∈ O, g x ∈ V := fun x => (h x).mpr

/-- Restriction. -/
def cut (g : C →+* K) (h : ∀ x ∈ O, g x ∈ V) : O →+* V :=
  (g.comp (incl O)).codRestrict V fun x => h _ x.property

lemma Above.small (h : Above O V g) (x : C) (hx : x ∈ O.nonunits) : g x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h]
  exact (O.mem_nonunits_iff_or.mp hx).imp_left (fun e => by rw [e, map_zero])

lemma Above.cut_local (h : Above O V g) : IsLocalHom (cut g h.maps) := by
  constructor
  intro a hu
  by_contra ha
  have t : cut g h.maps a ∈ maximalIdeal V :=
    ValuationSubring.coe_mem_nonunits_iff.mp
      (h.small _ (ValuationSubring.coe_mem_nonunits_iff.mpr ha))
  exact t hu

lemma small_mul {a b : C} (ha : a ∈ O.nonunits) (hb : b ∈ O) : a*b ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, Valuation.map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff ..).mpr hb)).trans_lt
    (O.mem_nonunits_iff.mp ha)

/-- A valuation-compatible map out of a sharp extension reflects integrality. -/
lemma Sharp.reflect (h : Sharp O V g) (f : K →+* F) (hf : ∀ x ∈ V, f x ∈ R)
    (hR : Above O R (f.comp g)) : Above V R f := by
  refine fun x => ⟨fun hx => h.tight x fun a ha => ?_, hf x⟩
  have s : f (g a * x) ∈ R.nonunits := by rw [map_mul]; exact small_mul (hR.small _ ha) hx
  rcases R.mem_nonunits_iff_or.mp s with z|z
  · rw [(map_eq_zero f).mp z]; exact V.zero_mem
  · rw [← map_inv₀] at z
    exact (V.mem_or_inv_mem _).resolve_right (mt (hf _) z)

lemma Above.diag {J : Type} (u : Ultrafilter J) (h : Above O V g) :
    Above O (upVal u V) ((Pairs.diag u).comp g) :=
  fun x => (diag_mem ..).trans (h x)

variable [IsAlgClosed C]

private lemma small_square (a : C) (ha : a ∈ O.nonunits) :
    ∃ b ∈ O.nonunits, a = b*b := by
  obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < 2 by decide)
  rw [ValuationSubring.mem_nonunits_iff, Valuation.map_pow] at ha
  exact ⟨b, O.mem_nonunits_iff.mpr (lt_of_not_ge fun h => ha.not_ge (one_le_pow₀ h)), sq b⟩

lemma tight_self (x : C) (h : ∀ a ∈ O.nonunits, a*x ∈ O) : x ∈ O := by
  by_contra hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx O.zero_mem
  obtain ⟨b,hb,e⟩ := small_square _ (O.inv_mem_nonunits_iff.mpr (.inr hx))
  have t := small_mul hb (h _ hb)
  rw [← mul_assoc, ← e, inv_mul_cancel₀ hx0, ValuationSubring.mem_nonunits_iff,
    Valuation.map_one] at t
  exact lt_irrefl _ t

/-- Every extension can be coarsened to a sharp one. -/
lemma Above.coarsen (h : Above O V g) : ∃ V', V ≤ V' ∧ Sharp O V' g := by
  let P : Set K := {x | ∀ a ∈ O.nonunits, g a * x ∈ V}
  have i : ∀ x ∈ V, x ∈ P := fun x hx _ ha =>
    mul_mem (h.maps _ (ValuationSubring.nonunits_subset ha)) hx
  let R : ValuationSubring K := {
    carrier := P
    zero_mem' := i _ V.zero_mem
    one_mem' := i _ V.one_mem
    add_mem' := fun hx hy a ha => by rw [mul_add]; exact add_mem (hx _ ha) (hy _ ha)
    neg_mem' := fun hx a ha => by rw [mul_neg]; exact neg_mem (hx _ ha)
    mul_mem' := fun hx hy a ha => by
      obtain ⟨b,hb,rfl⟩ := small_square _ ha
      rw [map_mul, mul_mul_mul_comm]; exact mul_mem (hx _ hb) (hy _ hb)
    mem_or_inv_mem' := fun x => (V.mem_or_inv_mem _).imp (i _) (i _) }
  refine ⟨R, fun _ => i _, ?_, ?_⟩
  · refine fun x => ⟨fun hx => tight_self x fun a ha => ?_, fun hx => i _ (h.maps _ hx)⟩
    rw [← h, map_mul]; exact hx _ ha
  · intro x hx a ha
    obtain ⟨b,hb,rfl⟩ := small_square _ ha
    rw [map_mul, mul_assoc]
    exact hx _ hb _ hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
