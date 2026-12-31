module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import Mathlib.RingTheory.Nilpotent.Defs
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import Mathlib.Basic.ENNReal.Operations

/-!
# Power-paired subgroup tests

If a subgroup on I is characterized (inside wires) by where n-th
powers land on nI, then calibration follows from wire calibration.
Exactness is automatic; the property is stable under intersections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable {B : Budget R U} {E : Point} [Module E.R R]

namespace Budget

/-- Power pairing between a subgroup and its dilation.
`pow_mem` tests in all wires on the given band. -/
structure PowerPair (B : Budget R U) (E : Point) [Module E.R R] (I : Band)
    (n : ℕ) (hn : 0 < n) (X Y : AddSubgroup R) : Prop where
  left : E.Compact (X : Set R)
  right : E.Compact (Y : Set R)
  le : ∃ p, X ≤ B.wire I p ∧ Y ≤ B.wire (I.stretch n hn) (n • p)
  pow_mem {p : U} {x : R} (hx : x ∈ B.wire I p) : x ^ n ∈ Y ↔ x ∈ X

variable {I : Band} {n : ℕ} {hn : 0 < n} {X Y : AddSubgroup R}

theorem power_in_wire (B : Budget R U) {x : R} {p : U} (hx : x ∈ B.wire I p)
    (n : ℕ) (hn : 0 < n) : x ^ n ∈ B.wire (I.stretch n hn) (n • p) := by
  induction n, hn using Nat.le_induction with
  | base => rwa [pow_one, Band.stretch_one, Nat.succ_eq_add_one, zero_add, one_smul]
  | succ n hn ih =>
    rw [pow_succ, Band.stretch_add I _ _ hn one_pos, Band.stretch_one, succ_nsmul]
    exact B.mul_mem_wire ih hx

variable [B.FiniteLength E]

theorem PowerPair.inf (h : B.PowerPair E I n hn X Y)
    {Z W : AddSubgroup R} (k : B.PowerPair E I n hn Z W) :
    B.PowerPair E I n hn (X ⊓ Z) (Y ⊓ W) where
  left := (B.stone E).inter h.left k.left
  right := (B.stone E).inter h.right k.right
  le := h.le.imp fun _ ⟨a,b⟩ => ⟨inf_le_left.trans a, inf_le_left.trans b⟩
  pow_mem hx := and_congr (h.pow_mem hx) (k.pow_mem hx)

theorem PowerPair.iInf {ι : Sort*} [Nonempty ι] {X Y : ι → AddSubgroup R}
    (h : ∀ i, B.PowerPair E I n hn (X i) (Y i)) :
    B.PowerPair E I n hn (⨅ i, X i) (⨅ i, Y i) where
  left := by rw [AddSubgroup.coe_iInf]; exact (B.stone E).iInter fun i => (h i).left
  right := by rw [AddSubgroup.coe_iInf]; exact (B.stone E).iInter fun i => (h i).right
  le := by
    obtain ⟨i⟩ : Nonempty ι := inferInstance
    obtain ⟨p,a,b⟩ := (h i).le
    exact ⟨p, (iInf_le X i).trans a, (iInf_le Y i).trans b⟩
  pow_mem hx := by simp only [AddSubgroup.mem_iInf, (h _).pow_mem hx]

private theorem cost_wire {p : U} (ha : E.Stable (X : Set R)) (hx : X ≤ B.wire I p) :
    E.h (B.wire I p : Set R) X + E.size X = E.size (B.wire I p) := by
  let A := B.wire I p
  let L := (B.wire_compact E I p).stable.submodule A.zero_mem
    (fun {_} a {_} b => A.sub_mem a b)
  change _ = E.h (L : Set R) {0}
  rw [← E.length_submodule]
  exact E.h_add_h L ha ⟨0,X.zero_mem⟩ hx

variable [B.toSpectrum.Resonates E] [Module ℝ U] [IsReduced R]

/-- Automatic calibration of power tests. -/
theorem Radial.size_of_power (hr : B.Radial E) (hi : I.Pos)
    (hn : 0 < n) {p : U}
    (hl : E.Compact (X : Set R)) (hk : E.Compact (Y : Set R))
    (hx : X ≤ B.wire I p) (hy : Y ≤ B.wire (I.stretch n hn) (n • p))
    (ht : ∀ {x : R}, x ∈ B.wire I p → (x ^ n ∈ Y ↔ x ∈ X)) :
    E.size Y = E.size X := by
  let W := B.wire I p
  let W' := B.wire (I.stretch n hn) (n • p)
  have sum : E.h (W : Set R) X + E.size X = E.h (W' : Set R) Y + E.size Y :=
    (cost_wire hl.stable hx).trans
      ((hr.calibrated hi p n hn).symm.trans (cost_wire hk.stable hy).symm)
  have cost : E.h (W : Set R) X ≤ E.h (W' : Set R) Y := by
    refine E.h_le.mpr fun x hx => le_trans ?_ (E.le_h (A := (W' : Set R))
      (B.power_in_wire hx _ _) _)
    refine E.valid.anti (fun m hm => ?_)
    rw [Set.mem_ofPred, B.smul_pow E] at hm
    exact (ht ((B.wire_compact E _ _).stable m hx)).mp hm
  apply le_antisymm
  · by_contra! hgt
    have hfin := B.wire_finite E hi p
    rw [← cost_wire hl.stable hx, ENNReal.add_ne_top] at hfin
    exact (ENNReal.add_lt_add_of_le_of_lt hfin.1 cost hgt).ne sum
  · refine E.h_le.mpr fun x hx' => le_trans ?_ (E.le_h (A := (Y : Set R))
      ((ht (hx hx')).mpr hx') _)
    refine E.valid.anti (fun m hm => ?_)
    rw [Set.mem_ofPred, B.smul_pow E] at hm
    exact (pow_eq_zero_iff hn.ne').mp hm

theorem PowerPair.size_eq (h : B.PowerPair E I n hn X Y) (hr : B.Radial E)
    (hi : I.Pos) : E.size Y = E.size X := by
  obtain ⟨p, hx, hy⟩ := h.le
  exact hr.size_of_power hi hn h.left h.right hx hy h.pow_mem

end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
