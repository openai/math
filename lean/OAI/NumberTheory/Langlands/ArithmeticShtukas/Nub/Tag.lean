module

public import OAI.NumberTheory.Langlands.Cyc.Point
public import OAI.NumberTheory.Langlands.Cyc.Contact
public import OAI.NumberTheory.Langlands.ToriRaw
import OAI.NumberTheory.Langlands.Sounds
import OAI.NumberTheory.Langlands.Cyc.CycloBase
import OAI.NumberTheory.Langlands.Witt.PrimitiveResidue
import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltClosed
import OAI.NumberTheory.Langlands.UntiltLift
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# A choice of standard tag on the cyclotomic disk

Take tags of the form p−[x] associated to the disk equation.
Make the choice constant on classes and prefer lag hues where
available. In particular on lags this recovers *exactly* the tags
of the unbranched trajectory.

We make no continuity assertion beyond convergence to the lid as
the depth tends to infinity; tags along the disk may only vary
well up to association.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub

open Cyc _root_.WittVector LatticeModifications FieldSetup
variable {p : Nat.Primes}

private theorem norm_constant (x : O p) :
    ‖constantCoeff ((p.val : AinfC p) - teichmuller p.val x)‖ = ‖x‖ := by
  rw [map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, norm_neg,
    constantCoeff_apply, teichmuller_coeff_zero]

public theorem standard_exists {z : K p} (h : Disk z) :
    ∃ x hx, Associated (B z) (Tag.standard p x hx).α := by
  obtain ⟨x, hd⟩ := Witt.Untilt.exists_dvd_sub_teichmuller h.primitive (↑p.val)
  have hx : ‖x‖ < 1 := by
    rw [← norm_constant x]
    exact lt_of_le_of_lt
      (unitBall.dvd_iff_norm_le.mp (map_dvd constantCoeff hd))
      h.primitive.1
  obtain ⟨q, hq⟩ := hd
  have : Witt.Primitive (B z * q) := hq ▸ Witt.primitive_sub_teichmuller hx
  have hu := this.isUnit_right h.primitive.1
  exact ⟨x,hx,hu.unit,hq.symm⟩

private def OK (z : Pt p) (t : StringTag p) : Prop :=
  (∃ x hx, t = Tag.standard p x hx) ∧
  Associated (B z.val) t.α ∧
  ∀ k, Associated (B z.val) (Coil.hue p k).α → t = Coil.hue p k

private theorem exists_ok (z : Pt p) : ∃ t, OK z t := by
  by_cases h : ∃ k, Associated (B z.val) (Coil.hue p k).α
  · obtain ⟨k,hk⟩ := h
    refine ⟨_,Coil.hue_standard p k, hk, fun j hj => ?_⟩
    have : k = j := by_contra fun h => Coil.hue_distinct p h (hk.symm.trans hj)
    rw [this]
  · obtain ⟨x,hx,ha⟩ := standard_exists z.2.disk
    exact ⟨_,⟨x,hx,rfl⟩,ha,fun k hk => (h ⟨k,hk⟩).elim⟩

/-- Standard tag chosen for a disk point. -/
public def diskTag (z : Pt p) : StringTag p := (exists_ok z).choose

public lemma diskTag_standard (z : Pt p) :
    ∃ x hx, diskTag z = Tag.standard p x hx :=
  (exists_ok z).choose_spec.1

public lemma diskTag_assoc (z : Pt p) :
    Associated (B z.val) (diskTag z).α :=
  (exists_ok z).choose_spec.2.1

public lemma diskTag_congr {z z' : Pt p}
    (h : Associated (B z.val) (B z'.val)) : diskTag z = diskTag z' := by
  have ha : Associated (B z.val) = Associated (B z'.val) :=
    funext fun _ => propext ⟨h.symm.trans, h.trans⟩
  have ho : OK z = OK z' := by
    unfold OK
    rw [ha]
  unfold diskTag
  congr

public lemma diskTag_base (p : Nat.Primes) (k : ℤ) :
    diskTag (p := p) ⟨_,good_base p k⟩ = Coil.hue p (some k) :=
  (exists_ok _).choose_spec.2.2 _ (B_base_assoc p k)

/-- Standard coordinate has exact norm, whichever representative chosen. -/
public lemma diskTag_coord_norm {z : Pt p} {x hx}
    (e : diskTag z = Tag.standard p x hx) :
    ‖x‖ = Real.exp (-v z.val) := by
  have h := diskTag_assoc z
  rw [e] at h
  rw [← norm_constant x]
  exact (unitBall.norm_eq_of_associated (h.symm.map constantCoeff)).trans
    (z.2.disk.coeff_norm.trans z.2.exp.symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub
