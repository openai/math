module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Natural

/-!
# Division by point sections

Vanishing jets are equivalent to divisibility by powers of point sections,
including simultaneously at any finite set of disjoint points.

All over local base. This reduces to the single-point Cartier divisor
sequence at H⁰, here isolated as the task `OAI.NumberTheory.BSD.RADCOM.JetDivision`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG

variable {A : Type} [CommRing A]

namespace AG.Space
variable {X : Space A}

/-- Cancellable section (on sections of any line). -/
structure Monic (X : Space A) (s : X.Fn) : Prop where
  isSection : ∃ L : Line X, s ∈ L.sects
  eq_zero {L : Line X} {t : X.Fn} : t ∈ L.sects → s*t=0 → t=0

namespace Monic

variable {s t : X.Fn}

theorem cancel (h : X.Monic s) {L : Line X} {a b : X.Fn}
    (ha : a ∈ L.sects) (hb : b ∈ L.sects) (e : s*a = s*b) : a = b := by
  rw [← sub_eq_zero]
  apply h.eq_zero (L.sects.sub_mem ha hb)
  rw [mul_sub,e,sub_self]

theorem one : X.Monic 1 :=
  ⟨⟨_, Line.one_mem⟩, fun _ e => by simpa using e⟩

theorem mul (hs : X.Monic s) (ht : X.Monic t) : X.Monic (s*t) := by
  obtain ⟨_,hs'⟩ := hs.isSection
  obtain ⟨_,ht'⟩ := ht.isSection
  exact ⟨⟨_, Line.mul_mem hs' ht'⟩, fun hu e =>
    ht.eq_zero hu (hs.eq_zero (Line.mul_mem ht' hu) (by rwa [← mul_assoc]))⟩

theorem pow (hs : X.Monic s) (n : ℕ) : X.Monic (s^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

theorem prod {ι : Type*} (S : Finset ι) {f : ι → X.Fn}
    (h : ∀ i ∈ S, X.Monic (f i)) : X.Monic (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

end Monic
end AG.Space

class JetDivision : Prop where
  monic : ∀ {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    (P : E.Proj A), (E.X A).Monic (E.zAt P)
  divide : ∀ {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    (P : E.Proj A) {L : Line (E.X A)} {s}, s ∈ L.sects → @s (LR.self A) P = 0 →
      ∃ t ∈ (L-E.thetaAt P).sects, s = E.zAt P * t

namespace Curve

open IsLocalRing

variable [IsLocalRing A] {E : Curve} [E.Smooth A]
  {P Q : E.Proj A} {r : ℕ} {L : Line (E.X A)} {s : (E.X A).Fn}

theorem zAt_self_apply : E.zAt P (R := LR.self A) Q = (Q-P).z := by
  rw [zAt_apply]
  change (_ - P.map (RingHom.id A)).z = _
  rw [Proj.map_id]

theorem isUnit_z_sub :
    IsUnit (Q-P).z ↔ Q.map (residue A) ≠ P.map (residue A) := by
  have := E.smooth_map (residue A)
  rw [← residue_ne_zero_iff_isUnit, Proj.map_z, Proj.factor_eq_one_of_local]
  simp [sub_eq_zero]

theorem isUnit_jet_zAt :
    IsUnit (E.jet Q 0 (E.zAt P)) ↔ Q.map (residue A) ≠ P.map (residue A) := by
  rw [(associated_jet_zero Q (E.zAt_mem P)).isUnit_iff, zAt_self_apply, isUnit_z_sub]

theorem isUnit_jet_zAt_pow (hne : Q.map (residue A) ≠ P.map (residue A)) (r : ℕ) :
    IsUnit (E.jet Q 0 (E.zAt P^r)) := by
  have h := (van_zero_order (P := Q) (s := E.zAt P)).jet_pow r
  rw [zero_mul] at h
  rw [h]
  exact (isUnit_jet_zAt.mpr hne).pow r

variable [JetDivision]

theorem monic_zAt (P : E.Proj A) : (E.X A).Monic (E.zAt P) := JetDivision.monic P

theorem Van.divide (h : E.Van P r s) (hs : s ∈ L.sects) :
    ∃ t ∈ (L - r • E.thetaAt P).sects, s = E.zAt P ^ r * t := by
  induction r generalizing s L with
  | zero => exact ⟨s, by simpa, by simp⟩
  | succ r ih =>
    obtain ⟨u,hu,rfl⟩ := JetDivision.divide P hs ((van_one_iff_eval P hs).mp (h.mono (by omega)))
    have hv : E.Van P r u := by
      apply (van_zAt_pow_mul_iff (r := 1)).mp
      simpa [add_comm 1] using h
    obtain ⟨t,ht,rfl⟩ := ih hv hu
    rw [sub_sub, add_comm] at ht
    exact ⟨t, by rwa [succ_nsmul], by rw [pow_succ',mul_assoc]⟩

theorem van_iff_dvd (hs : s ∈ L.sects) :
    E.Van P r s ↔ E.zAt P ^ r ∣ s :=
  ⟨fun h => let ⟨t,_,e⟩ := h.divide hs; ⟨t,e⟩,
   by rintro ⟨t,rfl⟩; exact van_zAt_pow.mul_right t⟩

theorem divide_many {ι : Type*} (P : ι → E.Proj A)
    (hinj : Function.Injective fun i => (P i).map (residue A))
    (r : ι → ℕ) (S : Finset ι) (hs : s ∈ L.sects)
    (h : ∀ i ∈ S, E.Van (P i) (r i) s) :
    ∃ t ∈ (L - ∑ i ∈ S, r i • E.thetaAt (P i)).sects,
      s = (∏ i ∈ S, E.zAt (P i) ^ r i) * t := by
  classical
  induction S using Finset.induction_on generalizing L s with
  | empty => exact ⟨s, by simpa, by simp⟩
  | @insert i S hi ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨u, hu, rfl⟩ := h.1.divide hs
    have hv (j) (hj : j ∈ S) : E.Van (P j) (r j) u :=
      (van_mul_of_isUnit_left (isUnit_jet_zAt_pow (hinj.ne (ne_of_mem_of_not_mem hj hi)) _)).mp
        (h.2 j hj)
    obtain ⟨t, ht, rfl⟩ := ih hu hv
    rw [sub_sub] at ht
    exact ⟨t, by rwa [Finset.sum_insert hi], by rw [Finset.prod_insert hi,mul_assoc]⟩

theorem divide_many_field {F : Type} [Field F] [E.Smooth F] {L : Line (E.X F)}
    {s : (E.X F).Fn} {ι : Type*} (P : ι → E.Proj F) (hinj : Function.Injective P)
    (r : ι → ℕ) (S : Finset ι) (hs : s ∈ L.sects)
    (h : ∀ i ∈ S, E.Van (P i) (r i) s) :
    ∃ t ∈ (L - ∑ i ∈ S, r i • E.thetaAt (P i)).sects,
      s = (∏ i ∈ S, E.zAt (P i) ^ r i) * t :=
  divide_many P ((Proj.map_injective (residue F).injective).comp hinj) r S hs h

end Curve
end OAI.NumberTheory.BSD.RADCOM
