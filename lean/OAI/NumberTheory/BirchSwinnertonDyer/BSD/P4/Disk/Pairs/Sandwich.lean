module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Control

/-!
# Comparing lattices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

/-- The lattice of B is contained in that of A, and contains d times it. -/
structure Sandwich (f : R →+* S) (d : S) (A B : MIso ι ι S) : Prop where
  upper : (A.inv * B.val).Descends f
  lower : (d • (B.inv * A.val)).Descends f

namespace Sandwich

variable {f : R →+* S} {d e : S} {A B C : MIso ι ι S}

lemma trans (h : Sandwich f d A B) (k : Sandwich f e B C) :
    Sandwich f (e * d) A C := by
  constructor
  · simpa only [Matrix.mul_assoc, B.val_inv_mul] using h.upper.mul k.upper
  · have t := k.lower.mul h.lower
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, B.val_inv_mul, smul_smul] at t
    exact t

lemma compare (h : Sandwich f d A B) (k : Sandwich f e A C) :
    (d • (B.inv * C.val)).Descends f := by
  simpa only [Matrix.smul_mul, Matrix.mul_assoc, A.val_inv_mul] using h.lower.mul k.upper

lemma of_same (h : A.SameLattice f B) : Sandwich f 1 A B :=
  ⟨h.val, by rw [one_smul]; exact h.symm.val⟩

lemma replace_right (h : Sandwich f d A B) (k : B.SameLattice f C) :
    Sandwich f d A C := by simpa only [one_mul] using h.trans (of_same k)


lemma replace_left (h : Sandwich f d B C) (k : A.SameLattice f B) :
    Sandwich f d A C := by simpa only [mul_one] using (of_same k).trans h

lemma increase {d e : R} (h : Sandwich f (f d) A B) (le : d ∣ e) :
    Sandwich f (f e) A B := by
  obtain ⟨z,rfl⟩ := le
  rw [mul_comm,map_mul]
  exact ⟨h.upper,by rw [← smul_smul]; exact h.lower.smul ⟨_,rfl⟩⟩

lemma any_of_same (h : A.SameLattice f B) (d : R) : Sandwich f (f d) A B :=
  ⟨h.val,h.symm.val.smul ⟨_,rfl⟩⟩

lemma same (inj : Function.Injective f) {d : R}
    (h : Sandwich f (f d) A B) (hd : IsUnit d) : A.SameLattice f B := by
  have k := h.increase (isUnit_iff_dvd_one.mp hd) |>.lower
  rw [map_one,one_smul] at k
  exact MIso.Descends.of_injective inj h.upper k

lemma transport {f' : T →+* U} (h : Sandwich f d A B) (g : S →+* U)
    (hg : ∀ M : Matrix ι ι S, M.Descends f → (M.map g).Descends f') :
    Sandwich f' (g d) (A.map g) (B.map g) := by
  constructor
  · simpa only [Matrix.map_mul] using! hg _ h.upper
  · simpa only [scaleMap, Matrix.map_mul] using! hg _ h.lower

lemma reflect {f' : T →+* U} (g : S →+* U)
    (hg : ∀ M : Matrix ι ι S, (M.map g).Descends f' → M.Descends f)
    (h : Sandwich f' (g d) (A.map g) (B.map g)) :
    Sandwich f d A B := by
  constructor
  · apply hg; rw [Matrix.map_mul]; exact h.upper
  · apply hg; rw [scaleMap, Matrix.map_mul]; exact h.lower

end Sandwich

end

lemma Sandwich.map_phi {p : ℕ} [Fact p.Prime] {C : Type} [Field C]
    {V : ValuationSubring C} {d : W p C} {A B : MIso ι ι (W p C)}
    (h : Sandwich (wi V) d A B) :
    Sandwich (wi V) (phi d) (A.map phi) (B.map phi) :=
  h.transport phi fun _ k => desc_phi _ k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
