module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Interchange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualWeil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.GmUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors

/-!
# Cross ratio on a biextension

Given frames x over (a, n b) and y over (n a, b), and an auxiliary
frame z over (a, b), we form

  ( x / [n]₂ z ) / ( y / [n]₁ z ).

Independent of z, this is biadditive in the two directions, and
specializes to the Weil pairing of our convention on torsion.

To express well-formedness, it is convenient to work directly with
the predicate that a unit is such a cross ratio.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid

variable {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
variable (P : FrameGrid R A B)

/-- c is the cross ratio of x and y at level n. -/
def IsCross (n : ℕ) (x y : P.E) (c : Rˣ) : Prop :=
  ∃ (z : P.E) (r s : Rˣ), x = r • P.v.mul n z ∧ y = s • P.h.mul n z ∧ c = r / s

/-- Cross ratio (when defined). -/
def cross (n : ℕ) (x y : P.E) : Rˣ :=
  Classical.epsilon (P.IsCross n x y)

lemma isCross_smul (n : ℕ) (z : P.E) (r s : Rˣ) :
    P.IsCross n (r • P.v.mul n z) (s • P.h.mul n z) (r / s) :=
  ⟨z, r, s, rfl, rfl, rfl⟩

lemma isCross_ratio (n : ℕ) {x y z : P.E}
    (hx : P.snd x = n • P.snd y)
    (hy : P.fst y = n • P.fst x)
    (ha : P.fst z = P.fst x) (hb : P.snd z = P.snd y) :
    P.IsCross n x y (P.ratio x (P.v.mul n z) / P.ratio y (P.h.mul n z)) := by
  refine ⟨z, _, _, ?_, ?_, rfl⟩
  · exact (P.ratio_smul (by simp [ha]) (by simp [hx, hb])).symm
  · exact (P.ratio_smul (by simp [hy, ha]) (by simp [hb])).symm

namespace IsCross

variable {P} {n : ℕ} {x y x' y' : P.E} {c c' : Rˣ}

lemma fst (h : P.IsCross n x y c) : P.fst y = n • P.fst x := by
  obtain ⟨z, r, s, rfl, rfl, rfl⟩ := h
  simp

lemma snd (h : P.IsCross n x y c) : P.snd x = n • P.snd y := by
  obtain ⟨z, r, s, rfl, rfl, rfl⟩ := h
  simp

lemma flip (h : P.IsCross n x y c) : P.flip.IsCross n y x c⁻¹ := by
  obtain ⟨z, r, s, rfl, rfl, rfl⟩ := h
  exact ⟨z, s, r, rfl, rfl, inv_div ..⟩

lemma of_flip (h : P.flip.IsCross n y x c⁻¹) : P.IsCross n x y c := by
  rw [← inv_inv c]
  exact h.flip

lemma unique (h : P.IsCross n x y c) (h' : P.IsCross n x y c') :
    c = c' := by
  obtain ⟨z, r, s, rfl, rfl, rfl⟩ := h
  obtain ⟨z', r', s', hx, hy, rfl⟩ := h'
  obtain ⟨t, rfl, _⟩ := P.torsor (x := z') (y := z)
    (by simpa using congrArg P.fst hx.symm) (by simpa using congrArg P.snd hy.symm)
  rw [v_mul_smul, ← mul_smul] at hx
  rw [h_mul_smul, ← mul_smul] at hy
  rw [P.smul_injective _ hx, P.smul_injective _ hy, mul_div_mul_right_eq_div]

lemma cross (h : P.IsCross n x y c) : P.cross n x y = c :=
  (Classical.epsilon_spec (p := P.IsCross n x y) ⟨_, h⟩).unique h

lemma hadd (h : P.IsCross n x y c) (h' : P.IsCross n x' y' c')
    (e : P.snd y = P.snd y') :
    P.IsCross n (P.h.add x x') (P.h.add y y') (c * c') := by
  obtain ⟨z, r, s, rfl, rfl, rfl⟩ := h
  obtain ⟨z', r', s', rfl, rfl, rfl⟩ := h'
  have hz : P.snd z = P.snd z' := by simpa using e
  rw [P.h_add_smul _ _ (by simp [hz]), P.h_add_smul _ _ (by simp [hz]),
      ← P.vmul_hadd _ hz, ← P.h.mul_add _ hz, div_mul_div_comm]
  apply isCross_smul

lemma vadd (h : P.IsCross n x y c) (h' : P.IsCross n x' y' c')
    (e : P.fst x = P.fst x') :
    P.IsCross n (P.v.add x x') (P.v.add y y') (c * c') := by
  apply of_flip
  rw [mul_inv]
  exact h.flip.hadd h'.flip e

lemma pow_eq_ratio (h : P.IsCross n x y c) :
    c ^ n = P.ratio (P.h.mul n x) (P.v.mul n y) := by
  obtain ⟨z, r, s, rfl, rfl, rfl⟩ := h
  rw [div_pow, h_mul_smul, v_mul_smul, zpow_natCast, zpow_natCast, hmul_vmul]
  exact P.eq_ratio _ (by rw [← mul_smul, div_mul_cancel])

lemma changeLevel {m : ℕ} (h : P.IsCross (n * m) x y c) :
    P.IsCross n (P.h.mul m x) (P.v.mul m y) (c ^ m) := by
  obtain ⟨z, r, s, rfl, rfl, rfl⟩ := h
  refine ⟨P.h.mul m (P.v.mul m z), r ^ m, s ^ m, ?_, ?_, div_pow ..⟩
  · rw [h_mul_smul, zpow_natCast, ← hmul_vmul, P.v.mul_mul, Nat.cast_mul]
  · rw [v_mul_smul, zpow_natCast, P.h.mul_mul, Nat.cast_mul, hmul_vmul]

end IsCross

lemma isCross_hzero (n : ℕ) (b : B) (r : Rˣ) :
    P.IsCross n (r • P.h.zero (n • b)) (P.h.zero b) r := by
  simpa using P.isCross_smul n (P.h.zero b) r 1

lemma isCross_vzero (n : ℕ) (a : A) (r : Rˣ) :
    P.IsCross n (P.v.zero a) (r • P.v.zero (n • a)) r⁻¹ :=
  (P.flip.isCross_hzero n a r).flip

lemma isCross_weil (n : ℕ) (z : P.E)
    (ha : n • P.fst z = 0) (hb : n • P.snd z = 0) :
    P.IsCross n (P.v.zero (P.fst z)) (P.h.zero (P.snd z)) (P.weil n z) := by
  unfold weil
  rw [← inv_div_inv]
  refine ⟨z, _, _, ?_, ?_, rfl⟩
  · exact (inv_smul_eq_iff.mpr (P.ratio_smul (by simp) (by simp [hb])).symm).symm
  · exact (inv_smul_eq_iff.mpr (P.ratio_smul (by simp [ha]) (by simp)).symm).symm

end FrameGrid

namespace Biext

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {G H : GS R} (P : Biext G H) {f : R →+* S} {g : R →+* T} {n : ℕ}

lemma isCross_map (i : S →+* T) (e : i.comp f = g)
    {x y} {c} (h : (P.obj f).IsCross n x y c) :
    (P.obj g).IsCross n (P.map i e x) (P.map i e y) (Units.map i.toMonoidHom c) := by
  obtain ⟨z, r, s, rfl, rfl, rfl⟩ := h
  rw [map_div, map_smul, map_smul, map_v_mul, map_h_mul]
  apply FrameGrid.isCross_smul

variable [IsLocalRing S]

lemma isCross {x y}
    (hx : (P.obj f).snd x = n • (P.obj f).snd y)
    (hy : (P.obj f).fst y = n • (P.obj f).fst x) :
    (P.obj f).IsCross n x y ((P.obj f).cross n x y) := by
  let z := P.pick ((P.obj f).fst x) ((P.obj f).snd y)
  exact Classical.epsilon_spec
    ⟨_, (P.obj f).isCross_ratio n (z := z) hx hy (by simp [z]) (by simp [z])⟩

lemma isCross_weil {a : G.pt f} {b : H.pt f}
    (ha : n • a = 0) (hb : n • b = 0) :
    (P.obj f).IsCross n ((P.obj f).v.zero a) ((P.obj f).h.zero b) (P.weil f n a b) := by
  simpa [weil] using (P.obj f).isCross_weil n (P.pick a b)
    (by simpa) (by simpa)

end Biext

namespace GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {H : GS R} {f : R →+* S}
variable {ι : Type} [Fintype ι] (q : ι → H.pts R)

/-- Division point for a linear combination. -/
def DividesPoints (n : ℕ) (m : ι → ℤ) (y : H.pt f) : Prop :=
  n • y = ∑ i, m i • H.map f rfl (q i)

lemma dividesPoints_zero (n : ℕ) (y : H.pt f) :
    DividesPoints q n 0 y ↔ n • y = 0 := by simp [DividesPoints]

lemma dividesPoints_single (n : ℕ) [DecidableEq ι] (i : ι) (y : H.pt f) :
    DividesPoints q n (Pi.single i 1) y ↔ n • y = H.map f rfl (q i) := by
  simp [DividesPoints, Pi.single_apply]

lemma dividesPoints_iff (n : ℕ) (m : ι → ℤ) (y : H.pt f) :
    DividesPoints q n m y ↔ n • y = H.map f rfl (∑ i, m i • q i) := by
  rw [DividesPoints, map_sum]
  simp only [map_zsmul]

namespace DividesPoints

variable {q} {n k : ℕ} {m m' : ι → ℤ} {y y' : H.pt f}

lemma add (h : DividesPoints q n m y) (h' : DividesPoints q n m' y') :
    DividesPoints q n (m + m') (y + y') := by
  rw [DividesPoints, smul_add, h, h']
  simp [add_smul, Finset.sum_add_distrib]

lemma smul_right (h : DividesPoints q (n * k) m y) :
    DividesPoints q n m (k • y) := by
  rw [DividesPoints, ← mul_smul]
  exact h

lemma map (h : DividesPoints q n m y) {g : R →+* T} (j : S →+* T) (e : j.comp f = g) :
    DividesPoints q n m (H.map j e y) := by
  subst g
  rw [dividesPoints_iff] at *
  rw [← map_nsmul, h]
  exact H.map_map _ _ _ _ _

end DividesPoints

end GS

namespace Biext

open GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {G H : GS R} (P : Biext G H) {f : R →+* S}
variable {ι : Type} [Fintype ι] (q : ι → H.pts R)

/-- Cross ratio for the Bloch extension. Used for x in n-torsion and
y dividing a combination above m, over a local ring S. -/
def blochPair (n : ℕ) (x : (P.bloch q).pt f) (m : ι → ℤ) (y : H.pt f) :
    (Gm R).pt f :=
  Gm.unit.symm ((P.obj f).cross n (x.eval m) ((P.obj f).h.zero y))

variable {n : ℕ} {m m' : ι → ℤ} {x x' : (P.bloch q).pt f} {y y' : H.pt f}

lemma blochPair_eq {z : (Gm R).pt f}
    (h : (P.obj f).IsCross n (x.eval m) ((P.obj f).h.zero y) (Gm.unit z)) :
    P.blochPair q n x m y = z :=
  Gm.unit.injective h.cross

lemma blochPair_torus (t) (hy : DividesPoints q n m y) :
    P.blochPair q n ((P.blochIncl q).app f t) m y = ∑ i, m i • t i := by
  apply blochPair_eq
  rw [blochIncl_eval, ← hy]
  apply FrameGrid.isCross_hzero

lemma nsmul_base_eq_zero (hx : n • x = 0) : n • x.base = 0 := by
  rw [← bloch_base_nsmul, hx, bloch_base_zero]

variable [IsLocalRing S]

lemma isCross_blochPair (hx : n • x = 0) (hy : DividesPoints q n m y) :
    (P.obj f).IsCross n (x.eval m) ((P.obj f).h.zero y)
      (Gm.unit (P.blochPair q n x m y)) := by
  apply isCross
  · rw [FrameGrid.BlochPt.snd_eval, FrameGrid.snd_h_zero]
    exact Eq.symm hy
  · rw [FrameGrid.fst_h_zero, FrameGrid.BlochPt.fst_eval,
        P.nsmul_base_eq_zero q hx]

lemma blochPair_add (hx : n • x = 0) (hx' : n • x' = 0) (hy : DividesPoints q n m y) :
    P.blochPair q n (x + x') m y =
      P.blochPair q n x m y + P.blochPair q n x' m y := by
  apply blochPair_eq
  have := (P.isCross_blochPair q hx hy).hadd (P.isCross_blochPair q hx' hy) rfl
  simpa [bloch_add_eval] using this

lemma blochPair_add_right (hx : n • x = 0)
    (hy : DividesPoints q n m y) (hy' : DividesPoints q n m' y') :
    P.blochPair q n x (m + m') (y + y') =
      P.blochPair q n x m y + P.blochPair q n x m' y' := by
  apply blochPair_eq
  have := (P.isCross_blochPair q hx hy).vadd (P.isCross_blochPair q hx hy') (by simp)
  simpa using this

lemma blochPair_weil (hx : n • x = 0) (hy : n • y = 0) :
    Gm.unit (P.blochPair q n x 0 y) = P.weil f n x.base y := by
  rw [blochPair, Equiv.apply_symm_apply, FrameGrid.BlochPt.eval_zero]
  exact (P.isCross_weil (P.nsmul_base_eq_zero q hx) hy).cross

lemma blochPair_level {k : ℕ}
    (hx : (n * k) • x = 0) (hy : DividesPoints q (n * k) m y) :
    P.blochPair q n (k • x) m (k • y) = k • P.blochPair q (n * k) x m y := by
  apply blochPair_eq
  simpa using (P.isCross_blochPair q hx hy).changeLevel

lemma blochPair_map {g : R →+* T} (i : S →+* T) (e : i.comp f = g)
    (hx : n • x = 0) (hy : DividesPoints q n m y) :
    P.blochPair q n ((P.bloch q).map i e x) m (H.map i e y) =
      (Gm R).map i e (P.blochPair q n x m y) := by
  apply blochPair_eq
  simpa using P.isCross_map i e (P.isCross_blochPair q hx hy)

/-- A division point above m gives a character. -/
def blochChar (hy : DividesPoints q n m y) :
    ntors ((P.bloch q).pt f) n →+ (Gm R).pt f :=
  AddMonoidHom.mk' (fun x => P.blochPair q n x m y)
    (fun x x' => P.blochPair_add q (ntors.smul_val x) (ntors.smul_val x') hy)

lemma blochChar_apply (hy : DividesPoints q n m y) (z) :
    P.blochChar q hy z = P.blochPair q n z m y := rfl

end Biext

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
