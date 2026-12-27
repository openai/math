module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Special.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Hull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus

open _root_.CategoryTheory CategoryTheory Limits

open Probe SharedCat Parity Weft _root_.HomologicalComplex HomologicalComplex
open scoped ENNReal

section Powers

variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]

lemma cheap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : elen (cokernel f) ≠ ∞) (hg : elen (cokernel g) ≠ ∞) :
    elen (cokernel (f ≫ g)) ≠ ∞ := by
  let q := cokernel.π (f ≫ g)
  have h : erk (g ≫ q) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (erk_le_erk_comp_add_elen_cokernel f (g ≫ q))
    rw [← Category.assoc, cokernel.condition, erk_zero, zero_add]
    exact hf
  rw [← erk_of_epi q]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h,hg⟩)
    (erk_le_erk_comp_add_elen_cokernel g q)

def Cheap (X : C) (f : X ⟶ X) : Prop :=
  Mono f ∧ elen (cokernel f) ≠ ∞

lemma powers (X : C) (p : ℕ) (h : Cheap X (p • 𝟙 X)) (k : ℕ) :
    Cheap X (p^k • 𝟙 X) := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul]
    refine ⟨inferInstance, ?_⟩
    rw [elen_of_isZero (isZero_cokernel_of_epi (𝟙 X))]
    simp
  | succ k ih =>
    have eq : p^k • (p • 𝟙 X) = (p^k • 𝟙 X) ≫ (p • 𝟙 X) := by
      rw [Preadditive.nsmul_comp, Category.id_comp]
    rw [pow_succ, mul_smul, eq]
    have := ih.1
    have := h.1
    exact ⟨inferInstance, cheap_comp _ _ ih.2 h.2⟩

end Powers

variable {P : Probe.{0}} [P.Saturated] {p : ℕ}
  {X : ℤ → P.RAb} {D : Ink X}

def units (p : ℕ) : Set (𝟭 P.RAb ⟶ 𝟭 P.RAb) :=
  {s | ∀ A, Adic.Complete p A → IsIso (s.app A)}

lemma flat (hc : Clean p D) (i : ℤ) :
    FlatIndex (units p) (homologyMap (Special.shift D p) i) :=
  Special.flat p D (fun j => (hc.terms j).tf) (hc.killed _ _) i
    (fun k => (powers _ _ ⟨(hc.terms i).tf,(hc.terms i).toll⟩ k).2)
    (fun k s => s.property _ (Adic.complete_of_killed k (Adic.Red.nsmul_id ..)))

/-! ## Summing the lengths by parity -/

lemma sum (Y : ℤ → P.RAb) (r : ZMod 2) :
    (tot Y r).entropy = ∑' i : Idx r, elen (Y i.1) :=
  -- As in entropy_tot_le
  (RAb.entropy_iso (limit.isoLimitCone ⟨_, RAb.piIsLimit _⟩)).trans
    (RAb.entropy_pi (fun i : Idx r => Y i.1))

def shifted (r t : ZMod 2) (h : r+1=t) : Idx r ≃ Idx t where
  toFun i := ⟨i.1+1, by simp [i.2,h]⟩
  invFun i := ⟨i.1-1, by simp [i.2,←h]⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

section
variable (s t : units (P:=P) p)

lemma sum_specialize (hc : Clean p D) (a b : ZMod 2) (h : a+1=b) :
    (tot ((Special.atZ D s.val).homology ·) a).entropy =
      (∑' i : Idx a, plus s.val (homologyMap (Special.shift D p) i.1)) +
      ∑' i : Idx b, minus s.val (homologyMap (Special.shift D p) i.1) := by
  rw [sum, ← (shifted a b h).tsum_eq, ← ENNReal.tsum_add]
  have complete j := (hc.terms j).complete
  have : ∀ i, IsIso (s.val.app (X i)) := fun i => s.property _ (complete i)
  exact tsum_congr (fun i => Special.length_specialize D p s.val complete i.1)

lemma cross_sum (hc : Clean p D) (a : ZMod 2) :
    (∑' i : Idx a, plus s.val (homologyMap (Special.shift D p) i.1)) +
      (∑' i : Idx a, minus t.val (homologyMap (Special.shift D p) i.1)) =
    (∑' i : Idx a, plus t.val (homologyMap (Special.shift D p) i.1)) +
      (∑' i : Idx a, minus s.val (homologyMap (Special.shift D p) i.1)) := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  exact tsum_congr (fun i => (flat hc i.1).cross s t)

private lemma interchange {a b c d e f g h : ℝ≥0∞}
    (p : a+d = e+h) (q : c+b = g+f) :
    a+b+(c+d) = e+f+(g+h) := by
  calc
    _ = (a+d)+(c+b) := by ac_rfl
    _ = _ := by rw [p, q]; ac_rfl

/-- Cross equality after splitting the Euler sums into positive and
negative parts, with infinities allowed. -/
theorem constant_cross (hc : Clean p D) :
    (tot ((Special.atZ D s.val).homology ·) 1).entropy +
      (tot ((Special.atZ D t.val).homology ·) 0).entropy =
    (tot ((Special.atZ D t.val).homology ·) 1).entropy +
      (tot ((Special.atZ D s.val).homology ·) 0).entropy := by
  rw [sum_specialize s hc 1 0 (by decide), sum_specialize t hc 0 1 (by decide),
    sum_specialize t hc 1 0 (by decide), sum_specialize s hc 0 1 (by decide)]
  exact interchange (cross_sum s t hc 1) (cross_sum t s hc 0)

/-- Euler length is independent of the evaluation point. -/
theorem constant_of_fined (hc : Clean p D)
    (hs : Fined (Special.atZ D s.val)) (ht : Fined (Special.atZ D t.val)) :
    ν (Special.atZ D s.val) = ν (Special.atZ D t.val) := by
  rw [ν, ν, sub_eq_sub_iff_add_eq_add, ← ENNReal.toReal_add (hs 1) (ht 0),
    ← ENNReal.toReal_add (ht 1) (hs 0), constant_cross s t hc]

end

public section

/-- Euler length is independent of the evaluation point (here 0 or 1),
for an integral pencil with suitably torsion cohomology. -/
theorem constant (p : Nat.Primes) (odd : p.val ≠ 2) {X : ℤ → P.RAb} (D : Ink X)
    (hc : Clean p D) (h0 : Fined D.sat0) (h1 : Fined D.sat1) :
    ν D.sat1 = ν D.sat0 := by
  have h : p.val.Coprime 2 := (Nat.coprime_primes p.2 Nat.prime_two).mpr odd
  let s : units (P:=P) p := ⟨𝟙 _, fun _ _ => inferInstanceAs (IsIso (𝟙 _))⟩
  let t : units (P:=P) p := ⟨𝟙 _ + 𝟙 _, fun A c => by
    change IsIso (𝟙 A + 𝟙 A)
    simpa only [two_smul] using c.isIso_coprime h⟩
  have a : Special.atZ D s.val = D.sat0 := by
    change D.complex _ (𝟙 _ - 𝟙 _) = _
    rw [sub_self]
  have b : Special.atZ D t.val = D.sat1 := by
    change D.complex _ (𝟙 _ + 𝟙 _ - 𝟙 _) = _
    rw [add_sub_cancel_right]
  rw [← b, ← a]
  exact constant_of_fined t s hc (b.symm ▸ h1) (a.symm ▸ h0)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus
