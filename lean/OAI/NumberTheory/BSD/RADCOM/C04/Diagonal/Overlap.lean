module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Stair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Local overlap estimate for the three-point argument

Use primal kernel cuts. In a duration interval, packets at depth y
have size (codimension) proportional to y. A small *dual* subcut D of
a packet of depth Y, containing the packet through depth Y−s, must
overlap significantly with a second packet at complementary depth z,
provided a contact hypothesis as in `contact_overlap`.

Normalize durations and depths to unit ranges. The main term in
the overlap bound is z times the size of D; the error is bounded by
a constant times s² (plus a term for nonzero age-step thickness).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Set

@[expose] public def unitCut (x : ℝ) : ℝ := min 1 (max x 0)

public theorem unitCut_of_mem {x : ℝ} (hx : x ∈ Icc 0 1) :
    unitCut x = x := by
  rw [unitCut, max_eq_left hx.1, min_eq_right hx.2]

universe u
variable {L : Type u} [Lattice L]

public structure LocalLaw (v : L → ℝ) (f p : ℝ → L) (B : L) (R : ℝ) : Prop where
  anti : Antitone p
  le (y) : p y ≤ B
  rate (y) {a} : a ∈ Icc 0 1 → growth v f B (p y) a = R * (a * unitCut y)

variable [IsModularLattice L]
variable {v : L → ℝ} {f p q : ℝ → L} {B D W : L} {R η : ℝ}

section
variable (l : Line v f B 1) (hR : 0 ≤ R)
include l hR

private theorem upper_area (hp : LocalLaw v f p B R) (hη : 0 ≤ η)
    (hW : W ≤ B) (hw : Barrier f p 1 (1 + η) W) :
    growth v f B W 1 ≤ R * (1/2 + η) := by
  have step y a b (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      growth v f B (p y) b - growth v f B (p y) a ≤ R * ((b - a) * max y 0) := by
    rw [hp.rate _ ⟨ha.trans hab, hb⟩, hp.rate _ ⟨ha, hab.trans hb⟩,
      ← mul_sub, ← sub_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)) hR
  have h := l.upper hw hR step (show (0 : ℝ) ∈ Icc _ _ from ⟨le_rfl, zero_le_one⟩)
  rw [l.zero (hW.trans l.base_le), max_eq_left (by linarith),
    max_eq_left (by linarith)] at h
  linear_combination h

/-- Projection lower bound in a staircase, for each of the two labels. -/
private theorem staircase_lower
    (hp : LocalLaw v f p B R) (hw : ∀ a ∈ Icc 0 1, W ≤ f a ⊔ p (1-a))
    {x z Y s : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) (hsY : s ≤ Y) (hY : Y + z = 1)
    (hbig : D ≤ p (Y-s)) (hsmall : p Y ≤ D)
    (hx : growth v f B D z = z * x) :
    z * x + R * ((Y^2 - s^2) / 2) ≤ growth v f B (W ⊔ D) 1 := by
  have h0 : growth v f B (W ⊔ D) z = z * x := by
    have hwz := hw z ⟨hz, by linarith⟩
    rw [show 1-z = Y by linarith] at hwz
    rw [← hx, growth, growth, sup_comm W D, ← sup_assoc,
      sup_of_le_left (hwz.trans (sup_le_sup le_rfl hsmall))]
  have step a b (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) d
      (hd : 0 ≤ d) (hdY : d ≤ Y-s) (hdb : d ≤ 1-b) :
      R * ((b-a)*d) ≤ growth v f B (W ⊔ D) b - growth v f B (W ⊔ D) a := by
    have hD := hbig.trans (hp.anti hdY)
    have hW := (hw b ⟨ha.trans hab, hb⟩).trans (sup_le_sup le_rfl (hp.anti hdb))
    have h := l.compare ha hab hb
      (inf_le_right.trans (sup_le hW (hD.trans le_sup_right)))
    rwa [hp.rate _ ⟨ha.trans hab, hb⟩, hp.rate _ ⟨ha, hab.trans hb⟩,
      unitCut_of_mem ⟨hd, by linarith⟩, ← mul_sub, ← sub_mul] at h
  have hzs : z+s ≤ 1 := by linarith
  have h1 := step z (z+s) hz (by linarith) hzs (Y-s)
    (by linarith) le_rfl (by linarith)
  have h2 := triangle_lower (growth v f B (W ⊔ D)) hzs R 1 hR
    (fun a b ha hab hb => step _ _ ((add_nonneg hz hs).trans ha) hab hb _
      (by linarith) (by linarith) le_rfl)
  rw [show 1-(z+s) = Y-s by linarith] at h2
  rw [h0] at h1
  linear_combination h1 + h2

end

variable [OrderBot L]

omit [IsModularLattice L] in
private theorem growth_one (hf : f 1 = ⊥) :
    growth v f B D 1 = v B - v D := by simp [growth, hf]

omit [OrderBot L] [IsModularLattice L] in
private theorem combine (l : Line v f B 1)
    (hW : W ≤ B) (hD : D ≤ B) {Q} (hQ : Q ≤ B) :
    v W + v (D ⊔ Q) ≤ v (W ⊔ D) + v (W ⊔ Q) := by
  have h1 := (sup_le hW hD).trans l.base_le
  have h2 := (sup_le hW hQ).trans l.base_le
  rw [← l.val (W ⊔ D)]
  exact add_le_add (l.mono (le_inf le_sup_left le_sup_left) (inf_le_left.trans h1))
    (l.mono (sup_le_sup le_sup_right le_sup_right) (sup_le h1 h2))

/-- Normalized local overlap estimate.

* `f a`: duration prefix kernel.
* `p y`, `q y`: packet kernels at depth y, relative to a base `B` (the
  kernel of the sub-packet we mod out to consider just one age grade).
* `R`: total length available on this grade of the duration interval.
* `η`: normalized age thickness of the grade.
* `hc`: at duration prefix a, packet q of depth 1−a lies in the
  triangle at p with threshold 1+η.
* `x` measures size of `D`, normalized so on duration prefix z its size
  is z·x. -/
public theorem contact_overlap
    (l : Line v f B 1) (hf : f 1 = ⊥) (hR : 0 ≤ R)
    (hp : LocalLaw v f p B R) (hq : LocalLaw v f q B R)
    (hη : 0 ≤ η)
    (hc : ∀ a ∈ Icc 0 1, Barrier f p 1 (1 + η) (f a ⊔ q (1-a)))
    {x z Y s : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) (hsY : s ≤ Y) (hY : Y + z = 1)
    (hbig : D ≤ p (Y-s)) (hsmall : p Y ≤ D)
    (hx : growth v f B D z = z * x) :
    z * x - R * (s^2 / 2 + η) ≤ v B - v (D ⊔ q z) := by
  apply le_of_mult_eps R
  intro ε he
  obtain ⟨t, ht⟩ := Stair.exists_good.{u} zero_le_one (1+η) he
  let W := B ⊓ t.cut f p
  have hWB : W ≤ B := inf_le_left
  have hw : Barrier f p 1 (1 + (η + ε)) W := by
    rw [← add_assoc]
    exact Barrier.inf (fun _ _ => inf_le_right.trans (hp.le _))
      (ht.barrier l.anti hp.anti)
  have hab {X} (hX : Barrier f p 1 (1+η) X) : W ≤ X :=
    inf_le_right.trans (ht.absorbs l.anti hp.anti (fun y => (hp.le y).trans l.base_le)
      (by simp [hf]) hX)
  have h0 := upper_area l hR hp (add_nonneg hη he.le) hWB hw
  have h1 := staircase_lower l hR hp
    (fun a ha => hab (Barrier.rect l.anti hp.anti ha (by linarith)))
    hz hs hsY hY hbig hsmall hx
  have hY0 := hs.trans hsY
  have hz1 : z ≤ 1 := by linarith
  have hx2 : growth v f B (q z) Y = Y * (R * z) := by
    rw [hq.rate _ ⟨hY0, by linarith⟩, unitCut_of_mem ⟨hz, hz1⟩, mul_left_comm]
  have h2 := staircase_lower l hR hq (fun a ha => hab (hc a ha))
    hY0 (le_refl 0) hz (by linarith) (by simp) le_rfl hx2
  have h3 := combine l hWB (hbig.trans (hp.le _)) (hq.le z)
  rw [growth_one hf] at h0 h1 h2
  linear_combination h0 + h1 + h2 + h3 - R * (Y + z + 1) / 2 * hY

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
