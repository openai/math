module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerSoft
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Grading compares corner prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter
open scoped Topology ENNReal

namespace Corner

variable {K : WordKit} {X Y Z : Word} {h : K.Height} (c : Choice h)

variable {t : ℝ≥0∞}

private theorem step (x : P K X) (p : Piece (h Y)) (f : (X.pair Y).Ar Z) (ht : t ≠ ∞) :
    p.n * soft (h Z) t (K.cyl f (pair x p.cell)) =
      soft (h Z) t (K.cyl f (K.cyl (X.inl Y) x)) := by
  have e : pair x (⊤ : P K Y) = K.cyl (X.inl Y) x := by simp [pair]
  rw [← e]
  apply p.average (fun y => soft (h Z) t (K.cyl f (pair x y)))
  refine ⟨fun _ => finite _ _ ht _, ?_⟩
  intro y z hd hy hz
  let g := (X.inr Y).seq f
  have le (w) : K.cyl f (pair x w) ≤ K.cyl g w := by
    rw [K.cyl_seq]
    exact (K.cyl f).mono inf_le_right
  have flat {w : P K Y} (hw : h Y w = 0) : h Z (K.cyl g w) = 0 :=
    nonpos_iff_eq_zero.mp ((h.cyl_le ..).trans hw.le)
  rw [pair_sup, RawPP.Hom.app_sup]
  refine soft_add _ _ (le y) (le z) ?_ (flat hy) (flat hz)
  rw [disjoint_iff, ← RawPP.Hom.app_inf, hd.eq_bot, RawPP.Hom.app_bot]

theorem pad_soft_cyl (x : P K X) (l) (f : (extend X l).Ar Z) (ht : t ≠ ∞) :
    scale c l * soft (h Z) t (K.cyl f (pad c l x)) =
      soft (h Z) t (K.cyl f (K.cyl (emb X l) x)) := by
  induction l with
  | nil =>
    change X.Ar Z at f
    change (↑(1:ℕ) : ℝ≥0∞) * soft _ _ (K.cyl f x) =
      soft _ _ (K.cyl f (K.cyl X.refl x))
    rw [K.cyl_refl, Nat.cast_one, one_mul]
  | cons a l ih =>
    let i := (extend X l).inl (.leaf a)
    change ((extend X l).pair (.leaf a)).Ar Z at f
    change (_:ℝ≥0∞) * soft _ _ (K.cyl f (pair (pad c l x) (c a).cell)) =
      soft _ _ (K.cyl f (K.cyl ((emb X l).seq i) x))
    rw [scale, Nat.cast_mul, mul_assoc, step _ _ _ ht, ← K.cyl_seq, ih,
        K.cyl_seq i f, K.cyl_seq (emb X l)]

theorem pad_soft (x : P K X) (l) (ht : t ≠ ∞) :
    scale c l * soft (h _) t (pad c l x) =
      soft (h _) t (K.cyl (emb X l) x) := by
  simpa only [K.cyl_refl] using pad_soft_cyl c x l (extend X l).refl ht

theorem canPay_iff_soft (allowed : List Tag → Prop) (x : P K X) (v : ℝ≥0∞) :
    CanPay c allowed x v ↔ ∀ b > v, ∀ t : ℝ≥0∞, t ≠ ∞ →
      ∃ l, allowed l ∧ soft (h _) t (K.cyl (emb X l) x) < b := by
  constructor
  · intro can b hb t ht
    obtain ⟨a,ha,ε,hε,H⟩ := cheap hb ht
    obtain ⟨l,hl,y,_,hd,hp⟩ := can ε hε a ha
    have h0 := H _ _ hd hp
    rw [mul_left_comm t, ← mul_add] at h0
    refine ⟨l, hl, ?_⟩
    rw [← pad_soft c x l ht]
    exact lt_of_le_of_lt (mul_le_mul_right (soft_le ..) _) h0
  · intro H ε hε b hb
    obtain ⟨a,ha,t,ht,h0⟩ := expensive hb hε
    obtain ⟨l,ha',hl⟩ := H a ha t ht
    rw [← pad_soft c x l ht] at hl
    obtain ⟨y,hy,hy'⟩ := clip _ _ _ _ (le_cap c x l) (cap_flat c l)
      (ENNReal.natCast_ne_top _) hl
    exact ⟨l,ha',y,hy,h0 _ _ hy'⟩

end Corner
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
