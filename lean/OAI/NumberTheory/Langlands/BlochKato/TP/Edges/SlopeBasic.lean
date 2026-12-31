module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Room
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Euler slopes: positivity and comparisons
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

namespace Polar

variable (m m' : Polar) (x y : I → P)

def PSD : Prop := ∀ z, 0 ≤ m.q z

def Smaller : Prop := ∀ z, m.q z ≤ m'.q z

lemma q_add : m.q (x + y) = m.q x + m.q y + 2*m.cross x y := by
  unfold q
  rw [m.add, m.symm x, m.symm y, m.add, m.add, m.symm y x]
  ring

private lemma cross_neg : m.cross (-x) y = -m.cross x y := by
  have e : m.cross 0 y = 0 := by simpa using m.add 0 0 y
  exact eq_neg_of_add_eq_zero_left (by rw [← m.add, neg_add_cancel, e])

private lemma cross_nsmul (n : ℕ) : m.cross (n • x) y = n * m.cross x y := by
  induction n with
  | zero => simpa using m.add 0 0 y
  | succ n ih => rw [succ_nsmul, m.add, ih, Nat.cast_succ, add_mul, one_mul]

lemma q_neg : m.q (-x) = m.q x := by
  unfold q
  rw [m.cross_neg, m.symm, m.cross_neg, neg_neg]

lemma q_sub : m.q (x - y) = m.q x + m.q y - 2*m.cross x y := by
  rw [sub_eq_add_neg, q_add, q_neg, m.symm, cross_neg, m.symm]
  ring

lemma q_nsmul (n : ℕ) : m.q (n • x) = n^2 * m.q x := by
  unfold q
  rw [m.cross_nsmul,m.symm,m.cross_nsmul]
  ring

variable {m m' x y}

lemma slope_le {a b c : ℝ} (h : ∀ n : ℕ, 0 < n → n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hb
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (a-b)))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr hb)] at hn
  linarith [h n (by exact_mod_cast hn.1)]

lemma Smaller.same (h : m.Smaller m') (hx : m.q x = m'.q x) (y) :
    m.cross x y = m'.cross x y := by
  have both (n : ℕ) := And.intro (h (n • x + y)) (h (n • x - y))
  simp only [q_add, q_sub, q_nsmul, hx, cross_nsmul] at both
  apply le_antisymm <;> apply slope_le (c := (m'.q y - m.q y) / 2) <;>
    intro n _ <;> linarith [both n]

lemma orthogonal
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ p : Polar, p.PSD ∧ p.Smaller m ∧ p.q x = m.q x ∧ p.q y = t * m.q y) :
    m.cross x y = 0 := by
  rw [m.symm]
  apply le_antisymm <;> apply slope_le (c := (m.q x + m.q y) / 2)
  all_goals
    intro n hn
    have a : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨p,g,s,r,u⟩ := h (n^2 : ℝ)⁻¹ (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ a))
    have c := And.intro (g (n • y + x)) (g (n • y - x))
    rw [q_add,q_sub,cross_nsmul,q_nsmul,r,u,
      mul_inv_cancel_left₀ (by positivity : (n^2 : ℝ) ≠ 0),
      p.symm y, s.same r, m.symm x] at c
    linarith

end Polar

variable {E : Point}

lemma Room.nonneg (X : Room E) : 0 ≤ X.size := ENNReal.toReal_nonneg

lemma Room.length (X : Room E) :
    E.length X = ENNReal.ofReal X.size :=
  (ENNReal.ofReal_toReal X.finite).symm

lemma Room.compare {X Y : Room E} (i : X →ₗ[E.R] Y) (hi : Function.Injective i) :
    X.size ≤ Y.size :=
  ENNReal.toReal_mono Y.finite (E.length_le_of_injective i hi)

variable [Division] [TorsionData]

lemma Canvas.Laws.psd {a : Canvas E} {G} (h : a.Laws G) : a.polar.PSD := by
  intro x
  refine Polar.slope_le (c := (a.X 0).size) (fun n _ => ?_)
  have hn : G ((n : ℚ) • Width.sq x) :=
    h.up h.zero (by rw [sub_zero]; exact (Width.nonneg_sq _).smul (by positivity))
  rw [mul_zero, add_comm]
  simpa only [h.size x n hn, Rat.cast_natCast] using
    (a.X ((n : ℚ) • Width.sq x)).nonneg

namespace Box

variable {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ]
  {b : Box E R Γ} {S : Slot E R Γ} {C A : I → Γ} {d : D} {U : Wid}

/-- Size of a split width is exactly the relative length. -/
theorem Proper.stamp_size {a : b.Plot} (h : Proper S C a)
    (e : b.At S C d U A) :
    E.h (b.W A : Set R) (S.Z A : Set R) = ENNReal.ofReal (a.X U).size := by
  let i := (b.W A).subtype
  have pre : i ⁻¹' (S.Z A : Set R) = a.stamp U A ⁻¹' {0} :=
    Set.ext fun x => (h.ker e x).symm
  have img : i '' Set.univ = (b.W A : Set R) := by simp [i]
  rw [← img, ← (E.equivar_linearMap i).h_preimage, pre,
    (E.equivar_linearMap _).h_preimage, Set.image_univ, (h.onto e).range_eq]
  exact (a.X U).length

variable [Lattice Γ]

namespace Atlas

variable (s : b.Atlas)

/-- Square slopes of the rectangle or slot pencil. -/
abbrev p (S : Slot E R Γ) (C : I → Γ) : Polar := (s.plot S C).polar

lemma psd (hs : b.Track S) (hc : b.Wide S C) :
    (s.p S C).PSD := (s.proper hs hc).toLaws.psd

lemma smaller (h : b.Valid) (hs : b.Track S) (hc : b.Wide S C) (le : C ≤ A) :
    (s.p S C).Smaller (s.p S A) := by
  intro x
  apply Polar.slope_le (c := ((s.plot S A).X 0).size)
  intro n _
  obtain ⟨i, -, hi⟩ := s.increase hs hc le
  have lc := s.proper hs hc
  have la := s.proper hs (h.wide hc le)
  have pos : Width.Nonneg ((n : ℚ) • Width.sq x - 0) := by
    rw [sub_zero]; exact (Width.nonneg_sq _).smul (by positivity)
  have cmp := Room.compare (i _) (hi _ (lc.up lc.zero pos))
  rw [lc.size x n (lc.up lc.zero pos), la.size x n (la.up la.zero pos), Rat.cast_natCast] at cmp
  exact (le_add_of_nonneg_left (Room.nonneg _)).trans (cmp.trans (add_comm ..).le)

lemma rect_size (h : b.Valid) (hc : b.Wide rect C) (e : b.At rect C d U A) :
    ((s.plot rect C).X U).size = b.volume A := by
  have k := (s.proper rectTrack hc).stamp_size e
  have nn : 0 ≤ b.volume A := by
    unfold volume
    have := h.rate_nn
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff (Room.nonneg _) nn).mp
    (k.symm.trans (h.volume A))

lemma slot_size (hs : b.SlotValid S) (hc : b.Wide S C) (e : b.At S C d U A) :
    ((s.plot S C).X U).size = b.slotVolume S A :=
  (ENNReal.ofReal_eq_ofReal_iff (Room.nonneg _) (hs.volume A e.wide).1).mp
    (((s.proper (.inr hs) hc).stamp_size e).symm.trans (hs.volume A e.wide).2)

end Atlas

end Box

end OAI.NumberTheory.Langlands.BlochKato.TP.Edges
