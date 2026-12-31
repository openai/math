module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.TensorStrip

/-!
# Generating lattices by thin strips

In a specialization, a lattice "wins" an offer if it dominates the strip on a
given cut up to a given level (with some sufficiently low floor). Dually, we
say a lattice is "offered" by a collection of offers if at every uniform depth
it is below a finite sup of the strips.

Both relations pass to tensor products. This allows bounding integrality or
budgets on tensor products of modified lattices by a check on offers. The
generator cuts need not be rational.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac
open Place

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good] {A B : R.Bundle}

/-- Lattice dominates a thin strip (with sufficiently low floor). -/
def Wins (x : v.Lat A) (t : ℝ) (X : A.Cut) : Prop := ∃ a, s.strip a t A X ≤ x

/-- For every depth h, lattice lies below a finite (nonempty) sup of
offered strips of depth h. Stated in terms of down-closed sup-closed predicates. -/
def Offered (x : v.Lat A) (offer : ℝ → A.Cut → Prop) : Prop :=
  ∀ (P : v.Lat A → Prop),
    (∀ z y, z ≤ y → P y → P z) → (∀ y z, P y → P z → P (y ⊔ z)) →
    ∀ h : ℝ, (∀ t X, offer t X → P (s.strip (t - h) t A X)) → P x


variable {x x' : v.Lat A} {y : v.Lat B} {a b t u : ℝ} {X X' : A.Cut} {Y : B.Cut}

theorem strip_mono_left (h : a ≤ b) : s.strip a t A X ≤ s.strip b t A X := by
  rcases le_total b t with ht | ht
  · rw [← s.strip_sup_scalar h ht]
    exact le_sup_left
  · rw [s.strip_of_ge b t A X ht]
    exact s.strip_upper _ _ _ _

theorem strip_mono_right (h : t ≤ u) : s.strip a t A X ≤ s.strip a u A X := by
  rcases le_total a t with ht | ht
  · rw [← s.strip_inf_scalar ht h]
    exact inf_le_left
  · exact (s.strip_upper _ _ _ _).trans
      ((Lat.scalar_mono (le_min ht h)).trans (s.strip_lower _ _ _ _))

variable {s}

theorem Wins.strip_le (w : s.Wins x t X) (h : v.scalarLat A a ≤ x) : s.strip a t A X ≤ x := by
  obtain ⟨b,hb⟩ := w
  rcases le_total a b with ha | ha
  · exact (s.strip_mono_left ha).trans hb
  rcases le_total a t with ht | ht
  · rw [← s.strip_sup_scalar ha ht]
    exact sup_le hb h
  · exact (s.strip_upper _ _ _ _).trans ((Lat.scalar_mono ht).trans h)

theorem Wins.mono (w : s.Wins x t X) (hx : x ≤ x') (ht : u ≤ t) (h : X' ≤ X) :
    s.Wins x' u X' := by
  obtain ⟨a,ha⟩ := w
  exact ⟨a, (s.monotone_strip a u A h).trans ((s.strip_mono_right ht).trans (ha.trans hx))⟩


theorem wins_bot : s.Wins x t ⊥ := by
  obtain ⟨a,ha⟩ := x.exists_scalar_le
  refine ⟨a, ?_⟩
  rw [strip_bot]
  exact (Lat.scalar_mono (min_le_left _ _)).trans ha

theorem wins_top : s.Wins x t ⊤ ↔ v.scalarLat A t ≤ x := by
  simp [Wins]

theorem Wins.shift (w : s.Wins x t X) (d : ℝ) : s.Wins (BT.shift x d) (t + d) X := by
  obtain ⟨a,ha⟩ := w
  exact ⟨a + d, s.shift_strip a t d A X ▸ shift_mono_left d ha⟩


theorem sup_tensor_strip_eq (s : Specialization v) [s.Good] (A B : R.Bundle)
    (t u : ℝ) {d : ℝ} (hd : 0 ≤ d) (X : A.Cut) (Y : B.Cut) :
    (s.strip (t-d) t A X).tensor (s.strip (u-d) u B Y) ⊔
        v.scalarLat (A.tensor B) (t + u - d) =
      s.strip (t + u - d) (t + u) (A.tensor B) (X.tensor Y) := by
  have h := s.sup_tensor_strip hd A X (s.strip_nonneg hd B Y) (s.strip_upper _ _ _ _)
  rw [strip_tensor_zero, zero_tensor_strip, ← strip_rect] at h
  apply_fun (fun z => BT.shift z ((t - d) + (u - d))) at h
  rw [shift_sup, shift_shift, show d + _ = t + u - d by abel, shift_strip,
    show d + _ = t + u by abel] at h
  rw [Lat.scalarLat_eq, shift_shift, show d + _ = t + u - d by abel, ← Lat.scalarLat_eq,
    ← shift_shift, ← Lat.shift_tensor, ← Lat.tensor_shift] at h
  rw [shift_strip, shift_strip, show d + (t-d) = t by abel, show d + (u-d) = u by abel] at h
  simpa only [zero_add] using h


theorem Wins.tensor (hx : s.Wins x t X) (hy : s.Wins y u Y) :
    s.Wins (x.tensor y) (t + u) (X.tensor Y) := by
  obtain ⟨a,ha⟩ := x.exists_scalar_le
  obtain ⟨b,hb⟩ := y.exists_scalar_le
  obtain ⟨d,hd,ha',hb',hc'⟩ :
      ∃ d, 0 ≤ d ∧ t-d ≤ a ∧ u-d ≤ b ∧ t+u-d ≤ a+b := by
    refine ⟨max (max 0 (t-a)) (max (u-b) (t+u-(a+b))), ?_⟩
    simp [sub_le_comm (a := t), sub_le_comm (a := u), sub_le_comm (a := t + u)]
  refine ⟨t + u - d, ?_⟩
  rw [← sup_tensor_strip_eq _ _ _ _ _ hd]
  refine sup_le (Lat.tensor_mono (hx.strip_le ((Lat.scalar_mono ha').trans ha))
    (hy.strip_le ((Lat.scalar_mono hb').trans hb))) ((Lat.scalar_mono hc').trans ?_)
  rw [← Lat.scalar_tensor]
  exact Lat.tensor_mono ha hb


theorem wins_staircase {z : v.Lat (A.tensor B)} {Z : (A.tensor B).Cut}
    {X : ℕ → A.Cut} {Y : ℕ → B.Cut} {m : ℕ}
    (hx : Monotone X) (hy : Antitone Y) (hs : X 0 = ⊥) (he : X m = ⊤)
    (test : ∀ i < m, Z ≤ (X i).tensor ⊤ ⊔ Sb.tensor ⊤ (Y i))
    (rect : ∀ i < m, s.Wins z t ((X (i+1)).tensor (Y i))) :
    s.Wins z t Z := by
  obtain ⟨a,ha⟩ := z.exists_scalar_le
  refine ⟨a, staircase_le (m := m)
    (X := fun i => s.strip a t _ ((X i).tensor ⊤))
    (Y := fun i => s.strip a t _ (Sb.tensor ⊤ (Y i))) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun _ _ h => s.monotone_strip _ _ _ (Sb.tensor_mono (hx h) le_rfl)
  · exact fun _ _ h => s.monotone_strip _ _ _ (Sb.tensor_mono le_rfl (hy h))
  · rw [hs, Sb.bot_tensor]
    exact wins_bot.strip_le ha
  · rw [he, Sb.top_tensor_top]
    exact s.monotone_strip _ _ _ le_top
  · intro i hi
    rw [← strip_cross]
    exact s.monotone_strip _ _ _ (test i hi)
  · intro i hi
    rw [← strip_rect]
    exact (rect i hi).strip_le ha


variable {ox : ℝ → A.Cut → Prop} {oy : ℝ → B.Cut → Prop}

theorem Offered.tensor (hx : s.Offered x ox) (hy : s.Offered y oy) :
    s.Offered (x.tensor y)
      (fun t Z => ∃ a X b Y, ox a X ∧ oy b Y ∧ t = a+b ∧ Z = X.tensor Y) := by
  intro P down sup h step
  apply hx (fun z => P (z.tensor y))
    (fun _ _ h => down _ _ (Lat.tensor_mono h le_rfl))
    (fun _ _ hf hg => by rw [Lat.sup_tensor]; exact sup _ _ hf hg) h
  intro a X ha
  apply hy (fun z => P ((s.strip (a-h) a A X).tensor z))
    (fun _ _ h => down _ _ (Lat.tensor_mono le_rfl h))
    (fun _ _ hf hg => by rw [Lat.tensor_sup]; exact sup _ _ hf hg) h
  intro b Y hb
  exact down _ _ (s.strip_tensor_strip a b h _ _ _ _)
    (step _ _ ⟨a, X, b, Y, ha, hb, rfl, rfl⟩)

omit [s.Good] in
theorem Offered.le_of_strip (hx : s.Offered x ox) (h : ℝ)
    (step : ∀ t X, ox t X → s.strip (t-h) t A X ≤ x') : x ≤ x' :=
  hx (· ≤ x') (fun _ _ => le_trans) (fun _ _ => sup_le) h step

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
