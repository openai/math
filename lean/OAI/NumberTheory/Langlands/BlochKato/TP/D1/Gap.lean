module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Gush
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Clove

/-!
# Low generation cost by a horizontal mark
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

open DC
open scoped ENNReal

variable {b : Boom K} {E : Point} {A : Fabric E.R (Paint K)}

open Function

lemma Lit.nil (h : Lit q c y d) (n : x ≠ y) :
    Space .nil q x y c d :=
  ⟨h.rect,.nil,by simp [n.symm],by simpa using h.hot⟩

/-- Cost of a failed lift from just before paying an x-pin, in negative y width. -/
lemma Woven.gap (w : Woven q c A)
    (n : x ≠ y) {r} (g : Clove K r)
    {X} (xn : 0 ≤ X)
    (h : Lit q c y d) (k : Lit q c y (d-mark x X))
    (z : c y = 0) (eq : q.w d y = -r) :
    miss E ((A.up ∅ (sub_le_self d (mark_nonneg (i:=x) |>.mpr xn))).H 1)
      ≤ weight E A {mark x X} (d + g.total y) 0 := by
  let m := mark (S:=Seam K) x X
  have mn : 0 ≤ m := mark_nonneg.mpr xn
  have p : Cork A ∅ (mark y g.a) (mark y g.b) (d + g.total y - m) (d-m) := by
    rw [add_sub_right_comm]
    exact g.cork' (k.nil n) w z (by simp [eq,n.symm])
  have u : Cork A ∅ (mark y g.a) (mark y g.b) (d+g.total y) d := g.cork' (h.nil n) w z eq
  rw [show ({mark x X} : Set (Paint K)) = insert m ∅ by simp [m]]
  refine le_trans ?_ (miss_exact _ (((A.monic_empty mn).short (d+g.total y)).exact_H 0))
  exact miss_surj u.iso.toLinearMap u.iso.surjective
    (fun x => ⟨_, (p.grow u (sub_le_self _ mn) (sub_le_self _ mn) x).symm⟩)

lemma Clove.wide {r} (g : Clove K r) (h : Lit q c y d)
    (z : c y = 0) (eq : q.w d y = -r) :
    Lit q c x (d + g.total y) := by
  have k : Lit q c y (d + g.total y) := h.slide _
  refine ⟨k.rect,fun i _ => ?_⟩
  rcases eq_or_ne i y with rfl|n
  · rw [g.total_w, eq, z]
    linarith [g.wa,Pole.width_nonneg g.pos.le]
  · exact k.hot _ n

lemma Woven.gap_bound (w : Woven q c A) (n : x ≠ y) {r} (rpos : 0 < r)
    {X} (xn : 0 ≤ X) (h : Lit q c y d) (k : Lit q c y (d-mark x X))
    (z : c y = 0) (eq : q.w d y = -r)
    {t} (nn : 0 ≤ t) (small : 2*c x + Pole.width X ≤ t)
    (N : ℕ) (budget : c x + N*t ≤ q.w d x) :
    N • miss E ((A.up ∅ (sub_le_self d (mark_nonneg (i:=x) |>.mpr xn))).H 1)
      ≤ weight E A ∅ d 1 := by
  obtain ⟨g⟩ := clove_exists (K:=K) rpos
  have u : Cork A ∅ (mark y g.a) (mark y g.b) (d+g.total y) d := g.cork' (h.nil n) w z eq
  refine (nsmul_le_nsmul_right (w.gap n g xn h k z eq) _).trans ?_
  refine le_trans ?_ (E.length_equiv u.iso).le
  simpa using w.weight_multiple (g.wide h z eq) xn 0 nn small N (by
    rw [Clove.total,q.w_mark]; simpa [n])

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
