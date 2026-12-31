module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch
import Mathlib.Tactic.Linarith

/-!
# Base width convenience
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (K) in
structure Floor where
  P : Packets K
  b : ℕ → ℝ

namespace Floor

variable (q : Floor K) (c : ℕ → ℝ)

def bed : Bed (Pole K) (Seam K) ℝ := { q.P.bed q.b with rug := c }

def w := (q.P.bed q.b).w

@[simp] lemma bed_zero : q.bed 0 = q.P.bed q.b := rfl
@[simp] lemma bed_w : (q.bed c).w = q.w := rfl
@[simp] lemma bed_pole (p : Pole K) : (q.bed c).pole p = Pole.width p := rfl
@[simp] lemma bed_rug : (q.bed c).rug = c := rfl

@[simp] lemma w_zero (i) : q.w 0 i = q.b i := Bed.w_zero _ i

@[simp] lemma w_mark (d x p i) :
    q.w (d + mark x p) i = q.w d i + Finsupp.single x (Pole.width p) i := by
  simp [w,Bed.w_add]

@[simp] lemma w_sub_mark (d x p i) :
    q.w (d - mark x p) i = q.w d i - Finsupp.single x (Pole.width p) i := by
  simp [w,Bed.w_sub]

lemma w_seam (d) {x y} (ne : x ≠ y) (E : Seam K) (i) :
    q.w (d + seam x y E) i = q.w d i +
      (Finsupp.single x E.mass i + Finsupp.single y E.flip.mass i) := by
  simp [w,Bed.w_add,Bed.shift_seam _ ne,Seam.turn_eq_flip]

lemma w_sub_seam (d) {x y} (ne : x ≠ y) (E : Seam K) (i) :
    q.w (d - seam x y E) i = q.w d i -
      (Finsupp.single x E.mass i + Finsupp.single y E.flip.mass i) := by
  simp [w,Bed.w_sub,Bed.shift_seam _ ne,Seam.turn_eq_flip]

/-- A full table's additions to the minimum rug payments. -/
def Tax (d : Paint K) (s : ℕ →₀ ℝ) : Prop :=
  ∃ σ : Bills ℝ, 0 ≤ σ ∧ (∀ r, q.P.Allows (d.2 r) (σ r).1 (σ r).2) ∧ Bills.total σ = s

variable {q c} {d : Paint K} {s : ℕ →₀ ℝ} {I : Set ℕ}

lemma Tax.cold (h : q.Tax d s) (le : ∀ i ∈ I, q.w d i + c i + s i ≤ 0) :
    (q.bed c).Cold I d := by
  obtain ⟨σ,n,p,rfl⟩ := h
  refine ⟨σ,⟨n,fun r _ => p r⟩,fun i hi => ?_⟩
  simp only [bed_w,Bed.due,bed_rug]
  linarith [le i hi]

lemma Tax.hot (h : q.Tax d s) (le : ∀ i ∈ I, c i + s i ≤ q.w d i) :
    (q.bed c).Hot I d := by
  obtain ⟨σ,n,p,rfl⟩ := h
  exact ⟨σ,⟨n,fun r _ => p r⟩,le⟩

lemma Tax.rect (q : Floor K) (r : d.2 = 0) : q.Tax d 0 :=
  ⟨0, le_rfl, by simp [r,Packets.allows_zero], map_zero _⟩

variable {E : Seam K} {x y : ℕ} {u v : ℝ}

lemma Tax.stitch (h : q.Tax d s) {r : Pair} (empty : d.2 r = 0)
    (a : q.P.Allows E u v) :
    q.Tax (d+stitch r E) (s + (Finsupp.single r.i u + Finsupp.single r.j v)) := by
  obtain ⟨σ,n,p,rfl⟩ := h
  refine ⟨σ + Finsupp.single r (u,v),
    add_nonneg n (Finsupp.single_nonneg.mpr ⟨a.nonneg,a.flip.nonneg⟩), ?_, by simp⟩
  intro r'
  rcases eq_or_ne r' r with rfl|ne
  · simpa [empty] using a.mono (le_add_of_nonneg_left (n r').1) (le_add_of_nonneg_left (n r').2)
  · simpa [ne] using p r'

lemma Tax.seam (h : q.Tax d s) (ne : x ≠ y) (empty : d.read x y = 0)
    (a : q.P.Allows E u v) :
    q.Tax (d+seam x y E) (s + (Finsupp.single x u + Finsupp.single y v)) := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · rw [seam_of_lt lt]; exact h.stitch (by rwa [Twist.read_of_lt d lt] at empty) a
  · rw [seam_of_gt lt, add_comm (Finsupp.single ..) (Finsupp.single ..)]
    exact h.stitch (by rw [← d.read_pair]; change d.read y x = _; rw [← d.turn_read x y, empty, map_zero])
      a.flip

lemma read_rect (r : d.2 = 0) (x y : ℕ) : d.read x y = 0 := by
  obtain ⟨d,e⟩ := d; change e = _ at r; subst e
  exact Twist.read_rect d ..

lemma Tax.sub_seam (h : q.Tax d s) (ne : x ≠ y) (empty : d.read x y = 0)
    (a : q.P.Allows E u v) :
    q.Tax (d - Studio.seam x y E) (s + (Finsupp.single x u + Finsupp.single y v)) := by
  simpa [sub_eq_add_neg] using h.seam ne empty a.neg

lemma tax_seam (r : d.2 = 0) (ne : x ≠ y) (a : q.P.Allows E u v) :
    q.Tax (d+seam x y E) (Finsupp.single x u + Finsupp.single y v) := by
  simpa using (Tax.rect q r).seam ne (read_rect r ..) a

lemma tax_sub_seam (r : d.2 = 0) (ne : x ≠ y) (a : q.P.Allows E u v) :
    q.Tax (d-seam x y E) (Finsupp.single x u + Finsupp.single y v) := by
  simpa using (Tax.rect q r).sub_seam ne (read_rect r ..) a

end Floor

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
