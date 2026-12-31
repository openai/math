module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Floor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree

/-!
# Optional extra edge cut; paying its widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

variable (K) in
inductive Boom
  | nil
  | edge (z : ℕ) (B : Seam K) (s t : ℝ)

namespace Boom

def cuts (b : Boom K) (x : ℕ) : Set (Paint K) :=
  match b with
  | nil => ∅
  | edge z B _ _ => {seam x z B}

def axes (b : Boom K) (x : ℕ) : Finset ℕ :=
  match b with
  | nil => {x}
  | edge z _ _ _ => {x,z}

def fee (b : Boom K) (x : ℕ) : ℕ →₀ ℝ :=
  match b with
  | nil => 0
  | edge z B s t => Finsupp.single x (s+B.mass) + Finsupp.single z (t+B.flip.mass)

@[simp] lemma cuts_nil (x) : cuts (K:=K) nil x = ∅ := rfl
omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
@[simp] lemma axes_nil (x) : axes (K:=K) nil x = {x} := rfl
@[simp] lemma fee_nil (x) : fee (K:=K) nil x = 0 := rfl
@[simp] lemma cuts_edge (x z B s t) : cuts (K:=K) (edge z B s t) x = {seam x z B} := rfl
omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
@[simp] lemma axes_edge (x z B s t) : axes (K:=K) (edge z B s t) x = {x,z} := rfl
lemma fee_edge (x z B s t) : fee (K:=K) (edge z B s t) x =
    Finsupp.single x (s+B.mass) + Finsupp.single z (t+B.flip.mass) := rfl

def Empty (b : Boom K) (x : ℕ) (d : Paint K) : Prop :=
  ∀ z ∈ b.axes x, d.read x z = 0

lemma Empty.rect {b : Boom K} (r : d.2 = 0) : b.Empty x d :=
  fun _ _ => Floor.read_rect r ..

inductive Legal (q : Floor K) (x : ℕ) : Boom K → Prop
  | nil : Legal q x nil
  | edge {z} (ne : x ≠ z) {B : Seam K} (nn : 0 ≤ B) (short : HasCompactSupport B)
      {s t} (tax : q.P.Allows B s t) : Legal q x (edge z B s t)

variable {b : Boom K}

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma mem (b : Boom K) (x) : x ∈ b.axes x := by cases b <;> simp

lemma fee_zero (h : y ∉ b.axes x) : b.fee x y = 0 := by
  cases b with
  | nil => simp
  | edge => simp only [axes,Finset.mem_insert,Finset.mem_singleton,not_or] at h; simp [fee,h]

lemma Legal.tree (h : b.Legal q x) : LoomTree (shortRoad K) (b.axes x) (b.cuts x) := by
  cases h with
  | nil => exact .nil _
  | edge ne nn short => exact .edge ne nn short (Seam.compact_flip short)

lemma Legal.fee (h : b.Legal q x) : 0 ≤ b.fee x := by
  cases h with
  | nil => exact le_rfl
  | edge ne nn short tax =>
    exact add_nonneg
      (Finsupp.single_nonneg.mpr (add_nonneg tax.nonneg (Seam.mass_nonneg nn)))
      (Finsupp.single_nonneg.mpr (add_nonneg tax.flip.nonneg
        (Seam.mass_nonneg (Seam.flip_nonneg.mpr nn))))

lemma mem_one {a e : Paint K} : e ∈ corners {a} d ↔ e = d ∨ e = d-a := by
  rw [show {a} = insert a (∅ : Set (Paint K)) by simp, corners_insert (Set.notMem_empty _), corners_empty, corners_empty]
  rfl

/-- Payment at a corner, with estimates valid both to heat and to cool. -/
lemma Legal.tax (h : b.Legal q x) {t} (pay : q.Tax d t) (em : b.Empty x d)
    {e} (he : e ∈ corners (b.cuts x) d) :
    ∃ s, q.Tax e s ∧ ∀ i,
      s i + |q.w e i - q.w d i| ≤ t i + b.fee x i := by
  by_cases r : e = d
  · subst e
    exact ⟨t,pay,fun i => by simpa using add_le_add (le_refl (t i)) (show 0 ≤ _ from h.fee i)⟩
  cases h with
  | nil => exact (r (by simpa [corners_empty] using he)).elim
  | @edge z ne B nn short u v tax =>
    obtain rfl := (mem_one.mp he).resolve_left r
    refine ⟨_,pay.sub_seam ne (em z (by simp)) tax,fun i => ?_⟩
    have h1 : 0 ≤ Finsupp.single x B.mass :=
      Finsupp.single_nonneg.mpr (Seam.mass_nonneg nn)
    have h2 : 0 ≤ Finsupp.single z B.flip.mass :=
      Finsupp.single_nonneg.mpr (Seam.mass_nonneg (Seam.flip_nonneg.mpr nn))
    rw [q.w_sub_seam _ ne, sub_right_comm, sub_self, zero_sub, abs_neg,
        abs_of_nonneg (add_nonneg (show (0 : ℝ) ≤ _ from h1 i) (show 0 ≤ _ from h2 i))]
    simp only [fee_edge,Finsupp.single_add,Finsupp.add_apply]
    exact le_of_eq (by abel)

lemma Legal.hot (h : b.Legal q x) {t} (pay : q.Tax d t) (em : b.Empty x d)
    {I : Set ℕ} (room : ∀ i ∈ I, c i + (t i + b.fee x i) ≤ q.w d i)
    {e} (he : e ∈ corners (b.cuts x) d) :
    (q.bed c).Hot I e := by
  obtain ⟨s,y,hs⟩ := h.tax pay em he
  exact y.hot (fun i hi => by linarith [room i hi, hs i, neg_le_abs (q.w e i - q.w d i)])

lemma Legal.hot_rect (h : b.Legal q x) (r : d.2 = 0) {I : Set ℕ}
    (room : ∀ i ∈ I, c i + b.fee x i ≤ q.w d i)
    {e} (he : e ∈ corners (b.cuts x) d) :
    (q.bed c).Hot I e :=
  h.hot (.rect q r) (.rect r) (by simpa) he

lemma Empty.beam (r : d.2 = 0) (hy : y ∉ b.axes x) (F : Seam K) :
    b.Empty x (d - seam x y F) := by
  have yx : y ≠ x := by rintro rfl; exact hy (b.mem _)
  intro z hz
  have yz : y ≠ z := by rintro rfl; exact hy hz
  rw [Twist.read_sub,Floor.read_rect r,zero_sub,neg_eq_zero]
  have hs : Skirts {y} (seam (P:=Pole K) x y F) := .of_seam _ (by simp)
  rcases lt_trichotomy x z with h|rfl|h
  · rw [Twist.read_of_lt _ h, hs]
    exacts [by simpa using yx.symm, by simpa using yz.symm]
  · exact Twist.read_self ..
  · rw [Twist.read_of_gt _ h, hs,map_zero]
    exacts [by simpa using yz.symm, by simpa using yx.symm]

end Boom

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
