module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignAction
import OAI.NumberTheory.ShaFiniteness.Flags.Convex

/-!
# Soft projection towards a sign symmetry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

variable [C.Length] [C.Complete]
section
variable (a : ι → ZMod 2) (r : ℝ)

/-- Soft projection enforcing sign displacement at most r in order. -/
def soft (x : s.total.Flag) : s.total.Flag :=
  halfChord (x ⊓ shift (s.signFlag a x) r) (x ⊔ shift (s.signFlag a x) (-r))

theorem simple_soft {x} (h : Simple x) : Simple (s.soft a r x) :=
  let k := (s.via_signFlag a).simple h
  (h.inf (k.shift _)).chord (h.sup (k.shift _)) _

theorem soft_mono : Monotone (s.soft a r) :=
  fun _ _ h =>
    let k := (s.via_signFlag a).map_mono h
    chord_mono (inf_le_inf h (shift_le_shift k le_rfl))
      (sup_le_sup h (shift_le_shift k le_rfl)) _

variable (x y : s.total.Flag)

theorem signFlag_soft (b : ι → ZMod 2) :
    s.signFlag b (s.soft a r x) = s.soft a r (s.signFlag b x) := by
  let g := s.via_signFlag b
  simp only [soft, halfChord_eq, g.map_chord, g.map_inf, g.map_sup, g.map_shift,
    s.signFlag_comm x b a]

private theorem half_shift (t : ℝ) :
    shift (halfChord x y) t = halfChord (shift x t) (shift y t) := by
  rw [halfChord_eq, halfChord_eq, chord_shift]
  congr 1
  ring

theorem soft_shift (t : ℝ) :
    s.soft a r (shift x t) = shift (s.soft a r x) t := by
  rw [soft, (s.via_signFlag a).map_shift, soft, half_shift]
  simp only [shift_inf, shift_sup, shift_shift, add_comm]

theorem soft_preserves {b : ι → ZMod 2} {t}
    (h : s.signFlag b x ≤ shift x t) :
    s.signFlag b (s.soft a r x) ≤ shift (s.soft a r x) t := by
  rw [signFlag_soft, ← soft_shift]
  exact s.soft_mono a r h

private theorem sort_sup :
    x ⊔ shift (s.signFlag a x) r =
      shift (s.signFlag a (x ⊔ shift (s.signFlag a x) (-r))) r := by
  let g := s.via_signFlag a
  rw [g.map_sup, g.map_shift, signFlag_self, shift_sup, shift_shift, neg_add_cancel,
    shift_zero, sup_comm]

theorem len_soft : len (s.soft a r x) = len x := by
  have h := len_val x (shift (s.signFlag a x) r)
  rw [sort_sup, len_shift, len_shift, (s.via_signFlag a).len_map,
    (s.via_signFlag a).len_map] at h
  rw [soft, len_halfChord]
  linarith

theorem gap_soft : gap (s.soft a r x) (s.soft a r y) ≤ gap x y := by
  rw [gap_eq, gap_eq, len_soft]
  refine sub_le_sub_left ?_ _
  exact (s.len_soft a r (x ⊓ y)).ge.trans (len_mono
    (le_inf (s.soft_mono a r inf_le_left) (s.soft_mono a r inf_le_right)))

theorem d1_soft : d1 (s.soft a r x) (s.soft a r y) ≤ d1 x y := by
  rw [d1_eq, d1_eq]
  exact add_le_add (s.gap_soft ..) (s.gap_soft ..)

theorem dist_soft : dist (s.soft a r x) (s.soft a r y) ≤ dist x y := by
  have h := dist_sq_sort x (shift (s.signFlag a x) r) y (shift (s.signFlag a y) r)
  rw [sort_sup, s.sort_sup a r y, dist_shift, dist_shift,
    (s.via_signFlag a).dist_map, (s.via_signFlag a).dist_map] at h
  refine (dist_halfChord_le ..).trans ?_
  have avg {u v w : ℝ} (hw : 0 ≤ w) (h : u^2 + v^2 ≤ w^2 + w^2) :
      (u+v)/2 ≤ w := le_of_sq_le_sq (by linarith [sq_nonneg (u-v)]) hw
  exact avg dist_nonneg h

private theorem d1_move :
    d1 x (s.soft a r x) ≤ len (x ⊔ shift (s.signFlag a x) (-r)) - len x := by
  let p := x ⊓ shift (s.signFlag a x) r
  let q := x ⊔ shift (s.signFlag a x) (-r)
  have pq : p ≤ x := inf_le_left
  have k := gap_chord_le p q x x halfTime
  rw [show chord p q halfTime = s.soft a r x from rfl, chord_same, coe_halfTime, gap_eq, gap_eq,
    inf_of_le_left pq, gap_eq, inf_of_le_right (show x ≤ q from le_sup_left), len_soft] at k
  change _ ≤ len q - len x
  rw [d1_eq, gap_eq, gap_eq, inf_comm, len_soft]
  linarith

variable {r}

theorem soft_cost (hr : 0 ≤ r) :
    r * d1 x (s.soft a r x) ≤ size x ^ 2 - size (s.soft a r x) ^ 2 := by
  apply (mul_le_mul_of_nonneg_left (s.d1_move a r x) hr).trans
  have h := dist_sq_sort x (shift (s.signFlag a x) r) 0 0
  rw [inf_idem, sup_idem, sort_sup] at h

  simp only [dist_origin, size_sq_shift, (s.via_signFlag a).size_map_sq,
    (s.via_signFlag a).len_map, one_mul] at h
  rw [le_sub_comm, soft, halfChord_eq]
  apply (size_sq_chord_le ..).trans
  rw [coe_halfTime]
  exact (sub_le_self _ (by positivity)).trans (by linarith)

theorem signFlag_soft_le (hr : 0 ≤ r) :
    s.signFlag a (s.soft a r x) ≤ shift (s.soft a r x) r := by
  rw [signFlag_soft, soft, signFlag_self, soft, half_shift, shift_inf, shift_sup,
    shift_shift, shift_shift, neg_add_cancel, shift_zero, inf_comm, sup_comm]
  refine chord_mono (inf_le_inf le_rfl ?_) (sup_le_sup ?_ le_rfl) _
  · simpa using (shift_le_shift (le_refl (s.signFlag a x)) (add_nonneg hr hr))
  · exact shift_le_shift le_rfl (by linarith)

theorem soft_fix (h : s.signFlag a x ≤ shift x r) : s.soft a r x = x := by
  have h₁ := (s.via_signFlag a).map_mono h
  have h₂ := shift_le_shift h (le_refl (-r))
  rw [signFlag_self, (s.via_signFlag a).map_shift] at h₁
  rw [shift_shift, add_neg_cancel, shift_zero] at h₂
  rw [soft, inf_of_le_left h₁, sup_of_le_left h₂, halfChord_self]

theorem soft_fix' (hr : 0 ≤ r) (h : s.signFlag a x = x) :
    s.soft a r x = x :=
  s.soft_fix a x (by rw [h]; simpa using shift_le_shift (le_refl x) hr)

theorem soft_anchor (hr : 0 ≤ r) (l : ℝ) : s.soft a r (anchor l) = anchor l :=
  s.soft_fix' a _ hr ((s.via_signFlag a).map_anchor _)

theorem soft_inCap (hr : 0 ≤ r) {l h} (hx : InCap l h x) :
    InCap l h (s.soft a r x) :=
  ⟨(s.soft_anchor a hr _).ge.trans (s.soft_mono a _ hx.1),
    (s.soft_mono a _ hx.2).trans (s.soft_anchor a hr _).le⟩

theorem dispSign_soft (r) (b) :
    s.dispSign (s.soft a r x) b ≤ s.dispSign x b := by
  rw [dispSign_eq, signFlag_soft]
  exact s.dist_soft ..

end

variable {κ : Type*} (r : ℝ)

/-- Apply a fixed list of soft projections (head first). -/
def soften (p : κ → ι → ZMod 2) (ks : List κ) (x : s.total.Flag) : s.total.Flag :=
  ks.foldl (fun y k => s.soft (p k) r y) x

variable (p : κ → ι → ZMod 2) (ks : List κ) (x y : s.total.Flag)

theorem soften_nil : s.soften r p [] x = x := rfl

theorem soften_cons (k) :
    s.soften r p (k :: ks) x = s.soften r p ks (s.soft (p k) r x) := rfl

theorem soften_congr (q) (h : ∀ k ∈ ks, p k = q k) :
    s.soften r p ks x = s.soften r q ks x := by
  induction ks generalizing x with
  | nil => rw [soften_nil, soften_nil]
  | cons k ks ih =>
    rw [soften_cons, soften_cons, h k (by simp)]
    exact ih _ fun _ h' => h _ (List.mem_cons_of_mem _ h')

theorem simple_soften (hx : Simple x) : Simple (s.soften r p ks x) := by
  induction ks generalizing x with
  | nil => exact hx
  | cons k ks ih => rw [soften_cons]; exact ih _ (s.simple_soft _ _ hx)

theorem d1_soften :
    d1 (s.soften r p ks x) (s.soften r p ks y) ≤ d1 x y := by
  induction ks generalizing x y with
  | nil => exact le_rfl
  | cons k ks ih => rw [soften_cons, soften_cons]; exact (ih ..).trans (s.d1_soft ..)

theorem dist_soften :
    dist (s.soften r p ks x) (s.soften r p ks y) ≤ dist x y := by
  induction ks generalizing x y with
  | nil => exact le_rfl
  | cons k ks ih => rw [soften_cons, soften_cons]; exact (ih ..).trans (s.dist_soft ..)

theorem dispSign_soften (a) :
    s.dispSign (s.soften r p ks x) a ≤ s.dispSign x a := by
  induction ks generalizing x with
  | nil => exact le_rfl
  | cons k ks ih => rw [soften_cons]; exact (ih ..).trans (s.dispSign_soft ..)

theorem soften_preserves {a} {t} (h : s.signFlag a x ≤ shift x t) :
    s.signFlag a (s.soften r p ks x) ≤ shift (s.soften r p ks x) t := by
  induction ks generalizing x with
  | nil => exact h
  | cons k ks ih => rw [soften_cons]; exact ih _ (s.soft_preserves _ _ _ h)

variable {r} (hr : 0 ≤ r)
include hr

theorem signFlag_soften_le {k} (h : k ∈ ks) :
    s.signFlag (p k) (s.soften r p ks x) ≤ shift (s.soften r p ks x) r := by
  induction ks generalizing x with
  | nil => simp at h
  | cons j ks ih =>
    rw [soften_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact s.soften_preserves _ _ _ _ (s.signFlag_soft_le _ _ hr)
    · exact ih _ h

theorem soften_fix (h : ∀ k ∈ ks, s.signFlag (p k) x = x) :
    s.soften r p ks x = x := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [soften_cons, s.soft_fix' _ _ hr (h k (by simp))]
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem soften_inCap {l h} (hx : InCap l h x) : InCap l h (s.soften r p ks x) := by
  induction ks generalizing x with
  | nil => exact hx
  | cons k ks ih => rw [soften_cons]; exact ih _ (s.soft_inCap _ _ hr hx)

theorem soften_deletion {G : Type*} [Fintype G] [DecidableEq G] (g : κ → G) :
    r * ∑ i, d1 (s.soften r p ks x)
      (s.soften r p (ks.filter (fun k => g k != i)) x) ≤
      size x ^ 2 - size (s.soften r p ks x) ^ 2 := by
  induction ks generalizing x with
  | nil => simp [soften]
  | cons k ks ih =>
    let y := s.soft (p k) r x
    let t (l : List κ) (x : s.total.Flag) (i : G) :=
      d1 (s.soften r p l x) (s.soften r p (l.filter (fun k => g k != i)) x)
    have step (i : G) :
        t (k :: ks) x i ≤ t ks y i + if g k = i then d1 x y else 0 := by
      unfold t
      rw [soften_cons]
      by_cases e : g k = i
      · rw [ite_eq_left e, List.filter_cons_of_neg (by simp [e]), d1_comm x]
        exact (d1_triangle ..).trans (add_le_add le_rfl (s.d1_soften ..))
      · rw [ite_eq_right e, List.filter_cons_of_pos (by simp [e]), add_zero]
        exact le_rfl
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => step i) hr).trans
    rw [Finset.sum_add_distrib,
      show (∑ i, if g k = i then d1 x y else 0) = d1 x y by simp,
      mul_add, soften_cons]
    exact (add_le_add (ih y) (s.soft_cost (p k) x hr)).trans (by dsimp [y]; linarith)


end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
