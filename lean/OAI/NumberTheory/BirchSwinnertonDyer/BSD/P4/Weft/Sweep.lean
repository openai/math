module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Advance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Tower

/-!
# Winding star systems

The delay for an order arrow is controlled using the spoke in the
target star for the old center. On short stars this leaves no ambiguity
in reading the winding between bins (even across a composable pair).
Only recentering is modified.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open CategoryTheory Limits

open P3.Stars Rope P5.Delta

/-! ## Advance bounds with bin error -/

section
variable {ι : Type} [DecidableEq ι] (i : ι) (A : Aster ι Unit)

/-- Lower bound for crossing from root i to A. -/
def early : ℝ :=
  if i = A.root then 0 else sInf (Function.support (A.wind i ())) - 1/1000

/-- Upper bound. -/
def late : ℝ :=
  if i = A.root then 0 else sSup (Function.support (A.wind i ())) + 1/1000

@[simp] lemma early_root : early A.root A = 0 := by simp [early]
@[simp] lemma late_root : late A.root A = 0 := by simp [late]

lemma in_bounds (d : i ≠ A.root) {v : ℝ} (h : 0 < A.wind i () v) :
    early i A + 1/1000 ≤ v ∧ v ≤ late i A - 1/1000 := by
  simp only [early, late, _root_.ite_eq_right d, sub_add_cancel, add_sub_cancel_right]
  exact ⟨csInf_le ((A.wind i ()).compact.bddBelow.mono subset_closure) h.ne',
    le_csSup ((A.wind i ()).compact.bddAbove.mono subset_closure) h.ne'⟩

lemma width_short {R : ℝ} (r : 0 < R)
    (h : i ≠ A.root → ShortWind R (A.wind i)) :
    late i A - early i A < R + 2/1000 := by
  by_cases d : i = A.root
  · rw [d, early_root, late_root]; linarith
  obtain ⟨x,y,z,h⟩ := h d
  simp only [early, late, _root_.ite_eq_right d]
  rcases Set.eq_empty_or_nonempty (Function.support (A.wind i ())) with e|n
  · rw [e, Real.sInf_empty, Real.sSup_empty]; linarith
  have g t (ht : t ∈ Function.support (A.wind i ())) :=
    h () t (((A.wind i ()).nonneg t).lt_of_ne' ht)
  linarith [le_csInf n (fun _ e => (g _ e).1),
    csSup_le n (fun _ e => (g _ e).2)]

end

variable {P : Config} {a b c : Test P}

/-- Advance bounds for an operation between tests. -/
abbrev lo (a b : Test P) := early a.center b.val
abbrev hi (a b : Test P) := late a.center b.val

lemma width_arr (e : a ≤ b) :
    hi a b - lo a b < 5 * P.T + 2/1000 :=
  width_short _ _ (by linarith [P.large]) fun h => b.property.2 _ ⟨e.1 a.mem, h⟩

lemma advance_bounds (e : a ≤ b) {t} (h : t ∈ b.times) :
    t a.center - t b.center ∈ Set.Icc (lo a b) (hi a b) := by
  unfold lo hi
  by_cases d : a.center = b.center
  · rw [d, early_root, late_root, sub_self]; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨p,q⟩ := in_bounds a.center b.val d (h _ ⟨e.1 a.mem,d⟩)
  constructor <;> linarith

lemma lo_step (e : Step P a b) :
    lo a b = e.lo - e.changes / 1000 := by
  by_cases d : a.center = b.center
  · rw [e.lo_eq_zero d, Step.changes, _root_.ite_eq_left d, lo, d, early_root]
    simp
  rw [Step.lo, e.advances_of_ne d, Step.changes, _root_.ite_eq_right d, lo, early, _root_.ite_eq_right d,
    Nat.cast_one]

lemma hi_step (e : Step P a b) :
    hi a b = e.hi + e.changes / 1000 := by
  by_cases d : a.center = b.center
  · rw [e.hi_eq_zero d, Step.changes, _root_.ite_eq_left d, hi, d, late_root]
    simp
  rw [Step.hi, e.advances_of_ne d, Step.changes, _root_.ite_eq_right d, hi, late, _root_.ite_eq_right d,
    Nat.cast_one]

lemma graft_bounds {u v : Test P} {j} (r : a.Graft u j) (s : b.Graft v j)
    (e : a ≤ b) :
    lo u v = lo a b ∧ hi u v = hi a b := by
  unfold lo hi early late
  have hb : v.val.root = b.val.root := s.center
  rw [r.center, hb]
  split
  · exact ⟨rfl,rfl⟩
  rename_i d
  have : v.val.wind a.center () = b.val.wind a.center () := s.wind ⟨e.1 a.mem,d⟩
  rw [this]
  exact ⟨rfl,rfl⟩

lemma quiet_center {e : Step P a b} (h : quiet e) : a.center = b.center := by
  cases e with
  | arr => exact False.elim h
  | cut => rfl
  | inv _ q => exact q.center.symm
  | direct _ q => exact q.center
  | branch _ _ _ q => exact q.center

variable {ι : Type} {k : Schedule ι}
  {C : Type*} [Category* C] [Preadditive C] {X : Sys P C}

/-- Marks and delay control on a system. -/
structure Sweep (k : Schedule ι) (X : Sys P C) where
  m (a : Test P) : Mark k (X.obj a)
  room : 100 * P.T < k.l
  fixed {a b : Test P} (e : a ≤ b) : a.center = b.center → Twine (m a) (m b) (X.arr e)
  cross {a b : Test P} (e : a ≤ b) : Cross (m a) (m b) (lo a b) (hi a b) (X.arr e)
  still {a b : Test P} (e : Step P a b) : quiet e → Twine (m a) (m b) (X.step e)

namespace Sweep

variable (s : Sweep k X) (u : Wheel C)

lemma cut (a : Test P) {d} (h : IsSector a.face d) :
    Twine (s.m a) (s.m a) (X.cut a d) :=
  s.still (.cut _ h) trivial

lemma direct {j} (h : a.Direct b j) :
    Twine (s.m b) (s.m a) (X.direct h) :=
  s.still (.direct _ h) trivial

lemma branch {j r l} (h : a.Branch b j r l) :
    Twine (s.m b) (s.m a) (X.branch h) :=
  s.still (.branch _ _ _ h) trivial

/-- Replace order arrows by their twists. -/
abbrev wind : Sys P C :=
  { X with arr := fun {a b} e =>
      twist (s.m a) (s.m b) u (lo a b) (hi a b) (X.arr e) }

lemma flow (e : a ≤ b) :
    Flow (s.m a) (s.m b) u (lo a b) (hi a b) (X.arr e) ((s.wind u).arr e) :=
  (s.cross e).twist u

lemma wind_fixed (e : a ≤ b) (d : a.center = b.center) :
    (s.wind u).arr e = X.arr e := by
  have h := s.flow u e
  rw [lo, hi, d, early_root, late_root] at h
  exact h.unique (s.fixed e d).flow (by linarith [k.pos])

lemma wind_still (e : Step P a b) (h : quiet e) :
    (s.wind u).step e = X.step e := by
  cases e with
  | arr => exact False.elim h
  | _ => rfl

lemma flow_step (e : Step P a b) :
    Flow (s.m a) (s.m b) u (lo a b) (hi a b) (X.step e) ((s.wind u).step e) := by
  by_cases h : quiet e
  · rw [s.wind_still u e h, lo, hi, quiet_center h, early_root, late_root]
    exact (s.still e h).flow
  cases e with
  | arr f => exact s.flow u f
  | _ => exact False.elim (h trivial)

lemma split (h : X.Split) : (s.wind u).Split := by
  intro a b e
  rw [s.wind_fixed u _ e.center]
  exact h e

include s in
lemma short (e : a ≤ b) : hi a b - lo a b < k.l := by
  linarith [width_arr e, s.room, P.large]

private lemma meet {f g g' : X.obj a ⟶ X.obj b} {x y z w : ℝ}
    (h : Flow (s.m a) (s.m b) u x y f g)
    (h' : Flow (s.m a) (s.m b) u z w f g')
    (bound : (y - x) + (w - z) < k.l)
    {r} (p : r ∈ Set.Icc x y) (q : r ∈ Set.Icc z w) :
    g = g' :=
  (h.mono (min_le_left _ z) (le_max_left _ w)).unique
    (h'.mono (min_le_right ..) (le_max_right ..)) (by
      rcases p with ⟨p₀,p₁⟩
      rcases q with ⟨q₀,q₁⟩
      rcases min_choice x z with d|d <;>
        rcases max_choice y w with e|e <;>
        rw [d,e] <;> linarith)

lemma wind_trans (h : X.Laws) (e : a ≤ b) (f : b ≤ c) :
    (s.wind u).arr (e.trans f) = (s.wind u).arr e ≫ (s.wind u).arr f := by
  rcases Set.eq_empty_or_nonempty c.times with d|⟨t,d⟩
  · have : IsZero (X.obj c) := by
      rw [IsZero.iff_id_eq_zero, ← h.cut_univ c]
      exact h.support .univ (by simp [d])
    exact this.eq_of_tgt _ _
  have g := s.flow u (e.trans f)
  rw [h.arr_trans e f] at g
  refine s.meet u g ((s.flow u e).comp (s.flow u f) ?_) ?_
    (advance_bounds (e.trans f) d) ?_
  · linarith [width_arr e, width_arr f, s.room, P.large]
  · linarith [width_arr e, width_arr f, width_arr (e.trans f), s.room, P.large]
  · obtain ⟨p,q⟩ := advance_bounds e (Slice.Test.times_subset f d)
    obtain ⟨r,w⟩ := advance_bounds f d
    constructor <;> linarith

lemma laws (h : X.Laws) : (s.wind u).Laws where
  arr_refl a := by rw [s.wind_fixed u _ rfl]; exact h.arr_refl _
  arr_trans := s.wind_trans u h
  cut_empty := h.cut_empty
  cut_univ := h.cut_univ
  cut_inter := h.cut_inter
  cut_compl := h.cut_compl
  support := h.support
  arr_cut e _ d := by
    have r := (s.flow u e).right (s.cut _ (d.mono e.1))
    rw [h.arr_cut e d] at r
    exact r.unique ((s.flow u e).left (s.cut _ d)) (s.short e)
  arr_inv d := by rw [s.wind_fixed u _ d.center]; exact h.arr_inv d
  inv_arr d := by rw [s.wind_fixed u _ d.center]; exact h.inv_arr d
  section_direct d := by rw [s.wind_fixed u _ d.center.symm]; exact h.section_direct d
  direct_arr d d' f g e := by
    rw [s.wind_fixed u _ e,
      s.wind_fixed u _ (d.center.trans (e.trans d'.center.symm))]
    exact h.direct_arr d d' f g e
  direct_cut := h.direct_cut
  direct_comm := h.direct_comm
  branch_cut := h.branch_cut
  arr_branch d f g gr face center d' sh hw := by
    rw [s.wind_fixed u _ sh.center]
    have r := (s.flow u g).right (s.branch d)
    obtain ⟨p,q⟩ := graft_bounds gr d.toGraft f
    rw [p,q,h.arr_branch d f g gr face center d' sh hw] at r
    exact r.unique (((s.flow u f).left (s.direct d')).left (s.fixed sh.le sh.center))
      (s.short f)

end Sweep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
