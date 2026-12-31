module

public import OAI.NumberTheory.Langlands.EaselPlan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config

/-!
Configuration and truncation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly

/-- Request at baseline −2 plus k units of facet. -/
def dart (k : ℕ) (f : Price) : Price :=
  ((k:ℝ) • f.1, -2 + k * f.2)

lemma eval_dart (k f q) : eval (dart k f) q = -2 + k * eval f q := by
  simp only [dart,eval,real_inner_smul_left]
  ring

namespace Design

open Mask

variable {I : Type}
variable {cut : I → Cell Plane} (g : Design cut)

abbrev Pins := Option (Σ z : I × Bool × g.J, (g.facets z.1 z.2.1 z.2.2).s)

def pin (w : g.Pins) : Assembly.Price := w.elim 0 fun z => z.2.val

open Classical in
def tip (i : I) (u : Bool) (j : g.J) (w : g.Pins) : Assembly.Price :=
  if g.pin w ∈ (g.facets i u j).s then g.pin w else 0

lemma tip_mem (i u j w) :
    g.tip i u j w = 0 ∨ g.tip i u j w ∈ (g.facets i u j).s := by
  unfold tip
  split <;> simp_all

lemma tipped {i u j f} (h : f ∈ (g.facets i u j).s) :
    ∃ w, g.tip i u j w = f :=
  ⟨some ⟨(i,u,j),f,h⟩, by simp [tip,pin,h]⟩

def palette (k : ℕ) : Config I g.J g.Pins where
  near := g.near
  far := g.far
  reach := 1
  w _ := 0
  point := (dart k g.whisk).1
  h _ := (dart k g.whisk).2
  cut _ := -1
  bonus _ := 0
  side i u j w := dart k (g.tip i u j w)
  d _ _ _ := -1

variable (k : ℕ)

lemma head_low (i) : (g.palette k).h i < -1 :=
  show -2 + k * (-g.near) < -1 by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) g.pos.le]

lemma valid : (g.palette k).Valid where
  near_pos := g.pos
  near_lt := g.lt
  reach_pos := zero_lt_one
  zero_mem := ⟨none,rfl⟩
  h_neg i := (g.head_low k i).trans (by norm_num)
  cut_neg _ := neg_one_lt_zero
  d_neg _ _ _ := neg_one_lt_zero
  h_lt i _ _ := g.head_low k i

lemma tip_le {i j q} (hq : q ∈ closure (g.tile i j : Set Plane)) (w) :
    eval (g.tip i g.sign j w) q ≤ 0 := by
  rcases g.tip_mem i g.sign j w with e|h
  · simp [e,eval]
  refine closure_minimal (t := {q | eval (g.tip i g.sign j w) q ≤ 0}) ?_
    (isClosed_le (by unfold eval; fun_prop) continuous_const) hq
  have he := (g.facets i g.sign j).eq
  have e : (g.tile i j : Set Plane) = region (g.facets i g.sign j).s := by
    simpa [panel] using he
  rw [e]
  exact fun _ hq' => (hq' _ h).le

lemma head_le {q} (h : (if g.sign then q.im else -q.im) ≤ g.near) (i) :
    (g.palette k).head i q ≤ 0 := by
  change eval (dart k g.whisk) q ≤ 0
  rw [eval_dart,eval_whisk]
  exact add_nonpos (by norm_num)
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h))

lemma wing {q u} (h : q ∈ (g.palette k).band u) (i) :
    (g.palette k).profile i u q ≤ 0 := by
  by_cases e : u = g.sign
  · subst u
    obtain ⟨j,hj⟩ := g.cover i q
    have hc : (g.palette k).clause i g.sign j q ≤ 0 := by
      refine ciSup_le fun w => ?_
      change eval (dart k (g.tip i g.sign j w)) q ≤ 0
      rw [eval_dart]
      exact add_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (g.tip_le hj w))
    exact min_le_of_right_le ((ciInf_le (Set.finite_range _).bddBelow j).trans hc)
  · refine min_le_of_left_le (g.head_le k ?_ i)
    simp only [Config.band,Config.lo,Config.hi,palette,Set.mem_ofPred_eq,Set.mem_Ioo] at h
    cases u <;> cases he : g.sign <;> simp_all <;> linarith [g.pos]

lemma trunc (i q) : (g.palette k).trunc i q ≤ 0 := by
  unfold Config.trunc
  split
  · next h =>
    refine g.head_le k ?_ i
    have hb := abs_lt.mp (show |q.im| < g.near from h)
    split <;> linarith
  split
  · exact g.wing k ‹_› i
  split
  · exact g.wing k ‹_› i
  · exact le_rfl
end Design

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
