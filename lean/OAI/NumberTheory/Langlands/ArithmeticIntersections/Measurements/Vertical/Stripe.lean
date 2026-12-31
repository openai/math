module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SpectrumAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut

/-!
# Half-spaces and bands in vertical frequency
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

variable {c d : ℝ}

/-- Below a nonzero vertical-frequency cut. -/
def below (hc : c ≠ 0) : Cell Plane := .halfCell Complex.I c hc

/-- Above a nonzero vertical-frequency cut. -/
def above (hc : c ≠ 0) : Cell Plane := .halfCell (-Complex.I) (-c) (neg_ne_zero.mpr hc)

/-- A vertical-frequency band. -/
def stripe (hc : c ≠ 0) (hd : d ≠ 0) : Cell Plane := above hc ⊓ below hd

variable {q : Plane}

@[simp] lemma mem_below {hc : c ≠ 0} : q ∈ below hc ↔ q.im < c := by simp [below]
@[simp] lemma mem_above {hc : c ≠ 0} : q ∈ above hc ↔ c < q.im := by simp [above]
@[simp] lemma mem_stripe {hc : c ≠ 0} {hd : d ≠ 0} :
    q ∈ stripe hc hd ↔ c < q.im ∧ q.im < d := by
  exact and_congr mem_above mem_below

lemma disjoint_below_above {hc : c ≠ 0} {hd : d ≠ 0} (h : c ≤ d) :
    Disjoint (below hc) (above hd) :=
  fun _ ha hb _ hx => ((mem_above.mp (hb hx)).not_ge ((mem_below.mp (ha hx)).le.trans h)).elim

lemma compactVert_stripe (hc : c ≠ 0) (hd : d ≠ 0) : (stripe hc hd).CompactVert :=
  ⟨max d (-c), fun _ hx => abs_le.mpr
    ⟨neg_le.mp ((neg_le_neg (mem_stripe.mp hx).1.le).trans (le_max_right ..)),
      (mem_stripe.mp hx).2.le.trans (le_max_left ..)⟩⟩

lemma exists_stripe {C : Cell Plane} (h : C.CompactVert) :
    ∃ (R : ℝ) (hR : 0 < R), C ≤ stripe (neg_ne_zero.mpr hR.ne') hR.ne' := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨R,hR⟩ := exists_gt (max r 0)
  exact ⟨R,(le_max_right ..).trans_lt hR, fun _ hx =>
    mem_stripe.mpr (abs_lt.mp ((hr _ hx).trans_lt ((le_max_left ..).trans_lt hR)))⟩

lemma below_mono {hc : c ≠ 0} {hd : d ≠ 0} (h : c ≤ d) : below hc ≤ below hd :=
  fun _ hx => mem_below.mpr ((mem_below.mp hx).trans_le h)

lemma above_anti {hc : c ≠ 0} {hd : d ≠ 0} (h : c ≤ d) : above hd ≤ above hc :=
  fun _ hx => mem_above.mpr (h.trans_lt (mem_above.mp hx))

variable {A : Type*} [CommRing A] (P : CellCuts Plane A)

lemma proj_below_above (hc : c ≠ 0) (x : A) :
    P.proj (below hc) x + P.proj (above hc) x = x := by
  simpa [below,above,Fintype.sum_bool] using
    P.sum_proj (Cell.subdivision_inf_halfCell (c := ⊤) (v := Complex.I) hc) x

lemma proj_stripe (hc : c ≠ 0) (hd : d ≠ 0) (h : c ≤ d) (x : A) :
    P.proj (stripe hc hd) x =
      P.proj (below hd) x - P.proj (below hc) x := by
  rw [eq_sub_iff_add_eq,add_comm]
  have e := proj_below_above P hc (P.proj (below hd) x)
  rwa [P.proj_proj,inf_eq_left.mpr (below_mono h),P.proj_proj] at e

lemma proj_three (hc : c ≠ 0) (hd : d ≠ 0) (h : c ≤ d) (x : A) :
    P.proj (below hc) x + P.proj (above hd) x + P.proj (stripe hc hd) x = x := by
  rw [proj_stripe P hc hd h]
  calc
    _ = P.proj (below hd) x + P.proj (above hd) x := by abel
    _ = x := proj_below_above P hd x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
