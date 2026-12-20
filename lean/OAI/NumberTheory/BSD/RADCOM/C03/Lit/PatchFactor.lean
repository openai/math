module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PatchOps
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Factor
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-! # Transfer of image inclusion over nonarchimedean places -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Budget Mold Mold.Mat

variable (W : Coh) [W.Coords] {r : RP} {S : Zone r} {h c : ℝ}
variable {X Y : Mold} {ι : Type*} {s : Finset ι} {Z : ι → Mold}

lemma patch_sum_im_le {A : ι → X.Mat Y} {U : W.C.Cut}
    (p : 0 ≤ h)
    (hx : X.Good ⊤) (hy : Y.Good ⊤) (e : X.grade = Y.grade)
    (ha : ∀ i ∈ s, (A i).Local S c)
    (hu : ∀ i ∈ s, (W.patch S h c (A i)).im ≤ U) :
    (W.patch S h c (∑ i ∈ s, A i)).im ≤ U := by
  let P (B : X.Mat Y) := B.Local S c ∧ (W.patch S h c B).im ≤ U
  apply And.right (a := (∑ i ∈ s, A i).Local S c)
  refine Finset.sum_induction A P ?_ ⟨local_zero hx hy e,?_⟩ (fun i hi => ⟨ha i hi,hu i hi⟩)
  · rintro B D ⟨b,u⟩ ⟨d,v⟩
    refine ⟨b.add d,?_⟩
    rw [W.patch_add p b d]
    chase only [u,v,W.patch_on S h c B,W.patch_on S h c D]
  · rw [W.patch_zero S p c hx hy e]
    chase

lemma patch_sum_le_ker {A : ι → X.Mat Y} {U : W.C.Cut}
    (p : 0 ≤ h)
    (hx : X.Good ⊤) (hy : Y.Good ⊤) (e : X.grade = Y.grade)
    (ha : ∀ i ∈ s, (A i).Local S c)
    (u : U ≤ ((W.place r).red h (W.lit.obj X)).full)
    (hu : ∀ i ∈ s, U ≤ (W.patch S h c (A i)).ker) :
    U ≤ (W.patch S h c (∑ i ∈ s, A i)).ker := by
  let P (B : X.Mat Y) := B.Local S c ∧ U ≤ (W.patch S h c B).ker
  apply And.right (a := (∑ i ∈ s, A i).Local S c)
  refine Finset.sum_induction A P ?_ ⟨local_zero hx hy e,?_⟩ (fun i hi => ⟨ha i hi,hu i hi⟩)
  · rintro B D ⟨b,v⟩ ⟨d,w⟩
    refine ⟨b.add d,?_⟩
    rw [W.patch_add p b d]
    chase only [v,w,W.patch_on S h c B,W.patch_on S h c D]
  · rw [W.patch_zero S p c hx hy e]
    chase only [u]

variable {q : Nat.Primes} {S : Zone (some q)} {B : X.Mat Y}

/-- If the columns of B are locally in the integral span of the
columns of the A's up to small enough error, the image is contained
in the sum of images on reduction.

All estimates are `Low`, so allow subexponential loss. Coefficients
may be in KB and the premise is placewise. -/
lemma patch_im_le_sup {A : ∀ i, (Z i).Mat Y} (p : 0 ≤ h)
    (hb : B.Local S c) (ha : ∀ i ∈ s, (A i).Local S c)
    (pv : ∀ v ∈ S, ∃ C : ∀ i, X.Mat (Z i), (∀ i ∈ s, Low v 0 (entries (C i))) ∧
      Low v (c-h) (entries (B - ∑ i ∈ s, A i ⊚ₘ C i))) :
    (W.patch S h c B).im ≤ s.sup (fun i => (W.patch S h c (A i)).im) := by
  obtain ⟨C,l,err⟩ := factor_right p ha hb pv
  rw [W.patch_congr p hb err]
  apply W.patch_sum_im_le p hb.src hb.tgt hb.grade
  · exact fun i hi => by simpa using (ha i hi).comp (l i hi)
  · intro i hi
    rw [W.patch_comp_zero p (ha i hi) (l i hi)]
    apply le_trans _ (Finset.le_sup (f := fun j => (W.patch S h c (A j)).im) hi)
    chase

/-- Row-span analogue for simultaneous kernels. -/
lemma patch_le_ker {A : ∀ i, X.Mat (Z i)} (p : 0 ≤ h)
    (hb : B.Local S c) (ha : ∀ i ∈ s, (A i).Local S c)
    (pv : ∀ v ∈ S, ∃ C : ∀ i, (Z i).Mat Y, (∀ i ∈ s, Low v 0 (entries (C i))) ∧
      Low v (c-h) (entries (B - ∑ i ∈ s, C i ⊚ₘ A i)))
    {U : W.C.Cut} (u : U ≤ ((W.place (some q)).red h (W.lit.obj X)).full)
    (hu : ∀ i ∈ s, U ≤ (W.patch S h c (A i)).ker) :
    U ≤ (W.patch S h c B).ker := by
  obtain ⟨C,l,err⟩ := factor_left p ha hb pv
  rw [W.patch_congr p hb err]
  refine W.patch_sum_le_ker p hb.src hb.tgt hb.grade ?_ u ?_
  · exact fun i hi => by simpa using (l i hi).comp (ha i hi)
  · intro i hi
    have eq := W.patch_comp p (l i hi) (ha i hi)
    rw [zero_add] at eq
    rw [eq]
    chase only [hu i hi]

lemma patch_im_le {T : Mold} {A : T.Mat Y} (p : 0 ≤ h)
    (hb : B.Local S c) (ha : A.Local S c)
    (pv : ∀ v ∈ S, ∃ C : X.Mat T, Low v 0 (entries C) ∧
      Low v (c-h) (entries (B - A ⊚ₘ C))) :
    (W.patch S h c B).im ≤ (W.patch S h c A).im := by
  have h := W.patch_im_le_sup (s := {()}) (A := fun _ => A) p hb (fun _ _ => ha)
    (fun v hv => by
      obtain ⟨C,l,e⟩ := pv v hv
      exact ⟨fun _ => C, fun _ _ => l, by simpa⟩)
  simpa using h

lemma patch_ker_le {T : Mold} {A : X.Mat T} (p : 0 ≤ h)
    (ha : A.Local S c) (hb : B.Local S c)
    (pv : ∀ v ∈ S, ∃ C : T.Mat Y, Low v 0 (entries C) ∧
      Low v (c-h) (entries (B - C ⊚ₘ A))) :
    (W.patch S h c A).ker ≤ (W.patch S h c B).ker := by
  refine W.patch_le_ker (s := {()}) (A := fun _ => A) p hb (fun _ _ => ha)
    ?_ (by wt) (fun _ _ => le_rfl)
  intro v hv
  obtain ⟨C,l,e⟩ := pv v hv
  exact ⟨fun _ => C, fun _ _ => l, by simpa⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
