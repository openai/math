module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Increments
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.TermLength
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory

/-!
# Lane fractions

For a single lane, monotonicity of term length under generated
increments is strengthened to monotonicity of its fraction of lane
length.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C}
  {s t r : Finset ℕ} {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T}
variable {l : Lane C} {c d q : Carrier C} {f g : Ev C.Arr}
variable {u v : Ev C.Cut}

variable [C.Linear KB] [C.Length] [hW : W.Good]
include hW

open OAI.NumberTheory.HeckeWeil.AR

variable [C.Rectangle] [C.ProductLength] [HMat.RegionTheory]
  {v : QRow ℕ}

/-- Lane rank profile on a transverse ray. -/
theorem Lane.Valid.profile (hl : l.Valid W s)
    (h : W.Test s t F A) (r : W.k.RayOn t v)
    (hv : ¬ v.RowLE (Face.cost (l.face ∪ F)).mat) :
    ∃ a b : ℝ, 0 ≤ b ∧ ∀ x : ℝ, (l.X W t F (A + x • v.sq)).rk = b * max (a + x) 0 := by
  let I := HMat.diagId t
  let D := Face.cost (l.face ∪ F)
  let b := l.coeff.rk * I.capacity (D + v.sq) (l.offset + A)
  have hc : I.IsCost D := (hl.eval h).face.kcost
  obtain ⟨a,e⟩ := hc.capacity_ray (l.offset + A) (QMat.rowLE_diagId.mpr r.cols) hv
  have f (x : ℝ) : (l.X W t F (A + x • v.sq)).rk = b * max (a + x) 0 := by
    rw [hl.rk (h.add ((r.sq.ofRat true).real_smul x)), ← add_assoc, e, ← mul_assoc]
  refine ⟨a,b,?_,f⟩
  have g := (l.X W t F (A + (1 - a) • v.sq)).rk_nonneg
  rw [f, add_sub_cancel] at g
  simpa using g


namespace Term

variable [T.BasicLaws] [C.Compatible KB] [C.Biexact]

theorem fraction_ray (hu : Term W s l.single u)
    (h : W.Test s t F A) (r : W.k.RayOn t v)
    (hv : ¬ v.RowLE (Face.cost (l.face ∪ F)).mat) {x : ℝ} (hx : 0 ≤ x) :
    len (u t F A) * (l.X W t F (A+x • v.sq)).rk ≤
      len (u t F (A+x • v.sq)) * (l.X W t F A).rk :=
  (hu.stable h.above).fraction_ray (hu.valid.regular h.above)
    (W.fresh_closed ..) (fun _ => trivial) h.face h.valid r
    ((Carrier.valid_single.mp hu.valid).profile h r hv) hx

/- Fraction inequalities telescope, using monotonicity. -/
omit hW [HMat.RegionTheory] in
private theorem telescope {a b c x y z : ℝ} (xa : a ≤ x)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hxy : x ≤ y)
    (ab : a*y ≤ b*x) (bc : b*z ≤ c*y) :
    a*z ≤ c*x := by
  rcases hx.eq_or_lt with rfl|h
  · simpa using mul_nonpos_of_nonpos_of_nonneg xa hz
  · apply le_of_mul_le_mul_left _ (h.trans_le hxy)
    linear_combination z * ab + x * bc

theorem gen_fraction (hu : Term W s l.single u) (h : W.Test s t ∅ A)
    {P} (gp : Generates W.k t (World.rows s) P) :
    len (u t ∅ A) * (l.X W t ∅ (A+P)).rk ≤
      len (u t ∅ (A+P)) * (l.X W t ∅ A).rk := by
  have hl := Carrier.valid_single.mp hu.valid
  induction gp generalizing A with
  | zero => rw [add_zero]
  | ray r hv hx =>
    refine hu.fraction_ray h r ?_ hx.le
    rw [Finset.union_empty]
    exact fun le => hv (QMat.rowLE_iff_mem.mp (le.trans hl.face.kvalid.rowLE_diagId))
  | add a _ f g =>
    rw [← add_assoc]
    exact telescope (len_mono (hu.le h)) (Ob.rk_nonneg _) (Ob.rk_nonneg _)
      (hl.term.gen_le h a) (f h) (g (h.add a.valid))

end Term
end OAI.NumberTheory.BSD.RADCOM.C05.Post
