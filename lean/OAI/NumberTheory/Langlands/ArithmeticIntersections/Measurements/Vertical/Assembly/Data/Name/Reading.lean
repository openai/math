module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Glue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Crossing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis

/-!
# Reading criteria and copying from spectral bounds
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} [Law d] [Nontrivial N] {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw

namespace Name

variable {X Y : d.Name w t}

variable {a : Apt N} {l : Plane} {b r : ℝ} {e : Set L}

lemma Sec.estimate (h : Sec a X (here t l b)) {c : Cell Plane}
    (hr : ∀ z ∈ c, r ≤ ⟪l,z⟫ + b) : Grade (project a c X) r := by
  refine Sec.grade (a := a)
    ((h.project_sec c).of_fence (h.bound.pr a c).fence (fun z hz => ?_))
  rw [eval_here, eval_vert]
  linarith [hr z hz]

lemma Bound.here_iff (hx : Bound X) :
    Sec a X (here t l b) ↔
      ∀ (c : Cell Plane) r, (∀ z ∈ c, r ≤ ⟪l,z⟫ + b) → Grade (project a c X) r := by
  refine ⟨fun h _ _ => h.estimate, fun h => ?_⟩
  refine hx.sec_of_lower (fun ε he => hx.glue_top fun z => ?_)
  have cont : Continuous (fun q => ⟪l,q⟫) := continuous_const.inner continuous_id
  obtain ⟨c,hc,sub⟩ := Cell.exists_mem_subset (cont.continuousAt (x := z)
    (Ioo_mem_nhds (sub_lt_self _ (half_pos he)) (lt_add_of_pos_right _ (half_pos he))))
  have near (q) (hq : q ∈ c) : ⟪l,q⟫ ∈ Set.Ioo (⟪l,z⟫-ε/2) (⟪l,z⟫+ε/2) := sub hq
  have g := h c (⟪l,z⟫-ε/2+b) (fun q hq => by linarith [(near q hq).1])
  have supp := hx.pr a c
  refine ⟨c,hc,(supp.bound.vertical a g).of_fence supp.fence (fun q hq => ?_)⟩
  rw [eval_lower, eval_here, eval_vert]
  linarith [(near q hq).2]

lemma read_iff (hx : d.Compact w x) (t a l b) :
    d.Read w (a.atTime t l) x b ↔
      ∀ (c : Cell Plane) r, (∀ z ∈ c, r ≤ ⟪l,z⟫ + b) →
        Grade (project a c (val w t x)) r := by
  rw [← (bound_val hx t).here_iff, sec_val_iff hx, secured_here]

lemma copy (he : d.Holds w (0,t) e)
    (h : ∀ (c : Cell Plane) r, (∀ z ∈ c, r ≤ ⟪l,z⟫) →
      Grade (project a c (flag w t e)) r) :
    d.Holds w (a.atTime t l) e := by
  refine Law.copy he _ (fun b _ ε hε => ?_)
  obtain ⟨n,hn⟩ := (limits_trunc (flag w t e) ε hε b).exists
  have hx := trunc_bound (flag w t e) n
  have sec : Sec a (trunc n (flag w t e)) (here t l 0) := by
    refine hx.here_iff.mpr (fun c r hr => ?_)
    rw [project_trunc]
    exact trunc_grade n (h c r (by simpa only [add_zero] using hr))
  obtain ⟨u,k,live,x,xr⟩ := free_get (he.generic_live.and hx.eventually)
  obtain ⟨v,i,g⟩ := hn.at_rep (xr.1.sub (rep_flag he k.le live))
  exact ⟨v,k.free_trans i, live_ext i.le live, x, (xr.extend i.le).2, g,
    secured_here.mp ((xr.extend i.le).of_sec sec)⟩

lemma rel_flag {s} (hs : d.Holds w (0,s) e) (ht : d.Holds w (0,t) e)
    (a) {c : Cell Plane} (hc : c.CompactVert) :
    Rel (project a c (flag w s e)) (project a c (flag w t e)) := by
  obtain ⟨u,k,h,h'⟩ := free_get (hs.generic_live.and ht.generic_live)
  exact rel_compactVert k (rep_flag hs k.le h) (rep_flag ht k.le h') a hc

/-! ## Half-space reading and crossing test -/

/-- Half-space ℓ < b, with b given by its positivity proof. -/
def below (l : Plane) (hb : 0 < b) := Cell.halfCell l b hb.ne'

def above (l : Plane) (hb : 0 < b) :=
  Cell.halfCell (-l) (-b) (neg_ne_zero.mpr hb.ne')

@[simp] lemma mem_below {hb : 0 < b} {z} :
    z ∈ below l hb ↔ ⟪l,z⟫ < b := Cell.mem_halfCell

@[simp] lemma mem_above {hb : 0 < b} {z} :
    z ∈ above l hb ↔ b < ⟪l,z⟫ := by
  rw [above, Cell.mem_halfCell, inner_neg_left, neg_lt_neg_iff]

lemma below_plus (a l) (hb : 0 < b) (X : d.Name w t) :
    project a (below l hb) X + project a (above l hb) X = X :=
  project_half _ _ _ _

lemma above_noncentral (l) (hb : 0 < b) : ¬(above l hb).IsCentral := by
  simpa [Cell.IsCentral] using hb.le

lemma Sec.from_low {s} (sec : Sec a X (here t (s • l) 0))
    (hs : s ∈ Set.Icc (0:ℝ) 1)
    {hb : 0 < b} (low : Grade (project a (below l hb) X) b) :
    Grade X (s*b) := by
  rw [← below_plus a l hb X]
  refine (low.mono (mul_le_of_le_one_left hb.le hs.2)).add (sec.estimate (fun z hz => ?_))
  rw [real_inner_smul_left, add_zero]
  exact mul_le_mul_of_nonneg_left (mem_above.mp hz).le hs.1

/-- Read the AS discrepancy by crossing: needs a little spectral room above b. -/
lemma cross (he : d.Holds w (0,t) e) (hend : d.Holds w (a.atTime t l) e)
    {hb : 0 < b} (hx : Supp a (below l hb) X)
    (g : Grade (X - flag w t e) r) (hr : 0 < r)
    {c} (bc : b < c) (hc : c ≤ Real.log p)
    (low : Grade (project a (below l (hb.trans bc)) (X^p-X)) c) :
    Sec a (X^p-X) (here t l 0) := by
  obtain ⟨u,k,live,x,xr⟩ := free_get (he.generic_live.and hx.bound.eventually)
  have ray : d.Ray u a x (l,-b) := xr.of_beam (supp_half.mp hx)
  have grade := (xr.1.sub (rep_flag he k.le live)).of_grade g
  have diff := (xr.pow p).sub xr
  refine diff.sec k (crossing (he.extend k.le) live (hend.extend k.le)
    hb.le bc hc xr.2 ray grade hr (fun s hs h => ?_))
  exact diff.1.of_grade ((diff.sec k h).from_low hs low)

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
