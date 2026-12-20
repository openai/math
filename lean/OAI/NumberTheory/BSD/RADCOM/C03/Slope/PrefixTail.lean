module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.SlopeTail
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

/-!
# From prefix inclusions to tail dominance

A rectangle formed from factor prefixes contributing to a product tail has rank
the product mass of the corresponding rectangle event. For a finite family of such
events the union mass is bounded by the rank of the join.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet Set OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
variable {A B : C.Ob}

variable [C.PureRects]

private lemma stairs {x y : ℝ → C.Cut} {a b : SLaw}
    (hx : ∀ r, x r ≤ A.full) (hy : ∀ r, y r ≤ B.full) (m : Antitone x)
    (lx : ∀ r, a.μ.real (Ici r) = len (x r))
    (ly : ∀ r, b.μ.real (Ici r) = len (y r))
    (t : ℝ) (s : Finset ℚ) :
    (a.μ.prod b.μ).real (⋃ q ∈ s, Ici (q : ℝ) ×ˢ Ici (t-q)) ≤
      len (s.sup fun q => x q * y (t-q)) := by
  let R (q : ℚ) := Ici (q : ℝ) ×ˢ Ici (t-q)
  let f (q : ℚ) := x q * y (t-q)
  let ν := a.μ.prod b.μ
  change ν.real (⋃ q ∈ s, R q) ≤ len (s.sup f)
  have rect (u v) : ν.real (Ici u ×ˢ Ici v) = len (x u * y v) := by
    rw [Cut.len_mul (hx u) (hy v), ← lx, ← ly]
    simp only [ν, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert q s qs ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl|hne
    · simpa [R, f] using (rect q (t-q)).le
    let r := s.min' hne
    have rs := s.min'_mem hne
    have qr : (q : ℝ) ≤ r := by exact_mod_cast (qs _ rs).le
    have le : s.sup f ≤ x r * B.full := by
      refine Finset.sup_le fun i hi => mul_le_mul' (m ?_) (hy _)
      exact_mod_cast s.min'_le i hi
    have inf : s.sup f ⊓ f q ≤ x r * y (t-q) := by
      refine (inf_le_inf le (le_refl (x q * y (t-q)))).trans ?_
      rw [Cut.mul_inf_mul_cut (hx _) (hx _) le_rfl (hy _)]
      exact mul_le_mul' inf_le_left inf_le_right
    let U := ⋃ i ∈ s, R i
    have l : len (s.sup f ⊓ f q) ≤ ν.real (U ∩ R q) := by
      refine (len_mono inf).trans ?_
      rw [← rect]
      refine measureReal_mono (subset_inter ?_ ?_)
      · exact (prod_mono_right (Ici_subset_Ici.mpr (sub_le_sub le_rfl qr))).trans
          (fun p hp => mem_iUnion₂.mpr ⟨r,rs,hp⟩)
      · exact prod_mono_left (Ici_subset_Ici.mpr qr)
    rw [Finset.set_biUnion_insert, union_comm, Finset.sup_insert, sup_comm]
    have e := measureReal_union_add_inter (μ := ν) (s := U) (t := R q)
      (measurableSet_Ici.prod measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have : ν.real (R q) = len (f q) := rect ..
    linear_combination e + this + ih + l - len_val (s.sup f) (f q)

open Filter
open scoped Topology

lemma mul_tail_bound {x y : ℝ → C.Cut} {a b : SLaw}
    (hx : ∀ r, x r ≤ A.full) (hy : ∀ r, y r ≤ B.full) (m : Antitone x)
    (lx : ∀ r, a.μ.real (Ici r) = len (x r))
    (ly : ∀ r, b.μ.real (Ici r) = len (y r))
    {t : ℝ} {W : C.Cut} (inc : ∀ r, x r * y (t-r) ≤ W) :
    (a*b).μ.real (Ioi t) ≤ len W := by
  let R (s : Finset ℚ) := ⋃ q ∈ s, Ici (q : ℝ) ×ˢ Ici (t-q)
  have h : Monotone R := fun _ _ le => biUnion_subset_biUnion_left le
  let ν := a.μ.prod b.μ
  have lim : Tendsto (fun s => ν.real (R s)) atTop (𝓝 (ν.real (⋃ s, R s))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (tendsto_measure_iUnion_atTop h)
  rw [SLaw.μ_mul, Measure.conv, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  apply le_trans _ (le_of_tendsto' lim (fun s =>
    (stairs hx hy m lx ly t s).trans (len_mono (Finset.sup_le (fun _ _ => inc _)))))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ⟨p,r⟩ (hp : t < p+r)
  obtain ⟨q,l,u⟩ := exists_rat_btwn (show t-r < p by linarith)
  exact mem_iUnion.mpr ⟨{q}, mem_iUnion₂.mpr
    ⟨q,by simp,u.le, show t - (q:ℝ) ≤ r by linarith⟩⟩

variable [C.Complete]
variable {D E F : Deg C.Cut ℝ} {u : C.Cut} {f : C.Arr}

lemma tailLE_of_prefix (hd : D.FullOn A.full) (he : E.FullOn B.full) (hg : F.FullOn u)
    (src : f.src = A*B) (m : f.Mono)
    (inc : ∀ s t, f.map (D.hi s * E.hi t) ≤ F.hi (s+t)) :
    (D.slope * E.slope).TailLE F.slope := by
  refine SLaw.tailLE_of_lt (fun s t lt => ?_)
  rw [hg.Ici]
  have x (r) := hd.le (hd.hi_reg r)
  have y (r) := he.le (he.hi_reg r)
  apply le_trans (b := len (f.comap (F.hi t)))
  · refine mul_tail_bound x y hd.antitone_hi hd.Ici he.Ici (fun r => ?_)
    rw [← Arr.map_le_iff_le_comap]
    · simpa using inc r (t-r)
    · rw [src, Ob.full_mul]
      exact mul_le_mul' (x r) (y _)
  · rw [← m.len_map (f.comap_le_full _)]
    apply len_mono
    rw [Arr.map_comap]
    exact inf_le_right.trans (hg.antitone_hi lt.le)

end OAI.NumberTheory.BSD.RADCOM.Deg
