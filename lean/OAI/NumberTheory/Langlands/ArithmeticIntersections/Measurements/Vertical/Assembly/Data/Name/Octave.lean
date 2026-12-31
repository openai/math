module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Reading
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaCells

/-!
# Reverse copying on octaves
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

variable {a : Apt N} {l : Plane} {b c r δ ε : ℝ} {e : Set L} {j : Cell Plane}

lemma pow_sep {hb : 0 < b}
    (hon : (cuts a).On (above l hb) Y)
    (hj : ∀ z ∈ j, ⟪l,z⟫ < p*b) :
    project a j (Y^p) = 0 := by
  rw [show Y^p = ∏ _i : Fin p, Y by simp, ← proj_eq]
  refine (cuts a).prod_disjoint _ (c := fun _ => above l hb) (fun _ _ => hon) ?_
  intro z hz h
  apply (hj _ h).not_ge
  rw [inner_sum]
  simpa using Finset.sum_le_sum (fun i hi => (mem_above.mp (hz i hi)).le)

/-- Below pb, the AS discrepancy mod p agrees with the above-b part. -/
lemma octave_congruence (he : d.Holds w (0,t) e) {hb : 0 < b}
    (g : Grade (X - project a (below l hb) (flag w t e)) (Real.log p))
    (hj : ∀ z ∈ j, ⟪l,z⟫ < p*b) :
    Grade (project a j (X^p-X) - project a (j ⊓ above l hb) (flag w t e))
      (Real.log p) := by
  let E := flag w t e
  let Y := project a (above l hb) E
  have ge := flag_grade he
  have gy : Grade Y 0 := project_grade _ _ ge
  have gx : Grade X 0 := by
    simpa using (g.mono (log_prime_pos p).le).add (project_grade a (below l hb) ge)
  have gz : Grade (X+Y-E) (Real.log p) := by
    rw [← below_plus a l hb E, add_sub_add_right_eq_sub]
    exact g
  have gp := grade_sub_pow (gx.add gy) ge gz p
  rw [(flag_idempotent he).pow_eq (Fact.out (p := p.Prime)).ne_zero] at gp
  have k := project_grade a j
    (((grade_add_pow gx gy).symm.trans gp).trans gz.symm)
  rw [show X^p+Y^p-(X+Y) = X^p-X+Y^p-Y by abel,
    map_sub, map_add,
    pow_sep (show (cuts a).On _ Y from (cuts a).on_proj _ _) hj, add_zero] at k
  rw [← project_project]
  exact k

lemma copied_here (he : d.Holds w (0,t) e) (hend : d.Holds w (a.atTime t l) e)
    (hb : 0 < b) (hb' : p*b < Real.log p)
    (hj : ∀ z ∈ j, ⟪l,z⟫ ∈ Set.Ioo b (p*b))
    (hr : ∀ z ∈ j, r ≤ ⟪l,z⟫) (small_r : r ≤ Real.log p)
    (hx : Supp a (below l hb) X)
    (g : Grade (X - project a (below l hb) (flag w t e)) (Real.log p))
    (pos : 0 < δ)
    (hi : Grade (project a (above l hb) (flag w t e)) δ)
    (bc : b < c) (hc : c < p*b)
    (thin : Grade (project a (below l (hb.trans bc) ⊓ above l hb) (flag w t e)) (Real.log p)) :
    Grade (project a j (flag w t e)) r := by
  have k : Grade (X - flag w t e) (min (Real.log p) δ) := by
    rw [← below_plus a l hb (flag w t e), ← sub_sub]
    exact (g.mono (min_le_left _ _)).sub (hi.mono (min_le_right _ _))
  have sec : Sec a (X^p-X) (here t l 0) := by
    refine cross he hend hx k (lt_min (log_prime_pos p) pos) bc (hc.trans hb').le ?_
    have congr := octave_congruence he g (j := below l (hb.trans bc))
      (fun z hz => (mem_below.mp hz).trans hc)
    simpa using (congr.add thin).mono (hc.trans hb').le
  have congr := octave_congruence he g (j := j) (fun z hz => (hj z hz).2)
  have sub : j ≤ above l hb := fun z hz => mem_above.mpr (hj z hz).1
  rw [inf_eq_left.mpr sub] at congr
  have g' := (congr.mono small_r).symm.add
    (sec.estimate (by simpa only [add_zero] using hr))
  rwa [sub_add_cancel] at g'

lemma high_close (hb : 0 < b) (g : Grade X 0) (a l) (he : 0 < ε) :
    ∃ δ > 0, Close ε δ (project a (above l hb) X) := by
  have nn : 0 ≤ (Λ Plane).real (above l hb) := measureReal_nonneg
  let δ := ε / ((Λ Plane).real (above l hb)+1)
  have pos : 0 < δ := by unfold δ; positivity
  refine ⟨δ,pos,upgrade (above_noncentral _ _) ((cuts a).on_proj _ _)
    (project_grade _ _ g) _ ?_⟩
  rw [sub_zero, max_eq_left pos.le]
  have eq : δ * ((Λ Plane).real (above l hb)+1) = ε :=
    div_mul_cancel₀ _ (by positivity)
  linarith

lemma thin_close (hb : 0 < b) (g : Grade X 0) (a l) (he : 0 < ε) :
    ∃ c, ∃ bc : b < c, c < p*b ∧ Close ε (Real.log p)
      (project a (below l (hb.trans bc) ⊓ above l hb) X) := by
  have lim := strip_lim (above l hb).isOpen (Cell.Λ_lt_top (above_noncentral _ _)) (-l,b)
  have lim' : Tendsto (fun n =>
      Real.log p * (Λ Plane).real (strip (above l hb) (-l,b) (gap n)))
      atTop (nhds 0) := by
    simpa [Function.comp_def, measureReal_def] using
      ((ENNReal.tendsto_toReal (by simp)).comp lim).const_mul (Real.log p)
  have bp : 0 < p*b - b :=
    sub_pos.mpr (lt_mul_of_one_lt_left hb
      (by exact_mod_cast (Fact.out (p := p.Prime)).one_lt))
  obtain ⟨n,price,lt⟩ := ((lim'.eventually (gt_mem_nhds he)).and
    (gap_lim.eventually (gt_mem_nhds bp))).exists
  have bc := lt_add_of_pos_right b (gap_pos n)
  have nc : ¬(below l (hb.trans bc) ⊓ above l hb).IsCentral :=
    fun h => above_noncentral l hb (Cell.mem_inf.mp h).2
  refine ⟨_,bc,by simpa [Set.mem_Iio, lt_sub_iff_add_lt'] using lt,
    upgrade nc ((cuts a).on_proj _ _) (project_grade _ _ g) _ ?_⟩
  have eq : ((below l (hb.trans bc) ⊓ above l hb : Cell Plane) : Set Plane) =
      strip (above l hb) (-l,b) (gap n) := by
    ext
    simp only [SetLike.mem_coe, Cell.mem_inf, mem_below, mem_above, mem_strip, eval,
      inner_neg_left]
    constructor
    · rintro ⟨_,_⟩; exact ⟨by linarith,by linarith,by assumption⟩
    · rintro ⟨_,_,h⟩; exact ⟨by linarith,h⟩
  rw [sub_zero, max_eq_left (log_prime_pos p).le, eq]
  exact price

lemma close_three {Z : d.Name w t}
    (hx : Close (ε/3) b X) (hy : Close (ε/3) c Y) (hz : Close (ε/3) r Z) :
    ∃ u, ∃ k : d.Cost w u ε, Grade (map k.le X) b ∧ Grade (map k.le Y) c ∧
      Grade (map k.le Z) r := by
  obtain ⟨u,k,x⟩ := hx
  obtain ⟨v,i,y,z⟩ := (hy.extend k.le).both (hz.extend k.le)
  have g := map_grade i.le x
  rw [map_trans] at y z g
  exact ⟨v,cost_mono (cost_trans k i) (by linarith),g,y,z⟩

lemma copied (he : d.Holds w (0,t) e) (hend : d.Holds w (a.atTime t l) e)
    (hb : 0 < b) (hb' : p*b < Real.log p)
    (hj : ∀ z ∈ j, ⟪l,z⟫ ∈ Set.Ioo b (p*b))
    (hr : ∀ z ∈ j, r ≤ ⟪l,z⟫) :
    Grade (project a j (flag w t e)) r := by
  by_cases le : r ≤ Real.log p
  swap
  · have bot : j = ⊥ :=
      bot_unique (fun z hz => (le ((hr z hz).trans ((hj z hz).2.trans hb').le)).elim)
    rw [bot, project_bot]
    exact grade_zero
  refine grade_of_close (fun ε hε => ?_)
  have pos : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hi⟩ := high_close hb (flag_grade he) a l pos
  obtain ⟨c,bc,hc,thin⟩ := thin_close hb (flag_grade he) a l pos
  obtain ⟨n,hn⟩ := ((limits_trunc (flag w t e)).pr a (below l hb) _ pos (Real.log p)).exists
  obtain ⟨u,k,g,g',g''⟩ := close_three hn hi thin
  refine ⟨u,k,?_⟩
  simp only [map_sub, map_project, map_trunc, map_flag _ he] at g g' g'' ⊢
  exact copied_here (he.extend k.le) (hend.extend k.le) hb hb' hj hr le
    ((trunc_bound _ _).pr _ _) g hδ g' bc hc g''

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
