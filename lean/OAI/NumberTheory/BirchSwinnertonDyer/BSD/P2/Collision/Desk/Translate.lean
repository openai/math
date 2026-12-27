module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Desk.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-! Translation into a slightly wider room, preserving finite-place drops. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Polynomial Real Filter
open scoped Classical

namespace BSD.P2.Collision.Desk
open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat

variable (D : Desk)

def matrix (j : ℕ) : Mat D.c D.c :=
  fun _ => Matrix.of fun u v => (taylor (j:Qbar) (X^(coord v).val)).coeff (coord u).val

lemma poly_mulVec (j : ℕ) {n : ℕ} (x : D.Page n) :
    poly ((D.matrix j n).mulVec x) = taylor (j:Qbar) (poly x) := by
  symm
  refine (poly_vec (d := Canvas.degrees family D.widths n) (by rw [natDegree_taylor]; exact deg_poly _)).symm.trans ?_
  congr 1
  funext u
  simp only [vec,poly,_root_.map_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← C_mul_X_pow_eq_monomial,taylor_mul,taylor_C,coeff_C_mul,mul_comm]
  rfl

def fee (j : ℕ) := ((D.a:ℝ) * pad j) • Pole.H

lemma fee_valid (j) : (D.fee j).Valid D.F := Pole.Valid.H.smul _


def gaugeAbs (v : AbsPlace) : Gauge Qbar where
  H := Pole.H (.inl v)
  av := v.abs
  cases := by rw [Pole.H_inl]; split <;> simp
  ultra h := by
    rw [Pole.H_inl] at h
    split at h
    · exact (one_ne_zero h).elim
    exact AbsPlace.nonarch ‹_›

lemma matrix_bound (j : ℕ) (p : Pole) :
    MatBound D.σ D.F (p+D.fee j-p) (D.matrix j) := by
  rw [add_sub_cancel_left]
  refine Bound.of_exact ?_
  filter_upwards [D.ord_eventually] with n hn ⟨x,y⟩
  change Exact _ _ _ _ ((taylor (j:Qbar) (X^(coord y).val)).coeff _)
  refine ⟨?_,fun v => ?_⟩
  · let a := (taylor (j:D.F) (X^(coord y).val)).coeff (coord x)
    have ha := show val D.F a ∈ D.F.toIntermediateField from a.2
    simpa [a, ← coeff_map,-val_apply] using ha
  · let g := gaugeAbs v
    have hy : (X ^ (coord y).val : Qbar[X]).natDegree ≤ D.ord n := by
      rw [natDegree_X_pow]; exact Nat.lt_succ_iff.mp (coord y).isLt
    have h0 : g.Fits (X ^ (coord y).val) 0 := by simpa using g.X_fit.pow (coord y).val
    refine ((h0.taylor_bound hy (mul_nonneg (Nat.cast_nonneg _) g.H_nn)
      (g.av_nat_price j)).coeff _).trans (exp_le_exp.mpr ?_)
    rw [fee,Pole.smul_apply]
    change _ ≤ n.factorial * (_ * pad j * g.H)
    rw [zero_add,← add_mul, mul_assoc _ (pad j), ← mul_assoc _ (D.a:ℝ),← hn]
    gcongr
    · exact g.H_nn
    · unfold pad; linarith

abbrev translate (j : ℕ) (p : Pole) : room D.c D.F p ⟶ room D.c D.F (p+D.fee j) :=
  roomMap D.c D.c D.F p _ (D.matrix j)

variable {D} {p q : Pole}

lemma in_jet (hp : p.Valid D.F) (j : ℕ) {I : Index} {x : D.Sheet I} (hx : BB D.σ D.F p x)
    (h : ℝ) :
    In (roomRead D.c D.F p I x) (D.cut p (jet D.a j) h) ↔
      ∀ᶠ r in pairs D.σ I, Vanish (poly (delta x r)) j (count (h*D.a) r.n.factorial) := by
  rw [cut_jet]
  simpa using! in_atX (z := (j:D.F)) (t := h*D.a) hp hx

lemma pull_translate (hp : p.Valid D.F) (j : ℕ) (h : ℝ) :
    (D.cut _ (jet D.a (0:ℕ)) h).pull (D.translate j p) = D.cut p (jet D.a j) h := by
  refine eq_of_in fun I x => ?_
  have hq := hp.add (D.fee_valid j)
  have hm := D.matrix_bound j p
  obtain ⟨y,hy,rfl⟩ := roomRead_surj hp x
  rw [in_pull,translate,roomMap_read hp hq hm hy,in_jet hq _ (hm.run hy),in_jet hp _ hy]
  simp_rw [delta_run,poly_mulVec,Nat.cast_zero,Vanish,taylor_zero]

lemma pull_drop (hp : p.Valid D.F) (hq : q.Valid D.F) (le : q ≤ p)
    (arch : ∀ v : AbsPlace, v.IsArch → q (.inl v) = p (.inl v)) (j : ℕ) :
    (roomCut D.c D.F (p+D.fee j) (q+D.fee j)).pull (D.translate j p) ≤ roomCut D.c D.F p q := by
  have hp' := hp.add (D.fee_valid j)
  have hq' := hq.add (D.fee_valid j)
  have hm := D.matrix_bound j p
  refine le_of_in fun I x => ?_
  obtain ⟨y,hy,rfl⟩ := roomRead_surj hp x
  rw [in_pull,translate,roomMap_read hp hp' hm hy,in_roomCut_exact hp' hq'
    (add_le_add_left le _) (hm.run hy),in_roomCut_exact hp hq le hy]
  intro h
  filter_upwards [h,BB.pairs_exact D.c hy hp] with r hr hr' i
  refine ⟨(hr' i).1,fun v => ?_⟩
  by_cases hv : v.IsArch
  · rw [arch _ hv]; exact (hr' _).2 _
  let g := gaugeAbs v
  have hz : g.H = 0 := by simp [g,gaugeAbs,Pole.H_inl,hv]
  let z := delta (run (D.matrix j) y) r
  let a := (D.σ.k r.n : ℝ) * q (.inl v)
  have hh (i) : g.av ((poly z).coeff i) ≤ exp a := by
    rw [coeff_poly]
    split
    · simpa [fee,Pole.H_inl,hv] using! (hr _).2 v
    · rw [map_zero]; exact (exp_pos _).le
  have hj : g.av (-(j:Qbar)) ≤ exp 0 := by simpa [hz] using g.av_nat_price j
  have := (g.taylor_fit hh (deg_poly _) le_rfl hj).coeff (coord i)
  simpa [z,delta_run,poly_mulVec,taylor_taylor,hz,coeff_poly_coord] using! this

lemma gap_drop (hp : p.Valid D.F) (hq : q.Valid D.F) (le : q ≤ p) (j : ℕ) (h : ℝ) :
    dirDist (D.cut p (jet D.a j) h) (roomCut D.c D.F p q) =
      size (D.cut p (jet D.a j) h) - size (D.cut q (jet D.a j) h) := by
  let f := roomIncl D.c D.F q p
  have hf : Mono f := roomIncl_mono hq hp le
  have pull : (D.cut p (jet D.a j) h).pull f = D.cut q (jet D.a j) h := by
    refine eq_of_in fun I x => ?_
    obtain ⟨y,hy,rfl⟩ := roomRead_surj hq x
    rw [in_pull,roomIncl_read hq hp le hy,in_jet hp _ (hy.mono le),in_jet hq _ hy]
  erw [dirDist, ← pull, ← size_push_of_mono f ((D.cut p _ _).pull f),
    Subobject.push_pull, inf_comm]
  rfl

end BSD.P2.Collision.Desk

end OAI.NumberTheory.BirchSwinnertonDyer
