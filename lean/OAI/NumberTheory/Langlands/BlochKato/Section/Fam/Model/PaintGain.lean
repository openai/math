module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Paint
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Splice
import OAI.NumberTheory.Langlands.FlagSlice

/-!
# Solar gain

Paper 9, toward `sr:41:41.lo`. Simpler direct argument. For a modification
`M.paint d X` along a regular finite chain, the χ gain is at least
the scalar-twist price for the scores paid on successive cells.
Work up from the lowest score. At step i enlarge the model so
far by the next scalar twist on the prefix through i. χ increases
by (at least) the corresponding difference in prices of the two
scalar twists on this prefix, since on that prefix both steps
are exactly scalar twists. Sum by parts.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [F.Sound] {M N : F.Model}
  {d : B.D} {n : ℕ}

private theorem chiOn_congr [AxisAPI] {x}
    (e : M.val ⊓ F.rep x = N.val ⊓ F.rep x) : M.chiOn ⊥ x = N.chiOn ⊥ x := by
  have c : M.chargesOn ⊥ x = N.chargesOn ⊥ x := by
    funext i
    rw [chargesOn, chargesOn, F.ax.charge_bot, F.ax.charge_bot, charge, charge, e]
  simp only [chiOn, resid, hilb, F.ax.sect_bot, e, poly, c]

variable [BasicAPI]

private theorem paint_point_le_iff (C : FlagChain F.Generic n)
    (s) (hd : 0 ≤ d) :
    M.paint d (C.point s) ≤ N ↔
      ∀ i, (twist (s i • d) M).val ⊓ F.rep (C.hi i) ≤ N.val := by
  rw [paint_le_iff hd (C.finiteStep_point s).bounded]
  simp only [C.ge_point]
  refine ⟨fun h i => le_trans (inf_le_inf le_rfl (F.rep_mono ?_)) (h (s i)), fun h r => ?_⟩
  · exact C.mono (FlagChain.succ_le_index le_rfl)
  generalize e : FlagChain.index _ = k
  cases k using Fin.cases with
  | zero => rw [C.cut_zero, F.basic.rep_bot, inf_bot_eq]; exact bot_le
  | succ i =>
    have a : r ≤ s i := FlagChain.index_spec e
    exact (inf_le_inf ((le_def ..).mp (twist_mono (smul_le_smul_of_nonneg_right a hd) M))
      le_rfl).trans (h i)

variable [AxisAPI] [RRAPI] [OrdinaryAPI]

private def price (M : F.Model) (d : B.D) (x : F.Generic) (s : ℝ) : ℝ :=
  ((twist (s • d) M).chiOn ⊥ x).toReal - (M.chiOn ⊥ x).toReal

private theorem solar (hm : M.Admissible) (h : F.Affine) (hd : 0 ≤ d)
    (C : FlagChain F.Generic n) (hc : ∀ j, F.Regular (C.cut j)) {s} (hs : Antitone s) :
    (M.paint d (C.point s)).Admissible ∧
      ∑ i, (price M d (C.hi i) (s i) - price M d (C.lo i) (s i)) ≤
        (M.paint d (C.point s)).chi.toReal - M.chi.toReal := by
  -- t extends s below
  obtain ⟨t,ht,e⟩ : ∃ t : Fin (n+1) → ℝ, Antitone t ∧ ∀ i : Fin n, t i.castSucc = s i := by
    obtain ⟨m,hb⟩ := (Set.finite_range s).bddBelow
    refine ⟨Fin.snoc s m, fun j k hj => ?_, fun _ => Fin.snoc_castSucc ..⟩
    cases j using Fin.lastCases
    · exact le_of_eq (by rw [le_antisymm (Fin.le_last k) hj])
    cases k using Fin.lastCases
    · rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hb (Set.mem_range_self _)
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hs hj
  -- P k clips the modification from above at scalar model T k
  let v (k : Fin (n+1)) (j : Fin n) := min (t k) (s j)
  have vst i (j : Fin n) (hij : j.castSucc ≤ i) : v i j = t i := min_eq_left (by rw [← e]; exact ht hij)
  have vss i (j : Fin n) (hij : i ≤ j.castSucc) : v i j = s j := min_eq_right (by rw [← e]; exact ht hij)
  let P k := M.paint d (C.point (v k))
  let T k := twist (t k • d) M
  have start : P 0 = M.paint d (C.point s) := by
    unfold P
    rw [show v 0 = s from funext fun j => vss 0 j (Fin.zero_le _)]
  have last : P (Fin.last _) = T (Fin.last _) := by
    unfold P T
    rw [show v (Fin.last _) = fun _ => t (Fin.last _) from funext fun j => vst _ j (Fin.le_last _),
      C.point_const, paint_constant M hd]
  have had k : (T k).Admissible := h.twist hm _
  have le k j (hkj : k ≤ j) : P j ≤ T k :=
    (paint_point_le_iff C _ hd).mpr fun i =>
      inf_le_of_left_le (twist_mono
        (smul_le_smul_of_nonneg_right ((min_le_left ..).trans (ht hkj)) hd) M)
  have sub k j : (twist (v k j • d) M).val ⊓ F.rep (C.hi j) ≤ (P k).val :=
    (paint_point_le_iff C _ hd).mp le_rfl j
  have start_sub k (i : Fin n) (hik : i.castSucc ≤ k) :
      (T k).val ⊓ F.rep (C.hi i) ≤ (P k).val :=
    by unfold T; rw [← vst k i hik]; exact sub k i
  have step (i : Fin n) :
      P i.castSucc = (P i.succ).spec (T i.castSucc) (C.hi i) := by
    apply le_antisymm
    · refine (paint_point_le_iff C _ hd).mpr fun j => ?_
      rcases le_or_gt j i with hji | hij
      · rw [vst _ _ hji]
        exact (inf_le_inf le_rfl (F.rep_mono (C.hi_mono hji))).trans inf_rep_le_spec
      · rw [vss _ _ hij.le, ← vss i.succ j hij]
        exact (sub i.succ j).trans (le_spec ..)
    refine spec_le_iff.mpr ⟨?_, start_sub _ i le_rfl⟩
    exact paint_mono hd (C.finiteStep_point _).bounded (C.finiteStep_point _).bounded le_rfl
      (C.point_mono fun _ => min_le_min_right _ (ht (show i.castSucc ≤ i.succ by exact Nat.le_succ _)))
  have lec (i : Fin n) : P i.succ ≤ T i.castSucc := le _ _ (by exact Nat.le_succ _)
  have reg i : F.Regular (C.hi i) := hc _
  have adm k : (P k).Admissible := by
    induction k using Fin.reverseInduction with
    | last => rw [last]; exact had _
    | cast i ih => rw [step]; exact ih.spec (had _) (lec i) (reg i)
  rw [← start]
  refine ⟨adm 0, ?_⟩
  -- u difference telescopes to full gain, termwise dominates cell price
  let u k := price M d (C.cut k) (t k) - (P k).chi.toReal
  have uz : u 0 = 0 - (P 0).chi.toReal := by
    have z (N : F.Model) : N.chiOn ⊥ ⊥ = 0 := by
      simp [chiOn, resid, hilb, poly, polar, chargesOn]
    simp only [u, price, C.cut_zero, z, sub_self]
  have ul : u (Fin.last _) = 0 - M.chi.toReal := by
    simp only [u, price, C.cut_last, last, chi, T]
    ring
  rw [show (P 0).chi.toReal - M.chi.toReal = u (Fin.last _) - u 0 by rw [uz, ul]; ring,
    ← FlagChain.sum_sub_succ]
  apply Finset.sum_le_sum
  intro i _
  have g := gain_spec (lec i) (reg i) (adm _).finite (had _).finite
  rw [← step, chiOn_congr (M := P i.succ) (N := T i.succ)] at g
  · rw [← e]
    change price M d _ _ - price M d _ _ ≤
      (price M d (C.hi i) (t i.succ) - _) - (price M d (C.lo i) (t i.castSucc) - _)
    unfold price
    unfold T at g
    linear_combination g
  · exact le_antisymm (inf_le_inf (le _ _ le_rfl) le_rfl)
      (le_inf (start_sub i.succ i (by exact Nat.le_succ _)) inf_le_right)

theorem Admissible.paint (hm : M.Admissible) (h : F.Affine)
    (hd : 0 ≤ d) {X : Score F.Generic} (hx : X.FiniteStep) (hr : ∀ t, F.Regular (X.ge t)) :
    (M.paint d X).Admissible := by
  obtain ⟨n,C,s,_,hs,rfl,e⟩ := hx.exists_point
  refine (solar hm h hd C (fun k => ?_) hs.antitone).1
  obtain ⟨t,ht⟩ := e.subset (Set.mem_range_self k)
  exact ht ▸ hr t

variable [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

theorem Admissible.gain_paint_chain (hm : M.Admissible) (h : F.Affine)
    (hd : 0 ≤ d) (C : FlagChain F.Generic n) (hc : ∀ j, F.Regular (C.cut j)) {s}
    (hs : Antitone s) :
    polar (fun i => (M.axis i).potential (C.point s)) (B.D.deg d) -
        ⟪∑ i, s i • (M.spectral (C.hi i) - M.spectral (C.lo i)), B.cls d⟫ +
      dist (C.point s) 0 ^ 2 * B.form d ≤
          (M.paint d (C.point s)).chi.toReal - M.chi.toReal := by
  have val i : (M.axis i).potential (C.point s) =
      ∑ j, s j * M.chargesOn (C.lo j) (C.hi j) i := by
    have f k := (F.rr.axis_regular M i (hc k)).finite
    rw [((M.axis i).gf (M.axis_l2 i) C).point_val f hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(M.axis i).total_slice' (C.le j) (f _) (f _)]
    unfold chargesOn
    rw [← F.rr.axis_charge M i (show F.Regular (C.lo j) from hc _),
      ← F.rr.axis_charge M i (show F.Regular (C.hi j) from hc _)]
  have q : dist (C.point s) 0 ^ 2 = ∑ i, C.mass i * s i ^ 2 := by
    rw [← show C.point (fun _ => 0) = 0 from Score2.toScore_injective (C.point_const 0),
      C.dist_sq_point hs antitone_const]
    simp only [sub_zero]
  refine le_of_eq_of_le ?_ (solar hm h hd C hc hs).2
  simp only [polar, val, q, Finset.sum_mul, sum_inner, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have p {x} (hx : F.Regular x) := h.formula hm (F.rr.regular_bot.cell hx bot_le) (s i • d)
  rw [price, price, p (show F.Regular (C.lo i) from hc _), p (show F.Regular (C.hi i) from hc _)]
  simp only [FlagChain.mass, map_smul, polar, chargesOn, Pi.smul_apply, smul_eq_mul,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, B.form_smul]
  ring

theorem Admissible.gain_paint_axis (hm : M.Admissible) (h : F.Affine)
    (i : Bool) {d : B.Axis} (hd : 0 ≤ d)
    {X : Score2 F.Generic} (hx : X.FiniteStep) (hr : ∀ t, F.Regular (X.ge t)) :
    M.chi.toReal + B.mass d * (M.axis (!i)).potential X ≤ (M.paint (B.axis i d) X).chi.toReal := by
  obtain ⟨n,C,s,_,hs,hx',e⟩ := hx.exists_point
  obtain rfl := Score2.toScore_injective hx'
  have hc k : F.Regular (C.cut k) := by
    obtain ⟨t,ht⟩ := e.subset (Set.mem_range_self k)
    exact ht ▸ hr t
  rw [← le_sub_iff_add_le', mul_comm]
  have g := hm.gain_paint_chain h ((B.axis i).nonneg hd) C hc hs.antitone
  cases i <;> simpa [Surface.form, Surface.cls_eq, polar, wp] using g

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model
