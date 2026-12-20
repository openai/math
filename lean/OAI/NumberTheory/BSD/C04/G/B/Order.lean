module

public import OAI.NumberTheory.BSD.C04.G.B.Base
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd

noncomputable section

namespace OAI.NumberTheory.BSD.C04.G

open HeckeWeil.AR ShaFiniteness Filter Topology

variable {L M : Type*} [RankLat L] [RankLat M]
variable {H : F L → F M}

lemma IsLift.scaled_pair (h : IsLift H) :
    ∃ d : ℝ, ∀ x y, Capped x → Capped y → pair (H x) (H y) = d * pair x y := by
  obtain ⟨h0,c,-,hd⟩ := h
  have hs x (hx : Capped x) : size (H x) = c * size x := by
    rw [size, ← h0]
    exact hd x 0 hx capped_zero
  refine ⟨c^2, fun x y hx hy => ?_⟩
  rw [pair_eq, hd x y hx hy, hs x hx, hs y hy, pair_eq]
  ring

public lemma IsLift.map_dil (h : IsLift H) (t : ℝ) (x) (hx : Capped x) :
    H (dil t x) = dil t (H x) := by
  rcases le_total t 0 with ht | ht
  · rw [dil_nonpos ht, h.1, dil_nonpos ht]
  obtain ⟨_,hp⟩ := h.scaled_pair
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_eq, ← pair_self, ← pair_self,
      pair_dil_right ht, pair_dil_left ht, pair_dil_right ht, hp _ _ hx hx,
      hp _ _ (hx.dil t) (hx.dil t), hp _ _ (hx.dil t) hx, pair_dil_right ht, pair_dil_left ht]
  ring

public lemma IsLift.map_cadd (h : IsLift H) {x y} (hx : Capped x) (hy : Capped y) :
    H (cadd x y) = cadd (H x) (H y) := by
  obtain ⟨_,hp⟩ := h.scaled_pair
  have hz := hx.cadd hy
  apply eq_cadd
  rw [← pair_self, ← pair_self, ← pair_self,
      hp _ _ hz hz, hp _ _ hx hx, hp _ _ hy hy,
      hp _ _ hx hy, hp _ _ hx hz, hp _ _ hy hz, pair_self,
      pair_self, pair_self, size_sq_cadd, pair_comm x (cadd ..), pair_comm y (cadd ..),
      pair_cadd_left, pair_cadd_right]
  exact le_of_eq (by ring)

/-- Superadditivity before taking limits. -/
public lemma cadd_restr_le (C : L) (x y : F L) :
    cadd (restr C x) (restr C y) ≤ restr C (cadd x y) := by
  refine le_iff_cut.mpr fun t => le_cut_of_forall_lt fun s hs =>
    (cut_cadd_le _ _ hs).trans (iSup_le fun a => ?_)
  rw [cut_restr, cut_restr, cut_restr]
  change (C ⊓ cut x a) ⊓ (C ⊓ cut y (s-a)) ≤ C ⊓ _
  refine le_inf (inf_le_left.trans inf_le_left) ?_
  exact (inf_le_inf inf_le_right inf_le_right).trans (by simpa using inf_le_cut_cadd x y a (s-a))

public lemma gap_cadd_le {X : Type*} [WBTCone X] (x y z w : X) :
    gap (cadd x y) (cadd z w) ≤ gap x z + gap y w := by
  rw [gap_eq, gap_eq, gap_eq, len_cadd, sub_add_sub_comm]
  apply sub_le_sub_left
  rw [← len_cadd]
  apply len_mono
  exact le_inf (cadd_mono inf_le_left inf_le_left)
    (cadd_mono inf_le_right inf_le_right)

lemma IsLift.step (h : IsLift H) (C : M) {x} (hx : Capped x)
    {t : ℝ} (ht : 0 ≤ t) (U : L) :
    gap (restr C (H x)) (restr C (H (cadd x (dil t (indic U))))) ≤
      t * gap 0 (restr C (H (indic U))) := by
  have hi : Capped (indic U) := (inCap_ind _).capped
  rw [h.map_cadd hx (hi.dil t), h.map_dil t _ hi]
  refine (gap_anti_right _ (cadd_restr_le ..)).trans ?_
  rw [restr_dil, ← gap_dil ht, dil_zero]
  simpa using gap_cadd_le (restr C (H x)) 0 (restr C (H x)) (dil t (restr C (H (indic U))))

/-- If one level is changed on the grid, realize the move by adding
a scaled indicator. -/
lemma exists_step {g : Levels} {x y : F L}
    (hx : g.Supports x) (hy : g.Supports y) (i : Fin g.n)
    (le : cut x (g i.succ) ≤ cut y (g i.succ))
    (compl : ∃ p : L, IsCompl (cut x (g i.succ)) p)
    (same : ∀ j : Fin g.n, j ≠ i → cut x (g j.succ) = cut y (g j.succ)) :
    ∃ U : L, y = cadd x (dil (g.jump i) (indic U)) := by
  obtain ⟨p,hp⟩ := compl
  let U := p ⊓ cut y (g i.succ)
  have disj : Disjoint (cut x (g i.succ)) U := hp.disjoint.mono_right inf_le_left
  have join : cut x (g i.succ) ⊔ U = cut y (g i.succ) := by
    unfold U
    rw [← sup_inf_assoc_of_le p le, hp.sup_eq_top, top_inf_eq]
  have prev : cut x (g i.castSucc) = cut y (g i.castSucc) := by
    generalize h : i.castSucc = j
    cases j using Fin.cases with
    | zero => rw [g.val_zero, hx.lo le_rfl, hy.lo le_rfl]
    | succ j =>
      exact same j (by rintro rfl; exact Fin.castSucc_lt_succ.ne h)
  have pos := g.jump_pos i
  let z := dil (g.jump i) (indic U)
  have zx : x ≤ cadd x z := by
    simpa using cadd_mono (le_refl x) (dil_mono (g.jump i) (ind_nonneg U))
  have zw : U ≤ cut (cadd x z) (g i.succ) := by
    rw [show g i.succ = g i.castSucc + g.jump i by unfold Levels.jump; ring]
    refine (inf_le_cut_cadd x z _ _).trans' (le_inf ?_ ?_)
    · rw [prev]
      exact inf_le_right.trans (antitone_cut _ (g.lt_succ i).le)
    · rw [show z = dil (g.jump i) (indic U) from rfl, cut_dil pos,
          div_self pos.ne', indic, cut_ind, ite_eq_right (not_le.mpr zero_lt_one), ite_eq_left le_rfl]
  refine ⟨U, eq_of_len_eq ?_ ?_⟩
  · change y ≤ cadd x z
    apply le_iff_cut.mpr
    intro t
    cases t using g.cases with
    | lo h =>
      refine le_trans ?_ (le_iff_cut.mp zx _)
      rw [hx.lo h]
      exact le_top
    | hi h =>
      rw [hy.hi h]
      exact bot_le
    | gap j l r =>
      rw [hy.gap j l r]
      refine le_trans ?_ (antitone_cut _ r)
      by_cases e : j = i
      · subst j
        rw [← join]
        exact sup_le (le_iff_cut.mp zx _) zw
      · rw [← same j e]
        exact le_iff_cut.mp zx _
  · rw [len_cadd, len_dil pos.le, indic, len_ind, ← sub_eq_iff_eq_add', hx.len_eq, hy.len_eq,
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · have h := len_val (cut x (g i.succ)) U
      rw [disj.eq_bot, len_bot, join, zero_add] at h
      rw [h]
      ring
    · intro j _ hj
      rw [same j hj, sub_self]
    · simp

lemma order_gap_le_round (g : Levels)
    (h : IsLift H) (C : M) (d : ℝ)
    (hd : ∀ U : L, gap 0 (restr C (H (indic U))) ≤ d)
    {x y : F L} (hx : Split x) (xy : x ≤ y) :
    gap (restr C (H (g.round x))) (restr C (H (g.round y))) ≤ (g.hi - g.lo) * d := by
  let v (k : Fin (g.n+1)) (j : Fin g.n) : L :=
    if j.succ ≤ k then g.sample y j else g.sample x j
  let z (k : Fin (g.n+1)) := g.flagF (v k)
  have anti k : Antitone (v k) := by
    intro i j hij
    by_cases hj : j.succ ≤ k
    · have hi := (Fin.succ_le_succ_iff.mpr hij).trans hj
      simpa only [v, hi, hj, ite_true] using g.sample_anti y hij
    · refine le_trans ?_ (show g.sample x i ≤ v k i from ?_)
      · simpa only [v, hj, ite_false] using g.sample_anti x hij
      · by_cases hi : i.succ ≤ k
        · simpa only [v, hi, ite_true, Levels.sample] using le_iff_cut.mp xy (g i.succ)
        · exact le_of_eq (ite_eq_right hi).symm
  have levels k (j : Fin g.n) : cut (z k) (g j.succ) = v k j := g.cut_flag (anti k) j
  have supp k : g.Supports (z k) := g.supports_flag _
  let fee k := gap (restr C (H (g.round x))) (restr C (H (z k)))
  have step (i : Fin g.n) : fee i.succ - fee i.castSucc ≤ g.jump i * d := by
    have here : cut (z i.castSucc) (g i.succ) = cut x (g i.succ) :=
      (levels ..).trans (ite_eq_right (not_le.mpr Fin.castSucc_lt_succ))
    have there : cut (z i.succ) (g i.succ) = cut y (g i.succ) :=
      (levels ..).trans (ite_eq_left le_rfl)
    have same j (hj : j ≠ i) :
        cut (z i.castSucc) (g j.succ) = cut (z i.succ) (g j.succ) := by
      rw [levels, levels]
      have : j.succ ≤ i.castSucc ↔ j.succ ≤ i.succ := by
        rw [Fin.succ_le_castSucc_iff, Fin.succ_le_succ_iff, lt_iff_le_and_ne, and_iff_left hj]
      simp only [v, this]
    obtain ⟨U,hu⟩ := exists_step (supp i.castSucc) (supp i.succ) i
      (by rw [here, there]; exact le_iff_cut.mp xy _)
      (by rw [here]; exact hx _) same
    rw [sub_le_iff_le_add']
    refine (gap_triangle _ _ _).trans (add_le_add le_rfl ?_)
    rw [hu]
    exact (h.step C (supp i.castSucc).cap.capped (g.jump_pos i).le U).trans
      (mul_le_mul_of_nonneg_left (hd U) (g.jump_pos i).le)
  have hz : z 0 = g.round x :=
    congrArg g.flagF (funext fun i => ite_eq_right (not_le.mpr (Fin.succ_pos i)))
  have hl : z (Fin.last _) = g.round y :=
    congrArg g.flagF (funext fun _ => ite_eq_left (Fin.le_last _))
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [sum_rises, ← Finset.sum_mul, g.sum_jump] at sum
  simpa only [fee, hz, hl, gap_self, sub_zero] using sum

public theorem order_gap_le
    (h : IsLift H) (C : M) (d : ℝ)
    (hd : ∀ U : L, gap 0 (restr C (H (indic U))) ≤ d)
    {x y : F L} (hx : Split x) (xy : x ≤ y)
    {a b : ℝ} (xa : anchor a ≤ x) (yb : y ≤ anchor b) (ab : a ≤ b) :
    gap (restr C (H x)) (restr C (H y)) ≤ (b - a) * d := by
  obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g lo hi fine using fun i => Levels.exists_fine ab (hu i)
  have mesh := squeeze_zero (fun i => (g i).mesh_nonneg) fine ht
  have lim (z : F L) (hz : InCap a b z) :
      Tendsto (fun i => restr C (H ((g i).round z))) atTop (𝓝 (restr C (H z))) := by
    refine (continuous_restr C).continuousAt.tendsto.comp ?_
    obtain ⟨_,c,hc,distH⟩ := h
    apply tendsto_iff_dist_tendsto_zero.mpr
    have top : Tendsto (fun i => c * (√(rate (F L)) * (g i).mesh)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (mesh.const_mul (√(rate (F L)))).const_mul c
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) top
    rw [distH _ _ ((g i).supports_round z).cap.capped hz.capped]
    exact mul_le_mul_of_nonneg_left ((g i).dist_round (by rwa [lo,hi])) hc
  apply le_of_tendsto (continuous_gap.continuousAt.tendsto.comp
    ((lim x ⟨xa, xy.trans yb⟩).prodMk_nhds (lim y ⟨xa.trans xy, yb⟩)))
  filter_upwards with i
  have hh := order_gap_le_round (g i) h C d hd hx xy
  rw [lo, hi] at hh
  exact hh

end OAI.NumberTheory.BSD.C04.G
