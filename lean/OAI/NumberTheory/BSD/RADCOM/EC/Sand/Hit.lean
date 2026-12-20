module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Twin

/-!
# Contacts and wall hits
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open C04.Raster
open QMat (unitRow entriesIn_unitRow)

abbrev WallId := QRow ℕ × ℤ
abbrev Axis (E : Curve) (g : ℕ) := Mask g (Site E)
abbrev Ask (E : Curve) (g : ℕ) := Query g (Site E)

variable {E : Curve} {g L : ℕ}
  {r : Chart g} {q : Ask E g} {a : Axis E g}
  {x : Fin g → Path E} {b : WallId → Site E} {l : WallId}

private lemma shade_rise_inj : Function.Injective (fun p : Site E => shade (rise p)) := by
  intro p q h
  apply_fun Curve.Proj.map PowerSeries.constantCoeff at h
  change Curve.Proj.map _ (Curve.Proj.map _ (rise p)) = Curve.Proj.map _ (Curve.Proj.map _ (rise q)) at h
  rw [Curve.Proj.map_map, Curve.Proj.map_map, ← red_toProj, ← red_toProj, red_rise, red_rise] at h
  exact (E.project KB).injective h

private lemma visits_single (x : Fin g → Path E) (i) (p : Site E) :
    Visits x (Mask.single i p).active (Mask.single i p).label ↔
      shade (x i) = shade (rise p) := by simp [Visits]

lemma reaches_iff (hr : r.Valid) (h : q.Attached r a) :
    Reaches x q ↔ Visits (act r.φ x) a.active a.label := by
  cases h with
  | inl h =>
    cases q with
    | axis m =>
      obtain ⟨rfl, h | h⟩ := h
      · simp [Reaches, Visits, h]
      · rw [h, act_one]; rfl
    | ray v p =>
      obtain ⟨i,rfl,rfl⟩ := h
      rw [Reaches, r.prj_row, act_mul (entriesIn_unitRow _ _) hr.int, act_unit, visits_single]
  | inr h =>
    obtain ⟨i,v,p,rfl,hi,rfl⟩ := h
    have e : prj g v = -(unitRow i * r.φ) := by
      rw [←r.prj_row, hi, prj, prj, QMat.neg_mul, neg_neg]
    rw [Reaches, e, act_neg ((entriesIn_unitRow _ _).mul hr.int),
      act_mul (entriesIn_unitRow _ _) hr.int, Pi.neg_apply, act_unit, visits_single,
      map_neg, map_neg, map_neg, neg_eq_iff_eq_neg]

private lemma shade_axis (hx : Reaches x (.axis a))
    (u : QRow (Fin g)) (z : Fin g → ℤ)
    (hz : ∀ i, z i ≠ 0 → i ∈ a.active)
    (e : u = ∑ i, z i • unitRow i) :
    shade (act u x ()) = shade (rise (∑ i, z i • a.label i)) := by
  rw [act_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ez : ints u () i = z i :=
    ints_of_eq (by simp [e, QMat.unitRow_apply, zsmul_eq_mul])
  rw [ez, map_zsmul, map_zsmul, map_zsmul]
  by_cases hi : z i = 0
  · simp [hi]
  · rw [hx i (hz i hi)]

def sample (x : Fin g → Path E) (L : ℕ) (b : WallId → Site E) (l : WallId) : Path E :=
  L • act (prj g l.1) x () - rise (b l)

lemma sample_zero (hx : Reaches x q) (h : Hit L b q l) :
    shade (sample x L b l) = 0 := by
  rw [sample, map_sub, map_nsmul, sub_eq_zero]
  cases q with
  | axis m =>
    obtain ⟨z,hz,e,e'⟩ := h
    rw [shade_axis hx _ _ hz e, ←e', map_nsmul, map_nsmul]
  | ray v p =>
    obtain ⟨rfl,e⟩ := h
    rw [Reaches] at hx
    rw [hx, ←e, map_nsmul, map_nsmul]

private def mix (J : Twin r) (l : WallId) := prj g l.1 * J.mat

private lemma mix_int (J : Twin r) (hl : Ray g l.1) :
    (mix J l).EntriesIn qInt :=
  hl.normed_prj.int.mul J.int

private lemma demix (J : Twin r) (l : WallId) :
    prj g l.1 = ((J.d : ℝ)⁻¹) • (mix J l * r.φ) := by
  rw [mix, QMat.mul_assoc, J.left, ←Nat.cast_smul_eq_nsmul ℝ, QMat.mul_smul,
    QMat.mul_one, inv_smul_smul₀ (Nat.cast_ne_zero.mpr J.pos.ne')]

private lemma mix_nonzero (J : Twin r) (hl : Ray g l.1) :
    ∃ i, ints (mix J l) () i ≠ 0 := by
  by_contra! h
  have he : mix J l = 0 := QMat.ext fun _ i => by rw [←ints_cast (mix_int J hl), h]; simp
  exact hl.normed_prj.ne (by rw [demix J l, he, QMat.zero_mul, smul_zero])

private lemma sum_ints (u : QRow (Fin g)) (hu : u.EntriesIn qInt) :
    u = ∑ i, ints u () i • unitRow i := by
  apply QMat.ext
  rintro ⟨⟩ i
  simp [QMat.unitRow_apply, zsmul_eq_mul, ints_cast hu]

private lemma mix_support (J : Twin r) (hl : Ray g l.1)
    (h : q.Attached r a) (hv : q.Valid) (hx : Reaches x q)
    (h0 : shade (sample x L b l) = 0)
    (hs : ∀ i, ints (mix J l) () i ≠ 0 → i ∈ a.active) :
    Hit L b q l := by
  rw [sample, map_sub, map_nsmul, sub_eq_zero] at h0
  cases q with
  | axis m =>
    obtain ⟨rfl,ha⟩|⟨_,_,_,e,_⟩ := h
    · have hid : r.φ = 1 := ha.resolve_left (by
        obtain ⟨i,hi⟩ := mix_nonzero J hl
        exact Finset.nonempty_iff_ne_empty.mp ⟨_,hs i hi⟩)
      let z := ints (prj g l.1) ()
      have e := sum_ints _ hl.normed_prj.int
      have hz : ∀ i, z i ≠ 0 → i ∈ a.active := by
        intro i hi
        refine hs i (fun h => hi (ints_of_eq ?_))
        rw [demix J l, hid, QMat.mul_one, QMat.smul_apply, ← ints_cast (mix_int J hl), h]
        simp
      refine ⟨z,hz,e,shade_rise_inj ?_⟩
      simpa [shade_axis hx _ z hz e] using h0
    · cases e
  | ray v p =>
    change Ray g v at hv
    obtain ⟨i,hi,c,hc⟩ : ∃ i, a.active = {i} ∧
        ∃ c : ℝ, unitRow i * r.φ = c • prj g v := by
      rcases h with ⟨i,hv,rfl⟩|⟨i,_,_,h,hv,rfl⟩
      · exact ⟨i,rfl,1, by rw [← r.prj_row, hv, one_smul]⟩
      · cases h
        exact ⟨i,rfl,-1, by rw [← r.prj_row, hv, neg_one_smul, prj, prj, QMat.neg_mul]⟩
    have em := sum_ints _ (mix_int J hl)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro j _ hj
      rw [show ints (mix J l) () j = 0 by
        by_contra h
        exact hj (Finset.mem_singleton.mp (hi ▸ hs j h)), zero_smul])] at em
    have ev : v = l.1 := by
      have he := demix J l
      rw [em, ←Int.cast_smul_eq_zsmul ℝ, QMat.smul_mul, hc, smul_smul, smul_smul] at he
      rw [← prj_inc hv.cols, ← prj_inc hl.cols, hv.normed_prj.eq_of_smul hl.normed_prj he.symm]
    subst v
    rw [Reaches] at hx
    exact ⟨rfl, shade_rise_inj (by simpa [hx] using h0)⟩

private def wiggle : Path E →+ Path E := AddMonoidHom.id _ - rise.comp red

private lemma wiggle_def (x : Path E) : wiggle x = x - rise (red x) := rfl

@[simp] private lemma wiggle_rise (p : Site E) : wiggle (rise p) = 0 := by simp [wiggle_def]

private lemma wiggle_fix {x : Path E} (h : shade x = 0) : wiggle x = x := by
  have hr : red x = 0 := by
    by_contra ne
    have hh := shade_eq_zero.mp h
    rw [PowerSeries.order_zero_of_isUnit (red_ne_zero.mp ne)] at hh
    simp at hh
  simp [wiggle_def, hr]

open scoped Classical

/-- Primary order upper bound for a wall's local equation,
evaluated on perturbed paths in twin coordinates. -/
lemma low_sample (J : Twin r) (hl : Ray g l.1)
    (h : q.Attached r a) (hv : q.Valid) (hx : Reaches x q)
    {p : Fin g → Site E} {D} {z}
    (hz : Spins z a.active p D) (k : Fin g → Site E)
    (e : x = act J.mat z + (fun i => rise (k i))) (hL : 0 < L) :
    Low (sample x L b l).z (if Hit L b q l then 1 else 0) := by
  by_cases h0 : shade (sample x L b l) = 0
  swap
  · rw [shade_eq_zero] at h0
    refine ⟨0, ?_, by split <;> norm_num⟩
    simpa using h0
  let c i := ints (mix J l) () i
  let n i := (L : ℤ) * c i
  let t := Finset.univ.filter fun i => c i ≠ 0
  have ex : (fun i => wiggle (x i)) = act J.mat (fun i => wiggle (z i)) := by
    funext i; rw [e, Pi.add_apply, map_add, wiggle_rise, add_zero, map_act]
  have ee : sample x L b l = ∑ i ∈ t, wiggle (n i • z i) := by
    rw [←wiggle_fix h0, sample, map_sub, wiggle_rise, sub_zero, map_nsmul,
      map_act, ex, ←act_mul hl.normed_prj.int J.int,
      act_apply, Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    change L • c i • _ = _
    by_cases hi : c i = 0
    · simp [hi]
    · rw [ite_eq_left hi, map_zsmul, show n i = (L : ℤ) * c i from rfl, mul_smul, natCast_zsmul]
  have ht (i) : i ∈ t ↔ c i ≠ 0 := by simp [t]
  have hs (i) (hi : i ∈ t) := (hz i).scale (show n i ≠ 0 from
    mul_ne_zero (Int.natCast_ne_zero.mpr hL.ne') ((ht i).mp hi))
  have hb (i) (hi : c i ≠ 0) :
      Low (sample x L b l).z (if i ∈ a.active then 1 else 0) := by
    have hi := (ht i).mpr hi
    have eord : (wiggle (n i • z i)).z.order = ↑(if i ∈ a.active then 1 else 0 : ℕ) := by
      rw [wiggle_def, (hs i hi).center]
      exact (hs i hi).order
    rw [ee]
    refine ⟨if i ∈ a.active then 1 else 0, ?_, by split <;> norm_num⟩
    rw [←eord]
    refine total_order_le (fun _ _ => by simp [wiggle_def]) ?_ hi
    intro j hj k hk e
    dsimp only at e
    rw [wiggle_def, wiggle_def, (hs j hj).center, (hs k hk).center,
      (hs j hj).sec, (hs k hk).sec] at e
    exact digit_inj _ (by exact_mod_cast e)
  split
  · obtain ⟨i,hi⟩ := mix_nonzero J hl
    exact (hb i hi).mono (by split <;> norm_num)
  · rename_i hmiss
    have := mt (mix_support J hl h hv hx h0) hmiss
    push Not at this
    obtain ⟨i,hi,ha⟩ := this
    simpa [ha] using hb i hi

lemma high_sample (hx : Reaches x q) :
    High (sample x L b l).z (if Hit L b q l then 1 else 0) := by
  split
  · rename_i hh
    exact_mod_cast High.nat (n := 1) (by simpa [← shade_eq_zero] using sample_zero hx hh)
  · exact .nonneg

end OAI.NumberTheory.BSD.RADCOM.Sand
