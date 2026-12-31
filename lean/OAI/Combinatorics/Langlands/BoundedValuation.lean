module

public import OAI.NumberTheory.Langlands.RankedScoreGrid
public import OAI.NumberTheory.Langlands.Score.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Uniqueness for Lovász-type valuations

On bounded flags. Use a direct comparison via subdivision into slabs:
two valuations that agree on indicators agree everywhere.

For each narrow slab of the flag we find an indicator level scoring at
least as well (normalized). Indeed if all score worse, one-sided
sufficiently thin subslabs around each point score worse by USC; this
propagates to the whole interval.

The resulting indicator staircase therefore scores at least as well
when measured by the second valuation. Conclude using USC again.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

/-- Subdivide by one-sided arbitrarily short pieces. -/
theorem by_local_subdivision {P : ℝ → ℝ → Prop} {a b : ℝ} (hab : a < b)
    (right : ∀ x ∈ Set.Ico a b, ∀ᶠ y in 𝓝[>] x, P x y)
    (left : ∀ x ∈ Set.Ioc a b, ∀ᶠ y in 𝓝[<] x, P y x)
    (trans : ∀ x y z, x < y → y < z → P x y → P y z → P x z) :
    P a b := by
  let S := {x | x ∈ Set.Ioc a b ∧ P a x}
  obtain ⟨x,hx⟩ : S.Nonempty := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hab))).and
      (right a ⟨le_rfl,hab⟩)).exists
  let c := sSup S
  have hc : IsLUB S c := isLUB_csSup ⟨x,hx⟩ ⟨b,fun _ hz => hz.1.2⟩
  have ha := hx.1.1.trans_le (hc.1 hx)
  have hb := hc.2 (show b ∈ upperBounds S from fun _ hz => hz.1.2)
  have hp : P a c := by
    obtain ⟨d,hd,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (left c ⟨ha,hb⟩)
    obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup ⟨x,hx⟩ hd
    rcases (hc.1 hz).eq_or_lt with e|hlt
    · exact e ▸ hz.2
    exact trans _ z _ hz.1.1 hlt hz.2 (h ⟨hz',hlt⟩)
  rcases hb.eq_or_lt with e|hlt
  · rwa [← e]
  obtain ⟨z,⟨hz,hz'⟩,hp'⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hlt))).and
      (right c ⟨ha.le,hlt⟩)).exists
  exact False.elim ((hc.1 ⟨⟨ha.trans hz,hz'⟩, trans _ _ _ ha hz hp hp'⟩).not_gt hz)

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Axioms needed for uniqueness on bounded flags. -/
structure IsFlagValuation (total : ℝ) (d : Score L → EReal) : Prop where
  scale {F} : F.Bounded → ∀ r, 0 ≤ r → d (F.scale r) = ↑r * d F
  shift {F} : F.Bounded → ∀ r, d (F.addConst r) = d F + ↑(r * total)
  add_le {F H} : F.Bounded → H.Bounded → d F + d H ≤ d (F + H)
  split {F} : F.Bounded → ∀ r : ℝ,
    d F ≤ d (F ⊓ .constant r) + d ((F ⊔ .constant r).addConst (-r))
  upper {G : Grid ℝ L} {F f} (rf : G.Realizes F f)
    {l : Filter ℝ} [l.IsCountablyGenerated] [l.NeBot]
    {Y : ℝ → Score L} {g : ℝ → ℝ → ℝ} (rY : ∀ i, G.Realizes (Y i) (g i))
    (hp : ∀ t, Tendsto (fun i => g i t) l (𝓝 (f t))) {B : ℝ}
    (hb : ∀ i, (Y i).InRange 0 B) {c} :
    d F < c → ∀ᶠ i in l, d (Y i) < c

namespace IsFlagValuation

private def band (x y t : ℝ) : ℝ := max (min t y) x - x

private theorem band_range {x y : ℝ} (h : x ≤ y) (t : ℝ) :
    band x y t ∈ Set.Icc 0 (y-x) :=
  ⟨sub_nonneg.mpr (le_max_right ..),
   sub_le_sub (max_le (min_le_right ..) h) le_rfl⟩

private theorem band_zero {x y t} (h : t ≤ x) : band x y t = 0 := by
  rw [band, max_eq_right ((min_le_left ..).trans h), sub_self]

private theorem band_top {x y t} (h : x ≤ y) (ht : y ≤ t) :
    band x y t = y-x := by
  rw [band, min_eq_right ht, max_eq_left h]

private theorem band_mono (x y) : Monotone (band x y) :=
  fun _ _ h => sub_le_sub (max_le_max (min_le_min h le_rfl) le_rfl) le_rfl

private theorem band_split {x y z} (h : x ≤ y) (h' : y ≤ z) (t) :
    min (band x z t) (y-x) = band x y t ∧
    max (band x z t) (y-x) + -(y-x) = band y z t := by
  rcases le_total t y with ht|ht
  · have e : band x z t = band x y t := by
      rw [band, band, min_eq_left (ht.trans h'), min_eq_left ht]
    rw [e, band_zero ht, min_eq_left (band_range h t).2, max_eq_right (band_range h t).2]
    simp
  · have hy := le_min ht h'
    rw [band_top h ht, band, band, max_eq_left hy, max_eq_left (h.trans hy),
      min_eq_right (sub_le_sub hy le_rfl), max_eq_left (sub_le_sub hy le_rfl)]
    exact ⟨rfl,by ring⟩

variable {D : ℝ} {d e : Score L → EReal} (h : IsFlagValuation D d)
  (k : IsFlagValuation D e) (G : Grid ℝ L)

private def B (x y) := G.score (band x y) (band_mono x y).measurable (band_mono x y)

private theorem rb (x y) : G.Realizes (B G x y) (band x y) :=
  G.realizes_score ..

private theorem range {x y} (hxy : x ≤ y) : (B G x y).InRange 0 (y-x) :=
  ((rb ..).inRange_iff ..).mpr (.of_forall (band_range hxy))

include h in
private theorem splitB {x y z} (hxy : x ≤ y) (hyz : y ≤ z) :
    d (B G x z) ≤ d (B G x y) + d (B G y z) := by
  refine (h.split ⟨_,_,range G (hxy.trans hyz)⟩ (y-x)).trans_eq ?_
  congr 2
  · exact (((rb G x z).inf (G.realizes_constant _)).eq_iff (rb ..)).mpr
      (.of_forall fun t => (band_split hxy hyz t).1)
  · exact ((((rb G x z).sup (G.realizes_constant _)).addConst _).eq_iff (rb ..)).mpr
      (.of_forall fun t => (band_split hxy hyz t).2)

private def frac (x y t : ℝ) := (max (y-x) 0)⁻¹ * band x y t

private def unitB (x y : ℝ) := (B G x y).scale ((max (y-x) 0)⁻¹)

private theorem runit (x y) : G.Realizes (unitB G x y) (frac x y) :=
  (rb ..).scale (inv_nonneg.mpr (le_max_right ..))

private theorem runit_range (x y) : (unitB G x y).InRange 0 1 := by
  refine ((runit ..).inRange_iff ..).mpr (.of_forall fun t => ?_)
  rcases lt_or_ge x y with hxy|hxy
  · have hw := sub_pos.mpr hxy
    have hn := inv_nonneg.mpr hw.le
    obtain ⟨hl,hu⟩ := band_range hxy.le t
    rw [frac, max_eq_left hw.le]
    exact ⟨mul_nonneg hn hl, (mul_le_mul_of_nonneg_left hu hn).trans_eq (inv_mul_cancel₀ hw.ne')⟩
  · simp [frac,max_eq_right (sub_nonpos.mpr hxy)]

include h in
private theorem lt_of_unit {x y} (hxy : x < y) {c}
    (hc : d (unitB G x y) < c) : d (B G x y) < ↑(y-x) * c := by
  by_contra! he
  have hw := sub_pos.mpr hxy
  have hn := inv_nonneg.mpr hw.le
  rw [unitB, max_eq_left hw.le, h.scale ⟨_,_,range G hxy.le⟩ _ hn] at hc
  have le := mul_le_mul_of_nonneg_left he (EReal.coe_nonneg.mpr hn)
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hw.ne', EReal.coe_one, one_mul] at le
  exact hc.not_ge le

private theorem frac_right (x t : ℝ) :
    Tendsto (fun y => frac x y t) (𝓝[>] x)
      (𝓝 ((Set.Ioi x).indicator (fun _ => (1:ℝ)) t)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_ge x t with ht|ht
  · filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds ht)] with y (hy : x < y) hy'
    have hw := sub_pos.mpr hy
    simp [ht, frac, max_eq_left hw.le, band_top hy.le hy', hw.ne']
  · simp [frac, band_zero ht,ht.not_gt]

private theorem frac_left (y t : ℝ) :
    Tendsto (fun x => frac x y t) (𝓝[<] y)
      (𝓝 ((Set.Ici y).indicator (fun _ => (1:ℝ)) t)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt y t with ht|ht
  · filter_upwards [eventually_mem_nhdsWithin] with x (hx : x < y)
    have hw := sub_pos.mpr hx
    simp [ht, frac, max_eq_left hw.le, band_top hx.le ht, hw.ne']
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds ht)] with x hx
    simp [frac, band_zero hx,ht.not_ge]

include h in
private theorem exists_ind {a b} (hab : a < b) :
    ∃ s : Set ℝ, UpperEvent s ∧ Set.Ici b ⊆ s ∧ s ⊆ Set.Ioi a ∧
      d (unitB G a b) ≤ d (.ind (G.cut s)) := by
  by_contra! hbad
  let c := d (unitB G a b)
  have hl : d (B G a b) < ↑(b-a) * c := by
    refine by_local_subdivision
      (P := fun x y => d (B G x y) < ↑(y-x) * c) hab ?_ ?_ ?_
    · intro x hx
      have hs := UpperEvent.Ioi x
      have hm := hbad _ hs (fun _ ht => hx.2.trans_le ht) (Set.Ioi_subset_Ioi hx.1)
      have he := h.upper (G.realizes_ind hs) (runit G x) (frac_right x)
        (runit_range G x) hm
      filter_upwards [eventually_mem_nhdsWithin, he] with y hy hm'
      exact h.lt_of_unit G hy hm'
    · intro y hy
      have hs := UpperEvent.Ici y
      have hm := hbad _ hs (Set.Ici_subset_Ici.mpr hy.2) (fun _ ht => hy.1.trans_le ht)
      have he := h.upper (G.realizes_ind hs) (fun x => runit G x y) (frac_left y)
        (fun x => runit_range G x y) hm
      filter_upwards [eventually_mem_nhdsWithin, he] with x hx hm'
      exact h.lt_of_unit G hx hm'
    · intro x y z hxy hyz i j
      rw [show z - x = (y - x) + (z - y) by ring, EReal.coe_add,
        EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr (sub_pos.mpr hxy).le)
          (EReal.coe_nonneg.mpr (sub_pos.mpr hyz).le)]
      exact (h.splitB G hxy.le hyz.le).trans_lt (EReal.add_lt_add i j)
  have hw := sub_pos.mpr hab
  unfold c at hl
  rw [unitB, max_eq_left hw.le, h.scale ⟨_,_,range G hab.le⟩ _ (inv_nonneg.mpr hw.le),
    ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hw.ne', EReal.coe_one, one_mul] at hl
  exact lt_irrefl _ hl

private structure Fits (x y ε : ℝ) (f : ℝ → ℝ) : Prop where
  range (t) : f t ∈ Set.Icc 0 (y-x)
  bottom {t} : t ≤ x → f t = 0
  top {t} : y ≤ t → f t = y-x
  close (t) : |f t - band x y t| ≤ ε

omit [CompleteLattice L] [Ranked L] [CutOK L] in
private theorem Fits.add {x y z ε : ℝ} {f g : ℝ → ℝ} (hf : Fits x y ε f) (hg : Fits y z ε g)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    Fits x z ε (fun t => f t + g t) where
  range t :=
    ⟨add_nonneg (hf.range t).1 (hg.range t).1,
     (add_le_add (hf.range t).2 (hg.range t).2).trans_eq (by ring)⟩
  bottom ht := by rw [hf.bottom ht, hg.bottom (ht.trans hxy), add_zero]
  top ht := by rw [hf.top (hyz.trans ht), hg.top ht]; ring
  close t := by
    have eq : band x z t = band x y t + band y z t := by
      rw [← (band_split hxy hyz t).1, ← (band_split hxy hyz t).2,
        ← add_assoc, min_add_max, add_neg_cancel_right]
    rw [eq]
    rcases le_total t y with ht|ht
    · rw [hg.bottom ht, band_zero ht, add_zero, add_zero]
      exact hf.close t
    · rw [hf.top ht, band_top hxy ht, add_sub_add_left_eq_sub]
      exact hg.close t

private theorem Fits.inRange {x y ε} {f} (hf : Fits x y ε f) {F} (rf : G.Realizes F f) :
    F.InRange 0 (y-x) :=
  (rf.inRange_iff ..).mpr (.of_forall hf.range)

include h k in
private theorem approx (hle : ∀ x, d (.ind x) ≤ e (.ind x))
    {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ F f, G.Realizes F f ∧ Fits a b ε f ∧ d (B G a b) ≤ e F := by
  let P x y := ∃ F f, G.Realizes F f ∧ Fits x y ε f ∧ d (B G x y) ≤ e F
  have piece {x y : ℝ} (hxy : x < y) (hw : y-x ≤ ε) : P x y := by
    obtain ⟨s,hs,hb,ha,hi⟩ := h.exists_ind G hxy
    have hy := sub_pos.mpr hxy
    refine ⟨_, _, (G.realizes_ind hs).scale hy.le, ?_, ?_⟩
    · have rr (t) : ((y-x) * s.indicator (fun _ => 1) t) ∈ Set.Icc 0 (y-x) := by
        by_cases ht : t ∈ s <;> simp [ht,hy.le]
      refine ⟨rr, ?_, ?_, ?_⟩
      · intro t ht
        simp [show t ∉ s from fun hts => (not_le_of_gt (ha hts)) ht]
      · intro t ht
        simp [hb ht]
      · intro t
        obtain ⟨l,u⟩ := rr t
        obtain ⟨l',u'⟩ := band_range hxy.le t
        rw [abs_le]
        constructor <;> linarith
    · rw [k.scale (Score.bounded_ind _) _ hy.le]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi.trans (hle _)) (EReal.coe_nonneg.mpr hy.le))
      rw [unitB, max_eq_left hy.le,
        h.scale ⟨_,_,range G hxy.le⟩ _ (inv_nonneg.mpr hy.le),
        ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hy.ne', EReal.coe_one, one_mul]
  refine by_local_subdivision (P := P) hab ?_ ?_ ?_
  · intro x _
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (lt_add_of_pos_right x hε))]
      with y hy hy'
    exact piece hy (by linarith)
  · intro y _
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds (sub_lt_self y hε))]
      with x hx hx'
    exact piece hx (by linarith)
  · rintro x y z hxy hyz ⟨F,f,rf,hf,i⟩ ⟨H,g,rg,hg,j⟩
    refine ⟨_, _, rf.add rg, hf.add hg hxy.le hyz.le, (h.splitB G hxy.le hyz.le).trans ?_⟩
    exact (add_le_add i j).trans (k.add_le ⟨_,_,hf.inRange G rf⟩ ⟨_,_,hg.inRange G rg⟩)

include h k

private theorem compare_band (hle : ∀ x, d (.ind x) ≤ e (.ind x))
    {a b} (hab : a < b) : d (B G a b) ≤ e (B G a b) := by
  let r (i : ℝ) := if 0 < i then i else 1
  have hr i : 0 < r i := by unfold r; split <;> positivity
  choose Y g rg hf hi using fun i => h.approx k G hle hab (hr i)
  have hp (t) : Tendsto (fun i => g i t) (𝓝[>] 0) (𝓝 (band a b t)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)]
      with i (hpos : 0 < i) hi'
    rw [Real.dist_eq]
    exact ((hf i).close t).trans_lt (by simpa [r,hpos])
  by_contra! hbad
  obtain ⟨i,hi'⟩ := (k.upper (rb ..) rg hp (fun i => (hf i).inRange G (rg i)) hbad).exists
  exact hi'.not_ge (hi i)

theorem compare (hle : ∀ x, d (.ind x) ≤ e (.ind x))
    {F : Score L} (hF : F.Bounded) : d F ≤ e F := by
  have r := F.realizes
  obtain ⟨a,b,hb⟩ := hF
  let c := max b (a+1)
  have hac : a < c := (lt_add_one _).trans_le (le_max_right ..)
  have eq : F = (B F.grid a c).addConst a := by
    refine (r.eq_iff ((rb ..).addConst _)).mpr ?_
    filter_upwards [(r.inRange_iff ..).mp hb] with t ht
    rw [band, min_eq_left (ht.2.trans (le_max_left ..)), max_eq_left ht.1, sub_add_cancel]
  have hc : (B F.grid a c).Bounded := ⟨_,_,range _ hac.le⟩
  rw [eq, h.shift hc, k.shift hc]
  exact add_le_add (h.compare_band k F.grid hle hac) le_rfl

theorem eq_of_ind (he : ∀ x, d (.ind x) = e (.ind x))
    {F : Score L} (hF : F.Bounded) : d F = e F :=
  (h.compare k (fun x => (he x).le) hF).antisymm (k.compare h (fun x => (he x).ge) hF)

end IsFlagValuation
end OAI.Combinatorics.Langlands
