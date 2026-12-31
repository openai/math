module

public import OAI.NumberTheory.Langlands.Cyc.Sample

/-!
# Harmonic-width chambers

Variable width is the sum of many contact potentials at a chosen small
scale. We want any prescribed center width, and a single trimmed box
whose collars are either very low or tall with high contact to a target.
The target set may be arbitrarily sparse in the high tail.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc

open BLine hiding Disk
open Filter Topology Set

variable {p : ℕ} [Fact p.Prime]

structure Spring (p : ℕ) [Fact p.Prime] (o : K p) where
  pole : K p
  good : Good pole
  deep : v o < v pole
  cap : ℝ
  pot : Potential (K p) (scale p) cap (v pole)
  contact : ∀ z, Good z → Contact (pot.u (pt z)) z pole

/-- A chamber. `openSet` is a larger open for using local analytic
assertions; width has a positive lower bound even there. -/
structure Chamber (o : K p) (target : Set (K p)) (T δ D : ℝ) where
  box : Box (K p)
  openSet : Set (BLine (K p))
  n : ℕ
  spring : Fin n → Spring p o
  coeff : ℝ
  positive : 0 < coeff
  width : BLine (K p) → ℝ
  formula (x) : width x = coeff * ∑ i, (spring i).pot.u x
  mem : pt o ∈ box.set
  covers : box.set ⊆ openSet
  isOpen : IsOpen openSet
  banded : ∃ b > 0, openSet ⊆ band p b
  center : width (pt o) = T
  bounded : ∃ b > 0, ∃ B, ∀ x ∈ openSet, width x ∈ Ioo b B
  cont : ∀ x ∈ openSet, ContinuousAt width x
  harm : HarmOn openSet (fun z => width (pt z))
  collar : ∀ x ∈ box.bd, ∀ᶠ z in x.cn,
    width (pt z) ≤ δ ∨
      (T ≤ width (pt z) ∧ v o ≤ v z ∧
        ∃ a ∈ target, Good a ∧ Contact (D * width (pt z)) z a)

namespace Chamber

theorem exists_chamber [PotentialLaw p] {o : K p} (ho : Good o) {target : Set (K p)}
    (high : ∀ r : ℝ, ∃ z ∈ target, r < v z)
    {T δ D : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hD : 0 < D) :
    Nonempty (Chamber o target T δ D) := by
  let s := scale p
  have P := ho.vpos
  have sv (z : K p) : s.v (pt z) = v z := (scale_v _).trans depth_pt
  -- poles at distinct high depths, with small width coefficient
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * D * T / v o)
  have hn' : 0 < (n : ℝ) := (by positivity : 0 < 2 * D * T / v o).trans hn
  choose g hg hg' using (fun r => high r)
  let f : ℕ → K p := Nat.rec (g (v o)) (fun _ x => g (v x))
  have hf : StrictMono (v ∘ f) := strictMono_nat_of_lt_succ (fun _ => hg' _)
  let a (i : Fin n) := f i
  have ha (i) : a i ∈ target := by cases i with | mk i h => cases i <;> exact hg _
  have deep (i) : v o < v (a i) := (hg' _).trans_le (hf.monotone (Nat.zero_le _))
  have ga (i) : Good (a i) := vpos_good (P.trans (deep i))
  let c := T / (n * v o)
  have cpos : 0 < c := by unfold c; positivity
  have cs : D * c ≤ 1/2 := by
    rw [show D * c = D * T / (n * v o) by rw [mul_div_assoc]]
    apply (div_le_iff₀ (mul_pos hn' P)).mpr
    linarith [(div_lt_iff₀ P).mp hn]
  have cn : c * (n * v o) = T := div_mul_cancel₀ _ (mul_pos hn' P).ne'

  let L := ∑ i, v (a i)
  obtain ⟨B, hB⟩ := exists_gt (max L (v o))
  have Bt := lt_of_le_of_lt (le_max_right ..) hB
  have BL := lt_of_le_of_lt (le_max_left ..) hB
  have ai (i) : v (a i) < B :=
    (Finset.single_le_sum (fun i _ => (ga i).vpos.le) (Finset.mem_univ i)).trans_lt BL
  let C := B + 1
  have BC : B < C := lt_add_one _
  choose pot contact using fun i =>
    PotentialLaw.potential (ga i) ((ai i).trans BC).le
  have contact' (i z) (hz : Good z) : Contact ((pot i).u (pt z)) z (a i) := by
    apply (contact i hz.disk _ ((pot i).le _ ?_)).mp le_rfl
    exact (pt_mem_band le_rfl).mpr ⟨hz, hz.vpos⟩

  obtain ⟨b, hb, hb'⟩ := exists_between
    (lt_min P (show 0 < δ / (c * n) by positivity))
  have bo := hb'.trans_le (min_le_left ..)
  have bδ := (lt_div_iff₀' (mul_pos cpos hn')).mp (hb'.trans_le (min_le_right ..))
  obtain ⟨b', hb', bb⟩ := exists_between hb

  let W (x) := c * ∑ i, (pot i).u x
  let U := {x ∈ band p b' | ∀ i, (pot i).u x < C}
  have uopen : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hx0 := s.band_anti hb'.le hx.1
    refine inter_mem ((s.isOpen_band b').mem_nhds hx.1) ?_
    change ∀ᶠ y in 𝓝 x, ∀ i, (pot i).u y < C
    exact eventually_all.mpr fun i => ((pot i).cont x hx0).eventually (gt_mem_nhds (hx.2 i))

  let M := {x : BLine (K p) | x 0 ≤ s.rad b} ∩ {x | s.rad B ≤ x 0}
  have compact : IsCompact M :=
    (compact_eval_le ..).inter_right (isClosed_le continuous_const (continuous_eval 0))
  have mband : M ⊆ band p b' := by
    intro x hx
    have pos := (s.rad_pos _).trans_le hx.2
    exact ⟨pos, bb.trans_le ((s.dep_rad b).symm.trans_le (s.dep_le pos hx.1))⟩
  have inM {x : BLine (K p)} (hx : x ∈ band p b')
      (h : b ≤ s.v x) (h' : s.v x ≤ B) : x ∈ M := by
    constructor
    · exact le_of_not_gt fun hn =>
        (s.dep_lt (s.rad_pos _) hn).not_ge ((s.dep_rad b).trans_le h)
    · exact le_of_not_gt fun hn =>
        (s.dep_lt hx.1 hn).not_ge (h'.trans_eq (s.dep_rad B).symm)
  let S := {x ∈ M | ∀ i, (pot i).u x ≤ B}
  have compS : IsCompact S := by
    have ct : ContinuousOn (fun x i => (pot i).u x) M :=
      continuousOn_pi.mpr fun i _ hx =>
        ((pot i).cont _ (s.band_anti hb'.le (mband hx))).continuousWithinAt
    exact compact.of_isClosed_subset
      (ct.preimage_isClosed_of_isClosed compact.isClosed
        (isClosed_le continuous_id' (continuous_const (y := fun _ : Fin n => B))))
      inter_subset_left
  have ssub : S ⊆ U := fun _ hx =>
    ⟨mband hx.1, fun i => (hx.2 i).trans_lt BC⟩

  have pot_low (z : K p) (hz : pt z ∈ band p b') (hz' : v z ≤ v o) (i) :
      (pot i).u (pt z) = v z := by
    rw [(pot i).off _ (s.band_anti hb'.le hz)
      ((sv z).trans_lt (hz'.trans_lt (deep i))).ne]
    rw [sv, min_eq_left (hz'.trans (deep i).le)]
  have wo (z) (hz : pt z ∈ band p b') (hz' : v z ≤ v o) :
      W (pt z) = c * (n * v z) := by
    simp [W, pot_low z hz hz']
  have ob := (pt_mem_band hb'.le).mpr ⟨ho, bb.trans bo⟩
  have om : pt o ∈ S :=
    ⟨inM ob (bo.le.trans_eq (sv o).symm) ((sv o).trans_le Bt.le),
      fun i => (pot_low o ob le_rfl i).trans_le Bt.le⟩
  obtain ⟨box, mem, bd, cov⟩ := trim compS om (fun _ hx => uopen.mem_nhds (ssub hx))

  have low {x} {r} (hx : x ∈ U) (hx' : r ≤ s.v x) (hr : r ≤ v o) :
      c * (n * r) ≤ W x := by
    refine mul_le_mul_of_nonneg_left ?_ cpos.le
    rw [show (n : ℝ) * r = ∑ _i : Fin n, r by simp]
    exact Finset.sum_le_sum fun i _ => (le_min hx' (hr.trans (deep i).le)).trans
      ((pot i).ge _ (s.band_anti hb'.le hx.1))

  refine ⟨⟨box, U, n, fun i => ⟨a i, ga i, deep i, C, pot i, contact' i⟩,
    c, cpos, W, fun _ => rfl, mem, cov, uopen, ⟨b', hb', fun _ h => h.1⟩,
    (wo o ob le_rfl).trans cn, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨c*(n*b')/2, by positivity, c*(n*C)+1, fun x hx => ⟨?_, ?_⟩⟩
    · exact (half_lt_self (by positivity)).trans_le (low hx hx.1.2.le (bb.trans bo).le)
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ cpos.le) (lt_add_one _)
      rw [show (n : ℝ) * C = ∑ _i : Fin n, C by simp]
      exact Finset.sum_le_sum fun i _ => (hx.2 i).le
  · intro x hx
    exact continuousAt_const.mul (tendsto_finsetSum _
      fun i _ => (pot i).cont x (s.band_anti hb'.le hx.1))
  · intro x hx
    exact (HarmAt.sum (fun i _ => (pot i).harm x (s.band_anti hb'.le hx.1)
      (hx.2 i))).const_mul _

  intro x hx
  filter_upwards [tendsto_pt_cn x (uopen.mem_nhds (cov (box.bd_subset hx))),
    tendsto_pt_cn x (compS.isClosed.isOpen_compl.mem_nhds (bd x hx))]
    with z (hz : pt z ∈ U) (hnz : pt z ∉ S)
  rcases le_total (v z) b with hz' | hz'
  · left
    rw [wo z hz.1 (hz'.trans bo.le), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hz' (by positivity)).trans bδ.le
  right
  have gz := ((pt_mem_band hb'.le).mp hz.1).1
  have off (i) (ne : v z ≠ v (a i)) : (pot i).u (pt z) ≤ v (a i) :=
    ((pot i).off _ (s.band_anti hb'.le hz.1)
      (fun h => ne ((sv z).symm.trans h))).trans_le (min_le_right ..)
  have bound {r} (rB : B ≤ r)
      (hle : ∑ i, (pot i).u (pt z) ≤ L + r) : D * W (pt z) ≤ r := by
    unfold W
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hle.trans (add_le_add_left (BL.le.trans rB) r))
      (by positivity)).trans ?_
    have rp := P.le.trans (Bt.le.trans rB)
    refine (mul_le_mul_of_nonneg_right cs (add_nonneg rp rp)).trans ?_
    exact le_of_eq (by ring)
  have tall (h : v o ≤ v z) : T ≤ W (pt z) :=
    cn.symm.trans_le (low hz (h.trans_eq (sv z).symm) le_rfl)

  rcases le_total B (v z) with hzB | hzB
  · have h := Bt.le.trans hzB
    obtain ⟨t, ht, ht'⟩ := high (v z)
    have gt := vpos_good (gz.vpos.trans ht')
    refine ⟨tall h, h, t, ht, gt, (gz.contact gt).mono ?_⟩
    rw [min_eq_left ht'.le]
    refine bound hzB ?_
    exact (Finset.sum_le_sum (fun i _ => off i ((ai i).trans_le hzB).ne')).trans
      (le_add_of_nonneg_right gz.vpos.le)

  have : ¬ ∀ i, (pot i).u (pt z) ≤ B := fun hall =>
    hnz ⟨inM hz.1 (hz'.trans_eq (sv z).symm) ((sv z).trans_le hzB), hall⟩
  push Not at this
  obtain ⟨i, hi⟩ := this
  have hv : v z = v (a i) := by
    by_contra ne
    exact hi.not_ge ((off i ne).trans (ai i).le)
  have h := (deep i).le.trans_eq hv.symm
  refine ⟨tall h, h, a i, ha i, ga i, (contact' i z gz).mono (bound hi.le ?_)⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  apply add_le_add _ le_rfl
  unfold L
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  refine le_trans (Finset.sum_le_sum ?_) (le_add_of_nonneg_right (ga i).vpos.le)
  intro j hj
  exact off j fun he => (Finset.mem_erase.mp hj).1
    (Fin.ext (hf.injective (he.symm.trans hv)))

end Chamber
end OAI.NumberTheory.Langlands.Cyc
