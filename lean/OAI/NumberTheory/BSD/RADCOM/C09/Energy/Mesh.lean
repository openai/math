module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Panel
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Wave

/-!
# Budgeting on a band mesh

Expansion of a squared wave sum on one cell gives a sum of panels.
Only waves meeting that cell contribute.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

namespace Mesh

def tiny (w : Wave) : Tiny :=
  ⟨w.b⁻¹ • w.q, by
    rcases w.b_nonneg.eq_or_lt with hb|hb
    · simp [← hb]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hb]
      linarith [w.amp]⟩

lemma harmonic_eq (w : Wave) (g : G) :
    w.harmonic g = w.b * Deconvolve.lin (tiny w) (Deconvolve.point g) := by
  have h : w.b • (tiny w : ℍ) = w.q := by
    by_cases hb : w.b = 0
    · have : w.q = 0 := norm_eq_zero.mp (by linarith [w.amp, norm_nonneg w.q])
      rw [hb, zero_smul, this]
    · exact smul_inv_smul₀ hb _
  rw [Deconvolve.lin_apply, Wave.harmonic, ← h, real_inner_smul_right]
  simp only [Deconvolve.point]
  ring

def coeff (I : Band) (w : Wave) : ℝ :=
  open scoped Classical in if (w.I ∩ I.carrier).Nonempty then w.b / w.L else 0

lemma coeff_nonneg (I : Band) (w : Wave) : 0 ≤ coeff I w := by
  rw [coeff]
  split
  · exact div_nonneg w.b_nonneg w.L_pos.le
  · exact le_rfl

/-- Cell load of a packet. -/
def load (I : Band) (p : Packet) : ℝ :=
  p.fold (coeff I)

@[simp] lemma load_zero (I : Band) : load I 0 = 0 := Packet.fold_zero _

@[simp] lemma load_packet (I : Band) (w : Wave) : load I w.packet = coeff I w :=
  Packet.fold_packet _ _

@[simp] lemma load_add (I : Band) (p q : Packet) : load I (p+q) = load I p + load I q :=
  Packet.fold_add _ _ _

lemma common_band {w v : Wave} {I : Band} (h : (I.carrier ∩ w.I ∩ v.I).Nonempty) :
    ∃ J ≤ I, J.ell ≤ I.ell ∧ J.carrier = I.carrier ∩ w.I ∩ v.I := by
  let l := max (max I.lo w.left) v.left
  let r := min (min I.hi w.right) v.right
  have he : I.carrier ∩ w.I ∩ v.I = Ioo l r := by
    rw [Band.carrier, Wave.I, Wave.I, Ioo_inter_Ioo, Ioo_inter_Ioo]
  rw [he] at h
  have hl : I.lo ≤ l := le_sup_of_le_left (le_max_left ..)
  have hr : r ≤ I.hi := inf_le_of_left_le (min_le_left ..)
  have hd : r - l ≤ I.ell := sub_le_sub hr hl
  exact ⟨⟨l, r, nonempty_Ioo.mp h, hd.trans I.ell_le⟩, ⟨hl,hr⟩, hd, he.symm⟩

section
variable {m : Model B G} {I : Band} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ J : Band, J.ell ≤ I.ell → ∀ q r, m.Can J (Panel.panel J q r) c)
include hc h

lemma wave_pair (w v : Wave) :
    ∃ P : Profile G, m.Can I P (coeff I w * coeff I v * c) ∧
      ∀ z ∈ I.strip, P z = w.profile G z * v.profile G z := by
  have hpos := mul_nonneg (coeff_nonneg I w) (coeff_nonneg I v)
  have hz {z : Z G} (hz : z ∈ I.strip) (hn : z.t ∉ I.carrier ∩ w.I ∩ v.I) :
      w.profile G z * v.profile G z = 0 := by
    by_cases hw : z.t ∈ w.I
    · rw [v.profile_of_notMem (fun hv => hn ⟨⟨hz,hw⟩,hv⟩), mul_zero]
    · rw [w.profile_of_notMem hw, zero_mul]
  by_cases hne : (I.carrier ∩ w.I ∩ v.I).Nonempty
  swap
  · exact ⟨0, Model.Can.zero.mono (mul_nonneg hpos hc),
      fun z h => (hz h (fun he => hne ⟨z.t,he⟩)).symm⟩
  obtain ⟨J,hJ,hL,he⟩ := common_band hne
  have hp := h J hL (tiny w) (tiny v)
  refine ⟨_, (hp.band (hp.supp.trans (Band.strip_mono hJ))).scale hpos, fun z h₁ => ?_⟩
  rw [Profile.scale_apply_of_nonneg _ hpos]
  by_cases h₂ : z ∈ J.strip
  swap
  · rw [Panel.panel_out _ _ _ h₂, mul_zero]
    exact (hz h₁ (by rw [← he]; exact h₂)).symm
  have ha : z.t ∈ I.carrier ∩ w.I ∩ v.I := by rw [← he]; exact h₂
  rw [Panel.panel_mem _ _ _ h₂, Panel.weight, Deconvolve.angular,
    coeff, coeff, ite_eq_left ⟨_,ha.1.2,h₁⟩, ite_eq_left ⟨_,ha.2,h₁⟩,
    w.profile_of_mem ha.1.2, v.profile_of_mem ha.2,
    Wave.density, Wave.density, harmonic_eq, harmonic_eq,
    div_eq_mul_inv _ z.R, Z.R, ← Real.exp_neg,
    show Real.exp (-z.t) = Real.exp (-z.t / 2) * Real.exp (-z.t / 2) by
      rw [← Real.exp_add, add_halves]]
  ring

lemma pair (p q : Packet) :
    ∃ P : Profile G, m.Can I P (load I p * load I q * c) ∧
      ∀ z ∈ I.strip, P z = p.profile G z * q.profile G z := by
  induction p with
  | zero =>
    simp only [load_zero, zero_mul, Packet.profile_zero, Profile.zero_apply]
    exact ⟨0, Model.Can.zero, fun _ _ => rfl⟩
  | add p p' h₁ h₂ =>
    obtain ⟨P,hp,e⟩ := h₁
    obtain ⟨P',hp',e'⟩ := h₂
    rw [load_add, add_mul, add_mul]
    exact ⟨P+P', hp.add hp', fun z hz => by simp [e z hz, e' z hz, add_mul]⟩
  | wave w =>
    induction q with
    | zero =>
      simp only [load_zero, mul_zero, zero_mul, Packet.profile_zero, Profile.zero_apply]
      exact ⟨0, Model.Can.zero, fun _ _ => rfl⟩
    | add q q' h₁ h₂ =>
      obtain ⟨P,hp,e⟩ := h₁
      obtain ⟨P',hp',e'⟩ := h₂
      rw [load_add, mul_add, add_mul]
      exact ⟨P+P', hp.add hp', fun z hz => by simp [e z hz, e' z hz, mul_add]⟩
    | wave v => simpa using wave_pair hc h w v

end

lemma budget (m : Model B G) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (I : Band), I.ell ≤ step → ∀ p : Packet,
      m.Can I (square ((p.profile G).piece I.strip)) (load I p ^ 2 * c) := by
  obtain ⟨c,hc,h⟩ := Panel.can m
  refine ⟨c,hc, fun I hi p => ?_⟩
  obtain ⟨P,hp,hv⟩ := pair hc (I := I) (fun J hJ => h J (hJ.trans hi)) p p
  rw [pow_two]
  convert hp using 1
  ext z
  rw [square_apply]
  by_cases hz : z ∈ I.strip
  · rw [Profile.piece_apply_of_mem _ I.measurableSet_strip hz, hv z hz, pow_two]
  · rw [Profile.piece_apply_of_notMem _ hz, P.eq_zero_of_notMem_support
      (fun he => hz (hp.supp he))]; simp

variable (a : ℝ)

def edge (n : ℕ) : ℝ := a + n * step

@[simp] lemma edge_zero : edge a 0 = a := by simp [edge]

lemma edge_strictMono : StrictMono (edge a) := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) step_pos) _

lemma tendsto_edge : Tendsto (edge a) atTop atTop :=
  tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const step_pos)

def cell (n : ℕ) : Band := Band.ofEll (edge a n) step step_pos step_small

lemma cell_lo (n : ℕ) : (cell a n).lo = edge a n := rfl

lemma cell_hi (n : ℕ) : (cell a n).hi = edge a (n+1) := by
  simp [cell, edge]; ring

lemma cell_ell (n : ℕ) : (cell a n).ell = step := by simp [cell]

lemma cell_disjoint {i j : ℕ} (h : i < j) :
    Disjoint (cell a i).carrier (cell a j).carrier := by
  rw [Band.carrier, Band.carrier, cell_hi a i, cell_lo a j]
  exact disjoint_left.mpr fun _ hi hj =>
    (edge_strictMono a).monotone (show i+1 ≤ j from h) |>.not_gt (hj.1.trans hi.2)

lemma cell_measure (i : ℕ) : volume.real (cell a i).carrier = step := by
  rw [Band.carrier, Real.volume_real_Ioo, ← Band.ell, cell_ell, max_eq_left step_pos.le]

lemma count (w : Wave) (s : Finset ℕ)
    (h : ∀ i ∈ s, (w.I ∩ (cell a i).carrier).Nonempty) :
    (s.card : ℝ) ≤ 25 * w.L := by
  have hd : (s : Set ℕ).PairwiseDisjoint (fun i => (cell a i).carrier) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact cell_disjoint a h
    · exact (cell_disjoint a h).symm
  have hs : ⋃ i ∈ s, (cell a i).carrier ⊆ Ioo (w.left-step) (w.right+step) := by
    refine iUnion_subset fun i => iUnion_subset fun hi x hx => ?_
    obtain ⟨_,⟨hl,hr⟩,hl',hr'⟩ := h i hi
    have he := cell_ell a i
    unfold Band.ell at he
    constructor <;> linarith [hx.1,hx.2]
  have hm := measureReal_mono (μ := volume) hs (by simp)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
    (fun _ _ => by simp [Band.carrier]), Real.volume_real_Ioo,
    show w.right + step - (w.left-step) = w.L + 2 * step by unfold Wave.L; ring,
    max_eq_left (by linarith [w.one_lt_L,step_pos])] at hm
  simp only [cell_measure, Finset.sum_const, nsmul_eq_mul, step] at hm
  linarith [w.one_lt_L]

lemma sum_coeff_sq (w : Wave) (s : Finset ℕ) :
    ∑ i ∈ s, coeff (cell a i) w ^ 2 ≤ (5 * w.δ)^2 := by
  classical
  let t := s.filter (fun i => (w.I ∩ (cell a i).carrier).Nonempty)
  calc
    _ = ∑ _i ∈ t, (w.b / w.L)^2 := by
      rw [show t = _ from rfl, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        rw [coeff]; split <;> simp
    _ ≤ 25 * w.L * (w.b / w.L)^2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (count a w t (fun _ hi => (Finset.mem_filter.mp hi).2)) (sq_nonneg _)
    _ = _ := by
      rw [Wave.δ, mul_pow, div_pow w.b, div_pow w.b, Real.sq_sqrt w.L_pos.le]
      field_simp [w.L_pos.ne']
      ring

lemma sum_load_sq (p : Packet) (s : Finset ℕ) :
    ∑ i ∈ s, load (cell a i) p ^ 2 ≤ (5 * p.δ)^2 := by
  induction p with
  | zero => simp
  | wave w => simpa using sum_coeff_sq a w s
  | add p q hp hq =>
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i => load (cell a i) p) (fun i => load (cell a i) q)
    have hm : ∑ i ∈ s, load (cell a i) p * load (cell a i) q ≤ 5*p.δ * (5*q.δ) := by
      have := p.δ_nonneg
      have := q.δ_nonneg
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact h.trans (mul_le_mul hp hq (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
    simp only [load_add, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, Packet.δ_add]
    linarith

def partialSum (Q : Profile G) (n : ℕ) : Profile G :=
  ∑ i ∈ Finset.range n, Q.piece (cell a i).strip

lemma partial_succ (Q : Profile G) (n : ℕ) :
    partialSum a Q (n+1) = partialSum a Q n + Q.piece (cell a n).strip :=
  Finset.sum_range_succ ..

@[simp] lemma partial_zero (Q : Profile G) : partialSum a Q 0 = 0 := by
  simp [partialSum]

lemma partial_out (Q : Profile G) (n : ℕ) {z : Z G} (hz : edge a n ≤ z.t) :
    partialSum a Q n z = 0 := by
  rw [partialSum, Profile.sum_apply]
  refine Finset.sum_eq_zero fun i hi => Q.piece_apply_of_notMem ?_
  intro h
  have hh := (edge_strictMono a).monotone (show i+1 ≤ n from Finset.mem_range.mp hi)
  exact (h.2.trans_le (by rw [cell_hi]; exact hh.trans hz)).false

lemma partial_le (Q : Profile G) (n : ℕ) : partialSum a Q n ≤ Q := by
  induction n with
  | zero => rw [partial_zero]; exact bot_le
  | succ n ih =>
    intro z
    rw [partial_succ, Profile.add_apply]
    by_cases hz : z ∈ (cell a n).strip
    · rw [partial_out a Q n hz.1.le, zero_add]
      exact Q.piece_le z
    · rw [Q.piece_apply_of_notMem hz, add_zero]
      exact ih z

lemma partial_end (Q : Profile G) (h : ∀ z ∈ Q.support, a < z.t) :
    ∃ n, partialSum a Q n =ᵐ[kappa G] Q := by
  have hp (n : ℕ) :
      ∀ᵐ z ∂kappa G, z.t < edge a n → partialSum a Q n z = Q z := by
    induction n with
    | zero =>
      refine .of_forall fun z hz => ?_
      rw [edge_zero] at hz
      rw [partial_zero, Profile.zero_apply]
      exact (by_contra fun hn => hz.not_gt (h z hn)).symm
    | succ n ih =>
      have he : ∀ᵐ z ∂kappa G, z.t ≠ edge a n :=
        kappa_time.quasiMeasurePreserving.ae (show ∀ᵐ x : ℝ, x ≠ edge a n by
          rw [ae_iff]; simp)
      filter_upwards [he, ih] with z hz h₀
      intro ht
      rw [partial_succ, Profile.add_apply]
      rcases lt_or_gt_of_ne hz with h|h
      · rw [h₀ h, Q.piece_apply_of_notMem (fun h' => h.not_gt h'.1), add_zero]
      · rw [partial_out a Q n h.le, zero_add,
          Q.piece_apply_of_mem (cell a n).measurableSet_strip
            ⟨h, by rwa [cell_hi]⟩]
  obtain ⟨b,hb⟩ := (Q.isCompact_closure_support.image Z.continuous_t).bddAbove
  obtain ⟨n,hn⟩ := ((tendsto_edge a).eventually (eventually_gt_atTop b)).exists
  refine ⟨n, ?_⟩
  filter_upwards [hp n] with z hz
  rcases lt_or_ge z.t (edge a n) with ht|ht
  · exact hz ht
  rw [partial_out a Q n ht]
  symm
  exact by_contra fun he => hn.not_ge (ht.trans (hb ⟨_,subset_closure he,rfl⟩))

end Mesh
end OAI.NumberTheory.BSD.RADCOM.C09.Energy
