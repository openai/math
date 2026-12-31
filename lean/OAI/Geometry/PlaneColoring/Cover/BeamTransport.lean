module

public import OAI.Geometry.PlaneColoring.Cover.BeamTransfer
public import OAI.Analysis.AffineReturn
public import OAI.Geometry.PlaneColoring.Cover.BeamJoint

/-!
# Transport between lines
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

open Bornology Analysis.AffineReturn

private theorem cone_pos {P : ℂ → Prop} (h : ∀ᶠ z in beam x t, P z) :
    ∀ᶠ b : ℝ × ℂ in 𝓝 (0,ray t), 0 < b.1 → P (x + b.1 • b.2) := by
  rw [beam_eq_comap,eventually_comap] at h
  have ht : Tendsto (fun b : ℝ × ℂ => (x+b.1 • b.2, NormedSpace.normalize b.2))
      (𝓝 (0,ray t)) (𝓝 (x,ray t)) := by
    have hc : ContinuousAt (fun b : ℝ × ℂ => (x+b.1 • b.2, NormedSpace.normalize b.2)) (0,ray t) :=
      (continuousAt_const.add (continuous_fst.continuousAt.smul continuous_snd.continuousAt)).prodMk
        (((continuous_snd.continuousAt.norm).inv₀ (by simp)).smul continuous_snd.continuousAt)
    simpa [ContinuousAt,NormedSpace.normalize] using hc
  filter_upwards [ht.eventually h] with b hb hp
  exact hb _ (Prod.ext rfl (by dsimp only; rw [add_sub_cancel_left,
    NormedSpace.normalize_smul_of_pos hp]))

theorem Binary.cone (h : H.Binary x p t) :
    ∀ᶠ b : ℝ × ℂ in 𝓝 (0,ray t), b.1 ≠ 0 → H.M (x+b.1 • b.2) ⊆ p := by
  have hn : Tendsto (fun b : ℝ × ℂ => (-b.1,-b.2)) (𝓝 (0,ray t)) (𝓝 (0,ray (t+3))) := by
    simpa using ((continuous_fst.neg.prodMk continuous_snd.neg).continuousAt
      (x := ((0:ℝ),ray t))).tendsto
  filter_upwards [cone_pos h.1, hn.eventually (cone_pos h.2)] with b hp hn hne
  rcases lt_or_gt_of_ne hne.symm with h|h
  · exact hp h
  · simpa using hn (neg_pos.mpr h)

theorem Binary.line (h : H.Binary x p t) :
    ∀ᶠ r in 𝓝[≠] (0:ℝ), H.M (x+r • ray t) ⊆ p := by
  rw [eventually_nhdsWithin_iff]
  exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.cone

private theorem R.exists_cone {D : ℂ} (h : H.R y a b) (hd : ‖D‖ = 1) {l : ℝ} (hl : l ≠ 0) :
    ∃ w, ⟪D,w⟫_ℝ = l ∧
      ∀ᶠ c : ℝ × ℂ in 𝓝 (0,w), c.1 ≠ 0 → H.M (y+c.1 • c.2) ⊆ {a,b} := by
  obtain ⟨t,ht⟩ := h.binary
  obtain ⟨s,hs,hne⟩ :=
    ((ht.eventually.filter_mono nhdsWithin_le_nhds).and (avoid_orth t hd)).exists
  rw [real_inner_comm] at hne
  let k := l/⟪D,ray s⟫_ℝ
  have hk : k ≠ 0 := div_ne_zero hl hne
  refine ⟨k • ray s, by rw [real_inner_smul_right]; exact div_mul_cancel₀ _ hne, ?_⟩
  have cf : Continuous (fun c : ℝ × ℂ => (c.1*k,k⁻¹ • c.2)) := by fun_prop
  have ht := (cf.continuousAt (x := ((0:ℝ), k • ray s))).tendsto
  simp only [zero_mul,inv_smul_smul₀ hk] at ht
  filter_upwards [ht.eventually hs.cone] with c hc hc'
  simpa only [mul_smul,smul_inv_smul₀ hk] using hc (mul_ne_zero hc' hk)

/-- Color traces in reciprocal coordinates. -/
@[expose] def Trace (H : Cover) (x : ℂ) (a : Color) (t : ℝ) : Set ℝ :=
  {r | 1 ≤ ‖r‖ ∧ x + r⁻¹ • ray t ∈ H a}

theorem trace_closed : IsClosed (H.Trace x a t) := by
  rw [isClosed_iff_frequently]
  intro r hr
  have he : 1 ≤ ‖r‖ := isClosed_iff_frequently.mp
    (isClosed_le continuous_const continuous_norm) _ (hr.mono fun _ h => h.1)
  have hne : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le he)
  have cf : ContinuousAt (fun z : ℝ => x + z⁻¹ • ray t) r := by fun_prop
  exact ⟨he, isClosed_iff_frequently.mp (H.closed a) _
    (cf.tendsto.frequently (hr.mono fun _ h => h.2))⟩

private theorem through_ray (h : ∀ᶠ r in 𝓝[>] (0:ℝ), x + r • ray t ∈ H a) :
    H.ThroughTangent x a t := by
  obtain ⟨r,hr,hs⟩ := (nhdsGT_basis _).eventually_iff.mp h
  let f := fun z : ℝ => x + z • ray t
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (beam x t) :=
    (show Tendsto (fun p : ℝ × ℝ => x+p.1 • ray p.2) (𝓝[>] 0 ×ˢ 𝓝 t) (beam x t) from
      le_rfl).comp (tendsto_id.prodMk tendsto_const_nhds)
  let K := f '' Ioo 0 r
  have hk : K ⊆ H a := image_subset_iff.mpr hs
  have hf : ∃ᶠ z in beam x t, z ∈ K := ht.frequently
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).frequently.mono fun _ hz =>
      mem_image_of_mem f hz)
  have hx := mem_closure_iff_frequently.mpr (hf.filter_mono (beam_le_nhds x t))
  have hc : IsPreconnected K := isPreconnected_Ioo.image f (by fun_prop)
  exact hf.mono fun _ hz => hc.closure.subset_connectedComponentIn hx
    (closure_minimal hk (H.closed a)) (subset_closure hz)

theorem tangent_of_tail
    (h : (∀ᶠ r in atTop, r ∈ H.Trace x a t) ∨ ∀ᶠ r in atTop, -r ∈ H.Trace x a t) :
    H.ThroughTangent x a t ∨ H.ThroughTangent x a (t+3) := by
  rcases h with h|h
  · left
    exact through_ray ((tendsto_inv_nhdsGT_zero.eventually h).mono fun _ hr => by
      simpa using hr.2)
  · right
    exact through_ray ((tendsto_inv_nhdsGT_zero.eventually h).mono fun _ hr => by
      simpa using hr.2)

theorem freq_trace (h : H.Binary x {b,c} t) (hc : H.Contact x y b)
    (ht : ⟪y-x,ray t⟫_ℝ ≠ 0) :
    ∃ᶠ r in cobounded ℝ, r ∈ H.Trace x c t := by
  by_contra hn
  have he : ∀ᶠ r in 𝓝[≠] (0:ℝ), x + r • ray t ∈ H b := by
    have hge : ∀ᶠ r in cobounded ℝ, 1 ≤ ‖r‖ :=
      tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [h.line,tendsto_inv₀_nhdsNE_zero.eventually
      (hge.and (not_frequently.mp hn))] with r hs hr
    obtain ⟨i,hi⟩ := H.M_nonempty (x + r • ray t)
    rcases (by simpa using hs hi : i = b ∨ i = c) with rfl|rfl
    · exact H.mem_M.mp hi
    · exact (hr.2 ⟨hr.1,by simpa using H.mem_M.mp hi⟩).elim
  have hpos := through_ray (he.filter_mono (nhdsWithin_mono _ fun _ h => (ne_of_gt h)))
  have htend : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact neg_ne_zero.mpr (ne_of_gt hr)
  have hneg : H.ThroughTangent x b (t+3) := through_ray
    ((htend.eventually he).mono fun _ hr => by simpa using hr)
  rw [real_inner_comm] at ht
  rcases lt_or_gt_of_ne ht with ht|ht
  · exact (hc.near hneg (by rwa [ray_add_three,inner_neg_left,neg_pos])).not_far
      (hc.far hpos ht)
  · exact (hc.near hpos ht).not_far
      (hc.far hneg (by rwa [ray_add_three,inner_neg_left,neg_lt_zero]))

private theorem transfer_color (h : H.M x ⊆ {a,b}) (hd : dist x y = 1)
    (hy : y ∈ H a) : x ∈ H b := by
  by_contra hn
  have hs : H.M x ⊆ {a} := by
    intro i hi
    rcases (by simpa using h hi : i = a ∨ i = b) with rfl|rfl
    · simp
    · exact (hn (H.mem_M.mp hi)).elim
  have he : H.M x = {a} :=
    Finset.eq_of_subset_of_card_le hs (by simpa using Finset.card_pos.mpr (H.M_nonempty x))
  exact H.interior_dist_ne (H.M_eq_singleton.mp he) hy hd

theorem push_trace (hd : dist x y = 1) (hy : H.R y a b)
    (hb : H.Binary x {b,c} t)
    (hs : ⟪y-x,ray s⟫_ℝ ≠ 0) (ht : ⟪y-x,ray t⟫_ℝ ≠ 0)
    (hst : ray s ≠ ray t) (hst' : ray s ≠ -ray t) :
    AdmitsSlope (H.Trace x a s) (H.Trace x c t) (⟪y-x,ray t⟫_ℝ / ⟪y-x,ray s⟫_ℝ) := by
  have hdn : ‖y-x‖ = 1 := by rwa [← dist_eq_norm,dist_comm]
  obtain ⟨w,hw,hp⟩ := hy.exists_cone hdn hs
  let A := ⟪y-x,ray t⟫_ℝ / ⟪y-x,ray s⟫_ℝ
  have hA : A ≠ 0 := div_ne_zero ht hs
  have hv : ⟪y-x,ray t⟫_ℝ = A * ⟪y-x,ray s⟫_ℝ := (div_mul_cancel₀ _ hs).symm
  have hne : ray s ≠ A⁻¹ • ray t := by
    intro heq
    have hn := congrArg norm heq
    rw [norm_smul,norm_ray,norm_ray,mul_one,Real.norm_eq_abs] at hn
    rcases (abs_eq (by norm_num)).mp hn.symm with h|h
    · rw [h, one_smul] at heq
      exact hst heq
    · rw [h, neg_smul, one_smul] at heq
      exact hst' heq
  obtain ⟨B₀,hB⟩ := joint_unit hd hA hv hs hw hne
    (P := fun r z => r ≠ 0 → H.M (y+r • z) ⊆ {a,b}) hp
  refine ⟨hA,B₀,hB.mono ?_⟩
  intro B hB
  have hge : ∀ᶠ r in cobounded ℝ, 1 ≤ ‖r‖ ∧ r ≠ 0 :=
    (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)).mono fun _ hr =>
      ⟨hr,norm_pos_iff.mp (zero_lt_one.trans_le hr)⟩
  have hinv : Tendsto (fun r : ℝ => r⁻¹) (cobounded ℝ) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv₀_cobounded,hge.mono fun _ h => inv_ne_zero h.2⟩
  filter_upwards [tendsto_inv₀_cobounded.eventually hB,hge,(tendsto_cobounded hA B).eventually
    (hge.and (hinv.eventually hb.line))] with r hr hge he hx
  obtain ⟨z,hz,hu,hv⟩ := hr
  have hr0 := hge.2
  have eq : r⁻¹/(A+B*r⁻¹) = (A*r+B)⁻¹ := by
    rw [show A+B*r⁻¹ = (A*r+B)/r by field_simp]
    rw [div_div_eq_mul_div,inv_mul_cancel₀ hr0,one_div]
  rw [eq,dist_comm] at hv
  exact ⟨he.1.1,transfer_color he.2 hv (transfer_color (hz (inv_ne_zero hr0)) hu hx.2)⟩

end OAI.Geometry.PlaneColoring.Cover
