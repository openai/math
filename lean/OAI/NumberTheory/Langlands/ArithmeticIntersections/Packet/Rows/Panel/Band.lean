module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Darboux
public import OAI.NumberTheory.Langlands.MPZoomBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric

/-!
# The lower bound in one narrow band

Band and kernel union asymptotics (Seams) match a row-plus-row kernel
to a one-row kernel with the other factor trimmed, after lifting
through some extra width in the first factor. All their operations
compare regularized heights too.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows

variable {S : Space} {T : Stage G ℝ S}

namespace Panel

open Langlands

variable (P : Panel T)

/-- Band subspace. -/
abbrev kernel (s : Strip G) (X Y : MP G ℝ) : Cut S :=
  P.band s.profile ⊓ P.den X Y

private lemma strip_band (z : TimeGroup G) :
    Band (thin z) z Strip.profile Strip.mass where
  jordan := Eventually.of_forall Strip.jordan_profile
  outer := ⟨_,tendsto_id,Eventually.of_forall fun _ => ⟨le_rfl,rfl⟩⟩
  mass := (tendsto_const_nhds (x := (1:ℝ))).congr (fun s =>
    (by rw [s.mass_profile, div_self s.mass_pos.ne']))

/-- Lift through a cut without paying more. -/
lemma lift_fee (w : Geometry T) (h : SoftBook T) {i}
    (hp : P.Fresh i) {r} (hr : 0 ≤ r) (s) (X) (f g) :
    h.fee i r (P.kernel s (X + .single i f) (.single i g)) ≤
      h.fee i r ((P.cut X 0).hit i f g s.profile) := by
  have he : P.kernel s (X + .single i f) (.single i g) =
      P.band s.profile ⊓ (P.cut X 0).hit i f g s.profile := by
    rw [Panel.hit, w.band_cut, ← inf_assoc, inf_sup_self, Panel.sum,
      Panel.den_cut, zero_add]
  rw [he,inf_comm]
  exact h.inf_le hr (w.flat_band hp _) _

/-- The error between the two kernels. -/
lemma kernel_gap (hs : T.slots.Seams) {z : TimeGroup G}
    (hd : 0 < P.d) (he : 0 < P.e)
    {X Y X₀ Y₀} (k : Knee (thin z) z Strip.mass P.d P.e X Y X₀ Y₀)
    {X' Y' X₁ Y₁} (k' : Knee (thin z) z Strip.mass P.d P.e X' Y' X₁ Y₁)
    (heq : X₀ + Y₀.zoom z⁻¹ = X₁ + Y₁.zoom z⁻¹) :
    Tendsto (fun s =>
      (P.kernel s (X s) (Y s)).gap (P.kernel s (X' s) (Y' s)) / s.mass)
      (thin z) (𝓝 0) :=
  hs.kernel_gap (strip_band z) P.ne hd he k k' (by rw [heq]; simp)

lemma den_gap (w : Geometry T) (s : Strip G) (Z F : MP G ℝ)
    (hz : Z.mass < P.d) (hf : P.e - F.mass = s.mass) :
    (P.den Z F).gap (P.kernel s Z F ⊔ P.den 0 F) =
      Z.mass * s.mass - P.box.size (P.kernel s Z F) + P.box.size (P.kernel s 0 F) := by
  have hd := Z.mass_nonneg.trans hz.le
  have h1 := w.gap_den P Z F
  have h2 := w.gap_den P 0 F
  rw [MP.mass_zero,sub_zero,max_eq_left hd] at h2
  rw [max_eq_left (sub_nonneg.mpr hz.le)] at h1
  rw [Cut.gap_of_ge (w.has_den ..).2,hf,max_eq_left s.mass_pos.le] at h1 h2
  have hb : P.den 0 F ≤ P.den Z F := w.den_mono P zero_le le_rfl
  have heq : P.kernel s Z F ⊓ P.den 0 F = P.kernel s 0 F := by
    rw [Panel.kernel, inf_assoc, inf_of_le_right hb]
  rw [Cut.gap_of_ge (sup_le inf_le_right hb),Cut.rk_sup,heq,
    Ivl.size_def,Ivl.size_def]
  linarith

lemma pay_kernel (b : Desk T) {i}
    (hp : P.Fresh i) {r} (hr : 0 ≤ r)
    (s : Strip G) (Z F : MP G ℝ) (hf : F.Fresh i) (hm : P.e-F.mass = s.mass) :
    s.mass * b.fee i r (T.slots.slot P.p Z) ≤
      b.fee i r (P.kernel s Z F) +
      r * (P.den Z F).gap (P.kernel s Z F ⊔ P.den 0 F) := by
  have hb : P.den 0 F ≤ P.den Z F := b.den_mono P zero_le le_rfl
  have hf0 : (0 : MP G ℝ).Fresh i := by simp [Finsupp.Fresh]
  have hb0 : (T.gauge i).Flat (P.den 0 F) := b.flat (hp.cut hf0 hf)
  have hl := b.lip i hr (P.den Z F) (P.kernel s Z F ⊔ P.den 0 F)
  rw [Cut.gap_of_le (sup_le inf_le_right hb),add_zero,b.passive P hp Z hf hr,hm,
    max_eq_left s.mass_pos.le] at hl
  exact hl.trans (add_le_add (b.sup_le hr hb0 _) le_rfl)

lemma den_gap_tendsto (w : Geometry T) (hs : T.slots.Seams) {z : TimeGroup G}
    (he : 0 < P.e) (Z : MP G ℝ) (hz : Z.mass < P.d)
    {F F₀} (k : Knee (thin z) z Strip.mass P.d P.e (fun _ => Z) F Z F₀)
    (hm : ∀ᶠ s in thin z, P.e - (F s).mass = s.mass) :
    Tendsto (fun s => (P.den Z (F s)).gap (P.kernel s Z (F s) ⊔ P.den 0 (F s)) / s.mass)
      (thin z) (𝓝 0) := by
  have k' : Knee (thin z) z Strip.mass P.d P.e (fun _ => 0) F 0 F₀ :=
    ⟨tendsto_const_nhds,k.tendsto_right,k.left.mono (fun _ h => h.trans
      (sub_le_sub le_rfl (by simp))),k.right⟩
  have hd := Z.mass_nonneg.trans_lt hz
  have h1 := hs.kernel_size (strip_band z) P.ne hd he k
  have h2 := hs.kernel_size (strip_band z) P.ne hd he k'
  rw [MP.mass_zero, zero_add] at h2
  have h := ((tendsto_const_nhds (x := Z.mass)).sub h1).add h2
  rw [show Z.mass - (Z.mass + scale z * F₀.mass) + scale z * F₀.mass = 0 by ring] at h
  refine h.congr' ?_
  filter_upwards [hm] with s hs'
  rw [P.den_gap w s Z _ hz hs', add_div, sub_div, mul_div_cancel_right₀ _ s.mass_pos.ne']
  rfl

private lemma estimate (b : Desk T) {i}
    (hp : P.Fresh i) (he : 0 < P.e) {r} (hr : 0 ≤ r)
    (z : TimeGroup G) (X Y Z : MP G ℝ)
    (hx : X.mass < P.d) (hy : Y.mass < P.e) (hz : Z.mass < P.d)
    (F : Strip G → MP G ℝ) (F₀ : MP G ℝ)
    (hF : Tendsto F (thin z) (𝓝 F₀))
    (hm : ∀ᶠ s in thin z, P.e - (F s).mass = s.mass)
    (hf : ∀ s, (F s).Fresh i)
    (heq : X + Y.zoom z⁻¹ = Z + F₀.zoom z⁻¹)
    {c : ℝ} (hc : c < b.fee i r (T.slots.slot P.p Z)) :
    ∀ᶠ s in thin z, c*s.mass ≤ b.fee i r (P.kernel s X Y) := by
  have t := Strip.tendsto_mass_thin z
  have t' := t.const_mul (scale z)
  rw [mul_zero] at t'
  have k : Knee (thin z) z Strip.mass P.d P.e (fun _ => X) (fun _ => Y) X Y :=
    ⟨tendsto_const_nhds,tendsto_const_nhds,t' (ge_mem_nhds (sub_pos.mpr hx)),
      t (ge_mem_nhds (sub_pos.mpr hy))⟩
  have k' : Knee (thin z) z Strip.mass P.d P.e (fun _ => Z) F Z F₀ :=
    ⟨tendsto_const_nhds,hF,t' (ge_mem_nhds (sub_pos.mpr hz)),hm.mono fun _ e => e.ge⟩
  have hd := Z.mass_nonneg.trans_lt hz
  have t1 := P.den_gap_tendsto b.toGeometry b.pr.seams he Z hz k' hm
  have t2 := P.kernel_gap b.pr.seams hd he k' k heq.symm
  have t3 := P.kernel_gap b.pr.seams hd he k k' heq
  have t4 := (t1.add (t2.add t3)).const_mul r
  simp only [← add_div, ← mul_div_assoc, add_zero, mul_zero] at t4
  filter_upwards [hm,t4 (ge_mem_nhds (sub_pos.mpr hc))] with s hs hs'
  have hbound := (div_le_iff₀ s.mass_pos).mp hs'
  linarith only [hbound,P.pay_kernel b hp hr s Z _ (hf s) hs,
    b.lip i hr (P.kernel s Z (F s)) (P.kernel s X Y)]

lemma pay_band [T2Space G] (b : Desk T) {i}
    (hp : P.Fresh i) {f g} (hf : Profile.Jordan f) (hg : Profile.Jordan g)
    (hd : f.mass < P.d) (he : g.mass < P.e)
    (z : TimeGroup G) {c : ℝ}
    (hc : ENNReal.ofReal c < bill T.slots.number f g P.d P.e z) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ s in thin z, c*s.mass ≤ b.fee i r (P.hit i f g s.profile) := by
  obtain ⟨P',hp'⟩ := b.panel i (P.d + P.e*scale z) P.e
  obtain ⟨u, -, hu⟩ := exists_jordan_mass (G := G) zero_le_one
  let G₀ := Finsupp.single (i-1) u
  let F (s : Strip G) := (P.e-s.mass).toNNReal • G₀
  let F₀ := P.e.toNNReal • G₀
  let X := F₀.zoom z⁻¹
  let v := f + g.zoom z⁻¹
  let Z := Finsupp.single i v
  have t := Strip.tendsto_mass_thin z
  have e0 := g.mass_nonneg.trans_lt he
  have hm : G₀.mass = 1 := (MP.mass_single ..).trans hu
  have hx : X.mass = P.e * scale z := by
    unfold X F₀
    rw [MP.mass_zoom,scale_inv,div_inv_eq_mul,MP.mass_smul,Real.coe_toNNReal _ e0.le,hm,mul_one]
  have hv : v.mass < P'.d := by
    unfold v
    rw [Profile.mass_add,Profile.mass_zoom,scale_inv,div_inv_eq_mul,hp'.left]
    exact add_lt_add hd (mul_lt_mul_of_pos_right he (scale_pos _))
  have hc' : ENNReal.ofReal c < (T.gauge i).cut (T.slots.slot P'.p Z) := by
    rw [slot_affine b.pr b.tail hp'.fresh.1 (hf.add (hg.zoom _)) hv]
    refine hc.trans_eq ?_
    rw [bill,add_comm,Profile.mass_add,Profile.mass_zoom,scale_inv,div_inv_eq_mul,
      Profile.moment_add,Profile.moment_zoom,show P'.p.width = _ from hp'.left]
    congr 2
    ring
  rw [b.recover, lt_iSup_iff] at hc'
  obtain ⟨r,hc'⟩ := hc'
  obtain ⟨hr,hc'⟩ := lt_iSup_iff.mp hc'
  have hr' : c < b.fee i r (T.slots.slot P'.p Z) :=
    lt_of_not_ge fun hle => (ENNReal.ofReal_le_ofReal hle).not_gt hc'
  have hc0 : (P'.cut X 0).At i P.d P.e := by
    apply hp'.cut_to _ (by simp [Finsupp.Fresh]) (by rw [hx]; ring) (by simp)
    unfold X F₀ G₀
    rw [Finsupp.smul_single,MP.zoom_single]
    exact fresh_single (sub_lt_self i one_pos) _
  refine ⟨r, hr, ?_⟩
  have hj : ∀ᶠ s in thin z, c*s.mass ≤
      b.fee i r (P'.kernel s (X + .single i f) (.single i g)) := by
    refine P'.estimate b hp'.fresh (hp'.right.symm ▸ e0) hr z _ _ Z
      ?_ ?_ ?_ F F₀ ?_ ?_ ?_ ?_ hr'
    · rw [MP.mass_add, hx, MP.mass_single, hp'.left]; linarith only [hd]
    · rwa [MP.mass_single, hp'.right]
    · exact (MP.mass_single ..).trans_lt hv
    · apply Tendsto.smul _ tendsto_const_nhds
      exact (continuous_real_toNNReal.tendsto _).comp (by simpa using t.const_sub P.e)
    · filter_upwards [t (ge_mem_nhds e0)] with s hs
      unfold F
      rw [MP.mass_smul,Real.coe_toNNReal _ (sub_nonneg.mpr hs),hm,hp'.right]
      ring
    · intro s
      unfold F G₀
      rw [Finsupp.smul_single]
      exact fresh_single (sub_lt_self i one_pos) _
    · rw [MP.zoom_single, add_assoc, ← Finsupp.single_add]
      exact add_comm X Z
  filter_upwards [hj] with s hs
  rw [b.hit_eq hr (show P.At i P.d P.e from ⟨hp,rfl,rfl⟩) hc0]
  exact hs.trans (P'.lift_fee b.toGeometry b.toSoftBook hp'.fresh hr ..)

end Panel
end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
