module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Torch
public import OAI.NumberTheory.Langlands.Profile.Thin
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.Profile.Continuous

/-! Compact support strictness; glimmers (thin lights at the unit). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set Function _root_.MeasureTheory Filter TimeGroup _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [IsTopologicalGroup K]

lemma tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set Y} (hs : IsCompact s) {x : X} {p : X → Y → Prop}
    (hp : IsOpen {z : X × Y | p z.1 z.2}) (h : ∀ y ∈ s, p x y) :
    ∀ᶠ a in 𝓝 x, ∀ y ∈ s, p a y := by
  obtain ⟨u,v,hu,_,h₁,h₂,e⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x)) hs hp (by rintro ⟨a,b⟩ ⟨rfl,hb⟩; exact h b hb)
  exact eventually_of_mem (hu.mem_nhds (h₁ rfl)) fun a ha y hy => e (mk_mem_prod ha (h₂ hy))

lemma Light.turned_ts (F : Light K) (z) {x} (h : x ∈ tsupport F) :
    z⁻¹ * x ∈ tsupport (F.turned z) := by
  refine closure_minimal (t := (z⁻¹ * ·) ⁻¹' tsupport (F.turned z)) ?_
    ((isClosed_tsupport _).preimage (by fun_prop)) h
  intro a ha
  apply subset_closure
  simpa [mem_support,(scale_pos z).ne'] using ha

variable [CompactSpace K]

/-- Glimmer: positive light to be taken arbitrarily thin. -/
structure Glimmer (K : Type) [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] where
  val : Light K
  pos : 0 < val.mass

def dim (K : Type) [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] : Filter (Glimmer K) :=
  Filter.comap (fun A => A.val.pr) (Profile.thin K)

variable [T2Space K]

lemma eventually_thin (a : TimeGroup K) {u} (hu : u ∈ 𝓝 a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ A in dim K, tsupport (A.val.right a) ⊆ u ∧ ∀ z, A.val.right a z ≤ ε := by
  obtain ⟨C,hC,cC,sC⟩ := exists_mem_nhds_isClosed_subset hu
  let V := (· * a) ⁻¹' C
  have hV : V ∈ 𝓝 1 := (continuous_id.mul continuous_const).continuousAt
    (show C ∈ 𝓝 (1 * a) from by simpa)
  have et : ∀ᶠ A in dim K, A.val.pr.Thin V ε 1 :=
    tendsto_comap.eventually (Profile.eventually_thin_mem hV he)
  filter_upwards [et] with A h
  rw [Profile.thin_one] at h
  refine ⟨(closure_minimal ?_ cC).trans sC, fun z => h.2 _⟩
  intro z hz
  have : z * a⁻¹ * a ∈ C := h.1 hz
  simpa

variable [SecondCountableTopology K]

instance : (dim K).NeBot := by
  apply forall_mem_nonempty_iff_neBot.mp
  intro s hs
  obtain ⟨t,ht,h⟩ := hs
  obtain ⟨u,hu,c,hc,d⟩ := ht
  obtain ⟨F,q,sub,b,e⟩ := Profile.exists_bump isCompact_singleton isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hu))
    (NNReal.mk c hc.le)
  have hp : 0 < F.mass :=
    integral_pos_of_integrable_nonneg_nonzero q F.integrable F.nonneg
      (show F 1 ≠ 0 from (e 1 rfl).symm ▸ hc.ne')
  exact ⟨⟨⟨F,q⟩,hp⟩, h (d F (Profile.thin_one.mpr
    ⟨subset_closure.trans (sub.trans interior_subset), b⟩))⟩

omit [SecondCountableTopology K] in
lemma Ray.clears (r : Ray K) {Y : Light K} (h : Y.Under r.val) :
    ∀ᶠ A in dim K, (A.val.right r.foot).Clears r.tip Y := by
  have t : ∀ᶠ p : ℝ × TimeGroup K in 𝓝 (0,r.foot),
      ∀ d ∈ tsupport Y, p.1 + Y d / scale p.2 < r.tip (p.2 * d) := by
    apply tube Y.compact
    · apply isOpen_lt
      · exact (by fun_prop : Continuous _).add (Continuous.div (by fun_prop)
          (by fun_prop) (fun z => (scale_pos _).ne'))
      · fun_prop
    · intro d hd
      simpa [Ray.val,div_lt_iff₀' (scale_pos r.foot)] using h d hd
  rw [nhds_prod_eq] at t
  obtain ⟨u,hu,v,hv,he⟩ := mem_prod_iff.mp t
  obtain ⟨ε,hε,hε'⟩ := (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds hu : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ u)).exists
  filter_upwards [eventually_thin _ hv hε] with A hA a ha d hd
  exact (add_le_add (hA.2 _) le_rfl).trans_lt (he (mk_mem_prod hε' (hA.1 ha)) d hd)

variable {I : Type} (S : Site K) {i j : I}

lemma Ray.query (r : Ray K) {F : Light K} (h : r.val.Under F)
    (hf : i = j → F.Away) :
    ∀ᶠ A in dim K,
      S.query i j (A.val.right r.foot) r.tip ≤
      (A.val.right r.foot).mass * S.cost i j F := by
  have t : ∀ᶠ a in 𝓝 r.foot,
      ∀ z ∈ tsupport r.tip, scale a * r.tip z < F (a⁻¹ * z) := by
    apply tube r.tip.compact
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    intro z hz
    simpa [Ray.val] using h _ (r.tip.turned_ts r.foot hz)
  filter_upwards [eventually_thin _ t one_pos] with A hA
  let B := A.val.right r.foot
  have le (z) : B.pr.crossing r.tip.pr z ≤ B.mass * F z := by
    rw [Light.mass,Profile.mass,← integral_mul_const]
    apply integral_mono (Profile.integrable_interaction_row ..) (B.pr.integrable.mul_const _)
    intro a
    change B a * scale a * r.tip (a*z) ≤ B a * F z
    rw [mul_assoc]
    by_cases ha : B a = 0
    · simp [ha]
    apply mul_le_mul_of_nonneg_left _ (B.nonneg _)
    by_cases hz : r.tip (a*z) = 0
    · rw [hz,mul_zero]; exact F.nonneg _
    simpa using (hA.1 (subset_closure ha) (a*z) (subset_closure hz)).le
  rw [Site.cost, ← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall (B.pr.crossing r.tip.pr).nonneg)
    ((S.measure_int hf).const_mul _) (Eventually.of_forall le)

omit [SecondCountableTopology K] in
lemma Ray.disjoint (r : Ray K) (h : r.val.Away) :
    ∀ᶠ A in dim K, Disjoint (tsupport (A.val.right r.foot)) (tsupport r.tip) := by
  have hm : r.foot ∈ (tsupport r.tip)ᶜ := fun z =>
    h (by simpa [Ray.val] using r.tip.turned_ts r.foot z)
  filter_upwards [eventually_thin _ ((isClosed_tsupport _).isOpen_compl.mem_nhds hm) one_pos]
    with A hA
  exact disjoint_left.mpr fun _ hx => hA.1 hx

omit [SecondCountableTopology K] in
lemma Site.exists_more (F : Light K) (h : i = j → F.Away)
    {t : ℝ} (ht : S.cost i j F < t) :
    ∃ G, (i = j → G.Away) ∧ F.Under G ∧ S.cost i j G < t := by
  classical
  let U := if i = j then {(1 : TimeGroup K)}ᶜ else Set.univ
  have hu : IsOpen U := by
    unfold U; split
    · exact isClosed_singleton.isOpen_compl
    · exact isOpen_univ
  have hs : tsupport F ⊆ U := by
    unfold U; split
    · rintro z hz (rfl : z = 1)
      exact h ‹_› hz
    · exact subset_univ _
  obtain ⟨B,b,sub,_,e⟩ := Profile.exists_bump F.compact hu hs 1
  let B' : Light K := ⟨B,b⟩
  have hb : i = j → B'.Away := by
    intro he hz
    simpa [U,he] using sub hz
  have ht' : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), S.cost i j F + r * S.cost i j B' < t := by
    exact (show Continuous (fun r => S.cost i j F + r * S.cost i j B') from by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨r,hr,e'⟩ := (eventually_mem_nhdsWithin.and ht').exists
  have hr' : 0 < r := hr
  let C : Light K := ⟨(NNReal.mk r hr'.le) • B, continuous_const.mul b⟩
  have ce (z) : C z = r * B' z := rfl
  have hc : i = j → C.Away := by
    intro he hz; apply hb he
    refine closure_mono ?_ hz
    intro z hx
    exact fun he => hx (by rw [ce,he,mul_zero])
  refine ⟨F+C,fun he => (h he).add (hc he),?_,?_⟩
  · intro z hz; rw [Light.add_apply, ce, show B' z = 1 from e z hz]; linarith
  · rw [S.cost_add h hc]
    simp only [Site.cost,ce,integral_const_mul]; exact e'

lemma Ray.query_eventually (r : Ray K) (h : i = j → r.val.Away)
    {t} (ht : S.cost i j r.val < t) :
    ∀ᶠ A in dim K, S.query i j (A.val.right r.foot) r.tip / (A.val.right r.foot).mass ≤ t := by
  obtain ⟨G,hg,hu,lt⟩ := S.exists_more r.val h ht
  filter_upwards [r.query S hu hg] with A le
  refine le_trans ((div_le_iff₀' ?_).mpr le) lt.le
  change 0 < (A.val.pr.right r.foot).mass; rw [Profile.mass_right]; exact A.pos

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
