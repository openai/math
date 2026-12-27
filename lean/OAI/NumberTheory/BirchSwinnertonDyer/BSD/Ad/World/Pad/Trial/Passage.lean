module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Trial.Invariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ApiClip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.W

/-!
# Passing finite comparisons to transport energy

* Restricting a pad field to a common band does not increase energy.
* Pointwise circuit inequalities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

namespace World.Pad

namespace Trial
variable {S : World} {I : Span}

variable {R : Type} [TopologicalSpace R] [Surface R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R]
variable {Γ : Type} [Group Γ] [MulAction Γ R]
variable [T2Space R] [ConnectedSpace R] [Countable Γ] {a : Arena R Γ}
variable {α : Type} [Fintype α] [DecidableEq α] {ρ : Γ → Matrix α α ℝ} {f g : R → S.Pad I α}

/-! ## Restriction -/

lemma fixed_lower {b} {hρ : Grid ρ}
    {F : ℕ → R → S.Sky (Labels (common α b))}
    {f : R → S.Sky (Labels (common α b))}
    (hf : a.Reg f) (hs : Stamp hρ b f)
    (hF : ∀ᶠ n in atTop, a.Reg (F n) ∧ Stamp hρ b (F n))
    (ht : TendstoLocallyUniformly F f atTop) :
    Reaches atTop (fun n => a.J (F n)) (a.J f) := by
  rw [hf.J_eq (skyPrim _ _)]
  refine (Reaches.of_enn (a.total_lsc (hs.inv a)
    (hF.mono fun n hn => hn.2.inv a) ?_)
    (hF.mono fun n hn => hn.1.finite_primitive _)).mono
    (hF.mono fun n hn => (hn.1.J_eq _).symm.le)
  exact fun u hu => Primitive.lsc _ hu (hF.mono fun n hn z _ => hn.1.nice z)
    (fun z _ => hf.nice z) ht.tendstoLocallyUniformlyOn

lemma fixed_reaches (hf : Valid a ρ f) (b : Band) :
    Reaches atTop (fun n => a.J (frame f n)) (a.J (view (common α b) ∘ f)) := by
  let c := common α b
  let F n := Sky.restrict c ∘ frame f n
  have h := (tendsto_window α).eventually (eventually_ge_atTop c)
  refine (fixed_lower (F:=F) (valid_reg_view hf b) (stamp_view hf.mon b) ?_ ?_).mono ?_
  · filter_upwards [h] with n hn
    refine ⟨(reg_frame hf n).post (Sky.lipschitz_restrict hn),fun γ z => ?_⟩
    unfold F frame
    rw [Function.comp_apply,stamp_view hf.mon _ γ z]
    exact Sky.restrict_fit hn hn _ _ ⟨_,_,(f z).caps_view _⟩
  · refine (controlled hf.nice 1 ?_
      (fun z => (f z).approx_window.toConv.restrict_lim c)).2
    filter_upwards [h] with n hn z w
    rw [one_mul]
    exact (Sky.dist_restrict_le hn _ _).trans (view_le ..)
  · filter_upwards [h] with n hn
    exact (reg_frame hf n).J_contracts ⟨Sky.lipschitz_restrict hn,Sky.j_restrict hn⟩

lemma valid_J_view_le (hf : Valid a ρ f) (b : Band) :
    a.J (view (fun _ => b) ∘ f) ≤ J a f := by
  refine Reaches.le_tendsto (x:=fun n => a.J (frame f n)) ?_ (ul_frame hf) (.of_forall fun _ => le_rfl)
  exact fun _ hd => through_le (fixed_reaches hf b hd)

lemma valid_J_limit (hf : Valid a ρ f) :
    Tendsto (fun n => a.J (view (window α n) ∘ f)) atTop (𝓝 (J a f)) := by
  refine tendsto_order.2 ⟨fun _ hd => ?_,fun _ hd =>
    .of_forall fun _ => (valid_J_view_le hf _).trans_lt hd⟩
  obtain ⟨n,hn⟩ := ((ul_frame hf).eventually (lt_mem_nhds hd)).exists
  exact fixed_reaches hf _ hn

/-! ## Binary operations -/

lemma binary (hf : Valid a ρ f) (hg : Valid a ρ g) {I'} {h : R → S.Pad I' α} {L : ℝ≥0}
    (p : ∀ n, Shot S α n → Shot S α n → Shot S α n)
    (hl : ∀ n, LipschitzWith L (Function.uncurry (p n)))
    (he : ∀ n (e : Labels (window α n) ≃+ Labels (window α n)) x y,
      p n (Sky.perm e x) (Sky.perm e y) = Sky.perm e (p n x y))
    (ht : ∀ z, (h z).val.Conv (fun n => p n (frame f n z) (frame g n z))) :
    Reaches through (fun n => a.J fun z => p n (frame f n z) (frame g n z)) (J a h) := by
  refine lower (fun z => (hf.nice z).prodMk (hg.nice z)) L hf.mon.integral
    (fun n γ z => ?_) (fun n => ((reg_frame hf n).prodMk (reg_frame hg n)).post (hl n))
    (fun n z w => ?_) ht
  · unfold frame
    rw [stamp_view hf.mon _ γ z,stamp_view hg.mon _ γ z]
    exact he ..
  · refine ((hl n).dist_le_mul (_,_) (_, _)).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_le_max (view_le ..) (view_le ..)

lemma valid_J_mix (hf : Valid a ρ f) (hg : Valid a ρ g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    J a (fun z => mix t (f z) (g z)) ≤ (1-t)*J a f + t*J a g := by
  refine (binary hf hg (fun _ => mix t) (h:=fun z => mix t (f z) (g z)) (L:=1) ?_
    (fun _ _ _ _ => (Sky.perm_mix ..).symm)
    (fun z => ((f z).approx_window.mix (g z).approx_window ht).toConv)).le_tendsto
    (((ul_frame hf).const_mul _).add ((ul_frame hg).const_mul _))
    (.of_forall fun n => (reg_frame hf n).J_mix (reg_frame hg n) ht)
  exact fun _ => LipschitzWith.of_dist_le_mul fun x y =>
    (dist_mix_mix_le ht ..).trans (by
      rw [Prod.dist_eq,NNReal.coe_one]
      conv_rhs => rw [show (1:ℝ)=(1-t)+t by ring,add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1))

lemma valid_J_clip (hf : Valid a ρ f) {I'} (hi : I' ≤ I) :
    J a (clip hi ∘ f) ≤ J a f := by
  refine (binary hf hf (h:=clip hi ∘ f) (fun _ x _ => Sky.clip I' x)
    (fun _ => (Sky.lipschitz_clip _).comp LipschitzWith.prod_fst)
    (fun _ _ _ _ => (Sky.perm_clip ..).symm)
    (fun z => ((f z).approx_window.clip hi).toConv)).le_tendsto
    (ul_frame hf) (.of_forall fun n => ?_)
  exact (reg_frame hf n).J_contracts (p:=Sky.clip I')
    ⟨Sky.lipschitz_clip I', fun H x => Sky.j_clip H _ x⟩

section
variable {X : Type} [Finite X] [AddCommGroup X]

lemma lip_ten :
    LipschitzWith 2 (fun x : S.Sky X × S.Sky X => x.1.ten x.2) :=
  W.tensor_lip (fun _ _ _ _ => Sky.dist_sq_ten ..)

lemma J_ten {f g : R → S.Sky X} (hf : a.Reg f) (hg : a.Reg g) :
    a.J (fun z => (f z).ten (g z)) = a.J f + a.J g :=
  hf.J_tensor hg Sky.preserves_ten (fun _ _ _ _ => Sky.dist_sq_ten ..)

lemma grade_contracts (e : X × X ≃ X × X) :
    W.Contracts (fun x : S.Sky (X × X) => (x.head e).ten (x.tail e)) := by
  constructor
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [Sky.dist_sq_ten]
    exact Sky.dist_grade ..
  · intros _ _ _ _ _ _ _ _ _ H x
    exact (Sky.j_ten H (fun i => (x i).head e) (fun i => (x i).tail e)).trans_le
      (Sky.j_grade_le H x e)

lemma J_grade {f : R → S.Sky (X × X)} (hf : a.Reg f) (e : X × X ≃ X × X) :
    a.J (fun z => (f z).head e) + a.J (fun z => (f z).tail e) ≤ a.J f := by
  rw [← J_ten (f := fun z => (f z).head e) (g := fun z => (f z).tail e)
    (hf.post (Sky.lipschitz_head e)) (hf.post (Sky.lipschitz_tail e))]
  have h := hf.J_contracts (grade_contracts (S := S) e)
  simpa only [Function.comp_def] using h

lemma sky_compare {f g : R → S.Sky X} (hf : a.Reg f) (hg : a.Reg g) :
    a.J (fun z => (f z).low (g z)) + a.J (fun z => (f z).high (g z)) ≤ a.J f + a.J g :=
  (J_grade ((hf.prodMk hg).post lip_ten) (Flag.diff X).e).trans_eq (J_ten hf hg)

end

lemma valid_J_compare (hf : Valid a ρ f) (hg : Valid a ρ g) :
    J a (fun z => low (f z) (g z)) + J a (fun z => high (f z) (g z)) ≤ J a f + J a g := by
  have hl := binary hf hg (h:=fun z => low (f z) (g z)) (fun _ => Sky.low)
    (fun _ => (Sky.lipschitz_head (Flag.diff _).e).comp lip_ten)
    (fun _ e x y => (x.compare_perm y e).1)
    (fun z => ((f z).approx_window.low (g z).approx_window).toConv)
  have hh := binary hf hg (h:=fun z => high (f z) (g z)) (fun _ => Sky.high)
    (fun _ => (Sky.lipschitz_tail (Flag.diff _).e).comp lip_ten)
    (fun _ e x y => (x.compare_perm y e).2)
    (fun z => ((f z).approx_window.high (g z).approx_window).toConv)
  exact (hl.add hh).le_tendsto ((ul_frame hf).add (ul_frame hg))
    (.of_forall fun n => sky_compare (reg_frame hf n) (reg_frame hg n))

/-! ## Hole solver -/

section
variable {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
  {ι : Type} [Fintype ι] [Nonempty ι] (H : Config T ι)

omit [DecidableEq α] in
lemma shot_solve (x : ι → S.Pad I α) (p : T) :
    (W.solve H x p).val.Conv
      (fun n => W.solve H (fun i => view (window α n) (x i)) p) := by
  refine ⟨tendsto_window _, ?_⟩
  rw [preserves_val.map_solve]
  have hl : LipschitzWith 1 (fun y : ι → S.Ambient I α => W.solve H y p) :=
    LipschitzWith.of_dist_le_mul fun _ _ => W.solve_close H
      (fun i => by simpa using dist_le_pi_dist _ _ i) p
  simp_rw [(Ambient.preserves_insertBand I).map_solve]
  exact (hl.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun i =>
    (x i).approx_window.tends)

end

lemma J_solve {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
    {ι : Type} [Finite ι] [Nonempty ι] (H : Config T ι)
    {F : ι → R → S.Pad I α} (h : ∀ i, Valid a ρ (F i)) {d} (hd : ∀ i, J a (F i) ≤ d)
    (p : T) :
    J a (fun z => W.solve H (fun i => F i z) p) ≤ d := by
  let := Fintype.ofFinite ι
  let G n z := W.solve H (fun i => frame (F i) n z) p
  refine (lower (F:=G) (fun z => niceAt_pi.mpr fun i => (h i).nice z)
    1 (h (Classical.arbitrary _)).mon.integral ?_
    (fun n => Arena.Reg.solve (fun i => reg_frame (h i) n) H p) ?_
    (fun z => shot_solve H _ _)).le_tendsto tendsto_const_nhds (.of_forall fun n => ?_)
  · intro n γ z
    unfold G
    rw [(Sky.preserves_perm _).map_solve]
    exact congrArg (fun y => W.solve H y p) (funext fun i =>
      stamp_view (h i).mon _ γ z)
  · intro n z w
    rw [one_mul]
    exact W.solve_close H (fun i => (view_le ..).trans (dist_le_pi_dist _ _ i)) p
  · exact Arena.Reg.J_solve_le (fun i => reg_frame (h i) n) H p
      (fun i => (valid_J_view_le (h i) _).trans (hd i))

end Trial
end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
