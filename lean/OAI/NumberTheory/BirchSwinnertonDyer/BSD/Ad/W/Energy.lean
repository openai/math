module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.EnergyBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Disk

/-!
# Energy, naturality and fixed points
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

namespace W
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]

section nice
variable {R : Type} [TopologicalSpace R] [Surface R]
variable {A B C : Type*} [MetricSpace A] [MetricSpace B] [MetricSpace C]
  {f : R → A} {g : R → B} {r : R} {L : ℝ≥0}

private lemma nice_const (a : A) (r : R) : NiceAt (fun _ => a) r := fun _ _ =>
  ⟨_, _, univ_mem, (LipschitzWith.const a).lipschitzOnWith⟩

private lemma nice_map (hf : NiceAt f r) {p : A → B} (hp : LipschitzWith L p) :
    NiceAt (p ∘ f) r := by
  intro c h
  obtain ⟨_,_,hs,h⟩ := hf c h
  exact ⟨_,_,hs,hp.comp_lipschitzOnWith h⟩

private lemma nice_map₂ (hf : NiceAt f r) (hg : NiceAt g r) (p : A → B → C)
    (hp : LipschitzWith L (Function.uncurry p)) :
    NiceAt (fun x => p (f x) (g x)) r := by
  refine nice_map (f := fun x => (f x, g x)) ?_ hp
  intro c h
  obtain ⟨_,_,hs,h₁⟩ := hf c h
  obtain ⟨_,_,ht,h₂⟩ := hg c h
  exact ⟨_,_,inter_mem hs ht,
    (h₁.mono inter_subset_left).prodMk (h₂.mono inter_subset_right)⟩

end nice

lemma solve_nice (H : Config S ι) (x : ι → X) (z : S) :
    NiceAt (solve H x) z :=
  nice_map (f := id) (fun c h =>
    GoodMetric.of_chart c _ (c.map_target h)) (solve_lip H x).choose_spec

@[simp] lemma energy_const (o : X) : energy (fun _ : S => o) = 0 := by
  have h := sample_tendsto (S:=S) (nice_const o)
  symm
  simpa [Function.comp_def] using h

section
variable {f : S → X}

lemma energy_nonneg (hf : ∀ z, NiceAt f z) : 0 ≤ energy f :=
  Certifies.zero.le hf

lemma Contracts.energy_le {p : X → Y} (h : Contracts p) (hf : ∀ z, NiceAt f z) :
    energy (p ∘ f) ≤ energy f :=
  le_of_tendsto_of_tendsto' (sample_tendsto fun z => nice_map (hf z) h.lip)
    (sample_tendsto hf) fun _ => h.cost _ _

lemma Preserves.contracts {p : X → Y} (hp : Preserves p) (hd : Isometry p) :
    Contracts p :=
  ⟨hd.lipschitzWith, fun _ _ => (hp.j_eq hd _ _).le⟩

lemma Preserves.energy_eq {p : X → Y} (hp : Preserves p) (hd : Isometry p)
    (hf : ∀ z, NiceAt f z) :
    energy (p ∘ f) = energy f :=
  tendsto_nhds_unique_of_eventuallyEq
    (sample_tendsto fun z => nice_map (hf z) hd.lipschitzWith) (sample_tendsto hf)
    (Eventually.of_forall fun _ => hp.j_eq hd _ _)

omit [CAT0 X] [CompleteSpace X] [WSpace X] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
  [CAT0 Z] [CompleteSpace Z] [WSpace Z] in
lemma tensor_lip {p : X → Y → Z}
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2) :
    LipschitzWith 2 (Function.uncurry p) := by
  refine LipschitzWith.of_dist_le_mul ?_
  rintro ⟨x,y⟩ ⟨x',y'⟩
  simp only [Prod.dist_eq, Function.uncurry_apply_pair, NNReal.coe_ofNat]
  rw [← sq_le_sq₀ dist_nonneg (by positivity), hd]
  rcases le_total (dist x x') (dist y y') with h|h
  · rw [max_eq_right h]; nlinarith [dist_nonneg (x:=x) (y:=x')]
  · rw [max_eq_left h]; nlinarith [dist_nonneg (x:=y) (y:=y')]

lemma Preserves₂.energy_eq {p : X → Y → Z} (hp : Preserves₂ p)
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2)
    {g : S → Y} (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z) :
    energy (fun z => p (f z) (g z)) = energy f + energy g :=
  tendsto_nhds_unique_of_eventuallyEq
    (sample_tendsto fun z => nice_map₂ (hf z) (hg z) _ (tensor_lip hd))
    ((sample_tendsto hf).add (sample_tendsto hg))
    (Eventually.of_forall fun _ => hp.j_eq hd _ _ _)

end

section
variable {f g : S → X}

lemma energy_mix {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z) :
    energy (fun z => mix t (f z) (g z)) ≤ (1-t) * energy f + t * energy g := by
  have h : LipschitzWith 1 (Function.uncurry (mix t : X → X → X)) := by
    refine LipschitzWith.of_dist_le_mul ?_
    rintro ⟨x,y⟩ ⟨x',y'⟩
    exact (dist_mix_mix_le ht ..).trans (by
      rw [Prod.dist_eq, NNReal.coe_one]
      nlinarith [ht.1, ht.2, le_max_left (dist x x') (dist y y'),
        le_max_right (dist x x') (dist y y')])
  exact le_of_tendsto_of_tendsto'
    (sample_tendsto fun z => nice_map₂ (hf z) (hg z) _ h)
    (((sample_tendsto hf).const_mul _).add ((sample_tendsto hg).const_mul _))
    (fun _ => j_mix _ ht _ _)

lemma energy_le_dir [MeasurableSpace S] [BorelSpace S] (hf : ∀ z, NiceAt f z) :
    energy f ≤ 2 * ((dir X).mass f).real univ :=
  (energy_le_radial hf (f (Classical.arbitrary S))).trans <|
    sub_le_self _ measureReal_nonneg

end

section
variable {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
  {κ : Type} [Finite κ] [Nonempty κ]
variable {R : Type} [TopologicalSpace R] [Surface R]

lemma niceAt_solve (G : Config T κ) {f : κ → R → X} {r}
    (h : ∀ i, NiceAt (f i) r) (z : T) :
    NiceAt (fun x => solve G (fun i => f i x) z) r := by
  intro c hc
  choose L U hU hL using fun i => h i c hc
  obtain ⟨K, hK⟩ := (finite_range L).bddAbove
  refine ⟨K, _, iInter_mem.mpr hU, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  apply solve_close
  intro i
  exact ((hL i).dist_le_mul _ (mem_iInter.mp hx i) _ (mem_iInter.mp hy i)).trans
    (mul_le_mul_of_nonneg_right (hK (mem_range_self i)) dist_nonneg)

lemma energy_solve_le (G : Config T κ) {f : κ → S → X}
    (hf : ∀ i r, NiceAt (f i) r)
    {d : ℝ} (h : ∀ i, energy (f i) ≤ d) (z : T) :
    energy (fun r => solve G (fun i => f i r) z) ≤ d := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  have h' : ∀ᶠ n in atTop, ∀ i,
      j (sample S n).H (f i ∘ (sample S n).center) ≤ b :=
    eventually_all.mpr fun i =>
      (sample_tendsto (hf i)).eventually (ge_mem_nhds ((h i).trans_lt hb))
  exact le_of_tendsto (sample_tendsto fun r => niceAt_solve G (fun i => hf i r) z)
    (h'.mono fun n hn => j_solve_le _ G _ hn z)

end

/-! ## Fixed points and reciprocal contractions -/

namespace Contracts

lemma solve_energy_min (H : Config S ι) (x : ι → X) {f : S → X}
    (hf : ∀ z, NiceAt f z)
    (he : ∀ i, ∀ z ∈ (H.hole i).disk, f z = x i) :
    energy (solve H x) ≤ energy f := by
  apply energy_min (solve_nice H x) hf (on_solve H x)
  intro z hz
  simp [Config.mem_free] at hz
  obtain ⟨i,hz⟩ := hz
  exact (solve_disk H x i hz).trans (he i z hz).symm

variable {p : X → Y} {q : Y → X}

lemma map_solve (hp : Contracts p) (hq : Contracts q)
    (H : Config S ι) {x} (he : ∀ i, q (p (x i)) = x i) :
    p ∘ solve H x = solve H (p ∘ x) := by
  apply eq_solve_of_energy_le (fun z => nice_map (solve_nice H x z) hp.lip)
  · exact fun i _ hz => congrArg p (solve_disk H x i hz)
  · apply (hp.energy_le (solve_nice H x)).trans
    refine le_trans ?_ (hq.energy_le (solve_nice H _))
    exact solve_energy_min H x (fun z => nice_map (solve_nice H _ z) hq.lip)
      (fun i _ hz => (congrArg q (solve_disk H (p ∘ x) i hz)).trans (he i))

lemma map_center (hp : Contracts p) (hq : Contracts q)
    {b : ℂ → X} (hb : ContinuousOn b edge)
    (he : ∀ z ∈ edge, q (p (b z)) = b z) :
    p (center b) = center (p ∘ b) := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (hp.lip.continuous.continuousAt.tendsto.comp (stencil_center hb))
    (stencil_center (hp.lip.continuous.comp_continuousOn hb))
  exact Eventually.of_forall fun n =>
    congrFun (hp.map_solve hq (stencil n).H (x := b ∘ (stencil n).pick)
      (fun i => he _ ((stencil n).picks i))) ((stencil n).map 0)

lemma dist_le (hp : Contracts p) (x y) : dist (p x) (p y) ≤ dist x y := by
  simpa using hp.lip.dist_le_mul x y

lemma dist_eq (hp : Contracts p) (hq : Contracts q) {x y}
    (hx : q (p x) = x) (hy : q (p y) = y) :
    dist (p x) (p y) = dist x y :=
  (hp.dist_le x y).antisymm (by simpa [hx,hy] using hq.dist_le (p x) (p y))

lemma map_mix (hp : Contracts p) (hq : Contracts q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {x y} (hx : q (p x) = x) (hy : q (p y) = y) :
    p (mix t x y) = mix t (p x) (p y) := by
  apply IsMix.eq_mix _ ht
  unfold IsMix
  rw [hp.dist_eq hq hx hy]
  exact ⟨(hp.dist_le ..).trans (isMix_mix ht ..).1,
    (hp.dist_le ..).trans (isMix_mix ht ..).2⟩

lemma fixed_stable {p : X → X} (hp : Contracts p) :
    Stable {x | p x = x} := by
  refine ⟨isClosed_eq hp.lip.continuous continuous_id, ⟨?_⟩, ?_⟩
  · intro t ht x y hx hy
    exact (hp.map_mix .id ht hx hy).trans (congrArg₂ (mix t) hx hy)
  · exact fun hb h => (hp.map_center .id hb (fun _ hz => h hz)).trans
      (center_congr hb (fun _ hz => (h hz : p _ = _).symm)).symm

end Contracts

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
