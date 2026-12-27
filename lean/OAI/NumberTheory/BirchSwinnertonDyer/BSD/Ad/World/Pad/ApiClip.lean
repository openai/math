module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ClipExists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Clip

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Pad clipping
-/

open _root_.Matrix Matrix CAT _root_.Filter Filter Topology EquivLike Labels RS

namespace World.Pad

variable {S : World} {I J : Span}

section

variable {α β : Type} [Finite α] [Finite β] {x : S.Pad I α}
  {b : ℕ → α → Band} {X : ∀ n, S.Sky (Labels (b n))}

lemma Approx.clip (le : J ≤ I) (hx : x.Approx X) :
    (x.clip le).Approx (fun n => (X n).clip J) := by
  obtain ⟨y,h⟩ := clip_ready le x
  rw [Pad.ext ((x.clip_conv le).unique (h x.approx_window).toConv)]
  exact h hx

lemma Rated.clip (le : J ≤ I) (hx : x.Rated X) :
    (x.clip le).Rated (fun n => (X n).clip J) := by
  obtain ⟨K,hK⟩ := hx.rate
  obtain ⟨K',e⟩ := Sky.clip_rate α K
  refine ⟨hx.toApprox.clip le,K',?_⟩
  filter_upwards [hx.bounded,hK] with n hb hr
  exact ⟨(e le hb).1 hr.1, (e le hb).2 hr.2⟩

lemma Local.clip (le : J ≤ I) (hx : x.Local) : (x.clip le).Local :=
  (hx.rated_window.clip le).loc

@[simp] lemma clip_self (x : S.Pad I α) : x.clip le_rfl = x :=
  (x.approx_window.clip le_rfl).unique <| x.approx_window.congr
    (Eventually.of_forall fun _ => (Sky.clip_eq_self (x.caps_view _)).symm)

lemma clip_rate (α : Type) [Finite α] (K : ℝ) :
    ∃ K', ∀ {I J} (le : J ≤ I) {S : World} {x : S.Pad I α} {t},
      (x.Cool K t → (x.clip le).Cool K' t) ∧
      (x.Warm K t → (x.clip le).Warm K' t) := by
  obtain ⟨K',e⟩ := Sky.clip_rate α K
  refine ⟨K', ?_⟩
  intro I J le S x t
  exact ⟨fun hc => (x.approx_window.clip le).cool
    (Eventually.of_forall fun _ => (e le (x.caps_view _)).1 (hc _)),
    fun hw => (x.approx_window.clip le).warm
      (Eventually.of_forall fun _ => (e le (x.caps_view _)).2 (hw _))⟩

lemma dist_clip (le : J ≤ I) (x y : S.Pad I α) :
    dist (x.clip le) (y.clip le) ≤ dist x y :=
  le_of_tendsto_of_tendsto' ((x.clip_conv le).dist_lim (y.clip_conv le))
    (x.approx_window.dist_lim y.approx_window.toConv)
    (fun _ => (Sky.lipschitz_clip _).dist_le_mul .. |>.trans_eq (by simp))

lemma lipschitz_clip (le : J ≤ I) : LipschitzWith 1 (clip (S:=S) (α:=α) le) :=
  lipschitzWith_iff_dist_le_mul.mpr (fun x y => by simpa using dist_clip le x y)

lemma continuous_clip (le : J ≤ I) : Continuous (clip (S:=S) (α:=α) le) :=
  (lipschitz_clip le).continuous

lemma perm_clip (le : J ≤ I) (e : α ≃ β) (x : S.Pad I α) :
    (x.clip le).perm e = (x.perm e).clip le :=
  ((x.approx_window.clip le).perm e (window β)).unique <|
    ((x.approx_window.perm e (window β)).clip le).congr
      (Eventually.of_forall fun _ => (Sky.perm_clip ..).symm)

lemma clip_ten (le : J ≤ I) (x : S.Pad I α) (y : S.Pad I β) :
    (x.ten y).clip le = (x.clip le).ten (y.clip le) := by
  let b := window (α ⊕ β)
  refine ((x.approx_window.ten b y.approx_window).clip le).unique <|
    ((x.approx_window.clip le).ten b (y.approx_window.clip le)).congr ?_
  refine Eventually.of_forall fun n => ?_
  erw [Sky.pairBand,Sky.pairBand,← Sky.clip_ten]
  exact Sky.perm_clip ..

lemma j_clip {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
    [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι]
    (H : Config R ι) (le : J ≤ I) (x : ι → S.Pad I α) :
    W.j H (fun i => (x i).clip le) ≤ W.j H x :=
  le_of_tendsto_of_tendsto' (Approx.j_lim H (fun i => (x i).approx_window.clip le))
    (Approx.j_lim H (fun i => (x i).approx_window)) (fun _ => Sky.j_clip ..)

end

variable {α : Type} [Fintype α] [DecidableEq α]

private lemma act_clip_unit (le : J ≤ I) {g : Matrix α α ℝ} (hg : |g.det| = 1) :
    ∀ x : S.Pad I α, (x.clip le).act g = (x.act g).clip le := by
  refine GridWord.extend
    (fun g => ∀ x : S.Pad I α, (x.clip le).act g = (x.act g).clip le)
    ?_ ?_ ?_ hg
  · intro g hg w hw _ ih x
    have d := det_ne_of_abs_one hg
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_act hw d tendsto_const_nhds)
      (((continuous_clip le).tendsto _).comp (tendsto_act hw d tendsto_const_nhds))
      (Eventually.of_forall fun n => ih n x)
  · intro g h dg dh eg eh x
    rw [act_mul (det_ne_of_abs_one dg) (det_ne_of_abs_one dh),
      act_mul (det_ne_of_abs_one dg) (det_ne_of_abs_one dh), eh, eg]
  · intro g r iso x
    have t := tendsto_stagger r
    have hx := x.approx_view t
    exact ((hx.clip le).act iso.stagger t).unique <|
      ((hx.act iso.stagger t).clip le).congr (Eventually.of_forall fun _ =>
        (Sky.perm_clip ..).symm)

lemma act_clip (le : J ≤ I) (g : Matrix α α ℝ) (x : S.Pad I α) :
    (x.clip le).act g = (x.act g).clip le := by
  by_cases hg : g.det = 0
  · simp [act_singular hg]
  have e := act_clip_unit le (balanced_det hg) (x.ten x)
  have dg : g⁻¹.det ≠ 0 := by simp [hg]
  rw [clip_ten, act_blockSum hg dg, act_blockSum hg dg, clip_ten, ten_eq_ten] at e
  exact e.1

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
