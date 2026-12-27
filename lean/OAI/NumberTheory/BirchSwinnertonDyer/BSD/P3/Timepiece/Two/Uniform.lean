module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Panel.InFocus

/-!
# Uniformity by compactness

Sharp tape rule for suitably related scalars. This is the
passage from localized sequences to a uniform thin-interval
conclusion for all protected maps on a fixed pair of boxes.
Bad behavior in arbitrarily small bins of the lifted dials would
give a pair of foci; see `good_focus`. Since representatives are
relatively compact, we only need finite additivity to globalize.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped Topology NNReal Cut

open Log Current Patch Patch.Space

open Set

private lemma of_open_cover {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (T : Set X → Prop) (empty : T ∅)
    (join : ∀ A B, IsOpen A → IsOpen B → T A → T B → T (A ∪ B))
    (near : ∀ a ∈ K, ∃ A, IsOpen A ∧ a ∈ A ∧ T A) :
    ∃ A, IsOpen A ∧ K ⊆ A ∧ T A := by
  apply hk.induction_on (p := fun S => ∃ A, IsOpen A ∧ S ⊆ A ∧ T A)
  · exact ⟨∅,isOpen_empty,Subset.rfl, empty⟩
  · rintro S S' h ⟨A,a,s,t⟩
    exact ⟨A,a,h.trans s,t⟩
  · rintro S S' ⟨A,a,s,t⟩ ⟨B,b,s',t'⟩
    exact ⟨A ∪ B,a.union b, union_subset_union s s',join A B a b t t'⟩
  · intro x hx
    obtain ⟨A,a,ha,t⟩ := near x hx
    exact ⟨A, mem_nhdsWithin_of_mem_nhds (a.mem_nhds ha), A,a,Subset.rfl,t⟩

variable {p : Nat.Primes}

def xband (p : Nat.Primes) (U : Set ℝ) : Set (Pair p) :=
  Prod.fst ⁻¹' Phase.time ⁻¹' U

lemma xband_meas {U} (h : MeasurableSet U) : MeasurableSet (xband p U) :=
  (h.preimage Phase.measurable_time).preimage measurable_fst

private lemma dial_box (p) (U : Set ℝ) :
    ∃ K : Set Dial, IsCompact K ∧ xband p U ⊆ reps ⁻¹' K ∧
      ∀ a ∈ K, a.1.t ∈ closure U := by
  let H : Set TimeAxis :=
    (fun z => ⟨z.1,z.2⟩) '' ((Icc 0 (Phase.period p)).prod (univ : Set GQ))
  have hh : IsCompact H := (isCompact_Icc.prod isCompact_univ).image
    (TimeType.continuous_mk continuous_fst continuous_snd)
  have inc (q : Phase p) : q.rep ∈ H :=
    ⟨(q.rep.t,q.rep.g), ⟨by simpa using Ico_subset_Icc_self q.time_mem, trivial⟩, rfl⟩
  refine ⟨_, (hh.prod hh).inter_right
    (isClosed_closure.preimage (TimeType.continuous_t.comp continuous_fst)),
    ?_,fun _ ha => ha.2⟩
  intro z hz
  refine ⟨⟨inc z.1, inc z.2⟩, show z.1.rep.t ∈ closure U from ?_⟩
  rw [Phase.rep_t]
  exact subset_closure hz

private lemma focus_basis {a : Dial} {A : ℕ → Set Dial}
    (h : (𝓝 a).HasAntitoneBasis A)
    {u : ℕ → Set (Pair p)} (mu : ∀ i, MeasurableSet (u i))
    (hu : ∀ i, u i ⊆ reps ⁻¹' A i)
    {f : ℕ → ℕ} (hf : StrictMono f) :
    Focus (u ∘ f) a := by
  refine ⟨fun _ => mu _, fun hw => ?_⟩
  obtain ⟨i,hi⟩ := h.mem_iff.mp hw
  filter_upwards [hf.tendsto_atTop.eventually (eventually_ge_atTop i)]
  exact fun j hj z hz => hi (h.antitone hj (hu _ hz))

namespace Panel

variable {σ : Bench p} {P P' : Panel σ} {m m' : ℝ≥0} {g : P.Box m →+ P'.Box m'} {x y : AInf p}

private lemma Good.left {u u' v} (h : P.Good P' g u v x y) (h' : P.Good P' g u' v x y)
    (mu : MeasurableSet u) (mu' : MeasurableSet u') (d : Disjoint u u') :
    P.Good P' g (u ∪ u') v x y := by
  intro z
  simpa only [block_apply, Events.union_of_disjoint _ mu mu' d, Map.add_apply,
    map_add] using congrArg₂ (· + ·) (h z) (h' z)

private lemma Good.right {u v v'} (h : P.Good P' g u v x y) (h' : P.Good P' g u v' x y)
    (mu : MeasurableSet v) (mu' : MeasurableSet v') (d : Disjoint v v') :
    P.Good P' g u (v ∪ v') x y := by
  intro z
  simpa only [block_apply, Events.union_of_disjoint _ mu mu' d, Map.add_apply,
    map_add] using congrArg₂ (· + ·) (h z) (h' z)

private lemma partition {u : Set (Pair p)} (mu : MeasurableSet u)
    {A B} (hu : u ⊆ reps ⁻¹' (A ∪ B)) (ha : IsOpen A) :
    ∃ v w : Set (Pair p), u = v ∪ w ∧ MeasurableSet v ∧ MeasurableSet w ∧ Disjoint v w ∧
      v ⊆ reps ⁻¹' A ∧ w ⊆ reps ⁻¹' B := by
  have m := ha.measurableSet.preimage (measurable_reps (p := p))
  refine ⟨_, _, (inter_union_sdiff ..).symm, mu.inter m, mu.diff m, ?_,
    inter_subset_right, fun z hz => (hu hz.1).resolve_left hz.2⟩
  exact disjoint_left.mpr fun _ a b => b.2 a.2

variable (P P') (m m') (x y) (J : Slope)

/-- Uniformly below some length threshold, on the given pair of bins. -/
private def Zone (P P' : Panel σ) (m m' : ℝ≥0) (x y : AInf p) (J : Slope)
    (A B : Set Dial) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ K : Slope, K ≤ J → K.length ≤ ε →
    ∀ g : P.Box m →+ P'.Box m', P.Protected P' K g →
      ∀ u v, MeasurableSet u → MeasurableSet v →
        u ⊆ reps ⁻¹' A → v ⊆ reps ⁻¹' B → P.Good P' g u v x y

private lemma zone_left (B) : Zone P P' m m' x y J ∅ B := by
  refine ⟨1,one_pos,fun _ _ _ g _ u v _ _ h _ => P.good_zero P' g ?_⟩
  simp [block_apply, subset_empty_iff.mp h]

private lemma zone_right (A) : Zone P P' m m' x y J A ∅ := by
  refine ⟨1,one_pos,fun _ _ _ g _ u v _ _ _ h => P.good_zero P' g ?_⟩
  simp [block_apply, subset_empty_iff.mp h]

variable {P P' m m' x y J} {A B A' B' : Set Dial}

private lemma Zone.smaller (h : Zone P P' m m' x y J A B)
    (ha : A' ⊆ A) (hb : B' ⊆ B) :
    Zone P P' m m' x y J A' B' := by
  obtain ⟨ε,hε,h⟩ := h
  exact ⟨ε,hε,fun K s k g q u v r t a b => h K s k g q u v r t
    (a.trans (preimage_mono ha)) (b.trans (preimage_mono hb))⟩

private lemma Zone.left (h : Zone P P' m m' x y J A B) (h' : Zone P P' m m' x y J A' B)
    (ha : IsOpen A) : Zone P P' m m' x y J (A ∪ A') B := by
  obtain ⟨ε,e,h⟩ := h
  obtain ⟨ε',e',h'⟩ := h'
  refine ⟨_, lt_min e e', fun K s k g q u v r t a b => ?_⟩
  obtain ⟨l,i,rfl,ml,mi,d,l',i'⟩ := partition r a ha
  exact (h K s (le_min_iff.mp k).1 g q l v ml t l' b).left
    (h' K s (le_min_iff.mp k).2 g q i v mi t i' b) ml mi d

private lemma Zone.right (h : Zone P P' m m' x y J A B) (h' : Zone P P' m m' x y J A B')
    (hb : IsOpen B) : Zone P P' m m' x y J A (B ∪ B') := by
  obtain ⟨ε,e,h⟩ := h
  obtain ⟨ε',e',h'⟩ := h'
  refine ⟨_, lt_min e e', fun K s k g q u v r t a b => ?_⟩
  obtain ⟨l,i,rfl,ml,mi,d,l',i'⟩ := partition t b hb
  exact (h K s (le_min_iff.mp k).1 g q u l r ml a l').right
    (h' K s (le_min_iff.mp k).2 g q u i r mi a i') ml mi d

private lemma zone_cover {S T : Set Dial} (hs : IsCompact S) (ht : IsCompact T)
    (h : ∀ a ∈ S, ∀ b ∈ T, ∃ A B, IsOpen A ∧ IsOpen B ∧ a ∈ A ∧ b ∈ B ∧ Zone P P' m m' x y J A B) :
    Zone P P' m m' x y J S T := by
  refine Exists.elim (of_open_cover hs (fun A => Zone P P' m m' x y J A T) (zone_left ..)
    (fun _ _ h _ z z' => z.left z' h) ?_) (fun _ r => r.2.2.smaller r.2.1 Subset.rfl)
  intro a ha
  refine Exists.elim (of_open_cover ht
    (fun B => ∃ A, IsOpen A ∧ a ∈ A ∧ Zone P P' m m' x y J A B)
    ⟨univ,isOpen_univ,trivial,zone_right ..⟩ ?_ ?_)
    (fun _ ⟨_,t,A,u,v,z⟩ => ⟨A,u,v,z.smaller Subset.rfl t⟩)
  · rintro _ _ hb - ⟨A,u,v,z⟩ ⟨A',u',v',z'⟩
    exact ⟨A ∩ A',u.inter u',⟨v,v'⟩,(z.smaller inter_subset_left Subset.rfl).right
      (z'.smaller inter_subset_right Subset.rfl) hb⟩
  · intro b bh
    obtain ⟨A,B,u,v,r,t,z⟩ := h a ha b bh
    exact ⟨B,v,t,A,u,r,z⟩

variable (P P') (sq : P.Squeeze P') (sb : P.SharpBlocks P') (m m') (hi : J.hi ≤ 1)
include sq sb hi

private lemma zone_local (a b)
    (cond : ∀ θ ∈ J, ∀ k : ℤ, θ * qx a / qx b = (p : ℝ)^k → y = (AInf.phi ^ k) x) :
    ∃ A B, IsOpen A ∧ IsOpen B ∧ a ∈ A ∧ b ∈ B ∧ Zone P P' m m' x y J A B := by
  by_contra! h
  obtain ⟨A,ma,ba⟩ := (nhds_basis_opens a).exists_antitone_subbasis
  obtain ⟨B,mb,bb⟩ := (nhds_basis_opens b).exists_antitone_subbasis
  obtain ⟨ε,-,he,le⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  unfold Zone at h
  push Not at h
  choose K k e g hg u v mu mv hu hv bad using
    (fun i => h _ _ (ma i).2 (mb i).2 (ma i).1 (mb i).1 _ (he i))
  obtain ⟨θ,hθ,f,hf,ll⟩ := (isCompact_Icc (a := J.lo) (b := J.hi)).tendsto_subseq
    (x := fun i => (K i).lo) (fun i => (K i).mem_of_le (k i) (K i).lo_mem)
  have len := squeeze_zero (fun i => (K i).length_nonneg) e le
  have lh : Tendsto (fun i => (K (f i)).hi) atTop (𝓝 θ) := by
    simpa [Function.comp_def, Slope.length] using (len.comp hf.tendsto_atTop).add ll
  obtain ⟨i,gi⟩ := (P.good_focus P' sq sb (focus_basis ba mu hu hf) (focus_basis bb mv hv hf)
    (K ∘ f) (J.pos_of_mem hθ) (α := ⟨J.lo,J.pos.le⟩) J.pos
    (fun _ => (k _).1) (fun _ => (k _).2.trans hi) ll lh
    (g ∘ f) (fun _ => hg _) x y (cond θ hθ)).exists
  exact bad _ gi

/-- Uniform thinness for the sharp rule on a pair of time bands. -/
lemma good_thin {U V : Set ℝ} (mu : MeasurableSet U) (mv : MeasurableSet V)
    (cond : ∀ θ ∈ J, ∀ a ∈ closure U, ∀ b ∈ closure V, ∀ k : ℤ,
      k * Phase.period p - b = -a + Real.log θ → y = (AInf.phi ^ k) x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Slope, K ≤ J → K.length ≤ ε →
      ∀ g : P.Box m →+ P'.Box m', P.Protected P' K g →
        P.Good P' g (xband p U) (xband p V) x y := by
  obtain ⟨S,hs,s,r⟩ := dial_box p U
  obtain ⟨T,ht,t,l⟩ := dial_box p V
  suffices Zone P P' m m' x y J S T by
    obtain ⟨ε,e,h⟩ := this
    exact ⟨ε,e,fun K k d g q => h K k d g q _ _ (xband_meas mu) (xband_meas mv) s t⟩
  apply zone_cover hs ht
  intro a ha b hb
  apply zone_local P P' m m' sq sb hi
  intro θ hθ k e
  apply cond θ hθ _ (r a ha) _ (l b hb)
  have := congrArg Real.log e
  rw [Real.log_div (mul_pos (J.pos_of_mem hθ) (qx_pos _)).ne' (qx_pos _).ne',
    Real.log_mul (J.pos_of_mem hθ).ne' (qx_pos _).ne', Real.log_zpow, qx, qx,
    Real.log_exp, Real.log_exp] at this
  rw [Phase.period, ← this]
  ring

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
