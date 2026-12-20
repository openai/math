module

public import OAI.NumberTheory.BSD.C04.RLim.FLim
public import OAI.NumberTheory.BSD.C04.RLim.Interval
public import OAI.NumberTheory.BSD.C05.Flags.Scut
import OAI.NumberTheory.BSD.C05.Flags.Dual

/-!
# Flag limits by cuts

Criteria, permanence properties, and existence for uniformly bounded flags.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RLim

variable {ι : Type*} {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
variable {r : RLim U k L K}
variable {x y : ∀ i, F (L i)} {a b : F K}

namespace FLim

lemma le (hx : r.FLim x a) (hy : r.FLim y b) (h : ∀ᶠ i in (U : Filter ι), x i ≤ y i) :
    a ≤ b :=
  le_iff_cut.mpr fun _ => le_cut_of_forall_lt fun s hs =>
    (cut_le_scut a hs).trans ((hx.scut_le s).trans
      ((r.lim_mono (h.mono fun _ hi => cut_mono hi s)).trans (hy.le_cut s)))

lemma unique (hx : r.FLim x a) (hy : r.FLim x b) : a = b :=
  le_antisymm (hx.le hy (.of_forall fun _ => le_rfl)) (hy.le hx (.of_forall fun _ => le_rfl))

lemma congr (hx : r.FLim x a) (h : ∀ᶠ i in (U : Filter ι), x i = y i) : r.FLim y a where
  scut_le t := (hx.scut_le t).trans_eq (r.lim_congr (h.mono fun _ hi => by rw [hi]))
  le_cut t := le_trans (r.lim_congr (h.mono fun _ hi => by rw [hi])).le (hx.le_cut t)

lemma flim_eq (hx : r.FLim x a) : r.flim x = a := by
  have h : ∃ a, r.FLim x a := ⟨a, hx⟩
  rw [flim, dite_eq_left h]
  exact h.choose_spec.unique hx

lemma lim_cut (hx : r.FLim x a) {t} (ht : ContinuousAt (cut a) t) :
    r.lim (fun i => cut (x i) t) = cut a t :=
  le_antisymm (hx.le_cut t) ((scut_eq_cut_iff.mpr ht).ge.trans (hx.scut_le t))

lemma sandwich (hx : r.FLim x a) {t : ℝ} {s : ι → ℝ} (hs : Tendsto s U (𝓝 t)) :
    scut a t ≤ r.lim (fun i => scut (x i) (s i)) ∧
    r.lim (fun i => cut (x i) (s i)) ≤ cut a t := by
  rw [scut_eq_iSup]
  exact ⟨iSup₂_le fun d hd => (hx.scut_le d).trans
    (r.lim_mono ((hs.eventually (gt_mem_nhds hd)).mono fun _ hi => cut_le_scut _ hi)),
    le_cut_of_forall_lt (x := a) fun d hd => le_trans
      (r.lim_mono ((hs.eventually (lt_mem_nhds hd)).mono fun _ hi => antitone_cut _ hi.le))
      (hx.le_cut d)⟩

lemma scut_le_scut (hx : r.FLim x a) (t) :
    scut a t ≤ r.lim (fun i => scut (x i) t) :=
  (hx.sandwich tendsto_const_nhds).1

lemma of_dense {s : Set ℝ} (hs : Dense s)
    (hlo : ∀ t ∈ s, scut a t ≤ r.lim (fun i => cut (x i) t))
    (hhi : ∀ t ∈ s, r.lim (fun i => scut (x i) t) ≤ cut a t) :
    r.FLim x a where
  scut_le t := by
    refine iSup₂_le fun d hd => ?_
    obtain ⟨s, h, h₁, h₂⟩ := hs.exists_between hd
    exact (cut_le_scut a h₂).trans ((hlo _ h).trans (r.monotone fun _ => antitone_cut _ h₁.le))
  le_cut t := by
    refine le_cut_of_forall_lt (x := a) fun d hd => ?_
    obtain ⟨s, h, h₁, h₂⟩ := hs.exists_between hd
    exact le_trans (r.monotone fun _ => cut_le_scut _ h₂)
      ((hhi _ h).trans (antitone_cut _ h₁.le))

lemma of_dense_eq {s : Set ℝ} (hs : Dense s)
    (h : ∀ t ∈ s, r.lim (fun i => cut (x i) t) = cut a t) : r.FLim x a :=
  of_dense hs (fun _ ht => (scut_le_cut ..).trans_eq (h _ ht).symm)
    (fun _ ht => (r.monotone fun _ => scut_le_cut ..).trans_eq (h _ ht))

lemma of_antiLimit {c : ℝ → K} (hc : ∀ t, cut a t = ⨅ s < t, c s)
    (h : ∀ t, r.lim (fun i => cut (x i) t) = c t) : r.FLim x a where
  scut_le t := by
    refine iSup₂_le fun d hd => ?_
    rw [hc, h]
    exact iInf₂_le_of_le t hd le_rfl
  le_cut t := by
    rw [hc]
    exact le_iInf₂ fun d hd => (r.monotone fun _ => antitone_cut _ hd.le).trans_eq (h d)

lemma sup (hx : r.FLim x a) (hy : r.FLim y b) : r.FLim (fun i => x i ⊔ y i) (a ⊔ b) where
  scut_le t := by
    simp only [scut_sup, cut_sup, r.lim_sup]
    exact sup_le_sup (hx.scut_le t) (hy.scut_le t)
  le_cut t := by
    simp only [cut_sup, r.lim_sup]
    exact sup_le_sup (hx.le_cut t) (hy.le_cut t)

lemma inf (hx : r.FLim x a) (hy : r.FLim y b) : r.FLim (fun i => x i ⊓ y i) (a ⊓ b) where
  scut_le t := by
    simp only [scut_inf, cut_inf, r.lim_inf]
    exact inf_le_inf (hx.scut_le t) (hy.scut_le t)
  le_cut t := by
    simp only [cut_inf, r.lim_inf]
    exact inf_le_inf (hx.le_cut t) (hy.le_cut t)

lemma shift_tendsto (hx : r.FLim x a) {t : ℝ} {s : ι → ℝ} (hs : Tendsto s U (𝓝 t)) :
    r.FLim (fun i => shift (x i) (s i)) (shift a t) where
  scut_le d := by
    simp only [scut_shift, cut_shift]
    exact (hx.sandwich (tendsto_const_nhds.sub hs)).1.trans
      (r.monotone fun _ => scut_le_cut ..)
  le_cut d := by
    simp only [cut_shift]
    exact (hx.sandwich (tendsto_const_nhds.sub hs)).2

lemma shift (hx : r.FLim x a) (t : ℝ) :
    r.FLim (fun i => shift (x i) t) (shift a t) :=
  hx.shift_tendsto tendsto_const_nhds

end FLim

variable (r)

lemma FLim_anchor (s) : r.FLim (fun _ => anchor s) (anchor s) := by
  refine FLim.of_dense_eq dense_univ fun t _ => ?_
  simp only [cut_anchor]
  split
  · exact r.lim_top
  · exact r.lim_bot

lemma FLim_zero : r.FLim (fun _ => 0) 0 := by simpa using r.FLim_anchor 0

lemma FLim_indic (z) : r.FLim (fun i => indic (z i)) (indic (r.lim z)) := by
  refine FLim.of_dense_eq dense_univ fun t _ => ?_
  simp only [indic, cut_ind]
  split
  · exact r.lim_top
  · split
    · rfl
    · exact r.lim_bot

namespace FLim

variable {r}

lemma clip (hx : r.FLim x a) (l u) :
    r.FLim (fun i => clip (x i) l u) (clip a l u) :=
  (hx.inf (r.FLim_anchor _)).sup (r.FLim_anchor _)

lemma inCap (hx : r.FLim x a) {l u} (h : ∀ᶠ i in (U : Filter ι), InCap l u (x i)) :
    InCap l u a :=
  ⟨(r.FLim_anchor l).le hx (h.mono fun _ => And.left),
    hx.le (r.FLim_anchor u) (h.mono fun _ => And.right)⟩

lemma capped (hx : r.FLim x a) (h : FCapped U x) : Capped a :=
  let ⟨l, u, h⟩ := h
  ⟨l, u, hx.inCap h⟩

lemma dil (hx : r.FLim x a) (s) : r.FLim (fun i => dil s (x i)) (dil s a) := by
  rcases le_or_gt s 0 with hs | hs
  · simp only [dil_nonpos hs]; exact r.FLim_zero
  · constructor
    · intro t; simp only [scut_dil hs, cut_dil hs]; exact hx.scut_le _
    · intro t; simp only [cut_dil hs]; exact hx.le_cut _

end FLim


private lemma exists_capped_aux (hx : FCapped U x) : ∃ a, r.FLim x a := by
  obtain ⟨l, u, h⟩ := hx
  let c (s) := r.lim fun i => cut (x i) s
  let f (t : ℝ) := ⨅ s < t, c s
  have ha : Antitone f := fun _ _ ht => le_iInf₂ fun s hs =>
    iInf₂_le_of_le s (hs.trans_le ht) le_rfl
  have left (t) : ContinuousWithinAt f (Set.Iic t) t := by
    have e : f t = ⨅ s < t, f s := by
      refine le_antisymm (le_iInf₂ fun _ hs => ha hs.le) (le_iInf₂ fun s hs => ?_)
      obtain ⟨u, hu, hut⟩ := exists_between hs
      exact iInf₂_le_of_le u hut (iInf₂_le_of_le s hu le_rfl)
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, e]
    exact tendsto_nhdsLT_biInf ha t
  have valid : IsFil f := by
    refine isFil_bounded (X := F K) f ha left l u ?_ ?_
    · intro t ht
      refine top_unique (le_iInf₂ fun s hs => ?_)
      rw [← r.lim_top]
      refine r.lim_mono (h.mono fun i hi => ?_)
      simpa [cut_anchor, hs.le.trans ht] using cut_mono hi.1 s
    · intro t ht
      obtain ⟨s, hs, hst⟩ := exists_between ht
      refine bot_unique (iInf₂_le_of_le s hst ?_)
      rw [← r.lim_bot]
      refine r.lim_mono (h.mono fun i hi => ?_)
      simpa [cut_anchor, hs.not_ge] using cut_mono hi.2 s

  exact ⟨assemble (F K) f, FLim.of_antiLimit
    (c := c) (fun t => congrFun (cut_assemble valid) t) (fun _ => rfl)⟩

lemma FLim_capped (hx : FCapped U x) : r.FLim x (r.flim x) := by
  obtain ⟨a, ha⟩ := exists_capped_aux r hx
  exact ha.flim_eq.symm ▸ ha

namespace FLim

variable {r}

open scoped HeckeWeil.AR.DualLen

lemma dual (hx : r.FLim x a) :
    r.dual.FLim (fun i => dualF (x i)) (dualF a) where
  scut_le t := by
    simp only [scut_dualF, cut_dualF]
    exact le_trans (α := K)
      (r.monotone fun _ => scut_le_cut ..) (hx.le_cut (-t))
  le_cut t := by
    simp only [cut_dualF]
    exact hx.scut_le_scut (-t)

lemma undual {x : ∀ i, F (L i)ᵒᵈ} {a : F Kᵒᵈ} (hx : r.dual.FLim x a) :
    r.FLim (fun i => undualF (x i)) (undualF a) where
  scut_le t := by
    simp only [scut_undualF, cut_undualF]
    exact le_trans (α := Kᵒᵈ)
      (r.dual.monotone fun _ => scut_le_cut ..) (hx.le_cut (-t))
  le_cut t := by
    simp only [cut_undualF]
    exact hx.scut_le_scut (-t)

private lemma scut_cadd_le (hx : r.FLim x a) (hy : r.FLim y b) (t) :
    scut (cadd a b) t ≤ r.lim (fun i => scut (cadd (x i) (y i)) t) := by
  simp only [scut_cadd']
  refine iSup_le fun s => (inf_le_inf (hx.scut_le_scut s) (hy.scut_le_scut _)).trans ?_
  rw [← r.lim_inf]
  exact r.monotone fun _ => le_iSup_of_le s le_rfl

lemma cadd (hx : r.FLim x a) (hy : r.FLim y b) :
    r.FLim (fun i => cadd (x i) (y i)) (cadd a b) where
  scut_le t := (hx.scut_cadd_le hy t).trans (r.monotone fun _ => scut_le_cut ..)
  le_cut t := by
    have h := hx.dual.scut_cadd_le hy.dual (-t)
    simp only [← dualF_cadd, scut_dualF, neg_neg] at h
    exact h

lemma pushF {M : ι → Type*} {K' : Type*} [∀ i, RankLat (M i)] [RankLat K']
    {k' : ι → ℝ} {r' : RLim U k' M K'} (hx : r.FLim x a)
    {p : ∀ i, L i → M i} {p' : K → K'} {c : ι → ℝ} {c' : ℝ}
    (hp : ∀ᶠ i in (U : Filter ι), Push (c i) (p i)) (hp' : Push c' p')
    (h : ∀ z, r'.lim (fun i => p i (z i)) = p' (r.lim z)) :
    r'.FLim (fun i => pushF (p i) (x i)) (pushF p' a) := by
  have e (t) : r'.lim (fun i => cut (ShaFiniteness.pushF (p i) (x i)) t) =
      p' (r.lim (fun i => cut (x i) t)) :=
    (r'.lim_congr (hp.mono fun _ h => h.cut_pushF ..)).trans (h _)
  exact ⟨fun t => by rw [e, hp'.scut_pushF]; exact hp'.mono (hx.scut_le t),
    fun t => by rw [e, hp'.cut_pushF]; exact hp'.mono (hx.le_cut t)⟩

lemma restr (hx : r.FLim x a) {z z'} (hz : r.lim z = z') :
    (r.Iic hz).FLim (fun i => restr (z i) (x i)) (restr z' a) := by
  refine hx.pushF (.of_forall fun _ => push_meetSub _) (push_meetSub _) fun w => Subtype.ext ?_
  simp only [coe_Iic_lim, val_meetSub, r.lim_inf, hz]

private lemma scut_dil_le (hx : r.FLim x a) {s : ι → ℝ} {t : ℝ} (hs : Tendsto s U (𝓝 t))
    (d : ℝ) :
    scut (HeckeWeil.AR.dil t a) d ≤ r.lim (fun i => scut (HeckeWeil.AR.dil (s i) (x i)) d) := by
  suffices aux : ∀ c, d < c * max t 0 → scut a c ≤
      r.lim (fun i => scut (HeckeWeil.AR.dil (s i) (x i)) d) by
    rcases le_or_gt t 0 with ht | ht
    · rw [dil_nonpos ht, scut_zero]
      split
      · refine le_of_tendsto (tendsto_cut_bot a) (.of_forall fun c =>
          (cut_le_scut a (sub_one_lt c)).trans (aux _ ?_))
        rw [max_eq_right ht, mul_zero]; assumption
      · exact bot_le
    · rw [scut_dil ht, scut_eq_iSup]
      exact iSup₂_le fun c hc => aux c (by rw [max_eq_left ht.le]; exact (div_lt_iff₀ ht).mp hc)
  intro c h
  refine (hx.scut_le c).trans (r.lim_mono ?_)
  filter_upwards [((hs.max tendsto_const_nhds).const_mul c).eventually (lt_mem_nhds h)]
    with i (hi : d < c * max (s i) 0)

  rcases le_or_gt (s i) 0 with h | h
  · rw [max_eq_right h, mul_zero] at hi
    rw [dil_nonpos h, scut_zero, ite_eq_left hi]; exact le_top
  · rw [max_eq_left h.le] at hi
    rw [scut_dil h]
    exact cut_le_scut _ ((div_lt_iff₀ h).mpr hi)

lemma dil_tendsto (hx : r.FLim x a) {s : ι → ℝ} {t : ℝ} (hs : Tendsto s U (𝓝 t)) :
    r.FLim (fun i => HeckeWeil.AR.dil (s i) (x i)) (HeckeWeil.AR.dil t a) where
  scut_le d := (hx.scut_dil_le hs d).trans (r.monotone fun _ => scut_le_cut ..)
  le_cut d := by
    have h := hx.dual.scut_dil_le hs (-d)
    simp only [← dualF_dil, scut_dualF, neg_neg] at h
    exact h

lemma chord_tendsto (hx : r.FLim x a) (hy : r.FLim y b)
    {s : ι → unitInterval} {t} (hs : Tendsto s U (𝓝 t)) :
    r.FLim (fun i => chord (x i) (y i) (s i)) (chord a b t) := by
  simp only [chord_eq_cadd]
  have h : Tendsto (fun i => (s i : ℝ)) U (𝓝 (t : ℝ)) := continuous_subtype_val.continuousAt.tendsto.comp hs
  exact (hx.dil_tendsto (tendsto_const_nhds.sub h)).cadd (hy.dil_tendsto h)

lemma chord (hx : r.FLim x a) (hy : r.FLim y b) (t) :
    r.FLim (fun i => chord (x i) (y i) t) (chord a b t) :=
  hx.chord_tendsto hy tendsto_const_nhds

end FLim

/-! ## Uniform cap calculus -/

variable (U) in
lemma FCapped_anchor (s) : FCapped U (fun _ => anchor s) (L := L) :=
  ⟨s, s, .of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩

variable (U) in
lemma FCapped_zero : FCapped U (fun _ => 0) (L := L) := by simpa using FCapped_anchor (L := L) U 0

variable (U) in
lemma FCapped_indic (z : ∀ i, L i) : FCapped U (fun i => indic (z i)) :=
  ⟨0, 1, .of_forall fun _ => inCap_ind _⟩

variable (U) (x) in
lemma FCapped_clip (l u) : FCapped U (fun i => clip (x i) l u) :=
  ⟨l, max l u, .of_forall fun _ => ⟨le_sup_right,
    sup_le (inf_le_right.trans (anchor_mono (le_max_right ..))) (anchor_mono (le_max_left ..))⟩⟩

namespace FCapped

lemma congr (hx : FCapped U x) (h : ∀ᶠ i in (U : Filter ι), x i = y i) :
    FCapped U y :=
  let ⟨l, u, hx⟩ := hx
  ⟨l, u, (hx.and h).mono fun _ hh => hh.2 ▸ hh.1⟩

lemma squeeze {z} (hx : FCapped U x) (hy : FCapped U y)
    (h : ∀ᶠ i in (U : Filter ι), x i ≤ z i ∧ z i ≤ y i) : FCapped U z := by
  obtain ⟨l, _, hx⟩ := hx
  obtain ⟨_, u, hy⟩ := hy
  refine ⟨l, u, ?_⟩
  filter_upwards [hx, hy, h] with i hx hy h using ⟨hx.1.trans h.1, h.2.trans hy.2⟩

lemma eventually (hx : FCapped U x) :
    ∀ᶠ t in atTop, ∀ᶠ i in (U : Filter ι), InCap (-t) t (x i) := by
  obtain ⟨l, u, h⟩ := hx
  filter_upwards [eventually_ge_atTop (-l), eventually_ge_atTop u] with t ht ht'
  exact h.mono fun _ hi => hi.mono (neg_le.mp ht) ht'

lemma symm (hx : FCapped U x) :
    ∃ t, 0 < t ∧ ∀ᶠ i in (U : Filter ι), InCap (-t) t (x i) :=
  ((eventually_gt_atTop 0).and hx.eventually).exists

lemma sup (hx : FCapped U x) (hy : FCapped U y) :
    FCapped U (fun i => x i ⊔ y i) :=
  let ⟨t,hx,hy⟩ := (hx.eventually.and hy.eventually).exists
  ⟨-t, t, (hx.and hy).mono fun _ h => h.1.sup h.2⟩

lemma inf (hx : FCapped U x) (hy : FCapped U y) :
    FCapped U (fun i => x i ⊓ y i) :=
  let ⟨t,hx,hy⟩ := (hx.eventually.and hy.eventually).exists
  ⟨-t, t, (hx.and hy).mono fun _ h => h.1.inf h.2⟩

lemma chord (hx : FCapped U x) (hy : FCapped U y) (s : ι → unitInterval) :
    FCapped U (fun i => chord (x i) (y i) (s i)) :=
  let ⟨t,hx,hy⟩ := (hx.eventually.and hy.eventually).exists
  ⟨-t, t, (hx.and hy).mono fun _ h => h.1.chord h.2 _⟩

lemma shift (hx : FCapped U x) (s : ℝ) : FCapped U (fun i => shift (x i) s) :=
  let ⟨_,_,h⟩ := hx
  ⟨_, _, h.mono fun _ hi => hi.shift s⟩

lemma dil (hx : FCapped U x) (s : ℝ) : FCapped U (fun i => dil s (x i)) := by
  rcases le_total s 0 with h | h
  · simp only [dil_nonpos h]; exact FCapped_zero _
  · obtain ⟨_,_,hx⟩ := hx
    exact ⟨_, _, hx.mono fun _ hi => hi.dil h⟩

lemma cadd (hx : FCapped U x) (hy : FCapped U y) :
    FCapped U (fun i => cadd (x i) (y i)) :=
  (hx.chord hy (fun _ => halfTime)).dil _

open scoped HeckeWeil.AR.DualLen

lemma dual (hx : FCapped U x) :
    FCapped U (fun i => dualF (x i)) := by
  obtain ⟨l,u,h⟩ := hx
  refine ⟨-u, -l, h.mono fun i hi => ?_⟩
  rw [InCap, ← dualF_anchor, ← dualF_anchor, dualF_le_dualF_iff, dualF_le_dualF_iff]
  exact ⟨hi.2, hi.1⟩

lemma pushF (hx : FCapped U x) {M : ι → Type*} [∀ i, RankLat (M i)]
    {p : ∀ i, L i → M i} {c : ι → ℝ}
    (hp : ∀ᶠ i in (U : Filter ι), Push (c i) (p i)) :
    FCapped U (fun i => pushF (p i) (x i)) :=
  let ⟨l,u,h⟩ := hx
  ⟨l, u, (hp.and h).mono fun _ ⟨hp, hi⟩ =>
    ⟨(hp.pushF_anchor l).ge.trans (hp.pushF_mono hi.1),
      (hp.pushF_mono hi.2).trans_eq (hp.pushF_anchor u)⟩⟩

lemma restr (hx : FCapped U x) (z : ∀ i, L i) :
    FCapped U (fun i => restr (z i) (x i)) :=
  hx.pushF (.of_forall fun _ => push_meetSub _)

end FCapped

end OAI.NumberTheory.BSD.RLim
