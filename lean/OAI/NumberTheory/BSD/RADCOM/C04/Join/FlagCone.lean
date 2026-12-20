module
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.FlagCone
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.StrictCut
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankCone
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, RankLat (L i)] [∀ i, FTh (L i)]
variable {M : Type*} [RankLat M] [FTh M] (c : RankCone l L M r)
variable {x y : ∀ i, F (L i)} {a b s t : ℝ}

lemma Uniform.congr (hx : Uniform l x) (h : ∀ᶠ i in l, x i = y i) : Uniform l y := by
  obtain ⟨a, b, hx⟩ := hx
  exact ⟨a, b, (hx.and h).mono fun _ hi => hi.2 ▸ hi.1⟩

lemma uniform_anchor (t : ℝ) : Uniform l (fun i => (anchor t : F (L i))) :=
  ⟨_, _, .of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩

lemma uniform_zero : Uniform l (fun i => (0 : F (L i))) := by
  simpa only [anchor_zero] using uniform_anchor (l := l) (L := L) 0

lemma uniform_indic (u : ∀ i, L i) : Uniform l (fun i => indic (u i)) :=
  ⟨0, 1, .of_forall fun _ => inCap_ind _⟩

lemma Uniform.common (hx : Uniform l x) (hy : Uniform l y) :
    ∃ a b, a ≤ b ∧ (∀ᶠ i in l, InCap a b (x i)) ∧ (∀ᶠ i in l, InCap a b (y i)) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨d,e,g⟩ := hy
  exact ⟨min a d, max a (max b e), le_trans (min_le_left ..) (le_max_left ..),
    h.mono fun _ hi => hi.mono (min_le_left ..) ((le_max_left ..).trans (le_max_right ..)),
    g.mono fun _ hi => hi.mono (min_le_right ..) ((le_max_right ..).trans (le_max_right ..))⟩

lemma Uniform.inf (hx : Uniform l x) (hy : Uniform l y) :
    Uniform l (fun i => x i ⊓ y i) :=
  let ⟨_,_,_,h,g⟩ := hx.common hy
  ⟨_, _, (h.and g).mono fun _ hi => hi.1.inf hi.2⟩

lemma Uniform.sup (hx : Uniform l x) (hy : Uniform l y) :
    Uniform l (fun i => x i ⊔ y i) :=
  let ⟨_,_,_,h,g⟩ := hx.common hy
  ⟨_, _, (h.and g).mono fun _ hi => hi.1.sup hi.2⟩

lemma Uniform.shift (hx : Uniform l x) (s : ℝ) :
    Uniform l (fun i => shift (x i) s) :=
  let ⟨_,_,h⟩ := hx
  ⟨_, _, h.mono fun _ hi => hi.shift _⟩

lemma Uniform.dil (hx : Uniform l x) (s : ℝ) :
    Uniform l (fun i => dil s (x i)) := by
  rcases le_total s 0 with h|h
  · simpa only [dil_nonpos h] using (uniform_zero (l := l) (L := L))
  · obtain ⟨_,_,g⟩ := hx
    exact ⟨_, _, g.mono fun _ hi => hi.dil h⟩

lemma Uniform.clip (hx : Uniform l x) (a b : ℝ) :
    Uniform l (fun i => clip (x i) a b) :=
  (hx.inf (uniform_anchor b)).sup (uniform_anchor a)

lemma uniform_clip (x : ∀ i, F (L i)) (h : a ≤ b) :
    Uniform l (fun i => clip (x i) a b) :=
  ⟨a,b,.of_forall fun _ => inCap_clip _ h⟩

lemma Uniform.cadd (hx : Uniform l x) (hy : Uniform l y) :
    Uniform l (fun i => cadd (x i) (y i)) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨d,e,g⟩ := hy
  refine ⟨a+d,b+e, (h.and g).mono fun _ hi => ⟨?_, ?_⟩⟩
  · rw [← shift_anchor, ← cadd_anchor]
    exact cadd_mono hi.1.1 hi.2.1
  · rw [← shift_anchor, ← cadd_anchor]
    exact cadd_mono hi.1.2 hi.2.2

omit [FTh M] in
private lemma level_le (h : s < t) :
    c.level x t ≤ c.lim (fun i => cut (x i) s) := iInf₂_le s h

variable [l.NeBot]

private lemma isFil_level (hx : Uniform l x) : IsFil (c.level x) := by
  obtain ⟨a, b, hx⟩ := hx
  let := FTh.theory M
  have ha : Antitone (c.level x) :=
    fun _ _ h => le_iInf₂ fun _ hs => c.level_le (hs.trans_le h)
  refine isFil_bounded (X := F M) _ ha ?_ a b ?_ ?_
  · intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let f (s : Set.Iio t) := c.lim (fun i => cut (x i) s)
    have he : iInf f = c.level x t := iInf_subtype
    have ht : Tendsto f atTop (𝓝 (c.level x t)) := by
      rw [← he]
      exact tendsto_atTop_iInf fun _ _ h => c.monotone fun i => antitone_cut (x i) h
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
    filter_upwards [Ioc_mem_nhdsLE (show s.val < t from s.2)] with u hu
    rw [dist_comm, dist_rank_of_le (ha hu.2)]
    rw [dist_comm, dist_rank_of_le (show _ ≤ f s from c.level_le s.2)] at hs
    exact (sub_le_sub (len_mono (c.level_le hu.1)) le_rfl).trans_lt hs
  · intro t ht
    apply top_unique
    rw [← c.lim_top]
    exact le_iInf₂ fun _ hs => c.mono (hx.mono fun _ hi =>
      (anchor_le_iff.mp ((anchor_mono (hs.le.trans ht)).trans hi.1)).ge)
  · intro t ht
    obtain ⟨s, hs, hst⟩ := exists_between ht
    apply bot_unique
    rw [← c.lim_bot]
    exact (c.level_le hst).trans (c.mono (hx.mono fun _ hi =>
      (le_anchor_iff.mp hi.2 _ hs).le))

lemma cut_limF (hx : Uniform l x) (t : ℝ) :
    cut (c.limF x) t = ⨅ s < t, c.lim (fun i => cut (x i) s) :=
  congrFun (cut_assemble (X := F M) (c.isFil_level hx)) t

lemma cut_limF_le (hx : Uniform l x) (h : s < t) :
    cut (c.limF x) t ≤ c.lim (fun i => cut (x i) s) := by
  rw [c.cut_limF hx]
  exact c.level_le h

lemma le_cut_limF (hx : Uniform l x) (t : ℝ) :
    c.lim (fun i => cut (x i) t) ≤ cut (c.limF x) t := by
  rw [c.cut_limF hx]
  exact le_iInf₂ fun _ h => c.monotone fun _ => antitone_cut _ h.le

lemma limF_eq (hx : Uniform l x) {z : F M}
    (lower : ∀ t, c.lim (fun i => cut (x i) t) ≤ cut z t)
    (upper : ∀ s t, s < t → cut z t ≤ c.lim (fun i => cut (x i) s)) :
    c.limF x = z := by
  apply cut_ext
  intro t
  apply le_antisymm
  · exact ge_of_tendsto ((cut_left z t).mono Set.Iio_subset_Iic_self)
      (mem_of_superset self_mem_nhdsWithin fun s h => (c.cut_limF_le hx h).trans (lower s))
  · rw [c.cut_limF hx]
    exact le_iInf₂ fun _ h => upper _ _ h

lemma limF_eq_of_cut (hx : Uniform l x) {z : F M}
    (h : ∀ t, c.lim (fun i => cut (x i) t) = cut z t) :
    c.limF x = z :=
  c.limF_eq hx (fun t => (h t).le) (fun _ _ ht => (antitone_cut z ht.le).trans (h _).ge)

lemma limF_mono (hx : Uniform l x) (hy : Uniform l y) (h : ∀ᶠ i in l, x i ≤ y i) :
    c.limF x ≤ c.limF y := by
  apply le_iff_cut.mpr
  intro t
  rw [c.cut_limF hx, c.cut_limF hy]
  exact iInf₂_mono fun _ _ => c.mono (h.mono fun _ hi => cut_mono hi _)

lemma limF_congr (h : ∀ᶠ i in l, x i = y i) : c.limF x = c.limF y := by
  unfold limF
  congr 1
  funext t
  exact iInf_congr fun _ => iInf_congr fun _ => c.congr (h.mono fun _ hi => by rw [hi])

lemma limF_anchor (t : ℝ) :
    c.limF (fun _ => anchor t) = anchor t := by
  apply c.limF_eq_of_cut (uniform_anchor _)
  intro s
  rcases le_or_gt s t with h|h
  · simpa only [cut_anchor, ite_eq_left h] using c.lim_top
  · simpa only [cut_anchor, ite_eq_right h.not_ge] using c.lim_bot

lemma limF_zero : c.limF (fun _ => 0) = 0 := by
  simpa only [anchor_zero] using c.limF_anchor 0

lemma limF_indic (u : ∀ i, L i) :
    c.limF (fun i => indic (u i)) = indic (c.lim u) := by
  apply c.limF_eq_of_cut (uniform_indic _)
  intro t
  simp_rw [indic, cut_ind]
  split
  · exact c.lim_top
  split
  · rfl
  exact c.lim_bot

lemma inCap_limF (h : ∀ᶠ i in l, InCap a b (x i)) : InCap a b (c.limF x) := by
  constructor
  · rw [← c.limF_anchor]
    exact c.limF_mono (uniform_anchor _) ⟨_,_,h⟩ (h.mono fun _ hi => hi.1)
  · rw [← c.limF_anchor]
    exact c.limF_mono ⟨_,_,h⟩ (uniform_anchor _) (h.mono fun _ hi => hi.2)

lemma capped_limF (hx : Uniform l x) : Capped (c.limF x) :=
  let ⟨_,_,h⟩ := hx
  ⟨_,_,c.inCap_limF h⟩

local instance cutTheoryCone {N : Type*} [RankLat N] [FTh N] : CutTheory (F N) :=
  (FTh.theory N).cuts _

lemma limF_sup (hx : Uniform l x) (hy : Uniform l y) :
    c.limF (fun i => x i ⊔ y i) = c.limF x ⊔ c.limF y := by
  apply c.limF_eq (hx.sup hy)
  · intro t
    simp_rw [cut_sup, c.lim_sup]
    exact sup_le_sup (c.le_cut_limF hx _) (c.le_cut_limF hy _)
  · intro s t h
    simp_rw [cut_sup, c.lim_sup]
    exact sup_le_sup (c.cut_limF_le hx h) (c.cut_limF_le hy h)

lemma limF_inf (hx : Uniform l x) (hy : Uniform l y) :
    c.limF (fun i => x i ⊓ y i) = c.limF x ⊓ c.limF y := by
  apply c.limF_eq (hx.inf hy)
  · intro t
    simp_rw [cut_inf, c.lim_inf]
    exact inf_le_inf (c.le_cut_limF hx _) (c.le_cut_limF hy _)
  · intro s t h
    simp_rw [cut_inf, c.lim_inf]
    exact inf_le_inf (c.cut_limF_le hx h) (c.cut_limF_le hy h)

lemma limF_clip (hx : Uniform l x) (a b : ℝ) :
    c.limF (fun i => clip (x i) a b) = clip (c.limF x) a b := by
  rw [clip, ← c.limF_anchor a, ← c.limF_anchor b, ← c.limF_inf hx (uniform_anchor _),
    ← c.limF_sup (hx.inf (uniform_anchor _)) (uniform_anchor _)]
  rfl

lemma limF_shift (hx : Uniform l x) (u : ℝ) :
    c.limF (fun i => shift (x i) u) = shift (c.limF x) u := by
  apply c.limF_eq (hx.shift u)
  · intro t
    simp_rw [cut_shift]
    exact c.le_cut_limF hx _
  · intro s t h
    simp_rw [cut_shift]
    exact c.cut_limF_le hx (by gcongr)

lemma limF_dil (hx : Uniform l x) (u : ℝ) :
    c.limF (fun i => dil u (x i)) = dil u (c.limF x) := by
  rcases le_or_gt u 0 with h|h
  · simpa only [dil_nonpos h] using c.limF_zero
  apply c.limF_eq (hx.dil u)
  · intro t
    simp_rw [cut_dil h]
    exact c.le_cut_limF hx _
  · intro s t g
    simp_rw [cut_dil h]
    exact c.cut_limF_le hx (by gcongr)

lemma strictCut_limF_le (hx : Uniform l x) (t : ℝ) :
    strictCut (c.limF x) t ≤ c.lim (fun i => strictCut (x i) t) := by
  refine iSup₂_le fun s hs => ?_
  obtain ⟨u, htu, hus⟩ := exists_between hs
  exact (c.cut_limF_le hx hus).trans (c.monotone fun _ => le_iSup₂ (f := fun u _ => cut _ u) u htu)

lemma le_strictCut_limF (hx : Uniform l x) (h : s < t) :
    c.lim (fun i => strictCut (x i) t) ≤ strictCut (c.limF x) s :=
  calc
    _ ≤ c.lim (fun i => cut (x i) t) := c.monotone fun _ =>
      iSup₂_le fun _ hu => antitone_cut _ hu.le
    _ ≤ _ := (c.le_cut_limF hx _).trans (le_iSup₂ (f := fun u _ => cut _ u) t h)

lemma strictCut_limF (hx : Uniform l x) (t : ℝ) :
    strictCut (c.limF x) t = ⨆ s > t, c.lim (fun i => strictCut (x i) s) := by
  refine le_antisymm ?_ (iSup₂_le fun _ h => c.le_strictCut_limF hx h)
  refine iSup₂_le fun s hs => ?_
  obtain ⟨u, htu, hus⟩ := exists_between hs
  calc
    _ ≤ strictCut (c.limF x) u := le_iSup₂ (f := fun v _ => cut _ v) s hus
    _ ≤ _ := (c.strictCut_limF_le hx u).trans
      (le_iSup₂ (f := fun v _ => c.lim (fun i => strictCut (x i) v)) u htu)

lemma cut_limF_eq (hx : Uniform l x) (ht : ContinuousAt (cut (c.limF x)) t) :
    cut (c.limF x) t = c.lim (fun i => cut (x i) t) := by
  refine le_antisymm ?_ (c.le_cut_limF hx t)
  exact le_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi t)))
    (mem_of_superset self_mem_nhdsWithin fun s h => c.cut_limF_le hx h)

end OAI.NumberTheory.BSD.RADCOM.RankCone
