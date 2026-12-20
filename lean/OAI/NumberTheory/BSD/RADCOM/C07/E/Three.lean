module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Stain
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-!
# Three aligned cells

An application of SlotTheory.threeCollision to masked colengths.
Mask coordinates always on the **low** strip.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Set MeasureTheory

namespace PhaseRF

variable {G : QGroup}

lemma strip_ae (I : Band) :
    I.strip =ᵐ[kappa G] (Z.t ⁻¹' I.oc) := by
  exact (kappa_time (G := G)).quasiMeasurePreserving.preimage_ae_eq Ioo_ae_eq_Ioc

variable {U : Set (Z G)}

public lemma on_strip (I : Band) {f : Z G → ℝ} (hf : Continuous f) :
    IntegrableOn f I.strip (kappa G) :=
  (hf.continuousOn.integrableOn_compact I.isBounded_strip.isCompact_closure).mono_set subset_closure

lemma strip_sum {I : Band} {ι : Type} [Fintype ι] {J : ι → Band} (part : I.Subdivision J)
    (hU : MeasurableSet U) {f : Z G → ℝ} (hf : Continuous f) :
    ∑ i, ∫ z in U ∩ (J i).strip, f z ∂kappa G =
      ∫ z in U ∩ I.strip, f z ∂kappa G := by
  have hae : (⋃ i, (J i).strip) =ᵐ[kappa G] I.strip := by
    refine (Filter.EventuallyEqSet.iUnion fun i => strip_ae (J i)).trans ?_
    rw [← preimage_iUnion, part.union_oc]
    exact (strip_ae I).symm
  rw [← integral_iUnion_fintype (fun _ => hU.inter (Band.measurableSet_strip _)) _ _,
    ← inter_iUnion]
  · exact setIntegral_congr_set (Filter.EventuallyEqSet.inter (.refl _ _) hae)
  · exact fun _ _ h => (part.disj h).disjoint_strip.mono inter_subset_right inter_subset_right
  · exact fun _ => (on_strip _ hf).mono_set inter_subset_right

lemma mask_weighted {ρ : ℝ} (hρ : 0 ≤ ρ) (I : Band) (hU : MeasurableSet U) :
    I.Weighted (fun J => ρ * (kappa G).real (U ∩ J.strip))
      (fun J => ρ * ∫ z in U ∩ J.strip, z.R ∂kappa G) where
  nonneg _ := mul_nonneg hρ measureReal_nonneg
  lo {J} _ := by
    rw [mul_assoc, ← smul_eq_mul ((kappa G).real _), ← setIntegral_const]
    apply mul_le_mul_of_nonneg_left _ hρ
    exact setIntegral_mono_on ((on_strip J continuous_const).mono_set inter_subset_right)
      ((on_strip J Z.continuous_R).mono_set inter_subset_right)
      (hU.inter J.measurableSet_strip) fun z hz => (J.nuLo_lt_R hz.2).le
  hi {J} _ := by
    rw [mul_assoc, ← smul_eq_mul ((kappa G).real _), ← setIntegral_const]
    apply mul_le_mul_of_nonneg_left _ hρ
    exact setIntegral_mono_on ((on_strip J Z.continuous_R).mono_set inter_subset_right)
      ((on_strip J continuous_const).mono_set inter_subset_right)
      (hU.inter J.measurableSet_strip) fun z hz => (J.R_lt_nuHi hz.2).le
  add _ _ _ _ part := by
    rw [← Finset.mul_sum]
    simpa using congrArg (ρ * ·) (strip_sum part hU (continuous_const (y := 1)))
  addν _ _ _ _ part := by rw [← Finset.mul_sum, strip_sum part hU Z.continuous_R]

lemma piece_mass (hU : MeasurableSet U) (x : Z G) (I : Band) (j : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (((I.translate (j * x.t)).box t).profile.piece (back x (-j) U)).mass =
      (kappa G).real (U ∩ I.strip) * t := by
  have tp (n : ℕ) : (x ^ n).t = n * x.t := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Z.t_mul, ih, Nat.cast_succ, add_mul, one_mul]
  rw [← Profile.mass_rt _ (x ^ (- (j : ℤ))), piece_back_rt _ _ _ hU,
    zpow_neg, zpow_natCast, Z.t_inv, tp]
  have e : ((I.translate (j * x.t)).box t).translate (-(j * x.t)) = I.box t :=
    Box.ext (by simp [Band.translate_translate]) rfl
  rw [e, Profile.mass_piece _ hU, show (I.box t).profile.toFun = _
      from funext (Box.profile_apply (I.box t)),
    Band.band_box, setIntegral_indicator I.measurableSet_strip,
    setIntegral_const, smul_eq_mul, I.h_box_of_nonneg ht]

lemma piece_le (hU : MeasurableSet U) (x : Z G) (n : ℤ) (I : Band)
    {t : ℝ} (ht : 0 ≤ t) {P : Profile G}
    (hp : ∀ z ∈ U, t ≤ P (z * (x ^ n)⁻¹)) :
    (I.box t).profile.piece (back x n U) ≤ P.piece (back x n U) := by
  intro z
  rw [Profile.piece_apply _ (measurableSet_back _ _ hU),
    Profile.piece_apply _ (measurableSet_back _ _ hU)]
  by_cases hz : z ∈ back x n U
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    refine ((I.box t).profile_le z).trans ?_
    rw [I.h_box_of_nonneg ht]
    simpa using hp (z * x^n) hz
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

open Filter in
lemma beam_exists (p : Nat.Primes) (I : Band) {D : ℝ} (hD : 0 ≤ D) (H : ℝ) :
    ∃ M, ∀ j : ℕ, j ≤ 2 →
      Fit p M D ((I.translate (j * logPrime p)).box H) D (-j) := by
  let P (j : ℕ) (t : ℝ) :=
    Fit p (I.box t) D ((I.translate (j * logPrime p)).box H) D (-j)
  have hp j : ∀ᶠ t in atTop, P j t :=
    Fit.eventually p I hD (-j) _ (by simp [Band.translate_translate])
  obtain ⟨t, a, b, c⟩ := ((hp 0).and ((hp 1).and (hp 2))).exists
  refine ⟨I.box t, fun j hj => ?_⟩
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

namespace Prefull

variable [EvalTheory] [KernelTheory] [LocalTheory] [SlotTheory]
variable {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} (h : F.Prefull R)
  {p : S} (ω : (W.place p.val).Ev) (w : ℝ)

local notation "L" => logPrime (p : Nat.Primes)
local notation "α" => R.α (Sigma.mk p ω)

include h

/-- Three-cell lower bound. H is any thickness allowance for all
three pieces combined. -/
public theorem three {D H} (hD : 0 ≤ D) (I : Band)
    (dur : H * (L * (I.translate L).nuHi) ≤ D)
    (hU : MeasurableSet U)
    {A : Box} (high : A.band = I.translate (2 * L))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ch : c ≤ A.h)
    (total : a + b + c ≤ H)
    {P Q : Profile G}
    (ga : ∀ z ∈ U, a ≤ P z)
    (gb : ∀ z ∈ U, b ≤ P (z * α))
    (gc : ∀ z ∈ U, c ≤ Q (z * α^2)) :
    L * (F.fam.ρ * ∫ z in U ∩ I.strip, z.R ∂kappa G) *
        (a + p.val.val * b) * c ≤
      F.stain p ω w D (F.specKer p w D P) A (Q.piece (back α (-2) U)) := by
  let J := I.translate L
  obtain ⟨M, fit⟩ := beam_exists p.val I hD H

  have f0 : Fit p M D (I.box H) D 0 := by simpa using fit 0 (by decide)
  have f1 : Fit p M D (J.box H) D (-1) := by simpa [J] using fit 1 (by decide)
  have f2 : Fit p M D (A.band.box H) D (-2) := by simpa [high] using fit 2 (by decide)
  have jk : A.band = J.translate L := by simp [high, J, Band.translate_translate, two_mul]
  have cols := ω.len.proj_colengths (F.localLS w ω hD M)
    (((h.toValid.local p.property hD).masks M w).proj hU)
  apply le_trans (SlotTheory.threeCollision h.rf p.property w
    (I := I) (J := J) rfl jk ha hb hc total dur f0.cross f1.cross f2.cross
    (mask_weighted h.ρ_pos.le I hU) cols ?_)
  · let C := A.band.box c
    have ca : C ≤ A := ⟨le_rfl, (A.band.h_box_of_nonneg hc).trans_le ch⟩
    apply le_trans (h.common_le_stain ω w
      (f0.thinner (a' := a) (by linarith only [total, hb, hc]) hD le_rfl)
      (f1.thinner (a' := b) (by linarith only [total, ha, hc]) hD le_rfl)
      (f2.thinner (a' := c) (by linarith only [total, ha, hb]) hD le_rfl)
      hU (P := P)
      ((piece_le hU α 0 _ ha (by simpa using ga)).trans P.piece_le)
      ((piece_le hU α (-1) _ hb (by simpa using gb)).trans P.piece_le))

    rw [← h.stain_box ω w hD _ ca C.profile.piece_le]
    exact h.stain_mono ω w hD _ A (piece_le hU α (-2) _ hc (by simpa [zpow_ofNat] using gc))
  · intro j hj I' he t ht d hd
    have q := (fit j hj).weaker (A := (I'.translate (j * L)).box t)
      ⟨(Band.translate_le_translate_iff _).mpr he, max_le_max ht.2 le_rfl⟩ hd.1 hd.2
    apply h.mask_tight ω w q hU
    have e := piece_mass hU α I' j ht.1
    rw [show (α).t = L from rfl] at e
    rw [e]
    ring

end Prefull

/-! ## From cells to integrals -/

open Filter Topology

/-- A finitely additive goal on a measurable domain can be proved locally
over a compact range. -/
lemma patch {X : Type*} [MeasurableSpace X] {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set X} (hs : MeasurableSet s) {f : X → Y} (hf : Measurable f)
    {K : Set Y} (hK : IsCompact K) (h : s ⊆ f ⁻¹' K)
    {p : Set X → Prop} (emp : p ∅)
    (add : ∀ u v : Set X, MeasurableSet u → MeasurableSet v →
      u ⊆ s → v ⊆ s → Disjoint u v → p u → p v → p (u ∪ v))
    (loc : ∀ y ∈ K, ∃ t ∈ 𝓝 y, ∀ u, MeasurableSet u → u ⊆ s → u ⊆ f ⁻¹' t → p u) :
    p s := by
  have : ∃ o, IsOpen o ∧ K ⊆ o ∧ ∀ u, MeasurableSet u → u ⊆ s → u ⊆ f ⁻¹' o → p u := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, Subset.rfl,
        fun _ _ _ h => (subset_empty_iff.mp h).symm ▸ emp⟩
    · rintro _ _ hst ⟨o, ho, hto, h⟩
      exact ⟨o, ho, hst.trans hto, h⟩

    · rintro _ _ ⟨o, ho, hso, h⟩ ⟨o', ho', hto', h'⟩
      refine ⟨o ∪ o', ho.union ho', union_subset_union hso hto', fun u hu hus hf' => ?_⟩
      have m := hu.inter (hf ho.measurableSet)
      have n := hu.diff (hf ho.measurableSet)
      have ms := (inter_subset_left (t := f ⁻¹' o)).trans hus
      have ns := (sdiff_subset (t := f ⁻¹' o)).trans hus
      rw [← inter_union_sdiff u (f ⁻¹' o)]
      exact add _ _ m n ms ns (disjoint_sdiff_right.mono_left inter_subset_right)
        (h _ m ms inter_subset_right)
        (h' _ n ns (fun x hx => (hf' hx.1).resolve_left hx.2))
    · intro y hy
      obtain ⟨t, ht, H⟩ := loc y hy
      obtain ⟨o, hot, ho, hy⟩ := mem_nhds_iff.mp ht
      exact ⟨o, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy), o, ho, Subset.rfl,
        fun u hu hus h => H u hu hus (h.trans (preimage_mono hot))⟩
  obtain ⟨o, _, hKo, H⟩ := this
  exact H s hs Subset.rfl (h.trans (preimage_mono hKo))

lemma corner {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g)
    {y m : ℝ × ℝ × ℝ} (hy : y ∈ Icc 0 m) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Icc 0 m, ∀ᶠ z in 𝓝 y, 0 ≤ z → c ≤ z ∧ g z < g c + ε := by
  let c (t : ℝ) := (0 : ℝ × ℝ × ℝ) ⊔ (y - (t, t, t))
  have hc : Continuous c := by
    change Continuous (fun t => (max 0 (y.1-t), max 0 (y.2.1-t), max 0 (y.2.2-t)))
    fun_prop
  have c0 : c 0 = y := by
    change 0 ⊔ (y - 0) = y
    rw [sub_zero, sup_eq_right.mpr hy.1]
  obtain ⟨t, gt, ht⟩ : ∃ t, g y - ε < g (c t) ∧ 0 < t := by
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), g y - ε < g (c t) :=
      ((hg.comp hc).continuousWithinAt).eventually
        (lt_mem_nhds (by simpa [c0] using sub_lt_self (g y) hε))
    exact (h.and self_mem_nhdsWithin).exists
  refine ⟨c t, ⟨le_sup_left, sup_le (hy.1.trans hy.2)
    (le_trans ⟨sub_le_self _ ht.le, sub_le_self _ ht.le, sub_le_self _ ht.le⟩ hy.2)⟩, ?_⟩

  have near (p : ℝ × ℝ × ℝ → ℝ) (hp : Continuous p) :
      ∀ᶠ z in 𝓝 y, p y - t ≤ p z :=
    (hp.tendsto y).eventually (le_mem_nhds (sub_lt_self _ ht))
  filter_upwards [near _ continuous_fst, near _ continuous_snd.fst, near _ continuous_snd.snd,
    (hg.tendsto y).eventually (gt_mem_nhds (sub_lt_iff_lt_add.mp gt))]
    with z h1 h2 h3 h4 hz
  exact ⟨sup_le hz ⟨h1,h2,h3⟩, h4⟩

/-- Integrate a continuous function of three bounded measurable heights
against a nonnegative weight. If a superadditive functional dominates
every lower-corner rectangle contribution, it dominates the integral. -/
lemma cell_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s)
    {f : X → ℝ × ℝ × ℝ} (hf : Measurable f) {m} (h : ∀ x, f x ∈ Icc 0 m)
    {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g)
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hi : IntegrableOn w s μ)
    {v : Set X → ℝ} (emp : 0 ≤ v ∅)
    (add : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t →
      v s + v t ≤ v (s ∪ t))
    (rect : ∀ u, MeasurableSet u → u ⊆ s → ∀ c ∈ Icc 0 m, (∀ x ∈ u, c ≤ f x) →
      (∫ x in u, w x ∂μ) * g c ≤ v u) :
    ∫ x in s, w x * g (f x) ∂μ ≤ v s := by
  have hk : IsCompact (Icc 0 m) := isCompact_Icc
  have hj : IntegrableOn (fun x => w x * g (f x)) s μ := by
    obtain ⟨_, bd⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
    exact hi.integrable.mul_bdd (hg.measurable.comp hf).aestronglyMeasurable
      (.of_forall fun x => bd _ (h x))

  have bound (ε : ℝ) (hε : 0 < ε) :
      ∫ x in s, w x * g (f x) ∂μ ≤ v s + (∫ x in s, w x ∂μ) * ε := by
    refine patch hs hf hk (fun x _ => h x)
      (p := fun u => ∫ x in u, w x * g (f x) ∂μ ≤ v u + (∫ x in u, w x ∂μ) * ε)
      (by simpa using emp) ?_ ?_
    · intro s t ms mt ss ts d a b
      rw [setIntegral_union d mt (hj.mono_set ss) (hj.mono_set ts),
        setIntegral_union d mt (hi.mono_set ss) (hi.mono_set ts), add_mul]
      linarith only [a, b, add s t ms mt d]
    · intro y hy
      obtain ⟨c,hc,hz⟩ := corner hg hy hε
      refine ⟨_, hz, fun u hu us hs => ?_⟩
      apply le_trans _ (add_le_add (rect u hu us c hc (fun x hx => ((hs hx) (h x).1).1)) le_rfl)
      rw [← mul_add, ← integral_mul_const]
      exact setIntegral_mono_on (hj.mono_set us)
        ((hi.mono_set us).integrable.mul_const _) hu (fun x hx =>
          mul_le_mul_of_nonneg_left ((hs hx) (h x).1).2.le (hw x))
  have := ge_of_tendsto
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)))
    ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).mono bound)
  simpa using this

lemma union_piece (P : Profile G) {s t : Set (Z G)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.piece s ⊔ P.piece t = P.piece (s ∪ t) := by
  ext z
  rw [Profile.sup_apply, Profile.piece_apply _ hs, Profile.piece_apply _ ht,
    Profile.piece_apply _ (hs.union ht)]
  by_cases a : z ∈ s <;> by_cases b : z ∈ t <;> simp [a, b, P.nonneg]

lemma inf_piece (P : Profile G) {s t : Set (Z G)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (d : Disjoint s t) :
    P.piece s ⊓ P.piece t = 0 := by
  ext z
  rw [Profile.inf_apply, Profile.piece_apply _ hs, Profile.piece_apply _ ht]
  by_cases a : z ∈ s <;> by_cases b : z ∈ t
  · exact (disjoint_left.mp d a b).elim
  all_goals simp [a, b, P.nonneg]

namespace Prefull

variable [EvalTheory] [KernelTheory] [LocalTheory] [SlotTheory]
variable {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} (h : F.Prefull R)
  {p : S} (ω : (W.place p.val).Ev) (w : ℝ)

local notation "L" => logPrime (p : Nat.Primes)
local notation "α" => R.α (Sigma.mk p ω)

include h

/-- Local collision bound in low coordinates. -/
public theorem integral_le_stain (I : Band) {A : Box}
    (high : A.band = I.translate (2 * L)) (P : Profile G)
    {Q : Profile G} (hq : Q ≤ A.profile)
    {D} (hD : 0 ≤ D)
    (dur : (P.height + P.height + A.h) * (L * (I.translate L).nuHi) ≤ D) :
    (∫ z in I.strip, z.R *
        (L * F.fam.ρ * (P z + p.val.val * P (z * α)) * Q (z * α^2)) ∂kappa G) ≤
      F.stain p ω w D (F.specKer p w D P) A Q := by
  let f (z) := (P z, P (z * α), Q (z * α^2))
  let g (t : ℝ × ℝ × ℝ) := L * F.fam.ρ * (t.1 + p.val.val * t.2.1) * t.2.2
  let v (u) := F.stain p ω w D (F.specKer p w D P) A (Q.piece (back α (-2) u))
  let m := (P.height, P.height, A.h)

  apply le_trans (b := v I.strip) _ (h.stain_mono ω w hD _ _ Q.piece_le)
  have hf (z) : f z ∈ Icc 0 m :=
    ⟨⟨P.nonneg _, P.nonneg _, Q.nonneg _⟩,
      P.le_height _, P.le_height _, (hq _).trans (A.profile_le _)⟩
  have emp : 0 ≤ v ∅ :=
    ω.len.gap_nonneg (F.localLS w ω hD A) _
  refine cell_integral_le I.measurableSet_strip
    (w := Z.R) (f := f) (g := g) (v := v)
    ?_ hf (by unfold g; fun_prop)
    (fun z => (Real.exp_pos _).le) (on_strip I Z.continuous_R) emp ?_ ?_
  · exact P.measurable.prodMk ((P.measurable.comp (by fun_prop)).prodMk
      (Q.measurable.comp (by fun_prop)))
  · intro s t hs ht dst
    apply (h.stain_supermod ω w hD _ _ _ _).trans
    have ms := measurableSet_back α (-2) hs
    have mt := measurableSet_back α (-2) ht
    rw [union_piece _ ms mt, inf_piece _ ms mt (dst.preimage _),
      h.stain_zero ω w hD, add_zero]
    exact le_rfl
  · rintro u hu us ⟨a,b,c⟩ ⟨⟨ha,hb,hc⟩,a',b',c'⟩ hu'
    apply le_trans _ (h.three ω w hD I dur hu high ha hb hc c'
      (add_le_add (add_le_add a' b') c')
      (fun z hz => (hu' z hz).1)
      (fun z hz => (hu' z hz).2.1)
      (fun z hz => (hu' z hz).2.2))
    rw [inter_eq_left.mpr us]
    dsimp [g]
    exact le_of_eq (by ring)

end Prefull
end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
