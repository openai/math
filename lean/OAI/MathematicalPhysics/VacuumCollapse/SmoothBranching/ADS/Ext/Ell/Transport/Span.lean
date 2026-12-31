module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TransportK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TransportCovK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.High
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllCRTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Descending supported linear operators

Forget requested finer support, weighted norms and motions briefly.
Given real operators with a priori (unweighted) price bounds at all
finite orders including zero, at a bandwidth threshold or higher,
construct K-linear operators compatible with readings, across such
bandwidths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open EE.Spot Ultra ZoomCalc Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable [Zoom] {W : Hy (Set (V 4))} {L : Hy Op} {g : Hy FieldM} {fee floor : ℝ}

/-- Unweighted global estimate at a finite order. -/
def Tune {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℝ}
    (k : ℕ) (p : ℝ) (hw : 0 ≤ w) (f : Hy (V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), Key thin k (note hw) (stepR p) f x

def Input (W : Hy (Set (V 4))) (f : Hy FieldV) : Prop :=
  Ev (SourceV f ∧ Function.support f ⊆ W)

structure Span (W : Hy (Set (V 4))) (g : Hy FieldM) (L : Hy Op) (floor fee : ℝ) : Prop where
  nonneg : 0 ≤ floor
  region : Ev (Region W)
  solves {f : Hy FieldV} : Input W f →
    Ev (SourceM (L f) ∧ Function.support (L f) ⊆ W ∧ divDen g (L f) = f)
  tune {f : Hy FieldV} {w k p} {hw : 0 ≤ w} :
    Input W f → floor ≤ w → Tune k p hw f → Tune k (p - fee) hw (L f)

def Compatible (W : Hy (Set (V 4))) (L : Hy Op) (Kop : KOp) : Prop :=
  ∀ {f : Hy FieldV} {F : KFieldV} {S}, Input W f → ModelsOn F f Set.univ →
    ModelsOn S (L f) Set.univ → Kop F = S

namespace Input

variable {f : Hy FieldV} (hf : Input W f)
omit [Zoom]
include hf

lemma cd : Ev (ContDiff ℝ ∞ f) := hf.mono fun h => h.1.cd

lemma at_now : Ev (∀ x, f (now x) = f x) :=
  hf.mono fun h x => by rw [now_shift]; exact h.1.time _ _

lemma off {x : Hy (V 4)} (hx : Ev (x ∉ sourceAnn)) :
    Ev (f =ᶠ[nhds x] fun _ => 0) := by
  filter_upwards [hf, hx] with i hf hx
  have hc : IsClosed sourceAnn := isClosed_Icc.preimage Ax.continuous_srad
  exact (hc.isOpen_compl.eventually_mem hx).mono fun y hy =>
    not_ne_iff.mp fun hn => hy (hf.1.support hn)

lemma linear {f' : Hy FieldV} (hf' : Input W f') (a b : Hy ℝ) :
    Input W (a • f + b • f') := by
  filter_upwards [hf, hf'] with i hf hf'
  have supp : Function.support (a • f + b • f') ⊆ Function.support f ∪ Function.support f' :=
    (Function.support_add _ _).trans
      (Set.union_subset_union (Function.support_const_smul_subset _ _) (Function.support_const_smul_subset _ _))
  refine ⟨⟨⟨?_, ?_, ?_⟩, (hf.1.cd.const_smul a).add (hf'.1.cd.const_smul b),
      supp.trans (Set.union_subset hf.1.support hf'.1.support)⟩,
    supp.trans (Set.union_subset hf.2 hf'.2)⟩
  · intro x t
    simp only [Pi.add_apply, Pi.smul_apply, hf.1.time x t, hf'.1.time x t]
  · intro z x
    simp only [Pi.add_apply, Pi.smul_apply, hf.1.axial, hf'.1.axial,
      Matrix.mulVec_add, Matrix.mulVec_smul]
  · intro x
    simp only [Pi.add_apply, Pi.smul_apply, hf.1.rev, hf'.1.rev,
      Matrix.mulVec_add, Matrix.mulVec_smul]

end Input

variable {f : Hy FieldV} {F : KFieldV} {w p : ℝ}

lemma Input.tune (hf : Input W f) {hw : 0 ≤ w} {k : ℕ}
    (h : ∀ x : Hy (V 4), Moderate ‖x‖ → Key thin k (note hw) (stepR p) f x) :
    Tune k p hw f := by
  intro x
  by_cases hx : Ev (x ∈ sourceAnn)
  · have hb := hx.mono fun h => ann_belt h
    have j := h (now x) ((now_bound hb).mono (Budget.base_le _))
    exact (j.comp ((jet_now hb).mono_budget (Budget.base_le _))).congr
      (hf.at_now.mono fun h => .of_forall fun y => (h y).symm)
  · exact Key.zero.congr (hf.off (ev_not.mpr hx))

lemma Input.tune_zero (hf : Input W f) (hm : ModelsOn F f Set.univ)
    (hp : ∀ x, Price p (F x)) (hw : 0 ≤ w) : Tune 0 p hw f := by
  refine hf.tune fun _ hx => Key.mk
    (hf.cd.mono fun h => (h.of_le (by simp)).contDiffAt) fun j hj => ?_
  obtain rfl := Nat.eq_zero_of_le_zero hj
  have h := hm (Set.mem_univ _) hx.reads_ofZ
  simpa using h.price_norm_iff.mp (hp _)

lemma Span.shadow_price (h : Span W g L floor fee)
    (hf : Input W f) (hm : ModelsOn F f Set.univ)
    (hp : ∀ x, Price p (F x))
    {S : KFieldM} (hs : ModelsOn S (L f) Set.univ) (x) : Price (p - fee) (S x) := by
  obtain ⟨xr, hx⟩ := exists_reads x
  exact (hs (Set.mem_univ _) hx).price_norm_iff.mpr
    (h.tune hf le_rfl (hf.tune_zero hm hp h.nonneg) xr).val

/-- Graph used to descend. -/
def Paired (W : Hy (Set (V 4))) (L : Hy Op) (F : KFieldV) (S : KFieldM) : Prop :=
  ∃ f : Hy FieldV, Input W f ∧ ModelsOn F f Set.univ ∧ ModelsOn S (L f) Set.univ

lemma Paired.linear : ∀ {F S}, Paired W L F S → ∀ {F' S'}, Paired W L F' S' →
    ∀ (a b : K), Paired W L (a • F + b • F') (a • S + b • S') := by
  rintro F S ⟨f, hf, hm, hs⟩ F' S' ⟨f', hf', hm', hs'⟩ a b
  obtain ⟨ar, ha⟩ := exists_reads a
  obtain ⟨br, hb⟩ := exists_reads b
  refine ⟨_, hf.linear hf' ar br, fun _ hx _ hr =>
    (ha.smul (hm hx hr)).add (hb.smul (hm' hx hr)), ?_⟩
  simp only [map_add, map_smul]
  exact fun _ hx _ hr => (ha.smul (hs hx hr)).add (hb.smul (hs' hx hr))

lemma Span.exists_compatible (h : Span W g L floor fee) : ∃ Kop, Compatible W L Kop := by
  refine (extend_relation (R := K) (Paired W L) (fun _ _ h _ _ h' => h.linear h') ?_).imp ?_
  · rintro S ⟨f, hf, hm, hs⟩
    funext x
    by_contra ne
    obtain ⟨p, hp⟩ := exists_low (show S x ≠ 0 from ne)
    have := (h.shadow_price hf hm (p := p + 1 + fee) (fun _ => .zero) hs x).le hp
    linarith
  · intro Kop hk f F S hf hm hs
    exact hk _ _ ⟨_, hf, hm, hs⟩

lemma Input.uniform (hf : Input W f) (hm : ModelsOn F f Set.univ) :
    ∃ q, ∀ x, Price q (F x) := by
  have max : Ev (∃ y, ‖y‖ ≤ 5 ∧ ∀ x, ‖f x‖ ≤ ‖f y‖) := by
    filter_upwards [hf] with i hf
    obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall (0 : V 4) 5).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr (by norm_num)) hf.1.cd.continuous.norm.continuousOn
    refine ⟨y, mem_closedBall_zero_iff.mp hy, fun x => ?_⟩
    by_cases hx : f x = 0
    · simp [hx]
    · have : f (now x) = f x := by rw [now_shift]; exact hf.1.time _ _
      rw [← this]
      exact hmax (mem_closedBall_zero_iff.mpr
        ((norm_now x).trans ((hf.1.support hx).2.trans (by norm_num))))
  obtain ⟨y, hy⟩ := ev_exists.mp max
  have h : Moderate ‖y‖ :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hy.mono fun h => h.1)).trans (.const _)
  have e := hm (Set.mem_univ _) h.reads_ofZ
  obtain ⟨q, hq⟩ := exists_price (F (ofZ _ y))
  refine ⟨q, fun x => ?_⟩
  obtain ⟨xr, hx⟩ := exists_reads x
  apply (hm (Set.mem_univ _) hx).price_norm_iff.mpr
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (hy.mono fun h => h.2 xr))
    (e.price_norm_iff.mp hq)

open OfScientific

lemma reads_scientific (m : ℕ) (s : Bool) (e : ℕ) :
    Reads (ofScientific m s e : K) (ofScientific m s e) := by
  have h := Reads.real ((ofScientific m s e : ℚ) : ℝ)
  rwa [map_ratCast, Rat.cast_ofScientific, Rat.cast_ofScientific] at h

lemma hull_ann [AxK.Theory] (h : Ev (Region W)) : hull W ⊆ kSourceAnn := by
  rintro x ⟨xr, hx, hr⟩
  have e := AxK.model_srad (Set.mem_univ _) hx
  have m := (h.and hr).mono fun h => h.1.radial _ h.2
  exact ⟨(reads_scientific ..).le e (m.mono fun h => h.1), e.le (.ofNat 4) (m.mono fun h => h.2)⟩

variable [TransferTheory]

lemma Input.tunes (hf : Input W f) (hm : MatchesV F f)
    (hF : KSourceV w F) (hp : ∀ x, Price p (F x)) (hw : 0 ≤ w) (k) :
    Tune k p hw f := by
  apply hf.tune
  intro x hx
  have hr := TransferTheory.rate_of_hol
    (fun _ _ => hm.models (Set.mem_univ _)) (fun _ _ => hm.tame (Set.mem_univ _))
    (hF.hol (ofZ _ x)) (fun _ _ => hp _)
  exact (rate_iff hw).mp hr mem_disc_self hx.reads_ofZ k

lemma Span.realize [AxK.Theory] [CRToolsTheory] (h : Span W g L floor fee)
    {Kop : KOp} (hk : Compatible W L Kop)
    (hf : Input W f) (hm : MatchesV F f)
    (hF : KSourceV w F) (hw : floor ≤ w) :
    MatchesM (Kop F) (L f) ∧ KSourceM w (Kop F) ∧ Function.support (Kop F) ⊆ hull W := by
  obtain ⟨p, hp⟩ := hf.uniform hm.models
  have hw' := h.nonneg.trans hw
  have hr : RateZ (L f) (Set.univ : Set (KV 4)) (p - fee) w :=
    (rate_iff hw').mpr fun _ _ _ _ k =>
      h.tune hf hw (hf.tunes hm hF hp hw' k) _
  have hs := hr.tame.models_shadowZ (B := KMat 4 4)
  rw [hk hf hm.models hs]
  have he := h.solves hf
  have hd := he.mono fun h => h.1
  have hu : Function.support (shadowZ (KV 4) (KMat 4 4) (L f)) ⊆ hull W := by
    intro x hx
    obtain ⟨xr, hr⟩ := exists_reads x
    refine ⟨_, hr, ?_⟩
    have ne : Ev (L f xr ≠ 0) := ev_not.mpr fun hz => hx ((hs (Set.mem_univ _) hr).eq .zero hz)
    exact (he.and ne).mono fun h => h.1.2.1 h.2
  refine ⟨⟨hd, hs, hr.tame⟩, ⟨hs.symM (hd.mono fun h => h.toSymM), ⟨_, hs⟩, ?_,
    hu.trans (hull_ann h.region)⟩, hu⟩
  exact fun _ => RateZ.hol_shadowZ (fun _ _ => hr (Set.mem_univ _))

omit [TransferTheory] in
/-- Parameterized smooth model-fitting lemma. Given a family of K fields
that lifts jointly and per-parameter witnesses for countably many raw
conditions on representatives, have both simultaneously. Here fields
on the entire `KV 4`. Can put multiple fields in a product. -/

lemma model_fit {P R : Type} [Reps P R] {U : Set P}
    {A E : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Reps A E] [RepsCart A E]
    {F : P → KV 4 → A} (hF : LiftsOn (Function.uncurry F) (U ×ˢ Set.univ))
    (C : Hy (R → ℕ → (V 4 → E) → Prop))
    (hc : ∀ t ∈ U, ∀ tr : Hy R, Reads t tr → ∃ f : Hy (V 4 → E),
      ModelsOn (F t) f Set.univ ∧ ∀ n : ℕ, Ev (C tr n f)) :
    ∃ Z : Hy (R → V 4 → E), ∀ t ∈ U, ∀ tr : Hy R, Reads t tr →
      ModelsOn (F t) (Z tr) Set.univ ∧ ∀ n : ℕ, Ev (C tr n (Z tr)) := by
  obtain ⟨m, hm⟩ := hF
  let B : Hy (R → ℕ → (V 4 → E) → Prop) := fun s n f =>
    C s n f ∧ ∀ x, |‖x‖| ≤ stepR (-n) → |‖f x - m (s, x)‖| < stepR n
  let Z : Hy (R → V 4 → E) := fun s => Render.pick UIdx.index (B s)
  refine ⟨Z, fun t ht s hs => ?_⟩
  obtain ⟨f, hf, he⟩ := hc t ht s hs
  have M : ModelsOn (F t) (fun x => m (s, x)) Set.univ :=
    fun _ hu _ hx => hm ⟨ht, hu⟩ (hs.pair hx)
  have bf (n : ℕ) : Ev (B s n f) := by
    refine ev_and.mpr ⟨he n, ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_⟩
    have h := (moderate_iff.mpr ⟨_, hx⟩).reads_ofZ (A := KV 4)
    have l := hf (Set.mem_univ _) h
    have r := M (Set.mem_univ _) h
    exact flat_iff.mp ((l.flat_norm_sub_iff r).mpr rfl) n
  have bz (n : ℕ) : Ev (B s n (Z s)) := by
    refine Render.pick_ev (P := B s) (fun n => ev_index (n+1)) (fun n => ?_) n
    exact ev_exists.mpr ⟨f, (eventually_all_finite (Set.finite_Iic n)).mpr fun k _ => bf k⟩
  refine ⟨fun _ hu _ hx => (M hu hx).of_flat_norm (flat_iff.mpr fun p => ?_),
    fun n => (bz n).mono fun h => h.1⟩
  obtain ⟨q, hq⟩ := moderate_iff.mp hx.moderate_norm
  obtain ⟨n, hn⟩ := exists_nat_gt (max p (-q))
  obtain ⟨hp, hn⟩ := max_lt_iff.mp hn
  filter_upwards [bz n, hq, stepR_lt hp, stepR_lt (neg_lt.mp hn)]
    with i hb hx hp hq using (hb.2 _ (hx.trans hq.le)).trans hp

section
omit [TransferTheory]

lemma Span.model_replace (h : Span W g L floor fee) {f' : Hy FieldV} {S : KFieldM}
    (hf : Input W f) (hm : ModelsOn F f Set.univ)
    (hf' : Input W f') (hm' : ModelsOn F f' Set.univ)
    (hs : ModelsOn S (L f) Set.univ) :
    ModelsOn S (L f') Set.univ := by
  have hd : Input W (f' - f) := by
    simpa [sub_eq_add_neg] using hf'.linear hf 1 (-1)
  have he : ModelsOn (0 : KFieldV) (f' - f) Set.univ := by
    intro x hx _ hr
    simpa using (hm' hx hr).sub (hm hx hr)
  intro _ hx xr hr
  refine (hs hx hr).of_flat_norm ?_
  have est (p : ℝ) : ‖L f' xr - L f xr‖ ≲[thin] stepR p := by
    simpa using (h.tune hd le_rfl
      (hd.tune_zero he (p := p + fee) (fun _ => .zero) h.nonneg) xr).val
  have r := (Moderate.of_thin (est 0)).reads
  exact r.flat_iff.mpr (zero_of_price (fun p => r.price_iff.mpr (est p)))

lemma Span.lifts (h : Span W g L floor fee) {P R : Type} [Reps P R] {U : Set P}
    {F : P → KFieldV} {S : P → KFieldM} (hp : ∀ t ∈ U, Paired W L (F t) (S t))
    (hF : LiftsOn (Function.uncurry F) (U ×ˢ Set.univ)) :
    LiftsOn (Function.uncurry S) (U ×ˢ Set.univ) := by
  have hh := model_fit hF (fun _ _ f => SourceV f ∧ Function.support f ⊆ W) (fun t ht _ _ => by
    obtain ⟨f, hf, hm, -⟩ := hp t ht
    exact ⟨f, hm, fun _ => hf⟩)
  obtain ⟨Z, hz⟩ := hh
  refine ⟨fun p => L (Z p.1) p.2, ?_⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩ p hr
  obtain ⟨f, hf, hm, hs⟩ := hp _ ht
  obtain ⟨hm', hf'⟩ := hz _ ht p.1 hr.fst
  exact h.model_replace hf hm (hf' 0) hm' hs hx hr.snd
end

omit [TransferTheory] in
lemma Span.arc [ArcTheory] (h : Span W g L floor fee)
    {F : K → KFieldV} {S : K → KFieldM} (hp : ∀ t ∈ delta, Paired W L (F t) (S t))
    (ha : ∀ x, Arc fun t => F t x) (x) :
    Arc fun t => S t x := by
  apply arc_of_linear ha
  · intro t ht
    obtain ⟨_, hf, hm, -⟩ := hp t ht
    exact hf.uniform hm
  intro p
  refine ⟨p + fee, fun n t u c ht hu _ he => ?_⟩
  have m (s : Finset (Fin n)) :
      Paired W L (F t - ∑ j ∈ s, c j • F (u j)) (S t - ∑ j ∈ s, c j • S (u j)) := by
    induction s using Finset.induction with
    | empty => simpa using hp t ht
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, sub_add_eq_sub_sub_swap,
        sub_add_eq_sub_sub_swap]
      simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using
        ih.linear (hp _ (hu j)) 1 (-c j)
  obtain ⟨_, hf, hm, hs⟩ := m Finset.univ
  simpa using h.shadow_price hf hm (p := p + fee) (by simpa using he) hs x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
