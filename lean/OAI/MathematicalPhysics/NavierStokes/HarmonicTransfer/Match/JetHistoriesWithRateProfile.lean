module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp
import OAI.Analysis.AsymptoticField.Hahn
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Compact
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.JetScale


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Match

open Analysis.AsymptoticField Set Filter Slot
open scoped Topology FastNormed FastCol

variable [Scale]

@[expose] public section

variable {s : 𝓡}

/-- A rate as encountered in this solver. -/
structure Profile (rate : 𝓡 → ℝ) : Prop where
  pos : ∀ t, 0 < rate t
  mono : Monotone rate
  upper : ∃ b, ∀ t, rate t ≤ b

lemma Profile.const {r} (hr : 0 < r) : Profile (fun _ => r) :=
  ⟨fun _ => hr, monotone_const, r, fun _ => le_rfl⟩

/-- Open prefix. -/
structure Region (S : Set 𝓡) : Prop where
  isOpen : IsOpen S
  lower : IsLowerSet S

theorem Region.univ : Region univ := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩

theorem Region.collar [Params] : Region collar :=
  ⟨collar_open, fun _ _ h hs => collar_lower hs h⟩

lemma profile_rho : Profile rhoS := ⟨rhoS_pos, rhoS_mono, _, rhoS_le⟩

lemma profile_pre : Profile rhoPre := ⟨rhoPre_pos, rhoPre_mono, _, rhoPre_le⟩

lemma profile_rapid [Params] [FarApart] : Profile rapid :=
  ⟨rapid_pos, rapid_mono, _, rapid_max⟩

omit [Scale] in
lemma emitRate_pos : 0 < emitRate := Real.exp_pos _

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {S T : Set 𝓡} {rate rate' : 𝓡 → ℝ} {A B : ℝ}
  {f g : 𝓡 → Y} {start : 𝓡}

/-- A history with the indicated jet bounds. -/
structure Pulse (S : Set 𝓡) (rate : 𝓡 → ℝ) (f : 𝓡 → Y) (A : ℝ) : Prop where
  reg : RegularOn f S
  jet : ∀ ⦃s⦄, s ∈ S → JetBound (steps (rate s)) f s A

theorem Allowed.pulse (h : Allowed f S start rate A) : Pulse S rate f A :=
  ⟨h.reg, fun _ hs => h.jet hs⟩

theorem cds_left (hf : RegularAt f s) (hg : RegularAt g s) (he : ∀ t ≤ s, f t = g t)
    (vs) : cds univ vs f s = cds univ vs g s :=
  tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[<] s)
    (hf.cds vs).diff.continuousAt.continuousWithinAt
    (hg.cds vs).diff.continuousAt.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun _ ht =>
      cds_congr_nhds ((gt_mem_nhds ht).mono fun _ hu => he _ hu.le) vs)

theorem jet_left {P} (hf : RegularAt f s) (he : ∀ t ≤ s, f t = g t)
    (hg : JetBound P g s A) : JetBound P f s A :=
  ⟨hf, fun vs hv => (cds_left hf hg.reg he vs).symm ▸ hg.bound vs hv⟩

theorem jet_left_zero {P} (hf : RegularAt f s) (he : ∀ t ≤ s, f t = 0) (hA : 0 ≤ A) :
    JetBound P f s A :=
  jet_left hf he (.zero hA)

theorem deriv_left (hf : RegularAt f s) (hg : RegularAt g s) (he : ∀ t ≤ s, f t = g t) :
    deriv f s = deriv g s := by
  simpa only [cds, dirDerivWithin_as_smul_deriv, one_smul] using cds_left hf hg he [1]

theorem deriv_left_zero (hf : RegularAt f s) (he : ∀ t ≤ s, f t = 0) : deriv f s = 0 := by
  simpa using deriv_left hf (RegularAt.const 0) he

theorem deriv_of_jet {r} (hr : 0 < r) (h : JetBound (steps r) f s A) :
    ‖deriv f s‖ ≤ r * A := by
  simpa [dirDerivWithin_as_smul_deriv,
    mul_comm] using (h.map.dirDerivWithin_ball (inv_pos.mpr hr) 1).norm

namespace Pulse

theorem allowed (hf : Pulse S rate f A) (he : ∀ s ≤ start, f s = 0) :
    Allowed f S start rate A :=
  ⟨hf.reg, he _, fun ht => hf.jet ht⟩

theorem norm (hf : Pulse S rate f A) (hs : s ∈ S) : ‖f s‖ ≤ A :=
  (hf.jet hs).norm

theorem der (hf : Pulse S rate f A) (hs : s ∈ S) (hr : 0 < rate s) :
    ‖deriv f s‖ ≤ rate s * A :=
  deriv_of_jet hr (hf.jet hs)

theorem regAt (hf : Pulse S rate f A) (hs : s ∈ S) : RegularAt f s :=
  (hf.jet hs).reg

theorem restrict (hf : Pulse S rate f A) (h : T ⊆ S) : Pulse T rate f A :=
  ⟨hf.reg.mono h, fun _ ht => hf.jet (h ht)⟩

theorem mono (hf : Pulse S rate f A) (h : A ≤ B) : Pulse S rate f B :=
  ⟨hf.reg, fun _ hs => (hf.jet hs).mono h⟩

theorem faster (hf : Pulse S rate f A) (hr : ∀ s, 0 < rate s)
    (h : ∀ s ∈ S, rate s ≤ rate' s) : Pulse S rate' f A :=
  ⟨hf.reg, fun _ hs => (hf.jet hs).mono_set (steps_sub (hr _) (h _ hs))⟩

theorem congr (hf : Pulse S rate f A) (hs : IsOpen S) (he : EqOn g f S) :
    Pulse S rate g A :=
  ⟨hf.reg.congr he, fun _ ht =>
    (hf.jet ht).congr (eventually_of_mem (hs.mem_nhds ht) he)⟩

theorem zero : Pulse S rate (fun _ => (0 : Y)) 0 :=
  ⟨.const _, fun _ _ => .zero le_rfl⟩

variable [ModelVectorSpace Y Y₀]

theorem tighten (hf : Pulse S rate f A) (hs : Region S) (hr : Profile rate)
    (hb : ∀ t ∈ S, ‖f t‖ ≤ B) : Pulse S rate f B := by
  refine ⟨hf.reg, fun s h => ?_⟩
  have hi : Iic s ⊆ S := fun _ ht => hs.lower ht h
  exact hf.reg.interp hs.isOpen hi (.of_isLowerSet (isLowerSet_Iic s))
    (fun _ ht => (hf.jet (hi ht)).mono_set (steps_sub (hr.pos _) (hr.mono ht)))
    (fun _ ht => hb _ (hi ht)) _ self_mem_Iic

theorem add (hf : Pulse S rate f A) (hg : Pulse S rate g B) :
    Pulse S rate (fun t => f t + g t) (max A B) :=
  ⟨hf.reg.add hg.reg, fun _ hs => (hf.jet hs).add (hg.jet hs)⟩

theorem sub (hf : Pulse S rate f A) (hg : Pulse S rate g B) :
    Pulse S rate (fun t => f t - g t) (max A B) :=
  ⟨hf.reg.sub hg.reg, fun _ hs => (hf.jet hs).sub (hg.jet hs)⟩

theorem smul (hf : Pulse S rate f A) (c : 𝓡) :
    Pulse S rate (fun t => c • f t) (‖c‖ * A) :=
  ⟨(RegularOn.const c).smul hf.reg, fun _ hs => (JetBound.const c).smul (hf.jet hs)⟩

theorem limit {F : ℕ → 𝓡 → Y} (h : ∀ n, Pulse S rate (F n) A)
    (hs : Region S) (hr : Profile rate) (ht : TendstoUniformlyOn F f atTop S) :
    Pulse S rate f A := by
  obtain ⟨b, hb⟩ := hr.upper
  have hp : steps b ∈ 𝓝 0 :=
    Metric.mem_nhds_iff.mpr ⟨_, inv_pos.mpr ((hr.pos 0).trans_le (hb 0)),
      fun _ hw => (mem_ball_zero_iff.mp hw).le⟩
  obtain ⟨hf, -, hd⟩ := regularOn_limit_cjet hs.isOpen hp (.of_isLowerSet hs.lower)
    (fun n => (h n).reg)
    (fun n _ hx => ((h n).jet hx).mono_set (steps_sub (hr.pos _) (hb _))) ht
  exact ⟨hf, fun _ hx =>
    ⟨hf.regAt (hs.isOpen.mem_nhds hx), fun vs hv =>
      le_of_tendsto (((hd vs).tendsto_at hx).norm)
        (Eventually.of_forall fun n => ((h n).jet hx).bound vs hv)⟩⟩

end Pulse

/-! ## Box property -/

variable [ModelVectorSpace Y Y₀]

theorem Allowed.add (hf : Allowed f S start rate A) (hg : Allowed g S start rate A) :
    Allowed (fun t => f t + g t) S start rate A :=
  ((hf.pulse.add hg.pulse).mono (max_le le_rfl le_rfl)).allowed fun _ ht => by
    rw [hf.early ht, hg.early ht, add_zero]

theorem Allowed.smul (hf : Allowed f S start rate A) {c : 𝓡} (h : ‖c‖ * A ≤ B) :
    Allowed (fun t => c • f t) S start rate B :=
  ((hf.pulse.smul c).mono h).allowed fun _ ht => by rw [hf.early ht, smul_zero]

theorem padded_box (hs : Region S) (hr : Profile rate) (ha : 0 ≤ A) :
    IsBox {f : History Y | Allowed f S start rate A ∧ ∀ t, t ∉ S → f t = 0} where
  zero := ⟨.zero ha, fun _ _ => rfl⟩
  add f g hf hg := ⟨hf.1.add hg.1, fun t ht => by
    change f t + g t = 0
    rw [hf.2 t ht, hg.2 t ht, add_zero]⟩
  smul c f hc hf := ⟨hf.1.smul (mul_le_of_le_one_left ha hc), fun t ht => by
    change c • f t = 0
    rw [hf.2 t ht, smul_zero]⟩
  isBounded := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨A, fun f hf => BoundedContinuousFunction.norm_le_of_nonempty.mpr fun t => ?_⟩
    by_cases ht : t ∈ S
    · exact hf.1.norm ht
    · simpa only [hf.2 t ht, norm_zero] using ha
  isClosed := by
    apply isSeqClosed_iff_isClosed.mp
    intro F f h ht
    have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
    have hp := Pulse.limit (fun n => (h n).1.pulse) hs hr hu.tendstoUniformlyOn
    have hz {s} (he : ∀ n, F n s = 0) : f s = 0 :=
      isClosed_singleton.mem_of_tendsto (hu.tendsto_at _) (Eventually.of_forall he)
    exact ⟨hp.allowed (fun _ hs => hz fun n => (h n).1.early hs),
      fun s hs => hz fun n => (h n).2 s hs⟩

theorem univ_box (hr : Profile rate) (ha : 0 ≤ A) :
    IsBox {f : History Y | Allowed f univ start rate A} := by
  simpa using padded_box (Y := Y) (start := start) .univ hr ha

section trial

variable [Params] {d : ℕ}

theorem Slow.box : IsBox {x : Slow d | x.OK} := by
  have eq : {x : Slow d | x.OK} =
      ({f : Port d | Allowed f univ onset rhoS retAmp} ×ˢ
      ({f : Port d | Allowed f univ onset rhoPre retAmp} ×ˢ
        {f : Port d | Allowed f univ 0 (fun _ => emitRate) emitAmp})) ∩
      {x : Slow d | ∀ s, Early (term s) → x.pre s = x.ret s} :=
    Set.ext fun _ =>
      ⟨fun h => ⟨⟨h.ret, h.pre, h.emit⟩, fun _ => h.seam⟩,
       fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2 _⟩⟩
  rw [eq]
  apply ((univ_box profile_rho (Real.exp_pos _).le).prod
    ((univ_box profile_pre (Real.exp_pos _).le).prod
      (univ_box (.const emitRate_pos) (Real.exp_pos _).le))).inter_closed
  · exact {
      zero := fun _ _ => rfl
      add := fun _ _ hf hg s hs => congrArg₂ (· + ·) (hf s hs) (hg s hs)
      smul := fun c _ _ hf s hs => congrArg (c • ·) (hf s hs)
    }
  · simp_rw [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_eq
        ((continuous_eval_const s).comp continuous_snd.fst)
        ((continuous_eval_const s).comp continuous_fst)

theorem Kick.box [FarApart] : IsBox {x : Kick d | x.OK} := by
  let B (amp) :=
    {f : Port d | Allowed f collar kick rapid amp ∧ ∀ t, t ∉ collar → f t = 0}
  have eq : {x : Kick d | x.OK} = B retAmp ×ˢ B extraAmp :=
    Set.ext fun _ =>
      ⟨fun h => ⟨⟨h.ret, fun _ hs => (h.outside hs).1⟩, h.emit, fun _ hs => (h.outside hs).2⟩,
       fun h => ⟨h.1.1, h.2.1, fun hs => ⟨h.1.2 _ hs, h.2.2 _ hs⟩⟩⟩
  rw [eq]
  exact (padded_box .collar profile_rapid (Real.exp_pos _).le).prod
    (padded_box .collar profile_rapid (Real.exp_pos _).le)

theorem Trial.box [FarApart] : IsBox {x : Trial d | x.OK} := by
  have eq : {x : Trial d | x.OK} = {x | x.OK} ×ˢ {x | x.OK} :=
    Set.ext fun _ => ⟨fun h => ⟨h.slow, h.fast⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [eq]
  exact Slow.box.prod Kick.box

end trial

/-! ## Padding to bounded continuous histories -/

def pad (S : Set 𝓡) (f : 𝓡 → Y) : History Y :=
  Classical.epsilon fun g => ⇑g = S.indicator f

/-- The padding worked: preserves data on `S`, zero off it. -/
structure Padded (S : Set 𝓡) (f : 𝓡 → Y) : Prop where
  eq : ∀ ⦃s⦄, s ∈ S → pad S f s = f s
  out : ∀ ⦃s⦄, s ∉ S → pad S f s = 0

omit [Model Y Y₀] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] in
theorem padded (hs : IsClopen S) (hc : ContinuousOn f S)
    (hb : ∀ s ∈ S, ‖f s‖ ≤ A) : Padded S f := by
  have cont : Continuous (S.indicator f) :=
    continuous_indicator (by simp [hs]) (hs.isClosed.closure_eq.symm ▸ hc)
  have bd (s) : ‖S.indicator f s‖ ≤ max A 0 := by
    by_cases h : s ∈ S
    · simpa [h] using (hb s h).trans (le_max_left _ 0)
    · simp [h]
  have eq : ⇑(pad S f) = S.indicator f :=
    Classical.epsilon_spec (p := fun g : History Y => ⇑g = S.indicator f)
       ⟨.ofNormedAddCommGroup _ cont _ bd, rfl⟩
  constructor <;> intro s h <;> simp [eq, h]

omit [ModelVectorSpace Y Y₀]

theorem Pulse.padded (hf : Pulse S rate f A) (hs : IsClopen S) : Padded S f :=
  Match.padded hs hf.reg.continuousOn fun _ ht => hf.norm ht

theorem Pulse.pad (hf : Pulse S rate f A) (hs : IsClopen S) :
    Pulse S rate (pad S f) A :=
  hf.congr hs.isOpen (fun _ ht => (hf.padded hs).eq ht)

theorem Allowed.pad (hf : Allowed f S start rate A) (hs : IsClopen S) :
    Allowed (pad S f) S start rate A := by
  apply (hf.pulse.pad hs).allowed
  intro t ht
  by_cases h : t ∈ S
  · exact ((hf.pulse.padded hs).eq h).trans (hf.early ht)
  · exact (hf.pulse.padded hs).out h

omit [Model Y Y₀]

theorem disc_pad [IsUltrametricDist Y] [CompleteSpace Y] {f : 𝓡 → 𝓡 → Y}
    (hp : ∀ z, ‖z‖ < 1 → Padded S (f z))
    (h : ∀ s ∈ S, Disc (fun z => f z s)) :
    Disc (fun z => pad S (f z)) := by
  refine (History.disc_iff _).mpr fun s => ?_
  by_cases hs : s ∈ S
  · exact (h s hs).congr fun z hz => ((hp z hz).eq hs).symm
  · exact (Disc.const 0).congr fun z hz => ((hp z hz).out hs).symm

end

/-! ## Linear continuation -/

variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {P S : Set 𝓡} {r A B : ℝ}

/-- Prefix with countable exhaustion. -/
@[expose] public def Cut (P : Set 𝓡) : Prop :=
  ∃ t : ℕ → 𝓡, Monotone t ∧ ∀ s, s ∈ P ↔ ∃ n, s ≤ t n

public lemma Cut.lower (hp : Cut P) : IsLowerSet P := by
  obtain ⟨t, _, he⟩ := hp
  intro x y hy hx
  obtain ⟨n, h⟩ := (he x).mp hx
  exact (he y).mpr ⟨n, hy.trans h⟩

public lemma Cut.nonempty (hp : Cut P) : P.Nonempty := by
  obtain ⟨t, _, he⟩ := hp
  exact ⟨_, (he _).mpr ⟨0, le_rfl⟩⟩

public lemma Cut.point (t) : Cut (Iic t) :=
  ⟨fun _ => t, monotone_const, fun _ => by simp⟩

namespace Cut

variable {f : 𝓡 → Y}

private lemma brake (x d : 𝓡) (hd : 0 < d) {q : ℝ} (hn : ‖d‖ = q⁻¹) :
    ∃ c, Regular c ∧ (∀ s, PositiveOrderJetBound (steps q) c s (steps q)) ∧
      (∀ s, c s ≤ x) ∧ (∀ s ≤ x, c s + d = s) := by
  refine ⟨_, regular_halt (-x / d) (x - d) d,
    fun _ => jet_halt _ _ _ _ hd.ne' hn.ge, fun s => ?_, fun s hs => ?_⟩
  · have h : freeze (-x / d + s / d) ≤ 1 := (freeze_max _).trans (by norm_num)
    exact (add_le_add le_rfl (mul_le_of_le_one_left hd.le h)).trans (sub_add_cancel _ _).le
  · rw [halt, ← add_div, freeze_id
      ((div_nonpos_of_nonpos_of_nonneg (by linarith only [hs] : -x + s ≤ 0) hd.le).trans
        (by norm_num)), div_mul_cancel₀ _ hd.ne']
    abel

/-- Approximate extension via high-order Taylor sums after braking. -/
private lemma approx [ModelVectorSpace Y Y₀] {x : 𝓡} {q ε : ℝ}
    (ho : IsOpen S) (hx : Iic x ⊆ S) (hr : 0 < r) (hq : r < q)
    (hf : RegularOn f S) (hj : ∀ s ≤ x, JetBound (steps r) f s A) (he : 0 < ε) :
    ∃ g, Pulse univ (fun _ => q) g A ∧ ∀ s ≤ x, ‖g s - f s‖ ≤ ε := by
  have hp := hr.trans hq
  obtain ⟨v, hv, nv⟩ := exists_col_pos (inv_pos.mpr hr)
  obtain ⟨t, ht, nt⟩ := exists_col_pos (div_pos hr hp)
  have htv : ‖t * v‖ = q⁻¹ := by rw [norm_mul, nt, nv]; field_simp
  have hlt : ‖t‖ < 1 := nt.trans_lt ((div_lt_one hp).mpr hq)
  obtain ⟨c, hc, jc, cx, cv⟩ := brake x _ (mul_pos ht hv) htv
  have ha := (hj x le_rfl).nonneg
  let g (n : ℕ) s := ∑ k ∈ Finset.range n,
    (t ^ k / k.factorial) • cds univ (List.replicate k v) f (c s)
  have hm k : ∀ w ∈ List.replicate k v, w ∈ steps r := by
    intro w hw
    rw [(List.mem_replicate.mp hw).2]
    exact nv.le
  have hg n : Pulse univ (fun _ => q) (g n) A := by
    induction n with
    | zero => simpa [g] using (Pulse.zero (Y := Y)
        (S := univ) (rate := fun _ => q)).mono ha
    | succ n ih =>
      have p : Pulse univ (fun _ => q) (fun s =>
          cds univ (List.replicate n v) f (c s)) A :=
        ⟨(hf.cds_univ ho _).comp hc (fun _ _ => hx (cx _)), fun _ _ =>
          (((hj _ (cx _)).cds _ (hm n)).mono_set (steps_sub hr hq.le)).comp (jc _)⟩
      simp only [g, Finset.sum_range_succ]
      apply (ih.add (p.smul _)).mono
      rw [norm_div, norm_pow, norm_natCast_col (Nat.factorial_ne_zero _), div_one]
      exact max_le le_rfl (mul_le_of_le_one_left ha (pow_le_one₀ (norm_nonneg _) hlt.le))
  have htend : Tendsto (fun n : ℕ => ‖t‖ ^ n * A) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).mul_const A
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds he)).exists
  refine ⟨_, hg n, fun s hs => ?_⟩
  have seg (u) (hu : u ∈ uIcc 0 t) : c s + u • v ≤ x :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hu.2.trans (max_le ht.le le_rfl)) hv.le)).trans
      ((cv _ hs).trans_le hs)
  have h : ‖f (c s + t * v) - g n s‖ ≤ ‖t‖ ^ n * A :=
    hf.taylor_le_open ho n (fun _ hu => hx (seg _ hu))
      (fun _ hu => (hj _ (seg _ hu)).bound _ (hm n))
  rw [cv _ hs, norm_sub_rev] at h
  exact h.trans (le_of_lt hn)

variable [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)]
  [ModelNorm Y Y₀]

private lemma close {x} (hf : NearlyInternalOn f (Iic x)) (ha : 0 < A) :
    SMClosed (fun g => ∀ s ≤ x, ‖g s - f s‖ ≤ A) := by
  have hm : NearlyInternal (fun s => min s x) := NearlyInternalOn.id.min (.const _)
  have hu : NearlyInternal (fun s => f (min s x)) :=
    hf.comp hm (fun _ _ => min_le_right _ _)
  refine (SMClosed.residual hm
    (NearlyInternalOn.id.snd.sub (hu.after NearlyInternalOn.id.fst)) ha).congr fun g => ⟨?_, ?_⟩
  · intro h s hs
    simpa only [min_eq_left hs] using h s
  · exact fun h s => h _ (min_le_right _ _)

variable [∀ i, CompleteSpace (Y₀ i)]

/-- Individual exact extension by saturation. -/
private lemma extend_one_pos (hp : Cut P) (hr : 0 < r)
    (ho : IsOpen S) (hs : P ⊆ S)
    (hf : RegularOn f S) (hj : ∀ s ∈ P, JetBound (steps r) f s A) (ha : 0 < A) :
    ∃ g, Pulse univ (fun _ => r) g A ∧ EqOn g f P := by
  obtain ⟨t, ht, he⟩ := hp
  have sub n : Iic (t n) ⊆ P := fun s h => (he s).mpr ⟨n, h⟩
  obtain ⟨q, hq, qr, ql⟩ := exists_seq_strictAnti_tendsto r
  obtain ⟨b, hb, bp, bl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have qw n := inv_pos.mpr (hr.trans (qr n))
  have hc n := close (hf.ni.mono ((sub n).trans hs)) (bp n)
  obtain ⟨g, hg, gh⟩ := SMClosed.compact (fun _ => ha) qw hc (by
    intro I
    let N := I.sup id
    obtain ⟨g, hg, ge⟩ := approx ho ((sub N).trans hs) hr (qr N) hf
      (fun _ h => hj _ (sub _ h)) (bp N)
    refine ⟨g, hg.reg, fun n hn => ?_⟩
    have h : n ≤ N := Finset.le_sup (f := id) hn
    exact ⟨fun _ => (hg.jet trivial).mono_set (steps_sub
        (hr.trans (qr N)) (hq.antitone h)),
      fun _ hs' => (ge _ (hs'.trans (ht h))).trans (hb.antitone h)⟩)
  refine ⟨g, ⟨hg, fun s _ => ?_⟩, ?_⟩
  · apply JetBound.of_shrink_ball
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
    obtain ⟨n, hn⟩ := (ql.inv₀ hr.ne').eventually (lt_mem_nhds
      (mul_lt_of_lt_one_left (inv_pos.mpr hr) hv.2)) |>.exists
    exact ((gh n).1 s).mono_set (fun _ h => h.trans hn.le)
  intro s h
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  obtain ⟨n, hn⟩ := (he s).mp h
  exact ge_of_tendsto bl (eventually_atTop.mpr ⟨n, fun m hm =>
    (gh m).2 s (hn.trans (ht hm))⟩)

omit [∀ i, CompleteSpace (Y₀ i)] in
private lemma closed (hp : Cut P) :
    SMClosed (fun g : 𝓡 → Y => ∀ s ∈ P, g s = 0) := by
  obtain ⟨t, ht, he⟩ := hp
  obtain ⟨b, _, bp, bl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  refine (SMClosed.all (fun n => close (x := t n) (NearlyInternalOn.const (0 : Y)) (bp n))).congr
    (fun g => ⟨?_, ?_⟩)
  · intro h s hs
    obtain ⟨n, hn⟩ := (he s).mp hs
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    exact ge_of_tendsto bl (eventually_atTop.mpr ⟨n, fun m hm => h m s (hn.trans (ht hm))⟩)
  · intro h n s hs
    simpa [h s ((he s).mpr ⟨n, hs⟩)] using (bp n).le

variable (Y) in
/-- Require matching on S, at the given global rate. -/
private def relation (r : ℝ) (S : Set 𝓡) : Submodule 𝓡 (History Y × History Y) where
  carrier := {p | (∃ A, Pulse univ (fun _ => r) p.2 A) ∧ EqOn p.2 p.1 S}
  zero_mem' := ⟨⟨_, .zero⟩, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨⟨_, hx⟩, ex⟩ ⟨⟨_, hy⟩, ey⟩
    exact ⟨⟨_, hx.add hy⟩, fun _ h => congrArg₂ (· + ·) (ex h) (ey h)⟩
  smul_mem' := by
    rintro c x ⟨⟨_, hx⟩, ex⟩
    exact ⟨⟨_, hx.smul c⟩, fun _ h => congrArg (c • ·) (ex h)⟩

omit [∀ i, CompleteSpace (Y₀ i)] in
private lemma pulse {x y} (hr : 0 < r) (h : (x, y) ∈ relation Y r S) :
    Pulse univ (fun _ => r) y ‖y‖ :=
  h.1.choose_spec.tighten .univ (.const hr) (fun _ _ => y.norm_coe_le_norm _)

private def history (hf : Pulse univ (fun _ => r) f A) : History Y :=
  .ofNormedAddCommGroup _
    (continuousOn_univ.mp hf.reg.continuousOn) _ (fun _ => hf.norm trivial)

private lemma spherical (hr : 0 < r)
    (hc : SMClosed (fun g : 𝓡 → Y => ∀ s ∈ S, g s = 0)) :
    Spherical {y | (0, y) ∈ relation Y r S} := by
  intro c R B hf hR hB hb h
  obtain ⟨g, hg, j, e, gh⟩ := hc.nest (f := fun i => (c i : 𝓡 → Y)) (inv_pos.mpr hr) hB hR
    (fun i =>
      let p := (pulse hr (hf i)).mono (hb i)
      ⟨p.reg, fun _ => p.jet trivial, (hf i).2⟩)
    (fun i j hij s => ((c j - c i).norm_coe_le_norm s).trans (h i j hij))
  have p : Pulse univ (fun _ => r) g B := ⟨hg, fun s _ => j s⟩
  exact ⟨history p, ⟨⟨_, p⟩, e⟩,
    fun i => (BoundedContinuousFunction.norm_le (hR i).le).mpr (gh i)⟩

/-- Single extension at norm cost on the prefix. -/
private lemma one (hp : Cut P) (hr : 0 < r) {x : History Y}
    (ho : IsOpen S) (hs : P ⊆ S)
    (hf : RegularOn x S) (hj : ∀ s ∈ P, JetBound (steps r) x s A)
    (hb : ∀ s ∈ P, ‖x s‖ ≤ B) :
    ∃ y, (x, y) ∈ relation Y r P ∧ ‖y‖ ≤ B := by
  obtain ⟨s, h⟩ := hp.nonempty
  rcases ((norm_nonneg _).trans (hb s h)).eq_or_lt with rfl | hB
  · exact ⟨0, ⟨⟨_, .zero⟩, fun _ h => (norm_le_zero_iff.mp (hb _ h)).symm⟩, norm_zero.le⟩
  have ji := hf.interp ho hs (.of_isLowerSet hp.lower) hj hb
  obtain ⟨g, hg, he⟩ := extend_one_pos hp hr ho hs hf ji hB
  exact ⟨history hg, ⟨⟨_, hg⟩, he⟩,
    (BoundedContinuousFunction.norm_le hB.le).mpr (fun _ => hg.norm trivial)⟩

variable [IsUltrametricDist Y]

/-- Continue at a given jet rate. The operator is defined on all BCF,
and is guaranteed to extend if the input has the rate on the prefix. -/
public theorem extend (hp : Cut P) (hr : 0 < r) :
    ∃ T : History Y →L[𝓡] History Y,
    ∀ (x : History Y) {A B : ℝ} {S : Set 𝓡}, IsOpen S → P ⊆ S → RegularOn x S →
    (∀ s ∈ P, JetBound (steps r) x s A) → (∀ s ∈ P, ‖x s‖ ≤ B) →
    Pulse univ (fun _ => r) (T x) B ∧ EqOn (T x) x P := by
  let restrict : History Y →ₗ[𝓡] P → Y :=
    ⟨⟨fun x s => x s, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Q := UltraGauge.uniform restrict
  have short : Q.Liftable (relation Y r P) := by
    refine ⟨spherical hr hp.closed, fun x y h B hb => ?_⟩
    have p := pulse hr h
    obtain ⟨z, hz, b⟩ := hp.one hr isOpen_univ (subset_univ P)
      (x := y) (B := B) p.reg (fun _ _ => p.jet trivial)
      (fun s hs => by rw [h.2 hs]; exact hb.2 ⟨s, hs⟩)
    exact ⟨z, ⟨hz.1, hz.2.trans h.2⟩, b⟩
  have dummy x : (x, 0) ∈ relation Y r ∅ := ⟨⟨_, .zero⟩, eqOn_empty ..⟩
  have wide : Q.Liftable (relation Y r ∅) :=
    ⟨spherical hr (SMClosed.eqOn (.const 0) .empty),
      fun x _ _ _ hb => ⟨0, dummy x, norm_zero.trans_le hb.1⟩⟩
  obtain ⟨L, hL, wL⟩ := Q.split_nested short wide (fun _ h => ⟨h.1, eqOn_empty ..⟩)
  refine ⟨L.mkContinuous 1 (fun x => ?_), ?_⟩
  · rw [one_mul]
    exact (wL (dummy x)).2 _ ⟨norm_nonneg _, fun _ => x.norm_coe_le_norm _⟩
  intro x A B S ho hs hf hj hb
  obtain ⟨y, h, b⟩ := hp.one hr ho hs hf hj hb
  obtain ⟨m, bound⟩ := hL h
  exact ⟨(pulse hr m).mono
    (bound B ⟨(norm_nonneg _).trans b, fun s => hb _ s.prop⟩), m.2⟩

end Cut
end HarmonicTransfer.Match

end

end OAI.MathematicalPhysics.NavierStokes
