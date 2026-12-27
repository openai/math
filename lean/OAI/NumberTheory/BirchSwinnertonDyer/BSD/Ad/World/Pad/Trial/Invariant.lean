module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Trial.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Estimates

/-!
# Transport total with integral monodromy

Both the Dirichlet mass and the pad primitive are invariant by
the monodromy, allowing use of arena total results. Also canonical
restrictions to a common band have exact finite monodromy and
their energies converge along the defining ultrafilter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

namespace World.Pad

namespace Trial
variable {S : World} {I : Span}

section
variable {ι : Type*}

/-- One-sided convergence from below, used to pass inequalities. -/
def Reaches (l : Filter ι) (x : ι → ℝ) (a : ℝ) : Prop :=
  ∀ ⦃b⦄, b < a → ∀ᶠ i in l, b < x i

namespace Reaches
variable {l : Filter ι} {x y : ι → ℝ} {a b : ℝ}

lemma of_tendsto (h : Tendsto x l (𝓝 a)) : Reaches l x a :=
  fun _ hb => h.eventually (lt_mem_nhds hb)

protected lemma add (hx : Reaches l x a) (hy : Reaches l y b) :
    Reaches l (fun i => x i + y i) (a + b) := by
  intro d hd
  obtain ⟨e,he,he'⟩ := exists_between (show d - b < a by linarith)
  filter_upwards [hx he',hy (show d-e < b by linarith)] with i h₁ h₂
  linarith

lemma mul (hx : Reaches l x a) (hb : 0 ≤ b) : Reaches l (fun i => b * x i) (b*a) := by
  rcases hb.eq_or_lt with h|h
  · rw [← h]
    simp only [zero_mul]
    exact of_tendsto tendsto_const_nhds
  intro d hd
  simpa only [div_lt_iff₀' h] using hx ((div_lt_iff₀' h).mpr hd)

lemma mono (hx : Reaches l x a) (hle : ∀ᶠ i in l, x i ≤ y i) :
    Reaches l y a :=
  fun _ hd => (hx hd).mp (hle.mono fun _ h h' => h'.trans_le h)

lemma le_tendsto [l.NeBot] (hx : Reaches l x a) (hy : Tendsto y l (𝓝 b))
    (hle : ∀ᶠ i in l, x i ≤ y i) :
    a ≤ b := by
  by_contra! h
  obtain ⟨d,hb,ha⟩ := exists_between h
  obtain ⟨i,h₁,h₂⟩ := (((hx.mono hle) ha).and (hy.eventually (gt_mem_nhds hb))).exists
  exact h₁.not_gt h₂

lemma of_enn {x : ι → ℝ≥0∞} {a : ℝ≥0∞}
    (h : a ≤ liminf x l) (hx : ∀ᶠ i in l, x i < ∞) :
    Reaches l (fun i => (x i).toReal) a.toReal := by
  intro d hd
  rcases lt_or_ge d 0 with hd0|hd0
  · exact .of_forall fun _ => hd0.trans_le ENNReal.toReal_nonneg
  have ha : a ≠ ∞ := by rintro rfl; simpa using hd0.trans_lt hd
  rw [← ENNReal.ofReal_lt_iff_lt_toReal hd0 ha] at hd
  filter_upwards [eventually_lt_of_lt_liminf (hd.trans_le h),hx] with i hi hix
  rwa [← ENNReal.ofReal_lt_iff_lt_toReal hd0 hix.ne]

end Reaches
end

variable {R : Type} [TopologicalSpace R] [Surface R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R]
variable {Γ : Type} [Group Γ] [MulAction Γ R]
variable {α : Type} [Fintype α] [DecidableEq α] {ρ : Γ → Matrix α α ℝ} {f g : R → S.Pad I α}

section
variable (a : Arena R Γ)

include a in
lemma invariant {M : Type*} [MetricSpace M] {c : Charge M} {f : R → M}
    (h : ∀ γ : Γ, c.mass (f ∘ (γ • ·)) = c.mass f) :
    IsPeriodM (⊤ : Subgroup Γ) (c.mass f) := by
  rw [isPeriodM_iff]
  intro γ _
  refine ⟨(a.emb γ).measurable.aemeasurable, ?_⟩
  simpa [Charge.pre_smul a] using h γ⁻¹

include a in
lemma dir_inv (hf : Mon ρ f) : IsPeriodM (⊤ : Subgroup Γ) ((dir _).mass f) :=
  invariant a fun γ => dir_eq_of_dist_eq fun z w => by simp [hf.equivariant]

include a in
lemma prim_inv (hf : Mon ρ f) : IsPeriodM (⊤ : Subgroup Γ) ((prim _ _ _).mass f) :=
  invariant a fun γ => by
    rw [show f ∘ (γ • ·) = act (ρ γ) ∘ f from funext (hf.equivariant γ),mass_act]

end

section
variable [T2Space R] [Countable Γ] {a : Arena R Γ}

lemma mon_total_dir (hf : Mon ρ f) (a : Arena R Γ) :
    a.total ((dir _).mass f) = (dir _).mass f a.fund :=
  a.total_eq_fund (dir_inv a hf)

lemma mon_J_eq (hf : Mon ρ f) (a : Arena R Γ) :
    J a f = ((prim _ _ _).mass f).real a.fund := by
  rw [J,Arena.energy,a.total_eq_fund (prim_inv a hf),Measure.real]

lemma valid_J_le (hf : Valid a ρ f) :
    J a f ≤ 2 * ((dir _).mass f).real a.fund := by
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top (by simp) hf.finite).ne
    ((prim _ _ _).bound f a.fund)
  simpa only [mon_J_eq hf.mon,Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using h

lemma prim_fin (hf : Valid a ρ f) : a.total ((prim _ _ _).mass f) < ∞ := by
  rw [a.total_eq_fund (prim_inv a hf.mon)]
  exact (Primitive.bound ..).trans_lt (ENNReal.mul_lt_top (by simp) hf.finite)

lemma valid_J_ten {β : Type} [Fintype β] [DecidableEq β]
    (hf : Valid a ρ f) {σ} {g : R → S.Pad I β} (hg : Valid a σ g) :
    J a (fun z => ten (f z) (g z)) = J a f + J a g := by
  have hm : (prim _ _ _).mass (fun z => ten (f z) (g z)) =
      (prim _ _ _).mass f + (prim _ _ _).mass g := by
    refine Measure.ext fun _ hu => ?_
    rw [Measure.add_apply, mass_ten hu (fun z _ => hf.nice z) (fun z _ => hg.nice z)]
  unfold J Arena.energy
  rw [hm,a.total_add (prim_inv a hf.mon).finPeriod (prim_inv a hg.mon).finPeriod,
    ENNReal.toReal_add (prim_fin hf).ne (prim_fin hg).ne]

variable [ConnectedSpace R]

lemma valid_lsc {ι : Type*} (hf : Valid a ρ f) {l : Filter ι} {F : ι → R → S.Pad I α}
    (hF : ∀ᶠ i in l, Valid a ρ (F i)) (ht : TendstoLocallyUniformly F f l)
    {d} (hd : d < J a f) :
    ∀ᶠ i in l, d < J a (F i) := by
  refine Reaches.of_enn (a.total_lsc (prim_inv a hf.mon)
    (hF.mono fun i hi => prim_inv a hi.mon) ?_) (hF.mono fun i hi => prim_fin hi) hd
  exact fun u hu => Primitive.lsc _ hu (hF.mono fun i hi z _ => hi.nice z)
    (fun z _ => hf.nice z) ht.tendstoLocallyUniformlyOn

end

/-! ## Finite views -/

abbrev common (α : Type) (b : Band) : α → Band := fun _ => b

abbrev Grid (ρ : Γ → Matrix α α ℝ) : Prop :=
  ∀ γ, GridIso (ρ γ) 0 0

/-- Integral monodromy is represented exactly on a common band. -/
def Stamp (hρ : Grid ρ) (b : Band) (F : R → S.Sky (Labels (common α b))) : Prop :=
  ∀ γ z, F (γ • z) = Sky.perm (((hρ γ).fits b).map) (F z)

omit [TopologicalSpace R] [Surface R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] in
lemma stamp_view (hf : Mon ρ f) (b : Band) :
    Stamp hf.integral b (view _ ∘ f) :=
  fun γ z => by rw [Function.comp_apply,hf.equivariant, view_act ((hf.integral γ).fits b)]; rfl

namespace Stamp

variable {hρ : Grid ρ} {b} {F : R → S.Sky (Labels (common α b))} (a : Arena R Γ)

omit [TopologicalSpace R] [Surface R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] in
lemma fin (h : Stamp hρ b F) : FinPeriod Γ F := by
  apply FinPeriod.of_finite
  refine (finite_range (fun e : Labels (common α b) ≃ _ => Sky.perm e ∘ F)).subset ?_
  rintro _ ⟨γ,rfl⟩
  exact ⟨_,(funext (h γ)).symm⟩

include a in
lemma dir (h : Stamp hρ b F) : IsPeriodM (⊤ : Subgroup Γ) ((dir _).mass F) :=
  invariant a fun γ => dir_eq_of_dist_eq fun z w => by simp [h γ]

include a in
lemma inv (h : Stamp hρ b F) : IsPeriodM (⊤ : Subgroup Γ) ((skyPrim _ _).mass F) :=
  invariant a fun γ => by
    rw [show F ∘ (γ • ·) = Sky.perm _ ∘ F from funext (h γ),sky_perm]

end Stamp

variable [T2Space R] [Countable Γ] {a : Arena R Γ}

lemma valid_reg_view (hf : Valid a ρ f) (b : Band) :
    a.Reg (view (fun _ => b) ∘ f) := by
  let c := common α b
  have h := stamp_view hf.mon b
  refine ⟨fun z => (lipschitz_view _).lipAt.comp_nice (hf.nice z), ?_, h.fin, ?_⟩
  · refine Metric.isBounded_iff.mpr ⟨(I.hi - I.lo) * √(Info.bits (Labels c)), ?_⟩
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    exact ((f z).caps_view c).diam ((f w).caps_view c)
  · rw [a.total_eq_fund (h.dir a)]
    refine (dir_le (k:=1) a.measurable_fund (fun z _ => hf.nice z)
      (fun z _ w _ => (lipschitz_view _).dist_le_mul (f z) (f w))).trans_lt ?_
    simpa using hf.finite

abbrev frame (f : R → S.Pad I α) (n : ℕ) :=
  view (window α n) ∘ f

lemma reg_frame (hf : Valid a ρ f) (n : ℕ) : a.Reg (frame f n) :=
  valid_reg_view hf _

variable [ConnectedSpace R]

lemma ul_frame (hf : Valid a ρ f) :
    Tendsto (fun n => a.J (frame f n)) through (𝓝 (J a f)) := by
  have h := prim_fin hf
  rw [a.total_eq_fund (prim_inv a hf.mon)] at h
  rw [mon_J_eq hf.mon]
  refine ((ENNReal.tendsto_toReal h.ne).comp
    (view_limit a.measurable_fund (fun z _ => hf.nice z) hf.finite)).congr
    fun n => ?_
  rw [(reg_frame hf n).J_eq (skyPrim _ _),Arena.energy,
    a.total_eq_fund ((stamp_view hf.mon _).inv a)]
  rfl

/-! ## Running shots showing energy lower bounds -/

omit [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [T2Space R] [ConnectedSpace R] in
lemma controlled {M Y : Type*} [MetricSpace M] [MetricSpace Y]
    {f : R → Y} {F : ℕ → R → Y}
    {k : R → M} (hk : ∀ z, NiceAt k z)
    (C : ℝ) (hb : ∀ᶠ n in atTop, ∀ z w, dist (F n z) (F n w) ≤ C * dist (k z) (k w))
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (f z))) :
    (∀ z, NiceAt f z) ∧ TendstoLocallyUniformly F f atTop := by
  have h z w := le_of_tendsto ((ht z).dist (ht w)) (hb.mono fun _ hn => hn z w)
  refine ⟨fun z => (hk z).of_dist_le (.of_forall fun p => h _ _),
    tendstoLocallyUniformly_iff.mpr fun ε he z => ?_⟩
  let t := {w | C * dist (k w) (k z) < ε/3}
  refine ⟨t, (((hk z).continuousAt.dist continuousAt_const).const_mul C)
    (gt_mem_nhds (by simpa using show 0 < ε/3 by positivity)), ?_⟩
  filter_upwards [hb, (ht z).eventually (ball_mem_nhds _ (show 0 < ε/3 by positivity))]
    with n hn he' w (hw : _ < ε/3)
  rw [dist_comm] at he'
  have h₁ := hn w z
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ (f z) (F n z) _).trans_lt (by linarith [h w z])

abbrev Shot (S : World) (α : Type) [Finite α] (n : ℕ) :=
  S.Sky (Labels (window α n))

/-- Lower bound from arbitrary equivariant approximations in finite windows. -/
lemma lower {M : Type*} [MetricSpace M] {k : R → M} (hk : ∀ z, NiceAt k z) (C : ℝ)
    (hρ : Grid ρ)
    {F : ∀ n, R → Shot S α n}
    (he : ∀ n, Stamp hρ _ (F n))
    (hr : ∀ n, a.Reg (F n))
    (hb : ∀ n z w, dist (F n z) (F n w) ≤ C * dist (k z) (k w))
    (ht : ∀ z, (f z).val.Conv (fun n => F n z)) :
    Reaches through (fun n => a.J (F n)) (J a f) := by
  have hm : Mon ρ f := by
    refine ⟨hρ,fun γ z => isometry_val.injective ((ht _).unique ?_)⟩
    rw [show (fun n => F n (γ • z)) = (fun n => Sky.perm _ (F n z))
      from funext fun n => he n γ z]
    exact conv_act (ht z) _ (tendsto_window α)
  obtain ⟨hn,hu⟩ := controlled (F:=fun n => Lift I n ∘ F n) hk C
    (.of_forall fun n z w => by simpa [Lift] using hb n z w) (fun z => (ht z).tends)
  refine (Reaches.of_enn (a.total_lsc (prim_inv a hm)
    (.of_forall fun n => (he n).inv a) ?_)
    (.of_forall fun n => (hr n).finite_primitive _)).mono
    (.of_forall fun n => ((hr n).J_eq _).symm.le)
  intro u ho
  rw [prim_mass]
  have hr' n := (hr n).post (Ambient.isometry_insertBand I).lipschitzWith
  have hu' : TendstoLocallyUniformly (fun n => Lift I n ∘ F n) (fun z => (f z).val) through :=
    fun s hs z => (hu s hs z).imp fun _ h => ⟨h.1,through_le h.2⟩
  have h := (far_converges S I α).lsc ho (.of_forall fun n z _ => (hr' n).nice z)
    (fun z _ => hn z) hu'.tendstoLocallyUniformlyOn
  simp_rw [near_mass] at h
  exact h

end Trial
end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
