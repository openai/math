module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Drop
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CostLimAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.FlagConeMetric
import OAI.NumberTheory.BSD.RADCOM.DepChoice

/-!
# Rank lattice limits with charges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankCone
open C04.Lift OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology ENNReal

universe u
variable [FlagTheory.{u}] {ι : Type*} {U : Ultrafilter ι} {r : ι → ℝ}
variable {L : ι → Type u} [∀ i, RankLat (L i)]
variable {M : Type u} [RankLat M]
variable (c : RankCone U L M r)
variable {f g : ∀ i, F (L i)}

/-- Nonnegative uniform. -/
def Bright (U : Ultrafilter ι) (f : ∀ i, F (L i)) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ i in U, InCap 0 b (f i)

theorem Bright.uniform (hf : Bright U f) : Uniform U f := by
  obtain ⟨_,_,h⟩ := hf
  exact ⟨_,_,h⟩

theorem Bright.day (hf : Bright U f) : ∀ᶠ i in U, Day (f i) := by
  obtain ⟨_,_,h⟩ := hf
  exact h.mono fun _ => C04.Lift.day

theorem bright_spike {t : ℝ} (ht : 0 ≤ t) (x : ∀ i, L i) :
    Bright U (fun i => spike t (x i)) :=
  ⟨t,ht,.of_forall fun _ => ⟨anchor_zero.le.trans (day_spike ..).nn, spike_le ht _⟩⟩

private theorem bright_anchor {t : ℝ} (ht : 0 ≤ t) :
    Bright U (fun i => (anchor t : F (L i))) :=
  ⟨t,ht,.of_forall fun _ => ⟨anchor_mono ht, le_rfl⟩⟩

private theorem Bright.inf (hf : Bright U f) (hg : Bright U g) :
    Bright U (fun i => f i ⊓ g i) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨_,_,k⟩ := hg
  refine ⟨a,ha,?_⟩
  filter_upwards [h,k] with i hi ki
  exact ⟨le_inf hi.1 ki.1, inf_le_left.trans hi.2⟩

private theorem exists_bright (surj : Function.Surjective c.lim) {z : F M} (hz : Day z) :
    ∃ f, Bright U f ∧ c.limF f = z := by
  obtain ⟨b,hb,h⟩ := hz.bound
  obtain ⟨f,hf,e⟩ := c.exists_limF surj hb.le ⟨anchor_zero.le.trans hz.nn,h⟩
  exact ⟨f,⟨b,hb.le,.of_forall hf⟩,e⟩

private theorem exists_two (surj : Function.Surjective c.lim)
    {z w : F M} (hz : Day z) (hw : Day w) (h : z ≤ w) :
    ∃ f g, Bright U f ∧ Bright U g ∧ f ≤ g ∧ c.limF f = z ∧ c.limF g = w := by
  obtain ⟨f,hf,rfl⟩ := c.exists_bright surj hz
  obtain ⟨g,hg,rfl⟩ := c.exists_bright surj hw
  exact ⟨_,_,hf.inf hg, hg, fun _ => inf_le_right,
    (c.limF_inf hf.uniform hg.uniform).trans (inf_eq_left.mpr h),rfl⟩

theorem limF_spike (x : ∀ i, L i) (t : ℝ) :
    c.limF (fun i => spike t (x i)) = spike t (c.lim x) := by
  unfold spike
  rw [c.limF_dil (uniform_indic _), c.limF_indic]

/-- Charge on the limit lattice, defined through its limiting property. -/
def limJ (J : ∀ i, L i → F (L i) → ℝ) (u : M) (z : F M) : ℝ :=
  Classical.epsilon fun a =>
    ∀ x f, Bright U f → c.lim x = u → c.limF f = z →
      Tendsto (fun i => r i * J i (x i) (f i)) U (𝓝 a)

variable {J : ∀ i, L i → F (L i) → ℝ} (charges : ∀ᶠ i in U, IsCharge (J i))
include charges

include c in
private theorem exists_val (hf : Bright U f) (x : ∀ i, L i) :
    ∃ a, Tendsto (fun i => r i * J i (x i) (f i)) U (𝓝 a) := by
  obtain ⟨b,hb⟩ := exists_gt (len (c.limF f))
  have k : ∀ᶠ i in U, r i * J i (x i) (f i) ∈ Set.Icc 0 b := by
    filter_upwards [hf.day, charges, c.nonneg,
      (c.tendsto_len_limF hf.uniform).eventually (gt_mem_nhds hb)] with i hi j nn le
    exact ⟨mul_nonneg nn (j.nonneg _ hi), (mul_le_mul_of_nonneg_left (j.le_len _ hi) nn).trans le.le⟩
  obtain ⟨a,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun i => r i * J i (x i) (f i))) k
  exact ⟨a,h⟩

private theorem val_le {x y : ∀ i, L i} (hf : Bright U f) (hg : Bright U g)
    (ex : c.lim x = c.lim y) (ef : c.limF f = c.limF g) {a b : ℝ}
    (ha : Tendsto (fun i => r i * J i (x i) (f i)) U (𝓝 a))
    (hb : Tendsto (fun i => r i * J i (y i) (g i)) U (𝓝 b)) : a ≤ b := by
  have k := c.tendsto_gap_limF hf.uniform hg.uniform
  obtain ⟨t,ht,hf⟩ := hf
  have h := ((c.tendsto_gap x y).const_mul t).add k
  rw [ex,ef,gap_self,gap_self,mul_zero,add_zero] at h
  refine sub_nonpos.mp (le_of_tendsto_of_tendsto (ha.sub hb) h ?_)
  filter_upwards [charges,c.nonneg,hf,hg.day] with i j nn hi hi'
  rw [← mul_sub, mul_left_comm t, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((sub_add_sub_cancel _ _ _).symm.le.trans (add_le_add
      (j.sub_bound _ _ (day hi) ht hi.2) (j.flag_bound _ (day hi) hi'))) nn

theorem tendsto_limJ (hf : Bright U f) (x : ∀ i, L i) :
    Tendsto (fun i => r i * J i (x i) (f i)) U
      (𝓝 (c.limJ J (c.lim x) (c.limF f))) := by
  have k : ∃ a, ∀ y g, Bright U g → c.lim y = c.lim x → c.limF g = c.limF f →
      Tendsto (fun i => r i * J i (y i) (g i)) U (𝓝 a) := by
    obtain ⟨a,ha⟩ := c.exists_val charges hf x
    refine ⟨a,fun y g hg ex ef => ?_⟩
    obtain ⟨b,hb⟩ := c.exists_val charges hg y
    rwa [le_antisymm (c.val_le charges hf hg ex.symm ef.symm ha hb)
      (c.val_le charges hg hf ex ef hb ha)]
  exact Classical.epsilon_spec k x f hf rfl rfl

theorem charge_limJ (surj : Function.Surjective c.lim) : IsCharge (c.limJ J) where
  bot hz := by
    obtain ⟨f,hf,rfl⟩ := c.exists_bright surj hz
    rw [← c.lim_bot]
    refine tendsto_nhds_unique_of_eventuallyEq (c.tendsto_limJ charges hf _) tendsto_const_nhds ?_
    filter_upwards [charges,hf.day] with i j hi
    rw [j.bot hi, mul_zero]
  top hz := by
    obtain ⟨f,hf,rfl⟩ := c.exists_bright surj hz
    rw [← c.lim_top]
    refine tendsto_nhds_unique_of_eventuallyEq (c.tendsto_limJ charges hf _)
      (c.tendsto_len_limF hf.uniform) ?_
    filter_upwards [charges,hf.day] with i j hi
    rw [j.top hi]
  scalar x ht := by
    obtain ⟨x,rfl⟩ := surj x
    rw [← c.limF_anchor]
    refine tendsto_nhds_unique_of_eventuallyEq (c.tendsto_limJ charges (bright_anchor ht) _)
      ((c.tendsto_len _).const_mul _) ?_
    filter_upwards [charges] with i j
    rw [j.scalar _ ht, mul_left_comm]
  diag x ht := by
    obtain ⟨x,rfl⟩ := surj x
    rw [← c.limF_spike]
    refine tendsto_nhds_unique_of_eventuallyEq (c.tendsto_limJ charges (bright_spike ht.le _) _)
      ((c.tendsto_len _).const_mul _) ?_
    filter_upwards [charges] with i j
    rw [j.diag _ ht, mul_left_comm]
  incr {x y _ _} h hz hw k := by
    obtain ⟨y,rfl⟩ := surj y
    obtain ⟨x,rfl,hx⟩ := c.exists_le surj h
    obtain ⟨f,g,hf,hg,le,rfl,rfl⟩ := c.exists_two surj hz hw k
    refine le_of_tendsto_of_tendsto
      ((c.tendsto_limJ charges hf y).sub (c.tendsto_limJ charges hf x))
      ((c.tendsto_limJ charges hg y).sub (c.tendsto_limJ charges hg x)) ?_
    filter_upwards [charges,c.nonneg,hf.day,hg.day] with i j nn hi hi'
    rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (j.incr (hx i) hi hi' (le i)) nn
  cap x s hs hz hw k := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨f,g,hf,hg,le,rfl,rfl⟩ := c.exists_two surj hz hw k
    rw [← c.limF_anchor, ← c.limF_inf hf.uniform (uniform_anchor s),
      ← c.limF_inf hg.uniform (uniform_anchor s)]
    refine le_of_tendsto_of_tendsto
      ((c.tendsto_limJ charges hf x).sub (c.tendsto_limJ charges (hf.inf (bright_anchor hs)) x))
      ((c.tendsto_limJ charges hg x).sub (c.tendsto_limJ charges (hg.inf (bright_anchor hs)) x)) ?_
    filter_upwards [charges,c.nonneg,hf.day,hg.day] with i j nn hi hi'
    rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (j.cap _ hs hi hi' (le i)) nn

omit charges [FlagTheory.{u}] in
private theorem limit_drop [FreeUl U] (surj : Function.Surjective c.lim)
    (h : ∀ i, L i → ℝ≥0∞) (q : ∀ i, L i → L i → ℝ) (Q : M → M → ℝ)
    (cont : ∀ x y, Tendsto (fun i => q i (x i) (y i)) U (𝓝 (Q (c.lim x) (c.lim y))))
    (d : ∀ᶠ i in U, ∀ y, ∃ x ≤ y, (↑(h i x) : EReal) + ↑(q i x y) ≤ ↑(h i y))
    (b : M) :
    ∃ a ≤ b, (↑(c.relax h a) : EReal) + ↑(Q a b) ≤ ↑(c.relax h b) := by
  obtain ⟨y,rfl,hy⟩ := c.recover h surj b
  obtain ⟨x,k⟩ := (d.mono fun i hi => hi (y i)).depChoice
  obtain ⟨v,hx⟩ : ∃ v, Tendsto (fun i => h i (x i)) U (𝓝 v) :=
    ⟨_, (U.map (fun i => h i (x i))).le_nhds_lim⟩
  refine ⟨c.lim x,c.mono (k.mono fun _ h => h.1),
    (add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (c.relax_le h x hx)) le_rfl).trans ?_⟩
  have hx' := ((continuous_coe_ennreal_ereal.tendsto _).comp hx).prodMk_nhds
    ((continuous_coe_real_ereal.tendsto _).comp (cont x y))
  exact le_of_tendsto_of_tendsto
    ((EReal.continuousAt_add (by simp) (by simp)).tendsto.comp hx')
    ((continuous_coe_ennreal_ereal.tendsto _).comp hy)
    (k.mono fun _ h => h.2)

variable [FreeUl U] (surj : Function.Surjective c.lim)
variable {h : ∀ i, L i → ℝ≥0∞} {z P : ∀ i, F (L i)} {ω t : ℝ}
include surj

theorem drop_lim
    (hf : Uniform U f) (hz : Bright U z) (hp : Uniform U P)
    {e : ι → ℝ} (he : Tendsto e U (𝓝 0))
    (d : ∀ᶠ i in U, Drop (h i) (J i) ω (f i) (z i) (P i) t (r i) (e i)) :
    Drop (c.relax h) (c.limJ J) ω (c.limF f) (c.limF z) (c.limF P) t 1 0 := by
  unfold Drop at d ⊢
  refine c.limit_drop surj h _ _ ?_ d
  intro x y
  have slope (a : ∀ i, L i) :=
    (c.tendsto_pair_limF (uniform_indic a) hf).add
      ((c.tendsto_limJ charges hz a).const_mul ω)
  have k := c.tendsto_pair_limF (uniform_indic y) (hp.inf (uniform_anchor t))
  have H := ((((slope y).sub (slope x)).sub k).add ((c.tendsto_len x).const_mul t)).sub he
  rw [c.limF_inf hp (uniform_anchor t), c.limF_anchor, c.limF_indic, c.limF_indic] at H
  rw [one_mul]
  refine H.congr fun i => ?_
  ring

theorem certificate_lim (htop : c.relax h ⊤ = 0) (hω : 0 ≤ ω)
    {A B T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : A + ω * B ≤ T)
    (hf : ∀ᶠ i in U, InCap (-A) A (f i)) (hz : ∀ᶠ i in U, InCap 0 B (z i))
    (hp : Uniform U P) {e : ι → ℝ} (he : Tendsto e U (𝓝 0))
    (d : ∀ᶠ i in U, ∀ t ≤ T, Drop (h i) (J i) ω (f i) (z i) (P i) t (r i) (e i)) :
    Certificate (c.relax h) (c.limJ J) ω (c.limF f) (c.limF z) (c.limF P) := by
  have hT₀ := (add_nonneg hA (mul_nonneg hω hB)).trans hT
  have k (t : ℝ) (ht : t ≤ T) :=
    c.drop_lim charges surj ⟨_,_,hf⟩ ⟨B,hB,hz⟩ hp he (d.mono fun _ hi => hi t ht)
  exact Drop.certificate (c.charge_limJ charges surj) htop hω
    (c.inCap_limF hf).2 (c.inCap_limF hz) hB hT (k 0 hT₀) (k T le_rfl)

end OAI.NumberTheory.BSD.RADCOM.RankCone
