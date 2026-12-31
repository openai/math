module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Wick
import OAI.Analysis.AsymptoticField.Glue

/-!
# Wick families and passenger stream

## Families

These are regular in cell space, and jointly nearly internal with
auxiliary parameters. Boundedness here is just some uniform price;
for velocities needed only on the tight ball. Operator closure,
including across the support boundary.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ChronologicalExpansion
open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale]

variable [Params] {d A B : ℝ}
variable {α β : Type} {α₀ β₀ : ℕ → Type} [Model α α₀] [Model β β₀]

/-- Family of Wick symbols (dual). -/
structure Lantern (X : α → Flame) (S : Set α) : Prop where
  lit : ∀ ⦃i⦄, i ∈ S → Lit (X i)
  bound : ∃ B, ∀ i ∈ S, Price 1 (X i) B
  ni : NearlyInternalOn (uncurry X) (S ×ˢ univ)

/-- Velocity family (dual). -/
structure Smoke (V : α → Flame) (S : Set α) : Prop where
  gas : ∀ ⦃i⦄, i ∈ S → Gas (V i)
  bound : ∃ B, ∀ i ∈ S, Price 1 (V i) B
  ni : NearlyInternalOn (uncurry V) (S ×ˢ buffer)

variable {S : Set α} {T : Set β} {X Y V W : α → Flame}

/-- Uniform bound downgrade or upgrade weight. -/
lemma Price.reweight {x : Flame} (h : Price d x B) (hd : 0 < d) (d' : ℝ) :
    Price d' x (max B (|d'| * (B / d))) :=
  fun u hu => max_le_max (h.stem u hu)
    (mul_le_mul (le_abs_self _) (h.tip hd u hu) (norm_nonneg _) (abs_nonneg _))

lemma Smoke.comp (h : Smoke X S) {f : β → α} (hf : NearlyInternalOn f T) (ht : MapsTo f T S) :
    Smoke (fun i => X (f i)) T where
  gas _ hi := h.gas (ht hi)
  bound := h.bound.imp fun _ b _ hi => b _ (ht hi)
  ni := h.ni.comp ((hf.comp NearlyInternalOn.id.fst fun _ hp => hp.1).prod NearlyInternalOn.id.snd)
    fun _ hp => ⟨ht hp.1, hp.2⟩

lemma Smoke.mono (h : Smoke X S) {T} (ht : T ⊆ S) : Smoke X T := h.comp NearlyInternalOn.id ht

lemma Smoke.congr (h : Smoke X S) (he : EqOn Y X S) : Smoke Y S where
  gas _ hi := he hi ▸ h.gas hi
  bound := h.bound.imp fun _ b i hi => he hi ▸ b i hi
  ni := h.ni.congr fun _ hp => congrFun (he hp.1) _

lemma Smoke.neg (h : Smoke X S) : Smoke (-X) S :=
  ⟨fun _ hi => (h.gas hi).neg, h.bound.imp fun _ b i hi => (b i hi).neg, h.ni.neg⟩

lemma Smoke.add (h : Smoke X S) (g : Smoke Y S) : Smoke (X + Y) S where
  gas _ hi := (h.gas hi).add (g.gas hi)
  bound := by
    obtain ⟨_, b⟩ := h.bound
    obtain ⟨_, c⟩ := g.bound
    exact ⟨_, fun i hi => ((b i hi).mono (le_max_left ..)).add
      ((c i hi).mono (le_max_right ..))⟩
  ni := h.ni.add g.ni

lemma Smoke.sub (h : Smoke X S) (g : Smoke Y S) : Smoke (X - Y) S := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma ni_extend_ball {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {b} (hb : wickRadius 0.25 < b) {f : α → AsymptoticVector3 → E}
      (h : NearlyInternalOn (uncurry f) (S ×ˢ Metric.ball 0 b))
    (hout : ∀ i ∈ S, ∀ u ∉ tight, f i u = 0) : NearlyInternalOn (uncurry f) (S ×ˢ univ) := by
  obtain ⟨χ, reg, inside, outside⟩ := exists_mask hb
  exact niOn_split_mask (reg.ni.after NearlyInternalOn.id.snd)
    (h.mono fun _ hu => ⟨hu.1.1, inside hu.2⟩)
    ((NearlyInternalOn.const _).congr fun _ hu => hout _ hu.1.1 _ (outside hu.2))

lemma ni_extend {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : α → AsymptoticVector3 → E} (h : NearlyInternalOn (uncurry f) (S ×ˢ buffer))
    (hout : ∀ i ∈ S, ∀ u ∉ tight, f i u = 0) : NearlyInternalOn (uncurry f) (S ×ˢ univ) :=
  ni_extend_ball buffer_gap (buffer_eq_ball ▸ h) hout

lemma Lantern.smoke (h : Lantern X S) : Smoke X S :=
  ⟨fun _ hi => (h.lit hi).gas, h.bound, h.ni.mono (prod_mono Subset.rfl (subset_univ _))⟩

lemma Smoke.lantern (h : Smoke X S) (hl : ∀ i ∈ S, Lit (X i)) : Lantern X S :=
  ⟨fun i hi => hl i hi, h.bound, ni_extend h.ni fun _ hi _ hu => (hl _ hi).out hu⟩

lemma Lantern.const {x : Flame} (hx : Lit x) : Lantern (fun _ => x) S where
  lit _ _ := hx
  bound := ⟨_, fun _ _ => hx.best _⟩
  ni := hx.reg.ni.comp NearlyInternalOn.id.snd fun _ hp => hp.2

lemma Lantern.zero : Lantern 0 S := Lantern.const Lit.zero

lemma Smoke.zero : Smoke 0 S := Lantern.zero.smoke

lemma Lantern.price (h : Lantern X S) (d : ℝ) : ∃ B, ∀ i ∈ S, Price d (X i) B := by
  obtain ⟨_, b⟩ := h.bound
  exact ⟨_, fun i hi => (b i hi).reweight zero_lt_one d⟩

lemma Lantern.comp (h : Lantern X S) {f : β → α} (hf : NearlyInternalOn f T) (ht : MapsTo f T S) :
    Lantern (fun i => X (f i)) T :=
  (h.smoke.comp hf ht).lantern fun _ hi => h.lit (ht hi)

lemma Lantern.mono (h : Lantern X S) {T} (ht : T ⊆ S) : Lantern X T := h.comp NearlyInternalOn.id ht

lemma Lantern.congr (h : Lantern X S) (he : EqOn Y X S) : Lantern Y S :=
  (h.smoke.congr he).lantern fun _ hi => he hi ▸ h.lit hi

lemma Lantern.neg (h : Lantern X S) : Lantern (-X) S :=
  h.smoke.neg.lantern fun _ hi => (h.lit hi).neg

lemma Lantern.add (h : Lantern X S) (g : Lantern Y S) : Lantern (X + Y) S :=
  (h.smoke.add g.smoke).lantern fun _ hi => (h.lit hi).add (g.lit hi)

lemma Lantern.sub (h : Lantern X S) (g : Lantern Y S) : Lantern (X - Y) S := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma Lantern.smul (h : Lantern X S) {c : α → 𝓡} (hc : NearlyInternalOn c S)
    (hb : ∀ i ∈ S, ‖c i‖ ≤ A) : Lantern (fun i => c i • X i) S where
  lit _ hi := (h.lit hi).smul _
  bound := by
    obtain ⟨_, b⟩ := h.bound
    exact ⟨_, fun i hi => ((b i hi).smul _).mono
      (mul_le_mul_of_nonneg_right (hb i hi) (b i hi).nonneg)⟩
  ni := (hc.comp NearlyInternalOn.id.fst fun _ hp => hp.1).smul h.ni

lemma Lantern.eval (h : Lantern X S) (u) :
    NearlyInternalOn (fun i => X i u) S :=
  h.ni.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const u)) fun _ hi => ⟨hi, trivial⟩

lemma Lantern.flick (h : Lantern X S) : Lantern (fun i => flick (X i)) S where
  lit _ hi := (h.lit hi).flick
  bound := h.bound.imp fun _ hb i hi => ((hb i hi).flick zero_le_one).mono (one_mul _).le
  ni := (NearlyInternalOn.const _).prod h.ni.fst

/-! ### Components -/

structure WickFamily (z : α → Plume) (S : Set α) : Prop where
  wick : ∀ ⦃i⦄, i ∈ S → Wick (z i)
  bound : ∃ B, ∀ i ∈ S, WickBound (z i) B
  ni : NearlyInternalOn (uncurry z) (S ×ˢ univ)

structure AirFamily (v : α → Plume) (S : Set α) : Prop where
  air : ∀ ⦃i⦄, i ∈ S → Air (v i)
  bound : ∃ B, ∀ i ∈ S, WickBound (v i) B
  ni : NearlyInternalOn (uncurry v) (S ×ˢ buffer)

variable {z y v : α → Plume}

lemma Lantern.stem (h : Lantern X S) : WickFamily (fun i => stem (X i)) S :=
  ⟨fun _ hi => (h.lit hi).stem,
   h.bound.imp fun _ b i hi => (b i hi).stem, h.ni.fst⟩

lemma Lantern.tip (h : Lantern X S) : WickFamily (fun i => tip (X i)) S :=
  ⟨fun _ hi => (h.lit hi).tip,
   h.bound.imp fun _ b i hi => ((b i hi).tip zero_lt_one).mono (div_one _).le, h.ni.snd⟩

lemma Smoke.stem (h : Smoke X S) : AirFamily (fun i => stem (X i)) S :=
  ⟨fun _ hi => (h.gas hi).stem,
   h.bound.imp fun _ b i hi => (b i hi).stem, h.ni.fst⟩

lemma Smoke.tip (h : Smoke X S) : AirFamily (fun i => tip (X i)) S :=
  ⟨fun _ hi => (h.gas hi).tip,
   h.bound.imp fun _ b i hi => ((b i hi).tip zero_lt_one).mono (div_one _).le, h.ni.snd⟩

lemma WickFamily.light (hz : WickFamily z S) (hy : WickFamily y S) :
    Lantern (fun i => light (z i) (y i)) S where
  lit _ hi := ⟨hz.wick hi, hy.wick hi⟩
  bound := by
    obtain ⟨_, b⟩ := hz.bound
    obtain ⟨_, c⟩ := hy.bound
    exact ⟨_, fun i hi u hu =>
      max_le_max (b i hi u hu) ((one_mul _).le.trans (c i hi u hu))⟩
  ni := hz.ni.prod hy.ni

/-! ### Applying differential operators to families

All spatial derivatives here are on tightly supported fields.
Uniform unit pitch, joint NI and some uniform value bound imply joint
NI for each standard derivative. To attack Lie, apply this principle
directly to the cross product (the velocity itself needn't be regular
far away).
-/

private lemma soft_ni_cds (h : NearlyInternalOn (uncurry z) (S ×ˢ univ))
    (hr : ∀ i ∈ S, Soft univ (z i)) (ho : ∀ i ∈ S, ∀ ⦃u⦄, u ∉ tight → z i u = 0)
    (hb : ∀ i ∈ S, WickBound (z i) B)
    (vs : List AsymptoticVector3) :
    NearlyInternalOn (fun p => cds univ vs (z p.1) p.2) (S ×ˢ univ) :=
  h.cds_cjet_right (fun i hi => (hr i hi).reg) pitch_mem JetThick.univ
    (fun i hi u _ => (hr i hi).jet_all (ho i hi) (hb i hi) u) vs

lemma WickFamily.ni_cds (hz : WickFamily z S) (vs : List AsymptoticVector3) :
    NearlyInternalOn (fun p => cds univ vs (z p.1) p.2) (S ×ˢ univ) := by
  obtain ⟨_, b⟩ := hz.bound
  exact soft_ni_cds hz.ni (fun _ hi => (hz.wick hi).toJReg)
    (fun _ hi => (hz.wick hi).out) b vs

lemma WickFamily.ni_lie (hz : WickFamily z S) (hv : AirFamily v S) :
    NearlyInternalOn (fun p => lie (v p.1) (z p.1) p.2) (S ×ˢ univ) := by
  have hg : NearlyInternalOn (uncurry fun i => stir (v i) (z i)) (S ×ˢ univ) :=
    ni_extend ((hz.ni.mono (prod_mono Subset.rfl (subset_univ _))).cross hv.ni)
      fun _ hi _ hu => (hz.wick hi).stir_out _ hu
  obtain ⟨A, a⟩ := hv.bound
  obtain ⟨B, b⟩ := hz.bound
  have hd (e) : NearlyInternalOn
    (fun p => dirDerivWithin univ e (stir (v p.1) (z p.1)) p.2) (S ×ˢ univ) := by
    exact soft_ni_cds hg (fun _ hi => (hz.wick hi).stir (hv.air hi))
      (fun _ hi => (hz.wick hi).stir_out _)
      (fun i hi u hu => (norm_crossProduct_le ..).trans
        (mul_le_mul (b i hi u hu) (a i hi u hu) (norm_nonneg _) (b i hi).nonneg))
      [e]
  refine NearlyInternalOn.pi fun i => ?_
  simp_rw [lie, ccurl_apply]
  exact ((hd _).apply _).sub ((hd _).apply _)

lemma WickFamily.ni_diffuse (hz : WickFamily z S)
    {G : α → AsymptoticMatrix3} (hg : NearlyInternalOn G S) :
    NearlyInternalOn (fun p => diffuse (G p.1) (z p.1) p.2) (S ×ˢ univ) := by
  have g : NearlyInternalOn (fun p => G p.1) (S ×ˢ (univ : Set AsymptoticVector3)) :=
    hg.comp NearlyInternalOn.id.fst fun _ hp => hp.1
  simp only [diffuse, Finset.sum_apply, Pi.smul_apply]
  exact NearlyInternalOn.sum fun i _ => NearlyInternalOn.sum fun j _ =>
    ((g.apply i).apply j).smul (hz.ni_cds [asymptoticUnitVec i, asymptoticUnitVec j])

lemma Lantern.burn (hx : Lantern X S) (hv : Smoke V S) :
    Lantern (fun i => burn (V i) (X i)) S where
  lit _ hi := (Torch.burn (hv.gas hi)).lit (hx.lit hi)
  bound := by
    obtain ⟨_, a⟩ := hv.bound
    obtain ⟨_, b⟩ := hx.bound
    exact ⟨_, fun i hi => Watt.burn zero_lt_one (hv.gas hi) (a i hi) (hx.lit hi) (b i hi)⟩
  ni := without_expected_type (hx.stem.ni_lie hv.stem).prod
    ((hx.tip.ni_lie hv.stem).add (hx.stem.ni_lie hv.tip))

variable {G : α → AsymptoticMatrix3 × AsymptoticMatrix3}

lemma Lantern.melt (hx : Lantern X S) (hg : NearlyInternalOn G S) (hb : ∀ i ∈ S, ‖G i‖ ≤ A) :
    Lantern (fun i => melt (G i) (X i)) S where
  lit _ hi := (Torch.melt _).lit (hx.lit hi)
  bound := by
    obtain ⟨_, b⟩ := hx.bound
    exact ⟨_, fun i hi => Watt.melt zero_lt_one ((dm_one _).le.trans (hb i hi))
      (hx.lit hi) (b i hi)⟩
  ni := without_expected_type (hx.stem.ni_diffuse hg.fst).prod
    ((hx.tip.ni_diffuse hg.fst).add (hx.stem.ni_diffuse hg.snd))

lemma Lantern.sear (hx : Lantern X S) (hv : Smoke V S) (hg : NearlyInternalOn G S)
    (hb : ∀ i ∈ S, ‖G i‖ ≤ A) :
    Lantern (fun i => sear (V i) (G i) (X i)) S :=
  (hx.melt hg hb).sub (hx.burn hv)

end


section
variable [Scale]

/-- A flow's coefficients in primitive form: velocity (`b`) and diffusion (`a`). -/
structure Flue where
  b : 𝓡 → Flame
  a : 𝓡 → AsymptoticMatrix3 × AsymptoticMatrix3

namespace Flue

/-- Drift increment. -/
def drift (f : Flue) (s t : 𝓡) : Flame := f.b t - f.b s

/-- Integrated diffusion matrix. -/
def covar (f : Flue) (s t : 𝓡) : AsymptoticMatrix3 × AsymptoticMatrix3 := f.a t - f.a s

/-- Integrated generator. -/
def spark (f : Flue) (s t : 𝓡) : Flame → Flame :=
  sear (f.drift s t) (f.covar s t)

variable [Params]

/-- Velocity family for `b`; NI for `a`; Lipschitz control at fee `e`. -/
structure Softly (f : Flue) (d e : ℝ) (I : Set 𝓡) : Prop where
  weight : 0 < d
  nonneg : 0 ≤ e
  small : e < 1
  unit : I ⊆ Icc 0 1
  interval : I.OrdConnected
  smoke : Smoke f.b I
  ni : NearlyInternalOn f.a I
  drift : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → Price d (f.drift s t) (e * ‖t - s‖)
  covar : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → dm d (f.covar s t) ≤ e * ‖t - s‖

/-- Solution criterion; unit weight (harmless since unspecified constant). -/
structure Carries (f : Flue) (Z : 𝓡 → Flame) (I : Set 𝓡) : Prop extends Lantern Z I where
  remainder : ∃ C : ℝ, ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
    Price 1 (Z t - Z s - f.spark s t (Z s)) (C * ‖t - s‖ ^ 2)

/-- The leg can propagate arbitrary lit symbols. -/
structure Steady (f : Flue) (d e : ℝ) (I : Set 𝓡) : Prop extends Softly f d e I where
  paths : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∀ X, Lit X →
    ∃ Z, f.Carries Z (Icc s t) ∧ Z s = X

def path (f : Flue) (s t : 𝓡) (X : Flame) :=
  Classical.epsilon fun Z => f.Carries Z (Icc s t) ∧ Z s = X

/-- Passenger propagator. -/
def run (f : Flue) (s t : 𝓡) (X : Flame) : Flame := path f s t X t

variable {d e e' : ℝ} {I J : Set 𝓡} {s t : 𝓡} {f : Flue}

lemma Carries.mono {Z} (h : f.Carries Z I) (hj : J ⊆ I) : f.Carries Z J where
  toLantern := h.toLantern.mono hj
  remainder := h.remainder.imp fun _ b s hs t ht => b s (hj hs) t (hj ht)

lemma Steady.path_spec (h : f.Steady d e I) (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t)
    {X} (hx : Lit X) :
    f.Carries (f.path s t X) (Icc s t) ∧ f.path s t X s = X :=
  Classical.epsilon_spec (h.paths s hs t ht hst X hx)

lemma Steady.run_eq_self (h : f.Steady d e I) (hs : s ∈ I) {X} (hx : Lit X) :
    f.run s s X = X :=
  (h.path_spec hs hs le_rfl hx).2

lemma Softly.mono (h : f.Softly d e I) (hj : J ⊆ I) (hc : J.OrdConnected) :
    f.Softly d e J :=
  ⟨h.weight, h.nonneg, h.small, hj.trans h.unit, hc, h.smoke.mono hj, h.ni.mono hj,
   fun _ hs _ ht => h.drift (hj hs) (hj ht), fun _ hs _ ht => h.covar (hj hs) (hj ht)⟩

lemma Steady.mono (h : f.Steady d e I) (hj : J ⊆ I) (hc : J.OrdConnected) :
    f.Steady d e J :=
  ⟨h.toSoftly.mono hj hc, fun _ hs _ ht => h.paths _ (hj hs) _ (hj ht)⟩

lemma Steady.lower (h : f.Steady d e I) {d' : ℝ} (hd : 0 < d') (hle : d' ≤ d) :
    f.Steady d' e I :=
  ⟨⟨hd, h.nonneg, h.small, h.unit, h.interval, h.smoke, h.ni,
    fun _ hs _ ht => (h.drift hs ht).mono_weight hle,
    fun _ hs _ ht => (dm_mono hle _).trans (h.covar hs ht)⟩, h.paths⟩

lemma Softly.gas (h : f.Softly d e I) (hs : s ∈ I) (ht : t ∈ I) :
    Gas (f.drift s t) :=
  (h.smoke.gas ht).sub (h.smoke.gas hs)

lemma Softly.torch_spark (h : f.Softly d e I) (hs : s ∈ I) (ht : t ∈ I) :
    Torch (f.spark s t) :=
  Torch.sear (h.gas hs ht) _

lemma Softly.watt_spark (h : f.Softly d e I) (hs : s ∈ I) (ht : t ∈ I) :
    Watt d (f.spark s t) (e * ‖t - s‖) :=
  Watt.sear h.weight (h.gas hs ht) (h.drift hs ht) (h.covar hs ht)

/-- Coefficients δ-close on I. -/
structure Near (f g : Flue) (d δ : ℝ) (I : Set 𝓡) : Prop where
  nonneg : 0 ≤ δ
  drift : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I →
    Price d (f.drift s t - g.drift s t) (δ * ‖t - s‖)
  covar : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I →
    dm d (f.covar s t - g.covar s t) ≤ δ * ‖t - s‖

/-- Family of flues. Primitive NI on varying legs, uniform smallness. -/
structure Bank {α : Type} {α₀ : ℕ → Type} [Model α α₀] (f : α → Flue) (d e : ℝ)
    (I : α → Set 𝓡) (S : Set α) : Prop where
  steady : ∀ ⦃i⦄, i ∈ S → (f i).Steady d e (I i)
  ni_b : NearlyInternalOn (fun q => (f q.1.1).b q.1.2 q.2)
    ({p : α × 𝓡 | p.1 ∈ S ∧ p.2 ∈ I p.1} ×ˢ buffer)
  ni_a : NearlyInternalOn (fun p => (f p.1).a p.2) {p : α × 𝓡 | p.1 ∈ S ∧ p.2 ∈ I p.1}

lemma Bank.const {α : Type} {α₀ : ℕ → Type} [Model α α₀] {S : Set α}
    (h : f.Steady d e I) : Bank (fun _ => f) d e (fun _ => I) S where
  steady _ _ := h
  ni_b := h.smoke.ni.comp (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd)
    fun _ hp => ⟨hp.1.2, hp.2⟩
  ni_a := h.ni.comp NearlyInternalOn.id.snd fun _ hp => hp.2

variable {α β : Type} {α₀ β₀ : RepresentativeSequence Type} [Model α α₀] [Model β β₀]
variable {S : Set α} {T : Set β}

lemma pull_bank {f : α → Flue} {I : α → Set 𝓡} (h : Bank f d e I S)
    {p} (hp : NearlyInternalOn p T) (hm : MapsTo p T S) :
    Bank (fun i => f (p i)) d e (fun i => I (p i)) T where
  steady _ hi := h.steady (hm hi)
  ni_b := h.ni_b.comp (((hp.comp NearlyInternalOn.id.fst.fst fun _ hi => hi.1.1).prod
    NearlyInternalOn.id.fst.snd).prod NearlyInternalOn.id.snd) fun _ hi => ⟨⟨hm hi.1.1, hi.1.2⟩, hi.2⟩
  ni_a := h.ni_a.comp
    ((hp.comp NearlyInternalOn.id.fst fun _ hi => hi.1).prod NearlyInternalOn.id.snd)
    fun _ hi => ⟨hm hi.1, hi.2⟩

end Flue

end

end StableCascade.ChronologicalExpansion

end

end OAI.MathematicalPhysics.NavierStokes
