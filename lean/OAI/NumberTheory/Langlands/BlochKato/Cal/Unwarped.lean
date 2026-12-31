module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Sparkles.SolarFog
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Glass

/-!
# Unwarped phase averages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab _root_.MeasureTheory _root_.Filter

section
variable {X : Geo finiteKit} {Ω : Type}

/-- Solar fog with default to permit arbitrary depth etc. -/
def sunFog (e : Eye X Ω) (t : ℝ) (ω : Ω) : Fog X :=
  have : Nonempty (Fog X) := ⟨clearFog X⟩
  Classical.epsilon (fun d => ∀ {A} (x y : State X A), d.gap x y = e.δ x y t ω / t)

/-- Squared deficit. -/
def mistCost (e : Eye X Ω) (t : ℝ) {A} (x y : State X A) (ω : Ω) :=
  dist x y ^ 2 - (e.δ x y t ω / t)^2

variable [IsCone X] [MeasurableSpace Ω] {μ : Measure Ω}
    {e : Eye X Ω} {J : Rotor X} (s : Sparkles e μ J) {t : ℝ} (ht : 0 < t) (ω : Ω)
include s ht

omit s ht [IsCone X] in
private lemma fog_ext (d w : Fog X) (h : ∀ {A} (x y : State X A), d.gap x y = w.gap x y) :
    d = w := by
  cases d
  cases w
  congr
  funext A x y
  exact h x y

lemma Sparkles.sun :
    sunFog e t ω = s.fog ht ω :=
  have q : ∃ d : Fog X, ∀ {A} (x y : State X A), d.gap x y = e.δ x y t ω / t :=
    ⟨s.fog ht ω, fun _ _ => rfl⟩
  fog_ext _ _ (Classical.epsilon_spec q)

lemma Sparkles.sun_eq {A} (x y : State X A) :
    e.δ x y t ω = t * (sunFog e t ω).gap x y := by
  rw [s.sun ht,s.δ_fog ht]

end

lemma Tab.sqrt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {c : ℝ} (hc : 0 < c) (h : Tab μ (c^2) f) :
    Tab μ c (fun ω => √(f ω)) := by
  have a (ω) : √(f ω) ≤ (f ω + c^2) / (2*c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (√(f ω)-c), Real.sq_sqrt (h.val ω)]
  have i := (h.integrable.add (integrable_const (c^2))).div_const (2*c)
  have j : Integrable (fun ω => √(f ω)) μ :=
    i.mono' h.integrable.aemeasurable.sqrt.aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact a ω)
  refine ⟨fun _ => Real.sqrt_nonneg _, j, (integral_mono j i a).trans ?_⟩
  change (∫ ω, (f ω + c^2) / (2*c) ∂μ) ≤ _
  rw [integral_div,integral_add h.integrable (integrable_const _), integral_const,
    probReal_univ,one_smul,div_le_iff₀ (by positivity)]
  linarith only [h.pay]

abbrev Look (g : Ground) (Ω : ℕ → Type) := ∀ k, Eye (g.G k) (Ω k)

variable {g : Ground} {I : Type} {p : Run I}
    {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)]

abbrev sun (p : Run I) (e : Look g Ω) (t : ℕ → ℝ) (z : ∀ i, Ω (p.k i)) : Fogs g p :=
  fun i => sunFog (e _) (t (p.k i)) (z i)

def Looks (e : Look g Ω) : Prop :=
  ∀ᶠ k in home.f, ∃ (μ : Measure (Ω k)), ∃ J, RotorLaw (g.D k) J ∧ Sparkles (e k) μ J

def Unwarped (e : Look g Ω) (μ : ∀ k, Measure (Ω k)) (t : ℕ → ℝ) : Prop :=
  ∀ᶠ k in home.f, 0 < t k ∧ IsProbabilityMeasure (μ k) ∧
    ∀ {A} {x y : State (g.G k) A}, g.Band x → g.Band y →
      Tab (μ k) (((glassScale k)^5 / 2)^2) (mistCost (e k) (t k) x y)

variable {e : Look g Ω} {μ : ∀ k, Measure (Ω k)} {t : ℕ → ℝ} {z : ∀ i, Ω (p.k i)}

lemma Looks.glass (l : Looks e) (h : Unwarped e μ t) :
    Glass g μ (fun k => sunFog (e k) (t k)) := by
  constructor
  filter_upwards [l,h] with k lk hk
  obtain ⟨_,J,r,s⟩ := lk
  obtain ⟨ht,b,m⟩ := hk
  refine ⟨b,J,r,fun ω => ?_,fun {A x y} hx hy => ?_⟩
  · rw [s.sun ht]
    exact s.soft ht _
  · have gp : 0 < glassScale k := inv_pos.mpr (EE_pos ..)
    simp only [s.sun ht, Fog.wobble]
    exact (m hx hy).sqrt (by positivity)

lemma Looks.scene (l : Looks e) (h : Unwarped e μ t)
    (h' : Unwarped e μ (fun k => 2*t k)) (w : Lives p μ z) :
    Scene (sun p e (fun k => 2*t k) z) (sun p e t z) := by
  refine (l.glass h').scene (l.glass h) ?_ w
  filter_upwards [l,h] with k lk hk
  obtain ⟨_,_,_,s⟩ := lk
  intro z
  rw [s.sun (mul_pos (by norm_num) hk.1), s.sun hk.1]
  exact s.duo hk.1 z

/-- Good readings at all fixed depths. -/
structure Spotlit (p : Run I) (e : Look g Ω) (z : ∀ i, Ω (p.k i)) : Prop where
  looks : Looks e
  scene (t : ℝ) (ht : 0 < t) : Scene (sun p e (fun _ => 2*t) z) (sun p e (fun _ => t) z)

lemma Looks.spotlit (l : Looks e) (h : ∀ t : ℝ, 0 < t → Unwarped e μ (fun _ => t))
    (w : Lives p μ z) : Spotlit p e z where
  looks := l
  scene t ht := l.scene (h t ht) (h (2*t) (by positivity)) w

namespace Spotlit
open scoped Topology

variable (l : Spotlit p e z) {A : ℕ → Lab finiteKit}
    {x y : ∀ k, State (g.G k) (A k)}
    (hx : g.Lit x) (hy : g.Lit y)
include l hx hy

lemma val {t : I → ℝ} {a : ℝ} (ha : 0 < a) (ht : Tendsto t p.f (𝓝 a)) :
    p.N 0.4031 fun i => t i * dist (x (p.k i)) (y (p.k i)) -
      (e _).δ (x (p.k i)) (y (p.k i)) (t i) (z i) := by
  have b : 0 < a/2 := by positivity
  have n : p.N 0.4031 (fun i => dapple (p.k i)) := Run.N.inv (by norm_num) (by norm_num)
  refine ((Run.M.of_limit ht).mn n).lower ?_
  filter_upwards [p.tendsto.eventually l.looks, (l.scene _ b).sharp hx hy,
    ht.eventually (le_mem_nhds (half_lt_self ha))]
    with i c d ht
  obtain ⟨_,_,_,s⟩ := c
  have bt : 0 < t i := lt_of_lt_of_le b ht
  rw [s.sun_eq bt,←mul_sub]
  refine ⟨mul_nonneg bt.le (sub_nonneg.mpr (Fog.le ..)),mul_le_mul_of_nonneg_left ?_ bt.le⟩
  rw [sub_le_iff_le_add']
  apply d.trans
  refine add_le_add ?_ le_rfl
  unfold sun
  rw [s.sun b, s.sun bt]
  exact s.gap_mono b _ ht _ _

lemma δ_limit {t : I → ℝ} {a v : ℝ} (ha : 0 < a) (ht : Tendsto t p.f (𝓝 a))
    (hd : Tendsto (fun k => dist (x k) (y k)) home.f (𝓝 v)) :
    Tendsto (fun i => (e _).δ (x (p.k i)) (y (p.k i)) (t i) (z i)) p.f (𝓝 (a*v)) := by
  have h : Tendsto (fun i => dist (x (p.k i)) (y (p.k i))) p.f (𝓝 v) :=
    hd.comp p.tendsto
  simpa only [sub_sub_cancel, sub_zero] using (ht.mul h).sub (l.val hx hy ha ht).limit

lemma solar (a : ℝ) (ha : 0 < a) :
    Tendsto (fun i =>
      let u := x (p.k i)
      let v := y (p.k i)
      ((a * dist u v)^2 - ((e _).δ u v a (z i))^2) *
        (1 + dist u 0 + dist v 0)^2) p.f (𝓝 0) := by
  have mx := (p.m_pull).mpr hx.size
  have my := (p.m_pull).mpr hy.size
  have md : p.M 0.4031 (fun i => dist (x (p.k i)) (y (p.k i))) :=
    (mx.add my).lower (.of_forall fun i => ⟨dist_nonneg, dist_triangle_right _ _ _⟩)
  have n := l.val hx hy ha tendsto_const_nhds
  have m := ((Run.M.const 2).mul ((Run.M.const a).mul md)).sub n.m
  refine (((m.mn n).congr (y := fun i => (a*dist (x (p.k i)) (y (p.k i)))^2 -
    ((e _).δ (x (p.k i)) (y (p.k i)) a (z i))^2) ?_).nm
    ((((Run.M.const 1).add mx).add my).pow 2)).limit
  exact .of_forall fun _ => by ring

end Spotlit

end OAI.NumberTheory.Langlands.BlochKato.Cal
