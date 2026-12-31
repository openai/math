module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Eye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMPotentialProfile

/-!
# Pulse: flat regular-forcing interface (Xh2.2)

`FourierTheory` solves the flat linearized gauge-fixed equation with globally
regular forcing, giving a radiating field with improved regularity in selected
quiet directions. It also covers quadratic radiation with quiet directions
off an angular beam on *both* halves.

### Parametric continuity through standard orders

Used in constructing families of pulses together. We write `Travels K Ω f`
when the family `f` indexed by `K` is continuous through all standard derivatives
on `Ω`. The domains can vary with the index; they are only used for deciding
which points to test. At a single point, write `Arrives K f t x`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ultra
open scoped ContDiff Topology

section

variable {I J : Type*} [TopologicalSpace I] [TopologicalSpace J]
  {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Arrives (K : Hy (Set I)) (f : Hy (I → E → F))
    (t : Hy I) (x : Hy E) : Prop :=
  ∀ n : ℕ, Ev (TendsCAt n (𝓝[K] t) f (f t) x)

def Travels (K : Hy (Set I)) (Ω : Hy (I → Set E)) (f : Hy (I → E → F)) : Prop :=
  ∀ ⦃t : Hy I⦄, Ev (t ∈ K) → ∀ ⦃x : Hy E⦄, Ev (x ∈ Ω t) → Arrives K f t x

abbrev Streams (K : Hy (Set I)) (f : Hy (I → E → F)) :=
  Travels K (fun _ => univ) f

variable {K : Hy (Set I)} {L : Hy (Set J)}
  {t : Hy I} {x : Hy E} {f g : Hy (I → E → F)}

namespace Arrives
open SmoothBranching.Extensions

lemma cd (hf : Arrives K f t x) (n : ℕ) :
    Ev (ContDiffAt ℝ n (f t) x) :=
  (hf n).mono fun h => h.contDiffAt

lemma tends (hf : Arrives K f t x) :
    Ev (Tendsto (fun z => f z.1 z.2) (𝓝[K] t ×ˢ 𝓝 x) (𝓝 (f t x))) :=
  (hf 0).mono fun h => h.tendsto

lemma congr (hf : Arrives K f t x) (ht : Ev (t ∈ K))
    (he : Ev (∀ᶠ z in 𝓝[K] t ×ˢ 𝓝 x, f z.1 z.2 = g z.1 z.2)) :
    Arrives K g t x := by
  intro n
  filter_upwards [hf n, ht, he] with i h ht he
  refine h.congr he ?_
  have c : Tendsto (fun _ => t) (𝓝 x) (𝓝[K] t) :=
    tendsto_const_nhdsWithin ht
  exact (c.prodMk tendsto_id).eventually he

lemma congr_point {u : Hy I} {y : Hy E} (hf : Arrives K f t x)
    (ht : Ev (t = u)) (hx : Ev (x = y)) : Arrives K f u y := by
  intro n
  filter_upwards [hf n, ht, hx] with i h ht hx using ht ▸ hx ▸ h

lemma reindex {σ : Hy (J → I)} {u : Hy J}
    (hf : Arrives K f (σ u) x) (hc : Ev (Tendsto σ (𝓝[L] u) (𝓝[K] (σ u)))) :
    Arrives L (fun s => f (σ s)) u x := by
  intro n
  filter_upwards [hf n, hc] with i h c using h.reindex c

lemma andThen {a : Hy (I → F → G)}
    (hf : Arrives K f t x) (ha : Arrives K a t (f t x)) :
    Arrives K (fun u y => a u (f u y)) t x := by
  intro n
  filter_upwards [hf n, ha n] with i h h' using h.andThen h'

lemma fixed {v : Hy (E → F)} (hv : ∀ n : ℕ, Ev (ContDiffAt ℝ n v x)) :
    Arrives K (fun _ => v) t x :=
  fun n => (hv n).mono fun h => h.tendsCAt

lemma post {a : Hy (F → G)}
    (hf : Arrives K f t x) (ha : ∀ n : ℕ, Ev (ContDiffAt ℝ n a (f t x))) :
    Arrives K (fun u y => a (f u y)) t x :=
  hf.andThen (fixed ha)

lemma const {v : Hy (I → F)} (hv : Ev (ContinuousWithinAt v K t)) :
    Arrives K (fun u _ => v u) t x :=
  fun _ => hv.mono fun h => tendsCAt_const h

lemma constant (v : Hy F) : Arrives K (fun _ _ => v) t x :=
  fun _ => .of_forall tendsCAt_fixed

lemma id : Arrives K (fun _ (z : E) => z) t x :=
  fun _ => .of_forall tendsCAt_id

lemma add (hf : Arrives K f t x) (hg : Arrives K g t x) :
    Arrives K (fun u y => f u y + g u y) t x := by
  intro n
  filter_upwards [hf n, hg n] with i h h' using h.add h'

lemma sub (hf : Arrives K f t x) (hg : Arrives K g t x) :
    Arrives K (fun u y => f u y - g u y) t x := by
  intro n
  filter_upwards [hf n, hg n] with i h h' using h.sub h'

lemma mul {f g : Hy (I → E → ℝ)}
    (hf : Arrives K f t x) (hg : Arrives K g t x) :
    Arrives K (fun u y => f u y * g u y) t x := by
  intro n
  filter_upwards [hf n, hg n] with i h h' using h.mul h'

lemma smul {f : Hy (I → E → ℝ)}
    (hf : Arrives K f t x) (hg : Arrives K g t x) :
    Arrives K (fun u y => f u y • g u y) t x := by
  intro n
  filter_upwards [hf n, hg n] with i h h' using h.smul h'

lemma prodMk {g : Hy (I → E → G)}
    (hf : Arrives K f t x) (hg : Arrives K g t x) :
    Arrives K (fun u y => (f u y, g u y)) t x := by
  intro n
  filter_upwards [hf n, hg n] with i h h' using h.prodMk h'

lemma clm_apply {f : Hy (I → E → F →L[ℝ] G)}
    (hf : Arrives K f t x) (hg : Arrives K g t x) :
    Arrives K (fun u y => f u y (g u y)) t x := by
  intro n
  filter_upwards [hf n, hg n] with i h h' using h.clm_apply h'

lemma fderiv (hf : Arrives K f t x) : Arrives K (fun u => fderiv ℝ (f u)) t x :=
  fun n => (hf (n+1)).mono fun h => h.fderiv_right (by norm_cast)

end Arrives

namespace Travels

variable {Ω : Hy (I → Set E)}

lemma ev (hf : Travels K Ω f) (n : ℕ) :
    Ev (∀ t ∈ K, ∀ x ∈ Ω t, TendsCAt n (𝓝[K] t) f (f t) x) := by
  simp only [ev_forall, ev_imp]
  exact fun _ ht _ hx => hf ht hx n

lemma of_ev (h : ∀ n : ℕ, Ev (∀ t ∈ K, ∀ x ∈ Ω t, TendsCAt n (𝓝[K] t) f (f t) x)) :
    Travels K Ω f := by
  simp only [ev_forall, ev_imp] at h
  exact fun _ ht _ hx n => h n _ ht _ hx

lemma mono (hf : Travels K Ω f) {A : Hy (I → Set E)} (hΩ : Ev (∀ t ∈ K, A t ⊆ Ω t)) :
    Travels K A f := by
  intro t ht x hx
  apply hf ht
  filter_upwards [ht,hx,hΩ] with i ht hx h using h _ ht hx

lemma reindex {σ : Hy (J → I)} (hf : Travels K Ω f)
    (hc : Ev (ContinuousOn σ L)) (hm : Ev (MapsTo σ L K)) :
    Travels L (fun u => Ω (σ u)) (fun u => f (σ u)) := by
  intro u hu x hx
  have hσ : Ev (σ u ∈ K) := by
    filter_upwards [hu, hm] with i h m using m h
  refine (hf hσ hx).reindex ?_
  filter_upwards [hc, hm, hu] with i c m h using (c _ h).tendsto_nhdsWithin m

end Travels

lemma Streams.arrives (hf : Streams K f) (ht : Ev (t ∈ K)) (x : Hy E) :
    Arrives K f t x :=
  hf ht (.of_forall (mem_univ _))

end

open EAlg WJ Matrix Zoom Cyl
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ### Flat equations -/

/-- Coefficients with symbol Λ. -/
def flatCoeff (i j : Ix) : Mat 10 10 :=
  W⁻¹ * Render.Gravity.linA mink (block (mink, 0) e₀) i j

def flatP (h : Fabric) : Fabric :=
  fun z => -(∑ i, ∑ j, flatCoeff i j *ᵥ pd i (pd j h) z)

/-- Quadratic forcing at a point (including factor 1/2). -/
def flatQJet : Jet2 (Ten ℝ) →L[ℝ] Jet2 (Ten ℝ) →L[ℝ] Ten ℝ :=
  (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (ein 0)) ((mink, 0), 0)

def flatQ (h : Fabric) : Fabric :=
  fun z => W⁻¹ *ᵥ (flatQJet (j2 h z) (j2 h z))

lemma flatCoeff_symbol (ξ : V 4) :
    ∑ i, ∑ j, (ξ i * ξ j) • flatCoeff i j = Λ 0 ξ := by
  have h := block_linA (mink, 0) e₀ 0 ξ
  rw [add_zero] at h
  rw [Λ, ← h]
  simp only [flatCoeff, Matrix.mul_sum, Matrix.mul_smul]

/-! ### Frequency data and margins -/

section

variable [Zoom]

/-- Slack depending also on position in the unbounded flat domain. -/
abbrev flat (z : Hy (V 4)) := Budget.subpow 0 (b⁻¹ * R 1 z)

structure Band (p : Hy Profile) : Prop where
  good : Ev (Profile.Good p)
  support : ∃ L : Hy ℝ, L ≲[subp] 1 ∧ Ev (1 ≤ L ∧ Profile.Band p L)
  jet (ξ : Hy (V 3)) : AllJetAt subp 1 p ξ

/-- `Clear S w`: S avoids some neighborhood of w of at least inverse
subpower width (only unit directions are tested). -/
def Clear (S : Hy (Set (V 3))) (w : Hy (V 3)) : Prop :=
  ∃ δ : Hy ℝ, 1 ≲[subp] δ ∧ Ev (0 < δ ∧ ∀ v ∈ S, rad v = 1 → δ ≤ rad (w - v))

abbrev Selector := Half → V 3 → ℝ

structure Selects (m : Hy Selector) : Prop where
  partition : Ev (∀ w : V 3, rad w = 1 → m .past w + m .future w = 1)
  smooth : Ev (∀ h, ContDiff ℝ ∞ (m h))
  jet (h : Hy Half) (w : Hy (V 3)) : AllJetAt subp 1 (m h) w

/-! ### Regular solve -/

def RegularSource (j : ℕ) (f : Hy Fabric) : Prop :=
  ∀ z : Hy (V 4), Reg (flat z) 1 ((R 1 z)^j / (R 1 z)^3) f z

structure RegularSolution (j : ℕ) (f u : Hy Fabric) : Prop where
  eqn : Ev (flatP u = f)
  thin (z : Hy (V 4)) : Thin (flat z) 1 ((R 1 z)^j / R 1 z) u z

def QuietOff (j : ℕ) (S : Hy (Half → Set (V 3))) (u : Hy Fabric) : Prop :=
  ∀ ⦃h : Hy Half⦄ ⦃z : Hy (V 4)⦄, Ev (OnCone h 1 z) → Clear (S h) (bearing h z) →
    Reg (flat z) 1 ((R 1 z)^j / R 1 z) u z

/-- Exceptional solve at j=0. `f` still regular as above. -/
def Quadratic (S : Hy (Set (V 3))) (f : Hy Fabric) : Prop :=
  ∃ p : Hy Profile, ∃ v : Hy Fabric, Band p ∧
    Ev (Profile.Support p S) ∧
    (∀ z : Hy (V 4), Thin (flat z) 1 ((R 1 z)⁻¹) v z) ∧
    Ev (∀ z, v z ≠ 0 → ∃ h, OnCone h 1 z ∧ bearing h z ∈ S) ∧
    Ev (f = flatQ (Profile.wave p) + flatP v)

end

/-- Interface for Xh2.2. -/
class FourierTheory : Prop where
  /-- Free linear pulse estimates. -/
  wave [Zoom] [Early] {p : Hy Profile} (hp : Band p) (z : Hy (V 4)) (j : ℕ) :
    Thin (flat z) 1 (1 / (R 1 z * d 1 z ^ j)) (Profile.wave p) z
  wave_quiet [Zoom] [Early] {p : Hy Profile} (hp : Band p)
    {S : Hy (Set (V 3))} (hs : Ev (Profile.Support p S))
    {h : Hy Half} {z : Hy (V 4)} (hz : Ev (OnCone h 1 z))
    (hc : Clear S (bearing h z)) (j : ℕ) :
    Reg (flat z) 1 (1 / (R 1 z ^ j)) (Profile.wave p) z
  solve [Zoom] [Early] (j : ℕ) {I : Type} [TopologicalSpace I] [FirstCountableTopology I]
    {K : Hy (Set I)} (hK : Ev (IsCompact K))
    {m : Hy (I → Selector)} (hm : ∀ t : Hy I, Ev (t ∈ K) → Selects (m t))
    (hloc : Ev (∀ t ∈ K, ∀ᶠ s in 𝓝[K] t, m s = m t))
    {f : Hy (I → Fabric)} (hf : Streams K f)
    (hg : ∀ t : Hy I, Ev (t ∈ K) → RegularSource j (f t)) :
    ∃ u : Hy (I → Fabric), Streams K u ∧
      ∀ t : Hy I, Ev (t ∈ K) →
        RegularSolution j (f t) (u t) ∧
        QuietOff j (fun h => Function.support (m t h)) (u t) ∧
        (j = 0 → ∀ S : Hy (Set (V 3)), Quadratic S (f t) → QuietOff j (fun _ => S) (u t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse
