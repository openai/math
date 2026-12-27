module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.EnergyCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.ClosedProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Transport

/-!
# Continuum energy on closed surfaces

Basic results (more in `Energy`). The inequalities here pass from the cost
of finite hole data to the energy of fields on the closed surface.
All closed-surface fields nice = locally Lipschitz at all points;
no bound required.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

namespace W

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]

/-! ## Hole cost naturality -/

lemma Preserves.j_eq {p : X → Y} (hp : Preserves p) (hd : Isometry p)
    (H : Config S ι) (x) :
    j H (p ∘ x) = j H x := Impl.Preserves.j_eq hp hd H x

lemma Preserves₂.j_eq {p : X → Y → Z} (hp : Preserves₂ p)
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2)
    (H : Config S ι) (x y) :
    j H (fun i => p (x i) (y i)) = j H x + j H y := Impl.Preserves₂.j_eq hp hd H x y

/-! ## Sampling -/

variable {f g : S → X}

/-- Universal sequence of sparse samples. -/
noncomputable def sample (S : Type) [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S] :
    ℕ → Sample S := Impl.sample S

lemma sample_tendsto (hf : ∀ z, NiceAt f z) :
    Tendsto (fun n => j (sample S n).H (f ∘ (sample S n).center))
      atTop (𝓝 (energy f)) :=
  Impl.sample_tendsto hf

lemma Certifies.le {d} (h : Certifies f d) (hf : ∀ z, NiceAt f z) :
    d ≤ energy f := Impl.Certifies.le h hf

lemma energy_lsc {A : Type*} {l : Filter A} {F : A → S → X}
    (hF : ∀ᶠ a in l, ∀ z, NiceAt (F a) z)
    (hf : ∀ z, NiceAt f z) (h : TendstoUniformly F f l)
    {d : ℝ} (hd : d < energy f) :
    ∀ᶠ a in l, d < energy (F a) := Impl.energy_lsc hF hf h hd

/-! ## Gauge locality -/

/-- Energy change agrees under locally gauge-matched alterations. -/
lemma energy_gauge {f₀ f₁ : S → X} {F₀ F₁ : S → Y}
    (hf₀ : ∀ z, NiceAt f₀ z) (hf₁ : ∀ z, NiceAt f₁ z)
    (hF₀ : ∀ z, NiceAt F₀ z) (hF₁ : ∀ z, NiceAt F₁ z)
    {K : Set S} (hK : IsClosed K) (hf : EqOn f₀ f₁ Kᶜ) (hF : EqOn F₀ F₁ Kᶜ)
    (hg : ∀ z ∈ K, ∃ u ∈ 𝓝 z, ∃ g, GaugeOn g u ∧
      (∀ w ∈ u, g w (f₀ w) = F₀ w) ∧ (∀ w ∈ u, g w (f₁ w) = F₁ w)) :
    energy f₁ - energy f₀ = energy F₁ - energy F₀ :=
  Impl.energy_gauge hf₀ hf₁ hF₀ hF₁ hK hf hF hg

/-! ## Minimum -/

/-- A W solution minimizes energy against changes in its open domain. -/
lemma energy_min (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    {u : Set S} (h : On f u) (he : EqOn f g uᶜ) :
    energy f ≤ energy g := Impl.energy_min hf hg h he

lemma eq_solve_of_energy_le (hf : ∀ z, NiceAt f z)
    (H : Config S ι) (x : ι → X) (he : ∀ i, ∀ z ∈ (H.hole i).disk, f z = x i)
    (hle : energy f ≤ energy (solve H x)) :
    f = solve H x := Impl.eq_solve_of_energy_le hf H x he hle

/-! ## Dirichlet energy estimates -/

variable [MeasurableSpace S] [BorelSpace S]

/-- Lower radial bound. -/
lemma dir_dist_le_energy (hf : ∀ z, NiceAt f z) (o : X) :
    ((dir ℝ).mass (fun z => dist (f z) o)).real univ ≤ energy f :=
  Impl.dir_dist_le_energy hf o

/-- Upper radial bound. Thus along rays we get equality. -/
lemma energy_le_radial (hf : ∀ z, NiceAt f z) (o : X) :
    energy f ≤ 2 * ((dir X).mass f).real univ -
      ((dir ℝ).mass (fun z => dist (f z) o)).real univ :=
  Impl.energy_le_radial hf o

/-- Symmetric paired interpolation inequality. -/
lemma energy_pair (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    {t : S → ℝ} (ht : ∀ z, NiceAt t z) (ht' : ∀ z, t z ∈ Icc (0:ℝ) 1) :
    energy (fun z => mix (t z) (f z) (g z)) +
      energy (fun z => mix (t z) (g z) (f z)) ≤
      energy f + energy g +
        ( ((dir ℝ).mass (fun z => (1 - 2 * t z) * dist (f z) (g z))).real univ -
          ((dir ℝ).mass (fun z => dist (f z) (g z))).real univ ) / 2 :=
  Impl.energy_pair hf hg ht ht'

/-- Sine-cutoff variant. -/
lemma energy_swap (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    {θ : S → ℝ} (hθ : ∀ z, NiceAt θ z) :
    energy (fun z => mix ((1 - Real.cos (θ z)) / 2) (f z) (g z)) +
      energy (fun z => mix ((1 - Real.cos (θ z)) / 2) (g z) (f z)) ≤
      energy f + energy g +
        (∫ z, dist (f z) (g z) ^ 2 ∂((dir ℝ).mass θ)) / 2 :=
  Impl.energy_swap hf hg hθ

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
