module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsHomPW

/-!
# Slab estimates and piecewise differentiation

* `SlabEstimates`: on compact half cylinders of duration ≥ 1/4, with
  uniform constants; includes mixed estimates, Gagliardo–Nirenberg and
  tame products.
* `coeff_div_pw`: distributional integration by parts identity for
  piecewise smooth fields with matching normal component.
* Some helpers for working with `PW`, `Twin`.

API: `[LocalPWAPI]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
public section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace RM

/-- Uniform Sobolev estimates through order `k` on a compact domain, for
fields valued in a given space. Constants `C` need not be uniform in `k`
or in the target.

The last estimate is a convenient consequence of `gn`. A
variant for products with different orders also follows using `gn`
and Hölder whenever ∑ jᵢ/kᵢ ≤ 1.
-/
structure SlabEstimates (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k N : ℕ) (C : ℝ) (s : Set ESU) (μ : Measure ESU) : Prop where
  fits {f : ESU → E} (hf : ∀ x ∈ s, CmAt ESU k f x) : dFits k μ f
  memLp {f : ESU → E} (hf : ∀ x ∈ s, CmAt ESU k f x) {w : List (Fin 4)}
    (hw : w.length ≤ k) {p : ENNReal} : MemLp (Ederivs w f) p μ
  sup {f : ESU → E} (hf : ∀ x ∈ s, CmAt ESU k f x) {w : List (Fin 4)}
    (hw : w.length + 3 ≤ k) {x} (hx : x ∈ s) :
    ‖Ederivs w f x‖ ≤ C * dNorm k μ f
  interp {f : ESU → E} (hf : ∀ x ∈ s, CmAt ESU k f x) {j : ℕ} (hj : j ≤ k) :
    dNorm j μ f ≤ C * lpNorm f 2 μ ^ (1 - (j:ℝ)/k) * dNorm k μ f ^ ((j:ℝ)/k)
  mixed {f : ESU → E} (hf : ∀ x ∈ s, CmAt ESU k f x)
    {w : List (Fin 4)} (hw : w.length ≤ k) :
    lpNorm (Ederivs w f) 2 μ ≤ C *
      dNorm k μ f ^ (1 - (w.count 0 : ℝ)/k) *
      (∑ j ∈ Finset.range (k+1), lpNorm (Ederivs (List.replicate j 0) f) 2 μ)
        ^ ((w.count 0 : ℝ)/k)
  gn {f : ESU → E} (hf : ∀ x ∈ s, CmAt ESU k f x)
    {j : ℕ} {w : List (Fin 4)} (hw : w.length ≤ j) (hj : j ≤ k)
    {B : ℝ} (hb : ∀ x ∈ s, ‖f x‖ ≤ B) {θ : ℝ} (hθ : θ ∈ Icc ((j:ℝ)/k) 1)
    {p : ENNReal} (hp : p⁻¹ = ENNReal.ofReal (θ/2)) :
    lpNorm (Ederivs w f) p μ ≤
      C * B ^ (1-θ) * lpNorm f 2 μ ^ (θ - (j:ℝ)/k) * dNorm k μ f ^ ((j:ℝ)/k)
  tame {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (hN : Fintype.card ι ≤ N)
    {f : ι → ESU → E} (hf : ∀ i x, x ∈ s → CmAt ESU k (f i) x)
    {w : ι → List (Fin 4)} (hw : ∑ i, (w i).length ≤ k)
    {B : ι → ℝ} (hb : ∀ i x, x ∈ s → ‖f i x‖ ≤ B i) :
    lpNorm (fun x => ∏ i, ‖Ederivs (w i) (f i) x‖) 2 μ ≤
      C * ∑ i, dNorm k μ (f i) * ∏ j ∈ Finset.univ.erase i, B j

end RM

class RM.LocalTwinCoreAPI : Prop where
  of_cm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ESU → E}
    (hf : Cm ESU ∞ f) : Twin I f f f
  const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} (v : E) :
    Twin I (fun _ => v) (fun _ => v) (fun _ => v)
  zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} :
    Twin I (0 : ESU → E) 0 0
  neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f a b : ESU → E}
    (hf : Twin I f a b) : Twin I (-f) (-a) (-b)
  add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f a b g c d : ESU → E}
    (hf : Twin I f a b) (hg : Twin I g c d) : Twin I (f+g) (a+c) (b+d)
  sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f a b g c d : ESU → E}
    (hf : Twin I f a b) (hg : Twin I g c d) : Twin I (f-g) (a-c) (b-d)
  prodMk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f a b : ESU → E}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g c d : ESU → G}
    (hf : Twin I f a b) (hg : Twin I g c d) :
    Twin I (fun p => (f p, g p)) (fun p => (a p, c p)) (fun p => (b p, d p))
  comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f a b : ESU → E}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : Twin I f a b) {φ : E → G} (hφ : ContDiff ℝ ∞ φ) :
    Twin I (fun p => φ (f p)) (fun p => φ (a p)) (fun p => φ (b p))
  sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {ι : Type} {s : Finset ι}
    {f a b : ι → ESU → E} (hf : ∀ i ∈ s, Twin I (f i) (a i) (b i)) :
    Twin I (∑ i ∈ s, f i) (∑ i ∈ s, a i) (∑ i ∈ s, b i)
  pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {ι : Type} [Fintype ι]
    {f a b : ESU → ι → E}
    (h : ∀ i, Twin I (fun p => f p i) (fun p => a p i) (fun p => b p i)) :
    Twin I f a b
  ed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f a b : ESU → E}
    (hf : Twin I f a b) (hI : IsOpen I) (i : Fin 4) :
    Twin I (Ederiv i f) (Ederiv i a) (Ederiv i b)
  eds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f a b : ESU → E}
    (hf : Twin I f a b) (hI : IsOpen I) (w : List (Fin 4)) :
    Twin I (Ederivs w f) (Ederivs w a) (Ederivs w b)
  eds_plus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f a b : ESU → E}
    (hf : Twin I f a b) (w : List (Fin 4)) :
    EqOn (Ederivs w f) (Ederivs w a) (Slab (interior I) ∩ {p | 0 < ESU.z p})
  eds_minus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f a b : ESU → E}
    (hf : Twin I f a b) (w : List (Fin 4)) :
    EqOn (Ederivs w f) (Ederivs w b) (Slab (interior I) ∩ {p | ESU.z p < 0})
  dNorm_plus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ} {f a b : ESU → E}
    (hf : Twin (Icc x y) f a b) (k : ℕ) :
    dNorm k (iSlabVol (Icc x y)) f = dNorm k (iSlabVol (Icc x y)) a
  dNorm_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ} {f a b : ESU → E}
    (hf : Twin (Icc x y) f a b) (k : ℕ) :
    let D := dNorm k (slabVol (Icc x y)) f
    let A := dNorm k (iSlabVol (Icc x y)) a
    let B := dNorm k (volESU.restrict (iSlabD (Icc x y))) b
    D ≤ A + B ∧ A ≤ D ∧ B ≤ D

namespace Twin
export RM.LocalTwinCoreAPI (of_cm const zero neg add sub prodMk comp sum pi ed eds eds_plus
  eds_minus dNorm_plus dNorm_split)
end Twin

class RM.LocalPWCoreAPI : Prop where
  of_cm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ESU → E}
    (hf : Cm ESU ∞ f) : PW I f
  const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} (v : E) :
    PW I (fun _ => v)
  zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} :
    PW I (0 : ESU → E)
  neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ESU → E}
    (hf : PW I f) : PW I (-f)
  add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ESU → E} {g : ESU → E}
    (hf : PW I f) (hg : PW I g) : PW I (f+g)
  sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ESU → E} {g : ESU → E}
    (hf : PW I f) (hg : PW I g) : PW I (f-g)
  prodMk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ESU → E}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ESU → G}
    (hf : PW I f) (hg : PW I g) :
    PW I (fun p => (f p, g p))
  comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ESU → E}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : PW I f) {φ : E → G} (hφ : ContDiff ℝ ∞ φ) :
    PW I (fun p => φ (f p))
  sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {ι : Type} {s : Finset ι}
    {f : ι → ESU → E} (hf : ∀ i ∈ s, PW I (f i)) :
    PW I (∑ i ∈ s, f i)
  pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {ι : Type} [Fintype ι]
    {f : ESU → ι → E}
    (h : ∀ i, PW I (fun p => f p i)) :
    PW I f
  ed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ESU → E}
    (hf : PW I f) (hI : IsOpen I) (i : Fin 4) :
    PW I (Ederiv i f)
  eds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ESU → E}
    (hf : PW I f) (hI : IsOpen I) (w : List (Fin 4)) :
    PW I (Ederivs w f)
  cmAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ESU → E}
    (hf : PW I f)
    {p} (hp : p ∈ splitSlab (interior I)) : CmAt ESU ∞ f p
  memLp_slab {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ} {f : ESU → E}
    (hf : PW (Icc x y) f) {q : ENNReal} :
    MemLp f q (slabVol (Icc x y))
  memLp_eds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ} {f : ESU → E}
    (hf : PW (Icc x y) f) (w : List (Fin 4)) {q : ENNReal} :
    MemLp (Ederivs w f) q (slabVol (Icc x y))
  dFits_slab {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ} {f : ESU → E}
    (hf : PW (Icc x y) f) (k : ℕ) : dFits k (slabVol (Icc x y)) f
  dNorm_add_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ} {f g : ESU → E}
    (hf : PW (Icc x y) f) (hg : PW (Icc x y) g) (k : ℕ) :
    dNorm k (slabVol (Icc x y)) (f+g) ≤
      dNorm k (slabVol (Icc x y)) f + dNorm k (slabVol (Icc x y)) g
  memLp_cyl [RM.Period] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    (hf : PW univ f)
    {q : ENNReal} : MemLp f q RM.cylVol

namespace PW
export RM.LocalPWCoreAPI (of_cm const zero neg add sub prodMk comp sum pi ed eds cmAt memLp_slab
  memLp_eds dFits_slab dNorm_add_le memLp_cyl)
end PW

namespace RM

class LocalPWAPI : Prop where
  twinCore : LocalTwinCoreAPI
  pwCore : LocalPWCoreAPI
  /-- Sobolev estimates on closed half and full cylinders of duration ≥ 1/4,
  cost independent of times. -/
  slabEstimates (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b : ℝ}, a + 1/4 ≤ b →
      SlabEstimates E k N C (iSlab (Icc a b)) (iSlabVol (Icc a b)) ∧
      SlabEstimates E k N C (Slab (Icc a b)) (slabVol (Icc a b)) ∧
      SlabEstimates E k N C (iSlabD (Icc a b)) (volESU.restrict (iSlabD (Icc a b)))
  /-- Weak divergence formula (there is no boundary term). -/
  coeff_div_pw [Period] {I : Type} [Fintype I]
    {f a b : Fin 4 → ESU → I → ℂ}
    (hf : ∀ i, Twin univ (f i) (a i) (b i))
    (hp : ∀ i, Per (f i))
    (hw : ∀ p, ESU.z p = 0 →
      ∑ i, Ederiv i ESU.z p • a i p = ∑ i, Ederiv i ESU.z p • b i p) :
    coeff (fun p => ∑ i, Ederiv i (f i) p) = ∑ i, frameOp i (coeff (f i))

attribute [instance] LocalPWAPI.twinCore LocalPWAPI.pwCore
export LocalPWAPI (slabEstimates coeff_div_pw)

end RM

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
