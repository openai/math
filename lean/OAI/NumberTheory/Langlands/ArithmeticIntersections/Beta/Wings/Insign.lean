module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings
public import OAI.NumberTheory.Langlands.Jensen.CellMarks
import OAI.NumberTheory.Langlands.BLine.PSH

/-!
# Signed expressions on wings, including uniform d₁ limits

Use on arbitrary relatively compact open collars. Thus for expressions and
approximations uniform on compact subdomains, apply to each such choice of
collars separately. Totalize all stage families away from sampled pieces;
estimates for approximations are only required on active samples.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings

open CategoryTheory.Langlands

section

open BLine

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac} [Tensor C] [Rows C]
  {Ω : Type} {b : Box K} {S : LMS C} (W : Wings b S) (s : Stage b Ω)

/-- Active samples on a stage. -/
inductive Active : Ω → Prop
  | center : Active s.o
  | collar {x : BLine K} (hx : x ∈ b.bd) {z : K} (hz : pt z ∈ W.U x) :
      Active (s.read x z)

variable [IsAlgClosed K] [CompleteSpace K] in
lemma Comparison.uniform {f : Ω → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : Ω → ℝ, W.Comparison s g ∧
      ∀ i, W.Active s i → dist (f i) (g i) ≤ ε) :
    W.Comparison s f := by
  have hf (x) (hx : x ∈ b.bd) : WPSHOn (W.U x) (s.germ f x) := by
    intro y hy
    refine wpshAt_of_uniform ((W.isOpen x hx).mem_nhds hy) (fun ε he => ?_)
    obtain ⟨g,hg,hfg⟩ := h ε he
    exact ⟨_, hg.wpsh x hx, fun _ hz => by rw [← Real.dist_eq]; exact hfg _ (.collar hx hz)⟩
  refine ⟨hf, le_of_forall_pos_le_add (fun ε he => ?_)⟩
  obtain ⟨g,hg,hfg⟩ := h _ (half_pos he)
  have hbd (x) (hx : x ∈ b.bd) :
      extend (s.germ g x) x ≤ extend (s.germ f x) x + ε / 2 := by
    have a := hf x hx x (W.mem x hx)
    have c := wpshAt_const (x := x) (ε / 2)
    rw [← extend_const (x := x) (ε / 2), ← a.extend_add c]
    apply (hg.wpsh x hx x (W.mem x hx)).boundedAt.extend_mono (a.add c).boundedAt
    filter_upwards [x.tendsto_pt_cn.eventually ((W.isOpen x hx).mem_nhds (W.mem x hx))]
      with z hz
    have hj : dist (s.germ f x z) (s.germ g x z) ≤ _ := hfg _ (.collar hx hz)
    rw [Real.dist_eq, abs_le] at hj
    exact (by linarith)
  have hs : s.edge g ≤ s.edge f + ε / 2 := by
    have hm := b.trunk_subset s.mem
    simpa only [Stage.edge, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      b.sum_weight hm, one_mul] using Finset.sum_le_sum
        (fun x hx => mul_le_mul_of_nonneg_left (hbd x hx) (b.weight_nonneg hm x))
  have hc := hfg _ .center
  rw [Real.dist_eq, abs_le] at hc
  linarith [hg.le]

end

open BLine LForm Jensen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
  {Ω : Type} {b : Box K}
  (W : Wings b (FB.system C)) (s : Stage b Ω)
variable {P Q R : FG C} {A : LForm P} {B : LForm Q} {D : LForm R} {σ τ τ' : Rack.Side}

/-- Exact plays: signed on collars and linked to signed on trunk. -/
abbrev Sign (σ : Rack.Side) (x : Ω → Cell A) :=
  W.Plays s (fun U g => CellSignedOn U g σ) x

/-- Signed up to uniform approximation on active samples in d₁ by exact plays. -/
def Insign (σ : Rack.Side) (x : Ω → Cell A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y : Ω → Cell A, W.Sign s σ y ∧
    ∀ i, W.Active s i → rdist (x i) (y i) ≤ ε

variable {W s} {x : Ω → Cell A} {y : Ω → Cell B}

lemma Sign.insign (h : W.Sign s σ x) : W.Insign s σ x :=
  fun _ he => ⟨_, h, fun _ _ => by simpa using he.le⟩

lemma Insign.uniform (h : ∀ ε : ℝ, 0 < ε → ∃ y : Ω → Cell A,
    W.Insign s σ y ∧ ∀ i, W.Active s i → rdist (x i) (y i) ≤ ε) :
    W.Insign s σ x := by
  intro ε he
  obtain ⟨y,hy,hxy⟩ := h _ (half_pos he)
  obtain ⟨z,hz,hyz⟩ := hy _ (half_pos he)
  refine ⟨z,hz,fun i hi => (rdist_triangle _ (y i) _).trans ?_⟩
  exact (add_le_add (hxy i hi) (hyz i hi)).trans_eq (add_halves ε)

/-- Generic binary rule (also sample-dependent) using a Lipschitz constant for d₁. -/
lemma Insign.binary (hx : W.Insign s σ x) (hy : W.Insign s τ y)
    {t : Ω → Cell A → Cell B → Cell D}
    (ht : ∀ {x y}, W.Sign s σ x → W.Sign s τ y → W.Sign s τ' (fun i => t i (x i) (y i)))
    (c : ℝ)
    (hl : ∀ i, W.Active s i → ∀ x u y v, rdist (t i x y) (t i u v) ≤
      c * (rdist x u + rdist y v)) :
    W.Insign s τ' (fun i => t i (x i) (y i)) := by
  intro ε he
  let c' := max 1 c
  have hc' : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨u,hu,hxu⟩ := hx _ (half_pos (div_pos he hc'))
  obtain ⟨v,hv,hyv⟩ := hy _ (half_pos (div_pos he hc'))
  refine ⟨_,ht hu hv,fun i hi => (hl i hi ..).trans ?_⟩
  have h := add_le_add (hxu i hi) (hyv i hi)
  rw [add_halves, le_div_iff₀' hc'] at h
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 c)
    (add_nonneg (rdist_nonneg ..) (rdist_nonneg ..))).trans h

lemma Insign.map (hx : W.Insign s σ x)
    {t : Ω → Cell A → Cell D}
    (ht : ∀ {x}, W.Sign s σ x → W.Sign s τ (fun i => t i (x i)))
    (c : ℝ)
    (hl : ∀ i, W.Active s i → ∀ x u, rdist (t i x) (t i u) ≤ c * rdist x u) :
    W.Insign s τ (fun i => t i (x i)) := by
  refine hx.binary (t := fun i x _ => t i x) hx (fun h _ => ht h) (max 0 c) ?_
  intro i hi x u y v
  exact (hl i hi x u).trans (mul_le_mul (le_max_right ..)
    (le_add_of_nonneg_right (rdist_nonneg ..)) (rdist_nonneg ..) (le_max_left ..))

lemma Insign.map₂ (hx : W.Insign s σ x) (hy : W.Insign s τ y)
    {t : Cell A → Cell B → Cell D}
    (ht : ∀ {U : Set (BLine K)} {g x y}, IsOpen U → Jensen.On (FB.system C) U g →
      CellSignedOn U g σ x → CellSignedOn U g τ y →
      CellSignedOn U g τ' (fun z => t (x z) (y z)))
    (hc : UniformContinuous (Function.uncurry t))
    (c : ℝ)
    (hl : ∀ x u y v, rdist (t x y) (t u v) ≤ c * (rdist x u + rdist y v)) :
    W.Insign s τ' (fun i => t (x i) (y i)) :=
  hx.binary (t := fun _ => t) hy (fun a b => a.map₂ b hc ht)
    c (fun _ _ => hl)

lemma Insign.map₁ (hx : W.Insign s σ x)
    {t : Cell A → Cell D}
    (ht : ∀ {U : Set (BLine K)} {g x}, IsOpen U → Jensen.On (FB.system C) U g →
      CellSignedOn U g σ x →
      CellSignedOn U g τ (fun z => t (x z)))
    (hc : UniformContinuous t) (c : ℝ)
    (hl : ∀ x u, rdist (t x) (t u) ≤ c * rdist x u) :
    W.Insign s τ (fun i => t (x i)) :=
  hx.map (t := fun _ => t) (fun a => a.map hc ht) c (fun _ _ => hl)

variable [IsAlgClosed K] [CompleteSpace K]

lemma Insign.compare₂ (hx : W.Insign s σ x) (hy : W.Insign s τ y)
    {t : Cell A → Cell B → ℝ}
    (ht : ∀ {U : Set (BLine K)} {g x y}, IsOpen U → Jensen.On (FB.system C) U g →
      CellSignedOn U g σ x → CellSignedOn U g τ y →
      WPSHOn U (fun z => t (x z) (y z)))
    (hc : UniformContinuous (Function.uncurry t))
    (hl : ∀ x u y v, dist (t x y) (t u v) ≤ rdist x u + rdist y v) :
    W.Comparison s (fun i => t (x i) (y i)) := by
  apply Comparison.uniform
  intro ε he
  obtain ⟨u,hu,hxu⟩ := hx _ (half_pos he)
  obtain ⟨v,hv,hyv⟩ := hy _ (half_pos he)
  refine ⟨_, Plays.compare (hu.map₂ hv hc ht), fun i hi => (hl ..).trans ?_⟩
  exact (add_le_add (hxu i hi) (hyv i hi)).trans_eq (add_halves ε)

lemma Insign.compare₁ (hx : W.Insign s σ x)
    {t : Cell A → ℝ}
    (ht : ∀ {U : Set (BLine K)} {g x}, IsOpen U → Jensen.On (FB.system C) U g →
      CellSignedOn U g σ x → WPSHOn U (fun z => t (x z)))
    (hc : UniformContinuous t)
    (hl : ∀ x u, dist (t x) (t u) ≤ rdist x u) :
    W.Comparison s (fun i => t (x i)) :=
  hx.compare₂ (t := fun x _ => t x) hx (fun a b c _ => ht a b c)
    (hc.comp uniformContinuous_fst)
    (fun x u _ _ => (hl x u).trans (le_add_of_nonneg_right (rdist_nonneg ..)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings
