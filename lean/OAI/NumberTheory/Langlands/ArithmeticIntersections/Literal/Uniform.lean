module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Hensel

/-!
# Uniform arena

Bounded functions uniformly continuous in given pseudodistance form an Arena.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {Ω : Type*} {d : Ω → Ω → ℝ} {f g : Ω → K}

structure UC (d : Ω → Ω → ℝ) (f : Ω → K) : Prop where
  bound : ∃ C, 0 < C ∧ ∀ x, ‖f x‖ ≤ C
  uniform : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y, d x y ≤ δ → dist (f x) (f y) ≤ ε

lemma Ultra.dist_mul {a b x y : K} {c : ℝ} (hc : ‖a‖ * dist x y ≤ c)
    (hd : dist a b * ‖y‖ ≤ c) : dist (a*x) (b*y) ≤ c := by
  rw [dist_eq_norm, show a*x-b*y = a*(x-y)+(a-b)*y by ring]
  rw [dist_eq_norm, ← norm_mul] at hc hd
  exact Ultra.add hc hd

lemma Ultra.dist_add {a b x y : K} {c : ℝ} (ha : dist a b ≤ c) (hx : dist x y ≤ c) :
    dist (a+x) (b+y) ≤ c := by
  rw [dist_eq_norm] at ha hx ⊢
  rw [add_sub_add_comm]
  exact Ultra.add ha hx

def uniformArena (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    (d : Ω → Ω → ℝ) : Arena K Ω where
  Reg := UC d
  const a := ⟨⟨max ‖a‖ 1, by positivity, fun _ => le_max_left ..⟩,
    fun ε hε => ⟨ε,hε,fun _ _ _ => by rw [dist_self]; exact hε.le⟩⟩
  add hf hg := by
    obtain ⟨M,hM,bf⟩ := hf.bound
    obtain ⟨N,hN,bg⟩ := hg.bound
    refine ⟨⟨max M N, by positivity, fun x => Ultra.add
      ((bf x).trans (le_max_left ..)) ((bg x).trans (le_max_right ..))⟩, fun ε hε => ?_⟩
    obtain ⟨a,ha,fa⟩ := hf.uniform ε hε
    obtain ⟨b,hb,gb⟩ := hg.uniform ε hε
    exact ⟨min a b, by positivity, fun x y h =>
      Ultra.dist_add (fa x y (le_min_iff.mp h).1) (gb x y (le_min_iff.mp h).2)⟩
  mul hf hg := by
    obtain ⟨M,hM,bf⟩ := hf.bound
    obtain ⟨N,hN,bg⟩ := hg.bound
    refine ⟨⟨_, mul_pos hM hN, fun x => Ultra.mul (bf x) (bg x)⟩, fun ε hε => ?_⟩
    obtain ⟨a,ha,fa⟩ := hf.uniform (ε/N) (by positivity)
    obtain ⟨b,hb,gb⟩ := hg.uniform (ε/M) (by positivity)
    refine ⟨min a b, by positivity, fun x y h => Ultra.dist_mul ?_ ?_⟩
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (bf x) dist_nonneg).trans
        ((le_div_iff₀ hM).mp (gb x y (le_min_iff.mp h).2))
    · exact (mul_le_mul_of_nonneg_left (bg y) dist_nonneg).trans
        ((le_div_iff₀ hN).mp (fa x y (le_min_iff.mp h).1))
  inv {f c} hf hc hb := by
    have pos x := hc.trans_le (hb x)
    refine ⟨⟨c⁻¹, by positivity, fun x => ?_⟩, fun ε hε => ?_⟩
    · rw [norm_inv]; exact inv_anti₀ hc (hb x)
    obtain ⟨a,ha,fa⟩ := hf.uniform (ε*(c*c)) (by positivity)
    refine ⟨a,ha,fun x y h => ?_⟩
    rw [dist_inv_inv₀ (norm_pos_iff.mp (pos x)) (norm_pos_iff.mp (pos y)),
      div_le_iff₀ (mul_pos (pos x) (pos y))]
    exact (fa x y h).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hb x) (hb y) hc.le (norm_nonneg _)) hε.le)
  approx h := by
    constructor
    · obtain ⟨g,hg,hd⟩ := h 1 zero_lt_one
      obtain ⟨M,hM,bg⟩ := hg.bound
      exact ⟨max 1 M, by positivity, fun x => Ultra.via ((hd x).trans (le_max_left ..))
        ((bg x).trans (le_max_right ..))⟩
    · intro ε hε
      obtain ⟨g,hg,hd⟩ := h ε hε
      obtain ⟨a,ha,ga⟩ := hg.uniform ε hε
      exact ⟨a,ha,fun x y h => Ultra.trans (hd x)
        (Ultra.trans (ga x y h) ((dist_comm ..).trans_le (hd y)))⟩
  bdd h := by obtain ⟨M,-,hM⟩ := h.bound; exact ⟨M,hM⟩

def pairD (f g : Ω → K) (x y : Ω) : ℝ := max (dist (f x) (f y)) (dist (g x) (g y))

lemma pair_left (hf : ∀ x, ‖f x‖ ≤ 1) : (uniformArena K (pairD f g)).Reg f :=
  ⟨⟨1,zero_lt_one,hf⟩, fun ε hε => ⟨ε,hε, fun _ _ h => (max_le_iff.mp h).1⟩⟩

lemma pair_right (hg : ∀ x, ‖g x‖ ≤ 1) : (uniformArena K (pairD f g)).Reg g :=
  ⟨⟨1,zero_lt_one,hg⟩, fun ε hε => ⟨ε,hε, fun _ _ h => (max_le_iff.mp h).2⟩⟩

def pairArena (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) : Arena K Ω where
  Reg h := ∀ A : Arena K Ω, A.Reg f → A.Reg g → A.Reg h
  const x A _ _ := A.const x
  add h k A hf hg := A.add (h A hf hg) (k A hf hg)
  mul h k A hf hg := A.mul (h A hf hg) (k A hf hg)
  inv h hc hb A hf hg := A.inv (h A hf hg) hc hb
  approx h A hf hg := by
    refine A.approx fun ε hε => ?_
    obtain ⟨k,hk,hd⟩ := h ε hε
    exact ⟨k,hk A hf hg,hd⟩
  bdd h := (uniformArena K (pairD f g)).bdd (h _ (pair_left hf) (pair_right hg))

lemma continuous_of_pair [TopologicalSpace Ω] {k : Ω → K} (hf : Continuous f) (hg : Continuous g)
    (h : (uniformArena K (pairD f g)).Reg k) : Continuous k := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hk⟩ := UC.uniform h (ε/2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hf.tendsto x) δ hδ,
    Metric.tendsto_nhds.mp (hg.tendsto x) δ hδ] with y hy hy'
  exact (hk _ _ (max_le hy.le hy'.le)).trans_lt (half_lt_self hε)

lemma continuous_hensel [TopologicalSpace Ω] [CompleteSpace K]
    {P : Polynomial (Polynomial K)} {a b : ℝ} (hf : Continuous f) (hg : Continuous g)
    (bf : ∀ x, ‖f x‖ ≤ 1) (h : ∀ x, HenselData (Study.baseEval P (f x)) (g x) a b) :
    Continuous (fun x => hensel (Study.baseEval P (f x)) (g x)) :=
  continuous_of_pair hf hg ((uniformArena K _).reg_hensel_baseEval
    (pair_left bf) (pair_right (fun x => (h x).norm_le)) h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
