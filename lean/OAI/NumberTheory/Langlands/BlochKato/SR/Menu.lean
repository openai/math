module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Stations
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import OAI.Probability.Langlands.CovarianceDiagonalization
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Axes of a chart

Elementary facts on pure and joint values on diagonal planes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open scoped _root_.Matrix ComplexOrder

variable {ι : Type} [DecidableEq ι]

theorem axH (s r : ℝ) :
    (axisPt s r).val.submatrix (ixH (ι := ι)) ixH =
      Matrix.diagonal fun _ ↦ (Real.exp s : ℂ) := by
  ext
  simp [axisPt, ixH, Matrix.diagonal_apply, -Complex.ofReal_exp, mul_div_cancel₀ s two_ne_zero]

theorem axV (s r : ℝ) :
    (axisPt s r).val.submatrix (ixV (ι := ι)) ixV =
      Matrix.diagonal fun _ ↦ (Real.exp r : ℂ) := by
  ext
  simp [axisPt, ixV, Matrix.diagonal_apply, -Complex.ofReal_exp, mul_div_cancel₀ r two_ne_zero]

theorem axH_le {s t : ℝ} (h : s ≤ t) (r r' : ℝ) :
    BlockLE (ixH (ι := ι)) (axisPt s r) (axisPt t r') := by
  rw [BlockLE, axH, axH, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  exact fun _ => sub_nonneg.mpr (Complex.real_le_real.mpr (Real.exp_le_exp.mpr h))

theorem axV_le {s t : ℝ} (h : s ≤ t) (r r' : ℝ) :
    BlockLE (ixV (ι := ι)) (axisPt r s) (axisPt r' t) := by
  rw [BlockLE, axV, axV, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  exact fun _ => sub_nonneg.mpr (Complex.real_le_real.mpr (Real.exp_le_exp.mpr h))

namespace Ports

open Probability.Langlands

variable [Fintype ι] {G : Ground} (p : Ports ι G)
variable {a b : ℝ}

theorem h_ax (ha : 0 < a) (x : G.X) (s r : ℝ) :
    p.D.d.h.M a (p.ax x s r) = p.H x a s :=
  (p.horiz x (axH_le le_rfl _ _) ha).antisymm (p.horiz x (axH_le le_rfl _ _) ha)

theorem v_ax (hb : 0 < b) (x : G.X) (s r : ℝ) :
    p.D.d.v.M b (p.ax x s r) = p.V x b r :=
  (p.vert x (axV_le le_rfl _ _) hb).antisymm (p.vert x (axV_le le_rfl _ _) hb)

theorem mix_ax (ha : 0 < a) (hb : 0 < b) (x : G.X) (s r : ℝ) :
    (p.D.d.mix a b).M 1 (p.ax x s r) =
      a * p.H x a s + b * p.V x b r + a * b * p.S x a b s r := by
  rw [Deck.S_eq ha hb, p.h_ax ha, p.v_ax hb]
  rfl

theorem H_anti (ha : 0 < a) (x : G.X) : Antitone (p.H x a) :=
  fun _ _ h => p.horiz x (axH_le h _ _) ha

theorem V_anti (hb : 0 < b) (x : G.X) : Antitone (p.V x b) :=
  fun _ _ h => p.vert x (axV_le h _ _) hb

theorem H_mono (ha : 0 < a) {c} (hac : a ≤ c) (x : G.X) (s : ℝ) :
    p.H x a s ≤ p.H x c s := p.D.d.h.M_mono ha hac _

theorem V_mono (hb : 0 < b) {c} (hbc : b ≤ c) (x : G.X) (r : ℝ) :
    p.V x b r ≤ p.V x c r := p.D.d.v.M_mono hb hbc _

theorem S_nonneg (ha : 0 < a) (hb : 0 < b) (x : G.X) (s r : ℝ) :
    0 ≤ p.S x a b s r := Deck.S_nonneg ha hb _

variable [Nonempty ι]

theorem ax_dist (x y : G.X) (s r t u : ℝ) :
    dist (p.ax x s r) (p.ax y t u) ^ 2 =
      dist x y ^ 2 + ((s-t)^2 + (r-u)^2)/4 := by
  rw [ax, ax, p.chart, axisPt, axisPt, Cov.dist_diag_sq]
  congr 1
  apply (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)).mpr
  simp [Fintype.sum_sum_type]
  ring

theorem ax_half (x y : G.X) (s r : ℝ) :
    halfDist (p.ax x s r) (p.ax y s r) = halfDist x y := by
  simp [halfDist, p.ax_dist]

theorem ax_interp (x y : G.X) (s r t u : ℝ) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    interp (p.ax x s r) (p.ax y t u) c =
      p.ax (interp x y c) ((1-c)*s + c*t) ((1-c)*r + c*u) := by
  symm
  apply eq_interp hc hc'
  all_goals
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_eq
    rw [mul_pow, p.ax_dist, p.ax_dist]
  · rw [dist_interp_left x y hc hc']
    ring
  · rw [dist_interp_right x y hc hc']
    ring

open _root_.Filter
open scoped Topology

variable {A : Type*} {l : Filter A} {x : G.X} {s r : ℝ} {y : A → G.X} {t u : A → ℝ}

theorem tendsto_ax (hx : Tendsto y l (𝓝 x)) (hs : Tendsto t l (𝓝 s))
    (hr : Tendsto u l (𝓝 r)) :
    Tendsto (fun i ↦ p.ax (y i) (t i) (u i)) l (𝓝 (p.ax x s r)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((hx.dist (tendsto_const_nhds (x := x))).pow 2).add
    ((((hs.sub_const s).pow 2).add ((hr.sub_const r).pow 2)).div_const 4)
  simpa [← p.ax_dist, Real.sqrt_sq dist_nonneg] using h.sqrt

theorem tendsto_H (ha : 0 < a) (hx : Tendsto y l (𝓝 x)) (hs : Tendsto t l (𝓝 s)) :
    Tendsto (fun i ↦ p.H (y i) a (t i)) l (𝓝 (p.H x a s)) :=
  ((p.D.d.h.continuous_M ha).tendsto _).comp (p.tendsto_ax hx hs tendsto_const_nhds)

theorem tendsto_V (hb : 0 < b) (hx : Tendsto y l (𝓝 x)) (hr : Tendsto u l (𝓝 r)) :
    Tendsto (fun i ↦ p.V (y i) b (u i)) l (𝓝 (p.V x b r)) :=
  ((p.D.d.v.continuous_M hb).tendsto _).comp (p.tendsto_ax hx tendsto_const_nhds hr)

theorem tendsto_S (ha : 0 < a) (hb : 0 < b)
    (hx : Tendsto y l (𝓝 x)) (hs : Tendsto t l (𝓝 s)) (hr : Tendsto u l (𝓝 r)) :
    Tendsto (fun i ↦ p.S (y i) a b (t i) (u i)) l (𝓝 (p.S x a b s r)) :=
  ((Deck.continuous_S ha hb).tendsto _).comp (p.tendsto_ax hx hs hr)

theorem H_interp (ha : 0 < a) (x y : G.X) (s t : ℝ) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (1-c) * p.H x a s + c * p.H y a t ≤ p.H (interp x y c) a ((1-c)*s + c*t) := by
  have h := p.D.d.h.M_joint_concave ha ha (p.ax x s 0) (p.ax y t 0) hc hc'
  rw [p.ax_interp _ _ _ _ _ _ hc hc', ← add_mul, sub_add_cancel, one_mul,
    p.h_ax ha, p.h_ax ha, p.h_ax ha] at h
  exact h

theorem V_interp (hb : 0 < b) (x y : G.X) (r u : ℝ) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (1-c) * p.V x b r + c * p.V y b u ≤ p.V (interp x y c) b ((1-c)*r + c*u) := by
  have h := p.D.d.v.M_joint_concave hb hb (p.ax x 0 r) (p.ax y 0 u) hc hc'
  rw [p.ax_interp _ _ _ _ _ _ hc hc', ← add_mul, sub_add_cancel, one_mul,
    p.v_ax hb, p.v_ax hb, p.v_ax hb] at h
  exact h

/-- For given y, moving x slightly in the projected vertical direction:
bound on distance cost (relative to y), and simultaneous lower bounds
for horizontal gains. This will pay for integrated S. -/
theorem direction (hp : p.Projection) (hb : 0 < b) (x y : G.X) (r : ℝ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∃ w : G.X,
        halfDist y w - halfDist y x ≤
          u * (b * (p.V x b r - p.V y b r)) + u^2 * C ∧
        ∀ a : ℝ, 0 < a → ∀ s,
          u * (b * p.S x a b s r) - u^2 * C / a ≤ p.H w a s - p.H x a s := by
  let C := 2*b * (p.V x (2*b) r - p.V x b r)
  have bound (s : ℝ) :
      halfDist (p.ax x s r) (p.D.d.v.prox b (p.ax x s r)) ≤ C := by
    have h := half_double p.D.d.v hb (p.ax x s r)
    rwa [p.v_ax hb, p.v_ax (mul_pos two_pos hb)] at h
  refine ⟨C, ?_⟩
  intro u hu hu'
  obtain ⟨w, hw⟩ := hp x r hb hu hu'
  refine ⟨w, ?_, ?_⟩
  · have h := half_step p.D.d.v hb _ _ hu hu' ((hw 0).1 y)
    rw [p.ax_half, p.ax_half, p.v_ax hb, p.v_ax hb] at h
    exact h.trans (by gcongr; apply bound)
  intro a ha s
  rw [← p.h_ax ha w s r, ← p.h_ax ha x s r]
  let j : Station p.D := ⟨a, b, p.ax x s r, ha, hb⟩
  calc
    _ ≤ u * (b * p.S x a b s r) - u^2 * halfDist j.x j.q / a := by
      gcongr
      exact bound s
    _ ≤ _ := j.step hu hu' ((hw s).2 a ha)

end Ports
end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Implicit surplus lemma

Paper 9 SR §44. Replace gradient ascent and infinitesimal
vertical gain by an actual proximal step. After the step, the gain
pays for the surplus evaluated **at the new point**, which is
convenient for both the witness and the energy estimate.

To include the possibility of averaging horizontal entries (finite
sums as well as integrals), a menu abstractly consists of:

* A continuous concave objective F on the ground;
* Proposed average surplus Z against any vertical entry;
* A rule that pointwise bounds, relating surplus to horizontal
  gain, imply corresponding bounds with F and Z.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Ports

open _root_.Filter
open scoped Topology

variable {ι : Type} [DecidableEq ι] [Fintype ι] {G : Ground}
variable (p : Ports ι G)

/-- A horizontal menu. -/
structure Menu (F : G.X → ℝ) (Z : G.X → ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous F
  concave (x y : G.X) {t : ℝ} :
    0 ≤ t → t ≤ 1 → (1-t) * F x + t * F y ≤ F (interp x y t)
  lift : ∃ e : ℝ, ∀ (x y : G.X) {b}, 0 < b → ∀ r t d : ℝ,
    (∀ a, 0 < a → ∀ s,
      t * p.S x a b s r - d / a ≤ p.H y a s - p.H x a s) →
    t * Z x b r - d * e ≤ F y - F x

theorem menu_single [Nonempty ι] {a : ℝ} (ha : 0 < a) (s : ℝ) :
    p.Menu (fun x ↦ p.H x a s) (fun x b r ↦ p.S x a b s r) where
  continuous := continuous_iff_continuousAt.mpr fun _ =>
    p.tendsto_H ha tendsto_id tendsto_const_nhds
  concave x y t h h' := by
    simpa only [← add_mul, sub_add_cancel, one_mul] using p.H_interp ha x y s s h h'
  lift := ⟨a⁻¹, fun x y _ _ r t d h => by rw [← div_eq_mul_inv]; exact h _ ha _⟩

namespace Menu

variable {p} {F F' : G.X → ℝ} {Z Z' : G.X → ℝ → ℝ → ℝ}

theorem add (m : p.Menu F Z) (n : p.Menu F' Z') :
    p.Menu (fun x ↦ F x + F' x) (fun x b r ↦ Z x b r + Z' x b r) where
  continuous := m.continuous.add n.continuous
  concave x y t h h' := by
    linear_combination m.concave x y h h' + n.concave x y h h'
  lift := by
    obtain ⟨e, he⟩ := m.lift
    obtain ⟨f, hf⟩ := n.lift
    refine ⟨e + f, ?_⟩
    intro x y b hb r t d h
    linear_combination he x y hb r t d h + hf x y hb r t d h

theorem scale (m : p.Menu F Z) {c : ℝ} (hc : 0 ≤ c) :
    p.Menu (fun x ↦ c * F x) (fun x b r ↦ c * Z x b r) where
  continuous := m.continuous.const_mul c
  concave x y t h h' := by
    linear_combination c * m.concave x y h h'
  lift := by
    obtain ⟨e, he⟩ := m.lift
    refine ⟨c * e, ?_⟩
    intro x y b hb r t d h
    linear_combination c * he x y hb r t d h

/-- Proximal inequality, without requiring choice of an optimizer. -/
def Prox (F : G.X → ℝ) (δ : ℝ) (y x : G.X) : Prop :=
  ∀ w : G.X,
    δ * (F w - F x) ≤ halfDist y w - halfDist y x - halfDist x w

variable {y x : G.X} {δ : ℝ}

theorem Prox.rise (h : Prox F δ y x) :
    dist x y ^ 2 ≤ δ * (F x - F y) := by
  have h₀ := h y
  rw [halfDist_self, halfDist_comm y, halfDist] at h₀
  linear_combination h₀

theorem Prox.pay (h : Prox F δ y x) (w : G.X) :
    δ * (F w - F x) ≤ halfDist y w - halfDist y x :=
  (h w).trans (sub_le_self _ (halfDist_nonneg ..))

theorem exists_prox (m : p.Menu F Z) (hδ : 0 < δ) (y : G.X) :
    ∃ x, Prox F δ y x := by
  let f : Concave G.X :=
    { dom := Set.univ
      val := F
      nonempty := ⟨y, trivial⟩
      concave := ⟨by intro _ _ _ _ _ _ _; trivial, by
        intro x _ z _ t
        exact m.concave x z⟩
      isClosed := fun a => by
        simpa only [Set.mem_univ, true_and] using
          (isClosed_le (f := fun _ => a) continuous_const m.continuous) }
  refine ⟨f.prox δ y, ?_⟩
  intro w
  change δ * (f w - f _) ≤ _
  linear_combination half_gap f hδ y (show w ∈ f.dom from trivial) + half_prox_eq f hδ y

/-- Vertical gain along the horizontal proximal step. -/
theorem gain [Nonempty ι] (m : p.Menu F Z) (hp : p.Projection)
    (hδ : 0 < δ) (h : Prox F δ y x) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    δ * Z x b r ≤ p.V x b r - p.V y b r := by
  apply le_of_mul_le_mul_left _ hb
  obtain ⟨e, he⟩ := m.lift
  obtain ⟨C, hC⟩ := p.direction hp hb x y r
  have lim : Tendsto
      (fun u ↦ b * (p.V x b r - p.V y b r) + u * (C + δ * C * e))
      (𝓝[>] (0:ℝ)) (𝓝 (b * (p.V x b r - p.V y b r))) := by
    have h₀ : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds (x := b * (p.V x b r - p.V y b r)) |>.add
        (h₀.mul_const (C + δ * C * e))
  apply ge_of_tendsto lim
  filter_upwards [Ioc_mem_nhdsGT one_pos] with u hu
  obtain ⟨w, cost, gain⟩ := hC u hu.1.le hu.2
  have a := he x w hb r (u*b) (u^2*C) (by simpa only [mul_assoc] using gain)
  apply le_of_mul_le_mul_left _ hu.1
  linear_combination δ * a + h.pay w + cost

end Menu
end OAI.NumberTheory.Langlands.BlochKato.SR.Ports
