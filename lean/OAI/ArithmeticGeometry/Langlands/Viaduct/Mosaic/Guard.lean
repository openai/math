module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Split
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Predict
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Density

/-!
Reducing the array theorem to a finite rank-price witness.

Wanted: a signed combination K of pairings with (decorated)
terms, pricing all terms from below by pin (up to tolerance),
and panel symbols from above by rank (similarly).

At a fresh column j, restrict K to the panel there.
It has a density orthogonal to the noise of bit (0,j), yet must
cover both the bit and a prediction of its complement.
This puts an upper bound on residual variance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid
open scoped RealInnerProductSpace

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic

open NumberTheory.Langlands

@[expose] public def prices (d : Decoration) : Submodule ℝ (d.L → ℝ) :=
  Submodule.span ℝ (Set.range (fun (p : Term) (x : d.L) => rk (d.form p ⊓ x)))

@[expose] public def Guard : Prop :=
  ∀ {r density η} {d : Decoration}, d.Fits r density η → 0 < η → η ≤ 1 →
  ∃ K ∈ prices d,
    (∀ p : Term, rk (d.pin ⊓ d.form p) / rk d.pin - η ≤ K (d.form p)) ∧
    (∀ j, K (d.panel j) ≤ (1 + η) * rk (d.panel j) + η)

namespace Canvas

variable (c : Canvas)
open Filter

private lemma restrict {d : Decoration} {η} (h : d.Fits c.r c.density η)
    {K} (hK : K ∈ prices d) :
    ∀ᶠ j in cofinite,
      ∃ x ∈ c.avoid (0, j), ∀ u : Word, ⟪x, c.vec u⟫ = K (d.panel j ⊓ u.eval d.edge) := by
  induction hK using Submodule.span_induction with
  | zero =>
    exact Eventually.of_forall fun _ => ⟨0, Submodule.zero_mem _, by simp⟩
  | add K L _ _ hk hl =>
    filter_upwards [hk, hl] with j ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    exact ⟨_, (c.avoid _).add_mem hx hy, fun u => by rw [inner_add_left, hx', hy']; rfl⟩
  | smul a K _ hk =>
    filter_upwards [hk] with j ⟨x, hx, hx'⟩
    exact ⟨_, (c.avoid _).smul_mem a hx, fun u => by rw [real_inner_smul_left, hx']; rfl⟩
  | mem K hk =>
    obtain ⟨p, rfl⟩ := hk
    have ev : ∀ᶠ j in cofinite, .inl (0, j) ∉ p.inks := by
      let f : ℕ → Tile := fun j => .inl (0, j)
      have inj : Function.Injective f := by intro a b; simp [f]
      exact (mem_cofinite.mpr (by
        change (f ⁻¹' (p.inks : Set Tile))ᶜᶜ |>.Finite
        simpa using (p.inks.finite_toSet.preimage inj.injOn)))
    filter_upwards [ev] with j hj
    obtain ⟨x, hx, hx'⟩ := c.term_density h (0, j) (.inf p (.var (.inr j))) (by simp [hj])
    refine ⟨x, hx, fun u => ?_⟩
    rw [hx', d.form_inf, inf_assoc]
    rfl

private lemma pin_loss {d : Decoration} {η} (h : d.Fits c.r c.density η)
    (j) (u : Word) :
    c.r (.inf (.var (0, j)) u) - η ≤ rk (d.pin ⊓ (d.panel j ⊓ u.eval d.edge)) / rk d.pin := by
  rw [le_div_iff₀ h.positive, mul_comm, mul_sub, ← h.pin_edge]
  let a := d.pin ⊓ d.edge (0, j)
  let b := d.pin ⊓ d.panel j
  let v := u.eval d.edge
  change rk (d.pin ⊓ (d.edge (0, j) ⊓ v)) - _ ≤ _
  rw [← inf_assoc, ← inf_assoc]
  have h₁ := rdist_sup_add_rdist_inf a v b v
  rw [rdist_self] at h₁
  linarith only [show rdist a b ≤ _ from h.close j,
    h₁, rdist_nonneg (a ⊔ v) (b ⊔ v),
    (abs_le.mp (abs_rk_sub_le_rdist (a ⊓ v) (b ⊓ v))).2]

private lemma cost (e : Edge) :
    ⟪c.vec (.var e), c.prediction e false⟫ = c.variance e false := by
  have h₁ := c.noise_word e false .top (by simp [free])
  have h₂ := c.noise_orth e false (c.prediction_mem e false)

  let a := c.noise e false
  let z := c.vec (.var e)
  let p := c.prediction e false
  have eq : a = c.vec .top - z - p := by unfold a noise; rw [false_eq]
  change ⟪z, p⟫ = ⟪a, a⟫
  nth_rw 2 [eq]
  rw [inner_sub_right, inner_sub_right, h₁, h₂, eq,
    inner_sub_left, inner_sub_left, real_inner_comm z p]
  unfold z
  rw [inner_top, inner_self]; ring

private lemma low_variance (g : Guard) {d : Decoration} {η} (h : d.Fits c.r c.density η)
    (hp : 0 < η) (hs : η ≤ 1) (f : Edge) : c.variance f false ≤ 7 * η := by
  obtain ⟨K, hK, lo, hi⟩ := g h hp hs
  obtain ⟨j, x, hx, hx'⟩ := (c.restrict h hK).exists
  let e := (0, j)
  let z := c.vec (.var e)
  rw [c.variance_symm _ _ e]
  have low (u) : ⟪z - x, c.vec u⟫ ≤ 2 * η := by
    unfold z
    rw [inner_sub_left, inner_vec, hx']
    have l := lo (.inf (.var (.inr j)) (tile u))
    rw [d.form_inf, d.form_tile] at l
    have eq : d.form (.var (.inr j)) = d.panel j := rfl
    rw [eq] at l
    linarith only [l, c.pin_loss h j u]
  have high : ⟪x, c.vec .top⟫ ≤ c.density + 3 * η := by
    rw [hx']
    simpa using (hi j).trans (show _ ≤ c.density + 3 * η by
      nlinarith [h.panel j, show rk (d.panel j) ≤ 1 from (rk_mono le_top).trans h.top.le])
  unfold z at low
  have l := c.bary e false _ _ (fun u _ => low u)
  rw [inner_sub_left, cost] at l
  have l' := low (.var e)
  rw [inner_sub_left, inner_self, c.fabric.single] at l'
  have orth := c.noise_orth e false hx
  rw [real_inner_comm, noise, false_eq, inner_sub_right, inner_sub_right] at orth
  linarith only [l, l', orth, high]

private lemma exact_prediction (g : Guard) (hd : Decorated c.r c.density) (e) (b) :
    c.target e b = c.prediction e b := by
  have hvar : c.variance e false ≤ 0 := by
    refine le_of_forall_pos_le_add (fun δ hδ => ?_)
    let η := min (δ / 7) 1
    have hp : 0 < η := by unfold η; positivity
    obtain ⟨d, h⟩ := hd η hp (min_le_right ..)
    refine (c.low_variance g h hp (min_le_right ..) e).trans ?_
    linarith [show η ≤ δ / 7 from min_le_left ..]
  have h : c.target e false = c.prediction e false :=
    sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm hvar real_inner_self_nonneg))
  cases b
  · exact h
  rw [false_eq] at h
  have mem : c.target e true ∈ c.avoid e := by
    rw [true_eq, ← sub_sub_cancel (c.vec .top) (c.vec (.var e)), h]
    exact (c.avoid _).sub_mem (c.vec_mem (by simp [free])) (c.prediction_mem e false)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (c.noise_orth _ _
    ((c.avoid _).sub_mem mem (c.prediction_mem e true))))

private lemma finish (g : Guard) (hd : Decorated c.r c.density) : ArrayLaw c.r c.μ := by
  refine ⟨c.prob, c.word, c.mp, c.dissociation, ?_⟩
  intro e b ε hε
  let B := blink e b
  have m : MeasurableSet B := (blink_clopen e b).1.measurableSet
  let v := c.atom B
  let w := c.atom Set.univ
  let x := v - (w - v)
  have err (A) (ha : MeasurableSet A) :
     c.μ.real (symmDiff A B) = ⟪v, w⟫ - ⟪x, c.atom A⟫ := by
    rw [c.atom_disagreement ha m, real_inner_comm]
    unfold x v w
    simp only [inner_sub_left, inner_sub_right]
    ring
  by_contra! hn
  have hit : ⟪x, v⟫ ≤ ⟪v, w⟫-ε := by
    change ⟪x, c.target e b⟫ ≤ _
    rw [c.exact_prediction g hd]
    refine c.bary _ _ _ _ ?_
    intro u hu
    rw [le_sub_comm, vec, ← err _ (word_meas u)]
    exact hn u hu
  have zero : 0 = ⟪v, w⟫-⟪x, v⟫ := by simpa [v] using err B m
  linarith only [zero, hε, hit]

end Canvas

public theorem of_guard (g : Guard) : Theorem := by
  intro r density hf hd
  obtain ⟨c, rfl, rfl⟩ := exists_canvas hf hd
  exact ⟨_, c.finish g hd⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic
