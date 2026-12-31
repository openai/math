module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Properties of the Wide topology

* Dyadic summation under pointwise decay, as used in Iq1.1.
* Comparison with compact tests for launch (Am1.2, If).
* Completeness witness: uniform comparison from below with Euclidean metric
  on the whole slice (hence Riemannian completeness by the usual path metric;
  we state the stronger uniform metric inequality to avoid a separate intrinsic
  distance definition).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

class WideAPI : Prop where
  zero (j : ℕ) : wideSq j 0 = 0
  mono {j k : ℕ} (h : j ≤ k) (d : Data) : wideSq j d ≤ wideSq k d
  add_le {j : ℕ} {d e : Data} (hd : ContDiff ℝ j d) (he : ContDiff ℝ j e) :
    wideSq j (d + e) ≤ 2 * (wideSq j d + wideSq j e)
  static_finite {j : ℕ} {d : Data} {m R : ℝ} (hd : ContDiff ℝ j d) (hs : d.StaticEnd m R) :
    wideSq j (d - Data.euclidean) < ⊤
  decays_small (j : ℕ) {ε : ENNReal} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : Data, ContDiff ℝ j d → d.Decays j δ → wideSq j d < ε

  equal_tail {j : ℕ} {ι : Type} {l : Filter ι} {d : ι → Data} {e : Data} {R : ℝ}
    (hd : ∀ x, TendsCAt j l d e x)
    (ht : ∀ᶠ i in l, ∀ x, R ≤ rad x → d i x = e x) :
    Tendsto (fun i => wideSq j (d i - e)) l (𝓝 0)
  close (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : Data, ContDiff ℝ (↑(k+4 : ℕ)) d → wideSq (k+4) d < δ →
    ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i d x‖ < ε
  tends {k : ℕ} {ι : Type} {l : Filter ι} {d c : ι → Data} {e : Data}
    (hc : ∀ x, TendsCAt k l c e x)
    (hd : ∀ᶠ i in l, ContDiff ℝ (↑(k+4 : ℕ)) (d i - c i))
    (h : Tendsto (fun i => wideSq (k+4) (d i - c i)) l (𝓝 0)) :
    ∀ x, TendsCAt k l d e x
  complete {j : ℕ} (hj : 4 ≤ j) {d : Data} (hd : Wide j d) :
    ∃ δ > 0, ∀ x v, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (d.h x *ᵥ v)

variable [WideAPI] {j k : ℕ} {d e : Data}

lemma Wide.of_sub (hd : d.SmoothVac) (he : Wide j e) (h : wideSq j (d - e) < ⊤) :
    Wide j d := by
  refine ⟨hd, ?_⟩
  rw [← sub_add_sub_cancel d e Data.euclidean]
  have heu : ContDiff ℝ j Data.euclidean := contDiff_const
  exact (WideAPI.add_le ((hd.contDiff j).sub (he.contDiff j)) ((he.contDiff j).sub heu)).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨h, he.finite⟩))

lemma Wide.of_static (hd : d.SmoothVac) {m R : ℝ} (hs : d.StaticEnd m R) : Wide j d :=
  ⟨hd, WideAPI.static_finite (hd.contDiff j) hs⟩

lemma Wide.mono (h : j ≤ k) (hd : Wide k d) : Wide j d :=
  ⟨hd.toSmoothVac, (WideAPI.mono h _).trans_lt hd.finite⟩

lemma Wide.exists_open (hd : Wide j d) {ε : ENNReal} (hε : 0 < ε) :
    ∃ s : Set Data, WideOpen j s ∧ d ∈ s ∧ ∀ e ∈ s, wideSq j (e - d) < ε := by
  refine ⟨{e | Wide j e ∧ ∃ δ > 0, ∀ f, Wide j f → wideSq j (f - e) < δ → wideSq j (f - d) < ε},
    ⟨fun _ he => he.1, ?_⟩, ⟨hd, ε, hε, fun _ _ => id⟩, ?_⟩

  · rintro e ⟨he, δ, hδ, h⟩
    have tend : Tendsto (fun x : ENNReal => 2 * (x + x)) (𝓝[>] 0) (𝓝 0) := by
      have t : Tendsto (fun x : ENNReal => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa [two_mul] using (t.add t).add (t.add t)
    have hp : ∀ᶠ x : ENNReal in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    obtain ⟨a, ha, ha'⟩ := (hp.and (tend.eventually (gt_mem_nhds hδ))).exists
    refine ⟨a, ha, fun f hf hf' => ⟨hf, a, ha, fun g hg hg' => h g hg ?_⟩⟩
    rw [← sub_add_sub_cancel g f e]
    apply lt_of_le_of_lt (WideAPI.add_le ((hg.contDiff j).sub (hf.contDiff j))
      ((hf.contDiff j).sub (he.contDiff j)))
    exact lt_of_le_of_lt (mul_le_mul_right (add_le_add hg'.le hf'.le) _) ha'
  · rintro e ⟨he, δ, hδ, h⟩
    exact h _ he (by simpa [WideAPI.zero] using hδ)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
