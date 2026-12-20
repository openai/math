module
public import OAI.NumberTheory.BSD.C12.Diag.ZSeq
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology

namespace OAI.NumberTheory.BSD.C08.Mixed

variable {I : Type} {G : PhaseGroup}

structure Lens (G : PhaseGroup) where
  μ : Measure (Z G)
  /-- rank integration is multiplier times integral against label measure -/
  ρ : ℝ
  /-- closed band -/
  K : Set (Z G)
  /-- slot rank -/
  s : ℝ
  /-- slot degree -/
  D : ℝ
  /-- slot frequency moment -/
  M : ℝ
  hK : IsCompact K
  integrable : ∀ {f : Z G → ℝ}, Continuous f → Integrable f μ
  s_eq : s = ρ * μ.real Set.univ
  M_eq : M = ρ * ∫ z, z.freq ∂μ

namespace Lens
variable (L : Lens G)

def sum (f : Z G → ℝ) : ℝ :=
  L.ρ * ∫ z, f z ∂L.μ

theorem sum_freq : L.sum Z.freq = L.M := L.M_eq.symm

theorem sum_const (a : ℝ) : L.sum (fun _ => a) = L.s * a := by
  rw [sum, integral_const, smul_eq_mul, ← mul_assoc, ← L.s_eq]

theorem sum_add {f g : Z G → ℝ} (hf : Continuous f) (hg : Continuous g) :
    L.sum (fun z => f z + g z) = L.sum f + L.sum g := by
  unfold sum
  rw [integral_add (L.integrable hf) (L.integrable hg), mul_add]

theorem sum_sub {f g : Z G → ℝ} (hf : Continuous f) (hg : Continuous g) :
    L.sum (fun z => f z - g z) = L.sum f - L.sum g := by
  unfold sum
  rw [integral_sub (L.integrable hf) (L.integrable hg), mul_sub]

theorem sum_mul (a : ℝ) (f : Z G → ℝ) : L.sum (fun z => a * f z) = a * L.sum f := by
  unfold sum
  rw [integral_const_mul, mul_left_comm]

/-- Averaging bound for a cut in a lifted interval vs its reference. -/
def Bound (r : ℝ) (d : Z G → ℝ) (d' : ℝ) : Prop :=
  ∀ (ψ : Z G → ℝ), Continuous ψ → (∀ z ∈ L.K, d z ≤ ψ z) →
    d' ≤ r * L.D + L.sum ψ

theorem untwist (c a b r₀ : ℝ) {r : ℝ} {d : Z G → ℝ} {d' : ℝ}
    {pre : Z G → ℝ} {pre' : ℝ}
    (h : ∀ (φ : Z G → ℝ), Continuous φ → (∀ z ∈ L.K, pre z ≤ φ z) →
      pre' ≤ (r + r₀) * (L.D + c * L.M) + L.sum φ)
    (hpre : ∀ z, pre z = a * z.freq + b + d z - r * c * z.freq)
    (hpre' : pre' = r₀ * (L.D + c * L.M) + a * L.M + b * L.s + d') : L.Bound r d d' := by
  intro ψ hc hb
  have H := h (fun z => ψ z + (a - r*c) * z.freq + b) (by fun_prop)
    (by intro z hz; cash [hb z hz, hpre z])
  rw [sum_add, sum_add, sum_const, sum_mul, sum_freq] at H <;> try fun_prop
  cash

/-- Uniformization on compact sets by diagonal choice. -/
theorem all_compact {u : Ultrafilter I} {p : I → Z G → Prop} {K : Set (Z G)}
    (hK : IsCompact K) (hp : ∀ z : ZSeq I G, ∀ᶠ i in u, p i (z i)) :
    ∀ᶠ i in u, ∀ z ∈ K, p i z := by
  have hi (i) : ∃ x : Z G, x ∈ insert 1 K ∧ (p i x → ∀ z ∈ K, p i z) := by
    by_cases h : ∀ z ∈ K, p i z
    · exact ⟨1, by simp, fun _ => h⟩
    push Not at h
    obtain ⟨z,hz,hn⟩ := h
    exact ⟨z, .inr hz, fun h => (hn h).elim⟩
  choose x hx hpx using hi
  exact (hp ⟨x, _, hK.insert 1, hx⟩).mono hpx

theorem limit {u : Ultrafilter I}
    {r : I → ℝ} {d : I → Z G → ℝ} {d' : I → ℝ} {R : ℝ} {T : Z G → ℝ} {T' : ℝ}
    (h : ∀ i, L.Bound (r i) (d i) (d' i))
    (hc : Continuous T)
    (hr : Tendsto r u (𝓝 R))
    (href : ∀ z : ZSeq I G, Tendsto (fun i => d i (z i)) u (𝓝 (T (z.lim u))))
    (h' : Tendsto d' u (𝓝 T')) :
    T' ≤ R * L.D + L.sum T := by
  have ht : Tendsto (fun e => R*L.D + (L.sum T + L.s * e)) (𝓝[>] 0)
      (𝓝 (R*L.D + L.sum T)) := by
    have C : Continuous (fun e => R*L.D + (L.sum T + L.s * e)) := by fun_prop
    simpa using ((C.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  have hb : ∀ᶠ i in u, ∀ z ∈ L.K, d i z ≤ T z + e := by
    apply all_compact L.hK
    intro z
    exact ((href z).eventually_lt (((hc.tendsto _).comp (z.tendsto_lim u)).add_const e)
      (lt_add_of_pos_right _ he)).mono fun _ => le_of_lt
  apply le_of_tendsto_of_tendsto h' ((hr.mul_const _).add_const _)
  filter_upwards [hb] with i hi
  simpa [sum_add L hc continuous_const, sum_const] using h i (fun z => T z + e) (by fun_prop) hi

/-- Kernel price in either realization. n = polarization coefficient ±2.
R, d, Q refer to horizontal rank, mass, quadratic score; r, b, q vertical.
m is mixed score (polarized divided by 2). -/
def price (n R d Q r b q m : ℝ) : ℝ :=
  R*b + r*d - 2*R*r*(q + Q + n*m)

/-- The one-sign comparison after passing to limits. -/
theorem compare {n R d Q q m : ℝ} {p : Z G → ℝ}
    (hp : Continuous p) (hR : 0 < R) (hq : L.s * q = L.M)
    (h : price n R d Q L.s L.D q m ≤ R * L.D +
      L.sum (fun z => price n R d Q 1 0 z.freq (p z))) :
    n * L.sum p ≤ n * (L.s * m) := by
  unfold price at h
  rw [sum_sub, sum_const, sum_mul, sum_add, sum_add, sum_freq, sum_const, sum_mul,
    ← hq] at h <;> try fun_prop
  apply le_of_mul_le_mul_left _ hR
  cash

end Lens
end OAI.NumberTheory.BSD.C08.Mixed
