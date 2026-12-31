module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.RealizationAPI
public import OAI.NumberTheory.Langlands.UFrame.Measure
import OAI.NumberTheory.Langlands.UFrame.Observe
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Sampling at a node

Outer free ultrafilter on base parameter, inner on stage index; Loeb samples
of raw probabilities at those two indices. `big` also takes all raw samples;
`seed` instead uses the representative of one Loeb sample.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

instance (b : BaseFrame) : b.filter.CI := ⟨id, tendsto_id'.mpr b.free⟩

abbrev Tick := ℕ × ℕ

namespace Raw
variable (P : Raw I C)

abbrev V := P.outer.filter.prod P.U

theorem tendsto_stage : Tendsto Prod.snd P.V.f P.U.f :=
  (P.outer.filter.prodSnd P.U).tendsto

abbrev Ω' (i : I) (r : Tick) := P.Ω i r.2
abbrev μ' (i : I) (r : Tick) := P.μ i r.2

instance (i n) : Nonempty (P.Ω i n) :=
  (P.μ i n).ae.nonempty_of_neBot

abbrev Sample (i : I) := P.V.Germ (P.Ω' i)
abbrev ν (i : I) := P.V.loeb (P.μ' i)

variable {P} {i : I}

abbrev ticket (r : Tick) (ω : P.Ω' i r) : P.Ix i := ⟨r.1, r.2, ω⟩
abbrev seed (e : P.Sample i) (r : Tick) := ticket r (e.rep r)

/-- Along V, all raw samples. -/
def big (P : Raw I C) (i : I) : Filter (P.Ix i) :=
  P.V.f.bind fun r => Filter.map (ticket r) ⊤

theorem eventually_big {p : P.Ix i → Prop} :
    (∀ᶠ j in P.big i, p j) ↔ ∀ᶠ r in P.V.f, ∀ ω, p (ticket r ω) := by
  simp only [big, eventually_bind, eventually_map, eventually_top]

theorem Often.eventually {p : P.Ix i → Prop} (h : P.Often p) :
    ∀ᶠ j in P.big i, p j :=
  eventually_big.mpr (P.outer.filter.eventually_prod.mpr (P.outer.free h))

theorem seed_tendsto (e : P.Sample i) : Tendsto (seed e) P.V.f (P.big i) :=
  fun _ h => (eventually_big.mp h).mono fun _ hr => hr _

theorem big_stage (P : Raw I C) (i) : Tendsto Ix.n (P.big i) P.U.f := by
  intro s h
  exact eventually_big.mpr ((P.tendsto_stage.eventually (show ∀ᶠ n in P.U.f, n ∈ s from h)).mono
    fun _ hr _ => hr)

theorem seed_ae {p : P.Ix i → Prop}
    (h : ∀ᶠ r in P.V.f, ∀ᶠ ω in (P.μ' i r).ae, p (ticket r ω)) :
    ∀ᵐ e ∂P.ν i, ∀ᶠ r in P.V.f, p (seed e r) := by
  let s (r : Tick) := {ω | p (ticket r ω)}
  have h' := (P.V.ae_loeb_iff (P.μ' i) s).mpr
    (tendsto_const_nhds.congr' (h.mono fun _ hr => (Mean.ae_iff _ |>.mp hr).symm))
  filter_upwards [h'] with e he
  rw [e.eq_cls_rep] at he
  exact (P.V.cls_mem_internalSet ..).mp he

abbrev avg (f : P.Ix i → ℝ) (r : Tick) : ℝ :=
  P.μ' i r (fun ω => f (ticket r ω))

def Reads (f : P.Ix i → ℝ) (g : P.Sample i → ℝ) : Prop :=
  ∀ e, Tendsto (fun r => f (seed e r)) P.V.f (𝓝 (g e))

namespace Reads
variable {f : P.Ix i → ℝ} {g : P.Sample i → ℝ}

private theorem obs (h : Reads f g) : P.V.ObsLim (fun r ω => f (ticket r ω)) g := by
  intro x
  refine (h _).congr' ?_
  filter_upwards [P.V.cls_eq.mp (P.V.cls x).cls_rep] with r hr
  exact congrArg (fun u => f (ticket r u)) hr

theorem integrable (h : Reads f g) : Integrable g (P.ν i) :=
  h.obs.integrable (P.μ' i)

theorem integral (h : Reads f g) :
    Tendsto (avg f) P.V.f (𝓝 (∫ e, g e ∂P.ν i)) :=
  h.obs.integral (P.μ' i)

/-- If increasing thresholds suffice at each germ, one suffices everywhere. -/
theorem uniform {f : ℕ → P.Ix i → ℝ} {g : ℕ → P.Sample i → ℝ}
    (h : ∀ n, Reads (f n) (g n))
    (hmono : ∀ e, Antitone (fun n => g n e))
    {a b : ℝ} (hab : a < b) (hsmall : ∀ e, ∃ n, g n e ≤ a) :
    ∃ n, ∀ e, g n e ≤ b := by
  by_contra! H
  have he (n) : ∀ᶠ r in P.V.f, ∃ ω, ∀ k < n, b < f k (ticket r ω) := by
    obtain ⟨e, he⟩ := H n
    have hb (k) (hk : k ∈ Set.Iio n) :=
      (h k e).eventually (lt_mem_nhds (he.trans_le (hmono e (le_of_lt hk))))
    filter_upwards [(eventually_all_finite (Set.finite_Iio n)).mpr hb] with r hr
    exact ⟨e.rep r, hr⟩
  obtain ⟨x, hx⟩ := P.V.saturation_nat (P := fun r k ω => b < f k (ticket r ω)) he
  obtain ⟨n, hn⟩ := hsmall (P.V.cls x)
  exact (hn.trans_lt hab).not_ge (ge_of_tendsto ((h n).obs x) ((hx n).mono fun _ hi => hi.le))

end Reads
end Raw
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
