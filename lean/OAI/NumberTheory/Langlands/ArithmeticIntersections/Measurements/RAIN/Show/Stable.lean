module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Add
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitLive

/-!
# Uniform stability of component prices

At this step we pass stamp legality as an explicit parameter (obvious:
only scores changed).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Show

open MvPolynomial
open scoped Topology

variable {H T : Type} [Finite L] {c : LocalScene p N}
variable (sh : Show c L H T)
variable {u v : H → QpBar p} {s : T → ℝ} {r : Line p L H T} {P : Probe c.D.data L}

lemma base_request (hr : r ∈ sh.lines) : sh.base.Live r.time (r.request u) := by
  unfold Line.request
  induction r.poly using induction_on with
  | C a =>
    simp only [aeval_C]
    exact Kit.live_C _
  | add _ _ ih ik =>
    simp only [map_add]
    exact ih.add ik
  | mul_X _ i ih =>
    simp only [map_mul, aeval_X]
    cases i with
    | inl j => exact ih.mul (sh.live _ hr j)
    | inr h => exact ih.mul (Kit.live_C (u h))

lemma kit_good : (sh.kit u s).Good := by
  refine (sh.good.add ?_).add ?_
  · rintro a ⟨v,h,rfl⟩
    exact sh.proper v h
  · rintro a ⟨r,hr,h⟩
    exact (sh.base_request hr).isOpen.legal_full a h

lemma sub_kit : sh.base.Sub (sh.kit u s) := Kit.sub_add.trans Kit.sub_add

lemma full (hr : r ∈ sh.lines) :
    Supply c P (sh.kit u s) (0,r.time) (r.request u) (r.score s) :=
  Supply.of_full sh.kit_good fun _ ha => Or.inr ⟨r,hr,ha⟩

lemma live_request (hr : r ∈ sh.lines) : (sh.kit u s).Live r.time (r.request v) :=
  (sh.base_request hr).extend sh.sub_kit sh.good sh.kit_good

variable [GateStartAPI] [Nontrivial N]

lemma response (hr : r ∈ sh.lines)
    (g : ∀ l, Gauss sh.base.osc.base (r.request u l - r.request v l) (r.score s)) :
    Supply c P (sh.kit v s) (0,r.time) (r.request u) (r.score s) := by
  have dv : (sh.kit v s).Live r.time (r.request v) := sh.live_request hr
  have hd : (sh.kit v s).Live r.time (r.request u - r.request v) :=
    (sh.live_request hr).sub dv
  rw [← sub_add_cancel (r.request u) (r.request v)]
  exact ((GateStartAPI.law ..).supply_default sh.kit_good hd g).add (sh.full hr) hd dv

lemma compare (h : ∀ r ∈ sh.lines, ∀ l,
    Gauss sh.base.osc.base (r.request u l - r.request v l) (r.score s))
    (ht : (sh.stamp s).Legal sh.base.osc) :
    sh.pay u s ≤ sh.pay v s := by
  refine Probe.price_mono (total_le_of_available sh.kit_good ?_ ht)
  rintro a ⟨r, hr, q, rfl⟩
  exact (sh.response hr (h r hr)).step q


theorem uniform (ht : ∀ s, (sh.stamp s).Legal sh.base.osc) (B : ℝ) :
    ∃ δ > 0, ∀ (u v : H → QpBar p) (s : T → ℝ), (∀ i, ‖u i‖ ≤ B) → (∀ i, ‖v i‖ ≤ B) →
      (∀ i, |s i| ≤ B) → (∀ i, dist (u i) (v i) ≤ δ) → sh.pay u s = sh.pay v s := by
  have h : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ sh.lines,
      ∀ (u v : H → QpBar p) (s : T → ℝ), (∀ i, ‖u i‖ ≤ B) → (∀ i, ‖v i‖ ≤ B) →
      (∀ i, |s i| ≤ B) → (∀ i, dist (u i) (v i) ≤ δ) →
      ∀ l, Gauss sh.base.osc.base (r.request u l - r.request v l) (r.score s) := by
    rw [eventually_all_finset]
    intro r _
    obtain ⟨d,hd⟩ := r.scores.bounded B
    obtain ⟨δ,p,hδ⟩ := r.uniform sh.base.osc.base B d
    filter_upwards [Ioc_mem_nhdsGT p] with e he u v s hu hv hs huv l
    exact (hδ u v hu hv (fun i => (huv i).trans he.2) l).mono
      ((le_abs_self _).trans (hd _ hs))
  obtain ⟨δ,h,p⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨δ,p,fun u v s hu hv hs huv => ?_⟩
  exact le_antisymm (sh.compare (fun r hr => h r hr u v s hu hv hs huv) (ht s))
    (sh.compare (fun r hr => h r hr v u s hv hu hs (by simpa [dist_comm])) (ht s))

end Show

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
