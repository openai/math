module

public import OAI.NumberTheory.Langlands.EN.RackLantern
public import OAI.NumberTheory.Langlands.Rack.MarkGeo
import OAI.NumberTheory.Langlands.Rack.Maximal
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic

public section

universe u v

namespace OAI.NumberTheory.Langlands.EN.RackLantern
open Rack Lab

variable {K : LabelKit} {G : Geo K}
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {Ω : Type v}
variable {r : RackLantern G S} {J : JensenTest Ω} {g : Gens S Ω}
variable {A B : Lab K} {x : Ω → State G A} {y : Ω → State G B}

namespace Bright

lemma congr {x' : Ω → State G A} (hx : r.Bright J g x)
    (e : ∀ i, x i = x' i) : r.Bright J g x' := (funext e : x = x') ▸ hx

lemma const (z : State G A) : r.Bright J g (fun _ => z) := Mark.const _

lemma push (hx : r.Bright J g x) (e : Gate A B) :
    r.Bright J g (fun i => EN.push e (x i)) := by
  unfold Bright
  simp_rw [r.push]
  exact Mark.act hx _

lemma tens (hx : r.Bright J g x) (hy : r.Bright J g y) :
    r.Bright J g (fun i => x i ⊗ₑ y i) := by
  unfold Bright
  simp_rw [r.tens]
  exact Mark.act (Mark.mul hx hy) _

variable [MarkGeoAPI.{u,v}]

lemma point (hx : r.Bright J g x) {y z : Ω → State G A}
    (hy : r.Bright J g y) (d : ℝ) {h : Ω → ℝ} (hh : h ∈ J.h)
    (hxy : ∀ i, dist (x i) (y i) = d)
    (hxz : ∀ i, dist (x i) (z i) = h i)
    (hzy : ∀ i, dist (z i) (y i) = d - h i) :
    r.Bright J g z := by
  apply MarkGeoAPI.result.segment hx hy <;> simp_rw [r.dist_draw]
  · intro i
    rw [hxz, hzy, hxy]
    ring
  · simpa only [hxz]
  · simp_rw [hzy]
    exact J.h.sub_mem (J.const_mem d) hh

/-- Segments parametrized at constant speed. -/
lemma segments {H : ℝ} {d : Ω → ℝ} (hd : d ∈ J.h)
    (hd' : ∀ i, d i ∈ Set.Icc 0 H) (hH : 0 ≤ H)
    (f : Ω → ℝ → State G A)
    (ha : r.Bright J g (fun i => f i 0))
    (hb : r.Bright J g (fun i => f i H))
    (v : ℝ)
    (hv : ∀ i, ∀ t ∈ Set.Icc 0 H, ∀ s ∈ Set.Icc 0 t,
      dist (f i s) (f i t) = v * (t-s)) :
    r.Bright J g (fun i => f i (d i)) := by
  apply ha.point hb (v*H) (J.h.smul_mem v hd)
  · intro i
    simpa using hv i H ⟨hH,le_rfl⟩ 0 ⟨le_rfl,hH⟩
  · intro i
    simpa using hv i _ (hd' i) 0 ⟨le_rfl,(hd' i).1⟩
  · intro i
    simpa [mul_sub] using hv i H ⟨hH,le_rfl⟩ _ (hd' i)

lemma anchor_mul {H : ℝ} {d : Ω → ℝ} (hd : d ∈ J.h)
    (hd' : ∀ i, d i ∈ Set.Icc 0 H) (hH : 0 ≤ H) (A : Lab K) (c : ℝ) :
    r.Bright J g (fun i => anchor G A (c * d i)) := by
  apply segments hd hd' hH (fun _ t => anchor G A (c*t)) (const _) (const _)
    (|c| * √(rate G A))
  intro i t ht s hs
  rw [dist_anchor, abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
  ring

lemma anchor {H : ℝ} {d : Ω → ℝ} (hd : d ∈ J.h)
    (hd' : ∀ i, d i ∈ Set.Icc 0 H) (hH : 0 ≤ H) (A : Lab K) :
    r.Bright J g (fun i => EN.anchor G A (d i)) := by
  simpa using anchor_mul (r := r) (g := g) hd hd' hH A 1

lemma segment {d : Ω → ℝ} (hd : d ∈ J.h) (hd' : ∀ i, d i ∈ Set.Icc 0 1)
    (a b : State G A) :
    r.Bright J g (fun i => interp a b (d i)) := by
  apply point (const a) (const b) _ (J.h.smul_mem (dist a b) hd) (fun _ => rfl)
  · intro i
    rw [dist_comm, dist_interp_left _ _ (hd' i).1 (hd' i).2, mul_comm]
    rfl
  · intro i
    rw [dist_interp_right _ _ (hd' i).1 (hd' i).2, Pi.smul_apply, smul_eq_mul]
    ring

end Bright
end OAI.NumberTheory.Langlands.EN.RackLantern
