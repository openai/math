module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Lobe

/-!
# More transfer facts for ambient gauges
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function


open Filter

namespace Transfer

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} (T : Transfer src κ)
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
variable {A B : ∀ i, Submodule (src i).R (V i)}
variable {P Q : ∀ i, ℝ → Set (V i)}

variable (A P) in
theorem lobe_clip (r : HR) : T.lobe A P (max r 1) = T.lobe A P r := by
  unfold lobe
  split
  · congr 1
    ext v
    change T.Smudge (restricted A P) (max (max r 1) 1) v ↔
      T.Smudge (restricted A P) (max r 1) v
    rw [max_assoc,max_self]
  · rfl

private theorem gauge_congr (hab : ∀ᶠ i in uf.f, A i = B i)
    (hpq : ∀ᶠ i in uf.f, P i = Q i) :
    Gauge src (restricted A P) ↔ Gauge src (restricted B Q) := by
  refine exists_congr fun C => exists_congr fun v => and_congr_right fun _ =>
    eventually_congr ?_
  unfold restricted
  filter_upwards [hab,hpq] with i e f
  rw [f]
  exact iff_of_eq (congrArg (fun s : Submodule (src i).R (V i) =>
    Radius (src i) (mg i) (v i) C (fun r => {x : s | x.val ∈ Q i r})) e)

theorem low_congr (hpq : ∀ᶠ i in uf.f, P i = Q i) (r v) :
    T.Low P r v ↔ T.Low Q r v := by
  unfold Low
  have e (s : ℕ → ℝ) : T.set (fun i => P i (s i)) = T.set (fun i => Q i (s i)) :=
    T.set_congr (hpq.mono fun i h => by rw [h])
  simp_rw [e]

theorem lobe_congr (hab : ∀ᶠ i in uf.f, A i = B i)
    (hpq : ∀ᶠ i in uf.f, P i = Q i) (r) : T.lobe A P r = T.lobe B Q r := by
  by_cases h : Gauge src (restricted A P)
  · rw [← T.lobe_clip A, ← T.lobe_clip B]
    ext v
    rw [T.lobe_mem h (le_max_right ..),
      T.lobe_mem ((gauge_congr hab hpq).mp h) (le_max_right ..),
      le_antisymm (T.submodule_mono (hab.mono fun _ e => e.le))
        (T.submodule_mono (hab.mono fun _ e => e.ge))]
    simp_rw [Smudge,T.low_congr hpq]
  · simp [lobe,h,mt (gauge_congr hab hpq).mpr h]

variable {W : ℕ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (src i).R (W i)]
variable {A' : ∀ i, Submodule (src i).R (W i)} {P' : ∀ i, ℝ → Set (W i)}

/-- Same-radius variant of lobe reading without lower bound on requested radius. -/
theorem lobe_read_self (h : Gauge src (restricted A P)) (h' : Gauge src (restricted A' P'))
    {x : T.Obj V} {z : T.Obj W} (hz : z ∈ T.submodule A')
    {l : ℕ → ℝ} (hl : ∀ᶠ i in uf.f, 1 ≤ l i) (hq : QP' l)
    (hf : ∀ᶠ ω in T.env, ∀ (a : ℤ) (t : ℝ), 1 ≤ t → a • T.rep x ω ∈ P (T.idx ω) t →
      (src (T.idx ω)).Force 1
        (fun m => m • a • T.rep z ω ∈ P' (T.idx ω) (l (T.idx ω) * t)))
    {r : HR} (hx : x ∈ T.lobe A P r) :
    z ∈ T.lobe A' P' r := by
  rw [← T.lobe_clip] at hx ⊢
  exact T.lobe_read h h' hz hl hf (le_max_right ..) (le_max_right ..) hq le_rfl hx

end Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
