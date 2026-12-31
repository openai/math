module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Printed

/-!
# Two-way finitary spacing test
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {o : OrdFrame} {p : Nat.Primes}

open Epoch
variable {A B : Lab o.kit} {T : PlaceTower}

namespace Photo

abbrev lanternFilter (p : Nat.Primes) := Filter (Lantern p)
variable {f : lanternFilter p}

variable (c : Crown U o.proto)

/-- A spacing test using recovery. -/
def Metered (f : lanternFilter p) (x y : Photo p A) (r : ℝ) :=
  ∃ v : (j : Lantern p) → Draw j.n → ℝ,
    (∀ᶠ j in f, ∀ d,
      j.ear.r.Curve (fun _ => 1) (x j d) (y j d) (v j d) ∧
      j.ear.r.Curve (fun _ => 1) (y j d) (x j d) (v j d)) ∧
    Tendsto (fun j => (Slot.count j.n : ℝ) *
      (∑ᶠ d, ((c.belt j.n).spool d).rate * v j d)) f (𝓝 r)

lemma lane_scale (t : PosReal) :
    Tendsto (fun n => (Rollup t n).size / (Slot.count n : ℝ)) atTop (𝓝 t.val) := by
  simpa [Rollup,Wheel.size,Wheel.mono,Nat.card_eq_fintype_card] using Slot.tendsto_card t

variable {x y : Photo p A} {c} {r : ℝ}

lemma Metered.symm (h : Metered c f x y r) : Metered c f y x r := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,a.mono (fun _ j d => (j d).symm),b⟩

lemma Metered.spacing (h : Metered c f x y r) (hf : f ≤ sky U p)
    (hx : x.Soft U) (hy : y.Soft U) :
    Spacing c f x y r := by
  rintro t
  obtain ⟨v,hv,k⟩ := h
  have n : Tendsto Lantern.n f atTop :=
    ((sky_n U p).mono_left hf).mono_right (c.home ▸ o.proto.free)
  refine (((lane_scale t).comp n).mul k).congr' ?_
  filter_upwards [hv,hf hx,hf hy,hf (sky_shines U p)] with j hj H K J
  simp only [Function.comp_apply]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact (J.scans.dist_wheel (c.belt _) (Rollup t _) (A.seq j.n)
    H K (fun d => (hj d).1)).symm

lemma Metered.snow (h : Metered c f x y r) (hf : f ≤ sky U p)
    (hx : x.Soft U) (hy : y.Soft U) (t : PosReal) :
    ∀ᶠ j in f, Snow (gleam c t x j) (gleam c t y j) := by
  obtain ⟨v,hv,k⟩ := h
  filter_upwards [hv,hf hx,hf hy,hf (sky_shines U p)] with j hj H K J
  exact J.snow (.belt (c.belt _) _ _ _ (H.whirl (Rollup t _)) (K.whirl _) (fun d =>
    ⟨_, Wheel.curve _ _ (hj d).1, Wheel.curve _ _ (hj d).2⟩))

open Drawer

def fever (p : Nat.Primes) (A : Lab o.kit) (z : ℝ) : Photo p A :=
  fun j d => j.ear.r.heat (reds (j.m+z) d)

lemma soft_fever [VerticalSystem] [TestAPI] (z : ℝ) : (fever p A z).Soft U := by
  filter_upwards [(sky_M U p).eventually (eventually_ge_atTop (-z))] with j hj d
  exact j.ear.r.heat_letter _ (reds_nonneg (by linarith) d)


variable (c)

lemma fever_gleam (t z) :
    gleam c t (fever p A z) = Gleam.red p (slot o.loom c t A) z := by
  funext j
  unfold gleam portrait frame Stand.spot whirl
  simp only [fever,Wheel.spin_heat, Epoch.belt_heat]
  rfl

/-- The expression used in the photo is written, hence glows are listed. -/
def Filed [VerticalSystem] (x : Photo p A) :=
  ∃ y : (_ : ℕ) → (n : ℕ) → Draw n → (e : Ear p) → e.r.Clip (fun _ => A.seq n),
    (∀ m n d, Written p (y m n d)) ∧ (∀ j d, x j d = y j.m j.n d j.ear)

variable {c} [VerticalSystem] [TestAPI]

lemma afford (hx : x.Soft U) (l : x.Filed)
    (h : Metered c (sky U p) x (fever p A 0) r) (t) :
    Affordable U (gleam c t x) where
  snow := by
    have hs := h.symm.snow le_rfl (soft_fever _) hx t
    rw [fever_gleam,red_zero] at hs
    exact hs
  bound := by
    have hs := h.symm.spacing le_rfl (soft_fever _) hx t
    rw [fever_gleam,red_zero] at hs
    exact ⟨_,hs.eventually (ge_mem_nhds (lt_add_one _))⟩
  listed := by
    obtain ⟨y,hk,k⟩ := l
    have e (m n) : Written p fun e =>
        belt (c.belt n) ((Rollup t n).page (A.seq n))
          (fun d => (Rollup t n).spin _ (y m n d e)) := by
      simp only [Rollup,Wheel.mono_spin]
      exact Written.belt _ _ (fun d => (hk m n d).echo _)

    choose V hV using fun m n => (e m n).named
    refine ⟨V, Eventually.of_forall (fun j => ?_)⟩
    erw [Scripts.project,hV]
    rw [gleam,funext (k j)]
    rfl

end Photo

namespace Preview
variable {σ : Script o.kit} {c : Crown U o.proto} {l : Look T U p} {t : PosReal}
variable {a : Tailor o.loom c σ} (w : Preview a l t)

lemma fervor [VerticalSystem] [TestAPI] (A : Lab o.kit) (z) :
    w.Printed (w.P.anchor A z) (Photo.fever p A z) :=
  printed (by rw [Photo.fever_gleam]; exact w.anchor A z) (Photo.soft_fever _)

end Preview
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
