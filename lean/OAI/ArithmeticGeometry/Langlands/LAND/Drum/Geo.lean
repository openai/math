module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Ticket
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.Tensor.Scale

/-! # A unit axis in a Euclidean-priced space; pressure under dilations -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {S F K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Field K]

def runway (a : S) : Runway S := ⟨fun t ↦ t • a⟩

@[simp] lemma center (a : S) : (runway a).center = 0 := zero_smul _ a

def start (a : S) (g : Price S F) : RawX F S := (runway a).ofPrice g

/-- Unit-speed and metric. Homogeneity separate. -/
structure Geo (a : S) (g : Price S F) : Prop where
  unit : ‖a‖ = 1
  law : g.MetricLaw .trivial

variable {a : S} {g : Price S F}

lemma isom (ha : ‖a‖ = 1) : Isometry (runway a).far :=
  Isometry.of_dist_eq fun s t ↦ by simp [runway, dist_eq_norm, ← sub_smul, norm_smul, ha]

lemma Geo.vol [VolXAPI] (h : Geo a g) : (runway a).VolLaw g .trivial :=
  VolXAPI.price (isom h.unit) h.law rfl

lemma Geo.raw [VolXAPI] (h : Geo a g) : (start a g).Law .trivial := h.vol.law

omit [InnerProductSpace ℝ S] in
lemma Geo.score [ScoreAPI] (h : Geo a g) : g.ScoreLaw .trivial := h.law.toLaw.score

def cost (a : S) (g : Price S F) {W : Type} [Fintype W]
    (x : Format S W) (τ : Equiv.Perm W) (t : ℝ) : ℝ :=
  (start a g).val x (ticket F τ t)

lemma cost_eqv [VolXAPI] (h : Geo a g)
    {W V : Type} [Fintype W] [Fintype V] [Nonempty W]
    {x : Format S W} {y : Format S V} {τ : Equiv.Perm W} {σ : Equiv.Perm V}
    (e : W ≃ V) (fit : FitTape x y e) (comm : ∀ i, e (τ i) = σ (e i)) (t : ℝ) :
    cost a g x τ t = cost a g y σ t :=
  ticket_reindex h.raw e fit comm

private lemma cancel {r : ℝ} (hr : 0 < r) (a b : WithBot ℝ) :
    ↑r * a ≤ ↑r * b ↔ a ≤ b := by
  induction a <;> induction b <;> simp [coe_mul_bot hr.ne', ← WithBot.coe_mul,
    mul_le_mul_iff_right₀ hr]

variable [ScoreAPI] {q : Price S K} (f : K →+* F)
    (geo : Geo a g) (gq : Geo a q)
    (over : q = g.over f) (hom : g.Homogeneous)

include geo gq over hom

private lemma scale_score {r : ℝ} (hr : 0 < r) {A : Type} [Finite A] (X : Format S A)
    {t : A → F} {u : A → K} {σ ψ : A → ℝ}
    (hs : X.LocalSum σ) (hp : X.LocalSum ψ)
    (he : ∀ i, f (u i) = t i) (hratio : ∀ i, ψ i = r * σ i)
    (b : WithBot ℝ) :
    q.score (X.map (r • ·)) u ψ ≤ ↑r * b ↔ g.score X t σ ≤ b := by
  have sec := geo.score.sector id t hs b
  rw [Format.map_id] at sec
  rw [sec, gq.score.sector _ u hp]
  refine forall_congr' fun I ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun j ↦ ?_
  rw [over, ← Format.map_pi, Price.over_eval, ← Price.along_eval, hom r hr, Price.scale_eval]
  have de : f ∘ (X.sector j).indicator (fun k ↦ ∏ᶠ i, u (k i)) =
      (X.sector j).indicator (fun k ↦ ∏ᶠ i, t (k i)) := by
    cases nonempty_fintype I
    funext k
    by_cases h : k ∈ X.sector j <;> simp [h, finprod_eq_prod_of_fintype, he]
  simp only [de, hratio, ← mul_finsum, WithBot.coe_mul, ← coe_mul_add]
  rw [mul_left_comm _ _ b, cancel hr]

lemma cost_scale [VolXAPI] {r : ℝ} (hr : 0 < r) {W : Type} [Fintype W] [Nonempty W]
    (x : Format S W) (τ : Equiv.Perm W) (t : ℝ) :
    cost a q (x.map (r • ·)) τ (r*t) = r * cost a g x τ t := by
  have tend : Tendsto (fun J : ℝ ↦ r*J) atTop atTop :=
    tendsto_id.const_mul_atTop hr
  refine tendsto_nhds_unique
    ((gq.vol.tendsto _ (sound_ticket ..)).comp tend)
    (((geo.vol.tendsto _ (sound_ticket ..)).const_mul r).congr (fun J ↦ ?_))
  have key (b : ℝ) :=
    scale_score f geo gq over hom hr ((runway a).fmt J x)
      (t := (ticket F τ t).entries) (u := (ticket K τ (r*t)).entries)
      ((runway a).scores_local J x (ticket F τ t))
      ((runway a).scores_local J x (ticket K τ (r*t)))
      (by simp [Tri.entries, ticket, apply_ite f])
      (by simp [Tri.scores, ticket])
      ↑b
  have fmt : ((runway a).fmt (R := W) (C := Bool) J x).map (r • ·) =
      (runway a).fmt (r*J) (x.map (r • ·)) := by
    simp [Runway.fmt, Format.map_prod, Format.map_single, runway, Runway.center, mul_smul]
  simp only [fmt, gq.vol.score _ (sound_ticket ..), geo.vol.score _ (sound_ticket ..),
    ← WithBot.coe_mul, WithBot.coe_le_coe, ← div_le_iff₀' hr] at key
  simp only [Function.comp_apply, Runway.net, (div_eq_iff hr.ne').mp (eq_of_forall_ge_iff key)]
  ring

omit gq over in
lemma cost_scale_self [VolXAPI] {r : ℝ} (hr : 0 < r) {W : Type} [Fintype W] [Nonempty W]
    (x : Format S W) (τ : Equiv.Perm W) (t : ℝ) :
    cost a g (x.map (r • ·)) τ (r*t) = r * cost a g x τ t := by
  refine cost_scale (.id _) geo geo ?_ hom hr x τ t
  exact Price.ext (by simp)

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
