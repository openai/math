module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.PlainShows
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-!
# Fold a sequence of plain presentations.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit Filter Topology BLine

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable {D : ℕ → Type} [∀ i, AddCommGroup (D i)]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {U : Tilt p (Cp p) → OShell p D} {s : Scale} {w : ℝ} {e : Digit.End}

structure Fold (s : Scale) (S : Study K) (V : Set (BLine K)) (U : K → OShell p D)
    (w : ℝ) (e : Digit.End) : Prop where
  rate : s.FiniteRate D
  nonneg : 0 ≤ w
  plain : ∀ᶠ i in s.l, Plain S V (fun z ↦ U z i) (s.n i * w) e

namespace Fold

variable [∀ i, Finite (D i)] [∀ i, PPower p (D i)] [Digit.API]
variable (h : Fold s S V U w e)
include h

lemma shows : ∃ (a b : ℝ) (t : Digit.End) (B : ℝ), ∀ᶠ i in s.l,
    ShowsWith S V (fun z => U z i) (s.n i * a) (s.n i * b) t ((s.n i : ℝ)^3 * s.M i * B) := by
  refine ⟨-w, w, scaled_spread h.rate ?_⟩
  filter_upwards [h.plain] with i hi
  rw [mul_neg]
  exact ⟨_, hi.shows (mul_nonneg (Nat.cast_nonneg _) h.nonneg)⟩

lemma valid {z : K} (hz : pt z ∈ V) : (s.geom p D).valid (U z) := by
  obtain ⟨a,b,_,_,hs⟩ := h.shows
  exact ⟨a, b, hs.mono fun _ hi ↦
    ⟨hi.showsOn.presented.isShell hz, hi.showsOn.betweenOn hz⟩⟩

lemma cost {z : K} (hz : pt z ∈ V) :
    Tendsto (fun i ↦ (physical p (D i)).cost (U z i) / ((s.n i : ℝ)^2 * s.M i))
      s.l (𝓝 ((s.geom p D).cost (U z))) := by
  have : s.Rate D := ⟨h.rate⟩
  exact Scale.tendsto_cost (h.valid hz)

lemma harm (hv : IsOpen V) {c : K → ℝ} (hc : HarmOn V c)
    (ht : ∀ z, pt z ∈ V → Tendsto
      (fun i => (physical p (D i)).cost (U z i) / ((s.n i : ℝ)^2 * s.M i)) s.l (𝓝 (c z))) :
    HarmOn V (fun z => (s.geom p D).cost (U z)) := by
  refine hc.congr (fun x hx ↦ ?_)
  have e : ∀ᶠ z in x.cn, pt z ∈ V := preimage_mem_comap (hv.mem_nhds hx)
  exact e.mono fun _ hz ↦ tendsto_nhds_unique (ht _ hz) (h.cost hz)

lemma harm_const (hv : IsOpen V)
    (hc : ∀ᶠ i in s.l, ∀ y, pt y ∈ V → ∀ z, pt z ∈ V →
      (physical p (D i)).cost (U y i) = (physical p (D i)).cost (U z i)) :
    HarmOn V (fun z => (s.geom p D).cost (U z)) := by
  by_cases hne : ∃ y : K, pt y ∈ V
  · obtain ⟨y,hy⟩ := hne
    apply h.harm hv (harmOn_const ((s.geom p D).cost (U y)))
    intro z hz
    refine (h.cost hy).congr' (hc.mono fun i hi ↦ ?_)
    rw [hi y hy z hz]
  exact h.harm hv (harmOn_const 0) (fun z hz ↦ (hne ⟨z,hz⟩).elim)
