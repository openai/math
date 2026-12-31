module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Shuttle
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Readings
public import OAI.Probability.Langlands.Cov.Scale
public import OAI.Probability.Langlands.Cov.Shear
public import OAI.NumberTheory.Langlands.BlochKato.Eye

/-!
# Limit properties of calibrated marker charts

For use below and in wiring. See "Two-ended matrix calibration".
Like the manuscript we keep the isometry requirement; incidence here will be tracked
via saturation of a mixed pairing (reward) along a ray.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands

open EN Cov Filter
open scoped Topology

variable {I κ : Type}

/-- A family of charts. -/
abbrev Tapestry (E : κ → Type) (W : I → Type) [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
    (X : I → Geo finiteKit) :=
  (i : I) → Shuttle E (W i) (X i)

variable {E : κ → Type} {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {X : I → Geo finiteKit} {Ω : I → Type}

/-- Graph-heat path in covariance space. Starting in a splitting basis, the
second coordinates `y - M x` receive log-standard-deviation `-t`. -/
def bridge {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix n m ℂ) (t : ℝ) : Point (m ⊕ n) :=
  lower M • ((1 : Point m).prod (Cov.scale (-t) 1))

variable (q : Filter I)

/-- Isometric and thermal calibration (total heating) in generic geometry.
Includes calibration of *units* — squared thermal speed of a single scalar marker. -/
structure Weighs (r : ℝ) (c : Tapestry E W X) : Prop where
  pos : 0 < r
  rate : ∀ᶠ i in q, (X i).rate (.ofFinite (W i)) = r
  metric {m : Type} [Fintype m] [DecidableEq m] (S : Stack E m) (P Q : Point m) :
    Tendsto (fun i => dist (c i S P) (c i S Q)) q (𝓝 (√r * dist P Q))
  longitude {m : Type} [Fintype m] [DecidableEq m] (S : Stack E m) (P Q : Point m) :
    Tendsto (fun i => lon (c i S Q) - lon (c i S P)) q (𝓝 (-r * (logVol Q - logVol P)))
  thermal {m : Type} [Fintype m] (S : Stack E m) (Q : Point m) (t : ℝ) :
    Tendsto (fun i => dist (warm (c i S Q) t) (c i S (Cov.scale (-t) Q))) q (𝓝 0)

/-- Isometry at a solar reading (e.g., over a spot). -/
def WeighsAt (r : ℝ) (c : Tapestry E W X)
    (e : ∀ i, Eye (X i) (Ω i)) (w : ∀ i, Ω i) : Prop :=
  ∀ ⦃m : Type⦄ [Fintype m] [DecidableEq m] (S : Stack E m) (P Q : Point m)
    {t : I → ℝ} {t₀ : ℝ}, 0 < t₀ → Tendsto t q (𝓝 t₀) →
    Tendsto (fun i => (e i).δ (c i S P) (c i S Q) (t i) (w i)) q
      (𝓝 (t₀ * (√r * dist P Q)))

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Generic calibration by shear congruence at chart points.
(The complex matrix here is already the limit.) -/
def Binds (c : Tapestry E W X)
    (S : Stack E m) (T : Stack E n) (A : ∀ i, Matrix n m (W i)) (M : Matrix n m ℂ) : Prop :=
  ∀ Q : Point (m ⊕ n), Tendsto (fun i =>
    dist (push (Strip.shear (A i)) (c i (S.sum T) Q)) (c i (S.sum T) (lower M • Q))) q (𝓝 0)

/-- Graph-heat reading. Uses tones for the **physical** graph `y − A x`. -/
def RingsAt (r : ℝ) (c : Tapestry E W X)
    (e : ∀ i, Eye (X i) (Ω i)) (w : ∀ i, Ω i)
    (S : Stack E m) (T : Stack E n) (A : ∀ i, Matrix n m (W i)) (M : Matrix n m ℂ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {a : I → ℝ} {a₀ : ℝ}, 0 < a₀ → Tendsto a q (𝓝 a₀) →
    Tendsto (fun i =>
      let v : Tone (Strip (W i) (m ⊕ n)) :=
        .single (graph (A i)).mulVec (a i)
      (e i).J (c i (S.sum T) (bridge M t)) v (w i) -
      (e i).J (c i (S.sum T) (bridge M 0)) v (w i)) q
    (𝓝 (t * a₀ * (r * Fintype.card n)))

section
variable {q} {c : Tapestry E W X} {r : ℝ} {S : Stack E m} {T : Stack E n}
  {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ}
  {J : Type} {p : Filter J} {f : J → I}

lemma Weighs.comp (h : Weighs q r c) (hf : Tendsto f p q) :
    Weighs p r (fun j => c (f j)) where
  pos := h.pos
  rate := hf.eventually h.rate
  metric S P Q := (h.metric S P Q).comp hf
  longitude S P Q := (h.longitude S P Q).comp hf
  thermal S Q t := (h.thermal S Q t).comp hf

lemma Binds.comp (h : Binds q c S T A M) (hf : Tendsto f p q) :
    Binds p (fun j => c (f j)) S T (fun j => A (f j)) M :=
  fun Q => (h Q).comp hf

end

end OAI.NumberTheory.Langlands.BlochKato.Cal
