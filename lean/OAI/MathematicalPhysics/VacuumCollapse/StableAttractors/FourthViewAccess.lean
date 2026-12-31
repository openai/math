module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Sampling patterns between views

For using operators whose samples lie in an internal stencil. This
formulation directly covers prefix and weighted tests.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {K : Scale}

/-- The past prefix is a lower set. -/
lemma Scale.Past.of_le {s t : ℋ ℝ} (ht : K.Past t) (hle : Ev (s ≤ t)) :
    K.Past s := by
  obtain ⟨c, hc, ht⟩ := ht
  exact ⟨c, hc, (hle.and ht).mono fun h => h.1.trans h.2⟩

lemma Scale.Past.of_le_add {s t : ℋ ℝ} (ht : K.Past t) {b : ℝ}
    (hle : Ev (s ≤ t + b)) : K.Past s := by
  obtain ⟨c, hc, ht⟩ := ht
  refine ⟨c/2, by linarith only [hc], ?_⟩
  have hp : 0 < -c/2 := by linarith only [hc]
  evt [ht, hle, K.large (Real.exp (b/(-c/2)))] with ht hle hl
  have := (div_le_iff₀ hp).mp ((Real.le_log_iff_exp_le K.pos).mpr hl)
  linarith only [ht, hle, this]

namespace View

variable {E : Type}

/-- To test in `d` an operation sampling `R`, view `D` suffices. -/
@[expose] def Access (d D : View K E) (R : ℋ (E → Set E)) : Prop :=
  ∀ x : ℋ E, d.has x → ∀ y : ℋ E, Ev (y ∈ R x) →
    D.has y ∧ K.g.Dom (D.w y) (d.w x)

variable {d d' D D' : View K E} {R S : ℋ (E → Set E)}

lemma all_access : (all K E).Access (all K E) R :=
  fun _ _ _ _ => ⟨trivial, .refl⟩

lemma bare_access : d.bare.Access (all K E) R :=
  fun _ _ _ _ => ⟨trivial, .refl⟩

lemma all_access_of {s : ℋ (Set E)} (h : Ev (∀ x, R x ⊆ s)) :
    (all K E).Access (of K s) R :=
  fun x _ _ hy => ⟨(h.and hy).mono fun h => h.1 x h.2, .refl⟩

lemma of_access {s t : ℋ (Set E)} (h : Ev (∀ x ∈ s, R x ⊆ t)) :
    (of K s).Access (of K t) R :=
  fun x hx _ hy => ⟨(h.and (hx.and hy)).mono fun h => h.1 x h.2.1 h.2.2, .refl⟩

lemma Access.sub (h : d.Access D R) (hs : Ev (∀ x, x ∈ R x)) : d.Sub D :=
  fun x hx => h x hx x (hs.mono fun h => h x)

lemma Access.weaken (h : d.Access D R) (hd : d'.Sub d) (hD : D.Sub D') :
    d'.Access D' R := by
  intro x hx y hy
  obtain ⟨hx, h1⟩ := hd x hx
  obtain ⟨hy, h2⟩ := h x hx y hy
  obtain ⟨hy, h3⟩ := hD y hy
  exact ⟨hy, h3.trans (h2.trans h1)⟩

lemma Access.shrink (h : d.Access D R) (hs : Ev (∀ x, S x ⊆ R x)) :
    d.Access D S :=
  fun x hx y hy => h x hx y ((hs.and hy).mono fun h => h.1 x h.2)

lemma Access.bare (h : d.Access D R) : d.bare.Access D.bare R :=
  fun x hx y hy => ⟨(h x hx y hy).1, .refl⟩

lemma Access.restrict (h : d.Access D R) {p q : (ℋ E) → Prop}
    (hp : ∀ x : ℋ E, d.has x → p x → ∀ y : ℋ E, Ev (y ∈ R x) → q y) :
    (d.restrict p).Access (D.restrict q) R :=
  fun x hx y hy => ⟨⟨(h x hx.1 y hy).1, hp x hx.1 hx.2 y hy⟩, (h x hx.1 y hy).2⟩

lemma Access.trans (h : d.Access D R) (h' : D.Access D' S) :
    d.Access D' (fun x => {z | ∃ y ∈ R x, z ∈ S y}) := by
  intro x hx z hz
  have hz : Ev (∃ y ∈ R x, z ∈ S y) := hz
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp hz
  obtain ⟨hyD, h1⟩ := h x hx y (hy.mono fun h => h.1)
  obtain ⟨hzD, h2⟩ := h' y hyD z (hy.mono fun h => h.2)
  exact ⟨hzD, h2.trans h1⟩

section

variable {m : ℕ} {s t : View K (X (m+1))}
variable {r : ℋ (X (m+1) → Set (X (m+1)))}

lemma Access.past (h : s.Access t r) (hr : Ev (∀ x, ∀ y ∈ r x, y 0 ≤ x 0)) :
    s.past.Access t.past r :=
  h.restrict fun x _ hx y hy =>
    hx.of_le ((hr.and hy).mono fun h => h.1 x y h.2)

lemma Access.past_bounded (h : s.Access t r) {b : ℝ}
    (hr : Ev (∀ x, ∀ y ∈ r x, y 0 ≤ x 0 + b)) :
    s.past.Access t.past r :=
  h.restrict fun x _ hx y hy =>
    hx.of_le_add ((hr.and hy).mono fun h => h.1 x y h.2)

lemma Access.through (h : s.Access t r) (hr : Ev (∀ x, ∀ y ∈ r x, y 0 ≤ x 0))
    (b : ℋ ℝ) :
    (s.restrict fun x => Ev (x 0 ≤ b)).Access
      (t.restrict fun x => Ev (x 0 ≤ b)) r :=
  h.restrict fun x _ hx y hy =>
    (hr.and (hy.and hx)).mono fun h => (h.1 x y h.2.1).trans h.2.2

lemma Access.growth (h : s.Access t r) (hr : Ev (∀ x, ∀ y ∈ r x, y 0 ≤ x 0))
    {γ : ℋ ℝ} (hγ : Ev (0 ≤ γ)) :
    (s.growth γ).Access (t.growth γ) r := by
  intro x hx y hy
  refine ⟨(h x hx y hy).1, Gauge.Dom.of_le ?_⟩
  evt [hr, hγ, hy]
  change |Real.exp (γ * y 0)| ≤ |Real.exp (γ * x 0)|
  rw [Real.abs_exp, Real.abs_exp]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr x y hy) hγ)

end

variable {F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℋ (E → F)} {n : ℕ} {b : ℝ}

lemma Low.cOn_reads (hf : D.Low n b f)
    (ha : d.Access D R) (x : ℋ E) (hx : d.has x) :
    Ev (COn n f (R x)) := by
  exact Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
    (hf y (ha x hx y hy).1).uc n le_rfl

lemma Low.continuousOn_reads (hf : D.Low n b f)
    (ha : d.Access D R) (x : ℋ E) (hx : d.has x) :
    Ev (ContinuousOn f (R x)) :=
  (hf.cOn_reads ha x hx).mono fun h _ hy => (h _ hy).continuousAt.continuousWithinAt

end View

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
