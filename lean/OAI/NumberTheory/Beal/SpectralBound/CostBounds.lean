module

public import OAI.NumberTheory.Beal.WindowPrice.Standard

/-!
Real-valued cost increments, for ease of adding up deterministic bounds.
See `OAI.NumberTheory.Beal.WindowPrice.Standard`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open ProbeCalculus WindowPrice Cone Filter Profile

section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}

def Afford (R B : Read L A) (d : ℝ) : Prop :=
  R.UB B (Asymptotic.const u d)

namespace Afford

variable {R R' B B' : Read L A} {d d' : ℝ}

theorem mono (h : Afford R B d) (hr : R' ≤ R) (hb : B ≤ B') :
    Afford R' B' d :=
  Read.UB.mono h hr hb

theorem weaken (h : Afford R B d) (hle : d ≤ d') :
    Afford R B d' :=
  Read.UB.weaken h (Asymptotic.const_le.mpr hle)

theorem trans (h : Afford R B d) (h' : Afford B B' d') : Afford R B' (d+d') := by
  unfold Afford
  rw [map_add]
  exact Read.UB.trans h h'

theorem attach (h : Afford R B d) : Afford (R ⊔ B) B d :=
  (Read.UB.sup_right h B).mono le_rfl (sup_le le_rfl le_rfl)

variable {J : Type*} [Fintype J] {f : J → Read L A}

theorem sum {c : J → ℝ} (h : ∀ j, Afford (f j) B (c j)) :
    Afford (Finset.univ.sup f) B (∑ j, c j) := by
  unfold Afford
  rw [map_sum]
  exact (Read.ub_finset_sup (fun j _ => h j)).mono le_rfl (Finset.sup_le (fun _ _ => le_rfl))

theorem many (h : ∀ j, Afford (f j) B d) :
    Afford (Finset.univ.sup f) B (Fintype.card J * d) := by
  simpa using sum h

/-- A saving on one read among many. -/
theorem one {a : ℝ} (h : ∀ j, Afford (f j) B d)
    (h' : ∃ j, Afford (f j) B (d - a)) :
    Afford (Finset.univ.sup f) B (Fintype.card J * d - a) := by
  classical
  obtain ⟨j,hj⟩ := h'
  have hs := sum (B := B) (f := f) (c := fun i => d - if i = j then a else 0) (by
    intro i
    split
    · exact ‹i = j› ▸ hj
    · simpa using h i)
  simpa [Finset.sum_sub_distrib] using hs

variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {I : Sector} {g : ∀ i, X i → Y i}

/-- Paying probe defect over an already supplied probe. -/
theorem read (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P Q : Probe L I Y) (hle : P.defect Q ≤ Asymptotic.const u d)
    (hq : ∀ (W : World L) (x : W.Val X), W.Sees B x → W.Has Q (fun i w => g i (x i w))) :
    Afford (P.read g) B d :=
  ((Probe.read_ub hg P Q).mono le_rfl <| Read.le_iff.mpr fun W x hx =>
    (World.sees_read hg).mpr ⟨hx.assigns,hq W x hx⟩).weaken hle

theorem base (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Y) (hp : Probe.tap 0 ≤ P) (hc : P.cap 0 = Asymptotic.const u d) :
    Afford (A := A) (P.read g) ⊥ d := by
  unfold Afford
  rw [← hc, ← Probe.defect_tap_right hp]
  exact Probe.read_ub_bot hg P

end Afford

end

open NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory

/-- Saving a profile's integral on a window. -/
theorem Afford.win {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) (D : Band) {h : ℝ} (hh : 0 ≤ h)
    {B : Read L.series (fun _ => A)}
    {g : ℝ → ℝ} (hg : Window 0 g) (hle : ∀ r, 0 < r → g r ≤ D.up 0 h r)
    (hs : ∀ (W : World L.series) x, W.Sees B x →
      L.RealizesProfile W w.cut g (fun i ω => w.x (x i ω))) :
    Afford (w.read L D h 0) B (w.cut.J.mass * (D.len * h - ∫ r, g r ∂logHaar)) := by
  rw [Win.read, Band.lid_zero]
  refine read w.glob_typed _ (L.view w.cut Shape.id 0 g) ?_ (fun W x hx => (hs W x hx).has)
  have hc := L.view_cap_up (c := w.cut) (a := 0) (t := h) D
  rw [up_zero, max_eq_right hh, sub_zero, Probe.cap_zero] at hc
  rw [Probe.defect_of_ge (L.view_mono hg.toRadial (D.window_up ..).toRadial hle),
    hc, ← Probe.cap_zero, L.view_cap_zero hg, Shape.card_id, Nat.cast_one, one_mul,
    ← map_sub, mul_assoc, ← mul_sub]

end OAI.NumberTheory.Beal.SpectralBound
