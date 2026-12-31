module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Defs

/-!
# The optical plate

Two scalar functions package the goal for the comparison of null dynamics:
a reference graph (`H`) on which we maintain integrals or normalizing data,
and a mixed generator (`S`) for an exact canonical map from reference to
physical coordinates. We systematically use **time-preserving** maps on
energy graphs, even when doing averaging with homotopies on extended phase.
This simplifies projection and composition. Cf. ADS.

Here are the notions of a plate, its target in physical coordinates
(still at a cut through the activations), and some conditions that
travel with it. `Works` treats a whole family at once, with an extra
parameter (e.g. phase offset). See also `Valid` for a single plate.
We work on the *whole* slit cone; restore this by homogeneity. We
don't narrow it depending on local applicability of averaging.
Good width for the plate is crucial as we use its image graph
as a target.

No wall, menu, storage or stage notions needed at this level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

/-- (Spacetime point, spatial covector). -/
abbrev Plate.Pt (R : Type) := (Fin 4 → R) × (Fin 3 → R)

abbrev Plate.Fn (R : Type) := Plate.Pt R → R

structure Plate (R : Type) where
  S : Plate.Fn R
  H : Plate.Fn R

namespace Plate

/-! ## Coordinates -/

variable {R : Type}
abbrev Family (R : Type) := R → Fn R
abbrev Suite (R : Type) := R → Plate R

instance [Zero R] : Zero (Plate R) := ⟨⟨0,0⟩⟩
instance [Zero R] : Inhabited (Plate R) := ⟨0⟩

def shift [AddCommGroup R] (t : R) (z : Pt R) : Pt R :=
  (z.1 + Pi.single 0 t, z.2)

def zoom [Mul R] (r : R) (z : Pt R) : Pt R :=
  (z.1, r • z.2)

section
variable [Field R]

@[simp] theorem zoom_one (z : Pt R) : zoom 1 z = z :=
  Prod.ext rfl (one_smul _ _)
theorem zoom_mul (r s : R) (z : Pt R) : zoom (r * s) z = zoom r (zoom s z) :=
  Prod.ext rfl (mul_smul _ _ _)
theorem zoom_shift (r t : R) (z : Pt R) :
    zoom r (shift t z) = shift t (zoom r z) := rfl

end

/-- Screw period of a family of functions on the slit cone. -/
def Holds [AddCommGroup R] (f : Family R) (vs t : R) : Prop :=
  ∀ v {z : Pt R}, z.2 ≠ 0 → f (v + vs) (shift t z) = f v z

structure Stays [AddCommGroup R] (P : Suite R) (vs t : R) : Prop where
  mix : Holds (fun v => (P v).S) vs t
  graph : Holds (fun v => (P v).H) vs t

section
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Degree one in momentum. -/
def Conic (f : Fn R) : Prop :=
  ∀ {z : Pt R}, z.2 ≠ 0 → ∀ {r}, 0 < r → f (zoom r z) = r * f z

end

variable [Zoom]

def hang (z : Pt K) (τ : K) : OpticK.Phase 4 :=
  (z.1, Fin.cons τ z.2)

def drop (u : OpticK.Phase 4) : Pt K :=
  (u.1, fun i => u.2 i.succ)

def shell (H : Fn K) (z : Pt K) := hang z (-H z)

@[simp] theorem drop_hang (z : Pt K) (τ : K) : drop (hang z τ) = z := by simp [drop, hang]
@[simp] theorem drop_shell (H : Fn K) (z : Pt K) : drop (shell H z) = z := drop_hang ..
theorem hang_drop (u : OpticK.Phase 4) : hang (drop u) (u.2 0) = u := by
  refine Prod.ext rfl ?_
  funext i
  cases i using Fin.cases <;> simp [hang, drop]

section
variable (F : Fn K)

def dt (z : Pt K) : K := difZ F z (Pi.single 0 1, 0)
def dx (z : Pt K) (i : Fin 3) : K := difZ F z (Pi.single i.succ 1, 0)
def dp (z : Pt K) (i : Fin 3) : K := difZ F z (0, Pi.single i 1)

/-- Characteristic field. -/
def charVec (z : Pt K) : Pt K := (Fin.cons 1 (dp F z), -dx F z)
/-- Rate w.r.t. graph Hamiltonian `F`. -/
def drift (G : Fn K) (z : Pt K) : K := difZ G z (charVec F z)

end

/-! ## Reading the plate -/

section
variable (U : Fn K)

/-- From mixed to reference coordinates. -/
def src (m : Pt K) : Pt K := (m.1, m.2 + dx U m)

/-- From mixed to physical coordinates. -/
def dst (m : Pt K) : Pt K := (m.1 + Fin.cons 0 (dp U m), m.2)

def ofSrc : Pt K → Pt K := OpticK.nearInv (src U)
def ofDst : Pt K → Pt K := OpticK.nearInv (dst U)

end
section
variable (p : Plate K)

/-- Map from reference to physical. -/
def pos (z : Pt K) := dst p.S (ofSrc p.S z)
def back (z : Pt K) := src p.S (ofDst p.S z)

/-- Comparison target graph. -/
def target (z : Pt K) : K := p.H (p.back z) + dt p.S (ofDst p.S z)

end

/-! ## Width and smallness -/

/-- Momentum of unit scale. -/
def band : Set (Pt K) := {z | ExactPrice 0 z.2}
def familyBand : Set (K × Pt K) := {x | x.2 ∈ band}

def Paid (e : ℝ) (f : Fn K) : Prop := ∀ z ∈ band, Price e (f z)

structure Regular (w : ℝ) (f : Fn K) : Prop where
  nonneg : 0 ≤ w
  conic : Conic f
  hol (z) : z ∈ band → Hol f (disc w z)
  lifts : LiftsOn f band
  paid : Paid (-w) f

structure Joint (w : ℝ) (f : Family K) : Prop where
  nonneg : 0 ≤ w
  conic (v) : Conic (f v)
  hol (x) : x ∈ familyBand → Hol (Function.uncurry f) (disc w x)
  lifts : LiftsOn (Function.uncurry f) familyBand
  paid (v) : Paid (-w) (f v)

section Small
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Low two derivatives on a normalized region.
With Cartesian-size directions. -/
def Neat (D : Set A) (ε : K) (f : A → K) : Prop :=
  ∀ x ∈ D, ∀ n ≤ 2, ∀ d : Fin n → A, (∀ i, Cart.size (d i) ≤ 1) →
    |iterZ n f x d| ≤ ε

/-- Two derivatives small enough for inversion and cheap composition.
The addend η lets us ignore tiny differences in this bound. -/
def Safe (D : Set A) (f : A → K) : Prop :=
  ∀ η : K, 0 < η → Low 0 η → Neat D (1 / 10^6 + η) f

end Small

def belt : Set (Pt K) := {z | 1/2 ≤ Cart.size z.2 ∧ Cart.size z.2 ≤ 2}
def familyBelt : Set (K × Pt K) := {x | x.2 ∈ belt}

structure Valid (w : ℝ) (p : Plate K) : Prop where
  mix : Regular w p.S
  graph : Regular w p.H
  safe : Safe belt p.S

structure Works (w : ℝ) (P : Suite K) : Prop where
  mix : Joint w (fun v => (P v).S)
  graph : Joint w (fun v => (P v).H)
  safe : Safe familyBelt (fun x => (P x.1).S x.2)

/-- Fit estimate on a set (spatial energy graphs). -/
def Fits (p : Plate K) (G : Fn K) (e : ℝ) (U : Set (Pt K)) : Prop :=
  ∀ z ∈ U, Price e (p.target z - G z)

section

variable {z : Pt K} {w e : ℝ}

theorem disc_subset_band (hz : z ∈ band) (hw : 0 ≤ w) : disc w z ⊆ band := by
  intro y hy
  have h := (mem_disc.mp hy).snd.mono hw
  change ExactPrice 0 y.2
  simpa only [Prod.snd_sub, add_sub_cancel] using (ExactPrice.add hz h)

theorem shift_mem_band (hz : z ∈ band) (t : K) : shift t z ∈ band := hz

end

section Band

variable {z : Pt K} {r : K}

theorem mem_band : z ∈ band ↔ ExactPrice 0 z.2 := Iff.rfl

theorem ne_zero_of_mem_band (hz : z ∈ band) : z.2 ≠ 0 := (mem_band.mp hz).low.ne_zero

theorem wideZ_band : WideZ band := ⟨0, fun _ hz => disc_subset_band hz le_rfl⟩

theorem zoom_mem_band (hz : z ∈ band) (hr : ExactPrice 0 r) : zoom r z ∈ band :=
  mem_band.mpr (zero_add (0 : ℝ) ▸ hr.smul (mem_band.mp hz))

theorem exists_zoom_mem_band (hz : z.2 ≠ 0) : ∃ r, 0 < r ∧ zoom r z ∈ band := by
  obtain ⟨e, he⟩ := exists_exact hz
  exact ⟨mon (-e), mon_pos _, mem_band.mpr (neg_add_cancel e ▸ (ExactPrice.mon (-e)).smul he)⟩

theorem cone_induction {p : Pt K → Prop}
    (base : ∀ z ∈ band, p z) (lift : ∀ z ∈ band, ∀ r, 0 < r → p z → p (zoom r z))
    (hz : z.2 ≠ 0) : p z := by
  obtain ⟨r, hr, hz'⟩ := exists_zoom_mem_band hz
  simpa only [← zoom_mul, inv_mul_cancel₀ hr.ne', zoom_one]
    using lift _ hz' r⁻¹ (inv_pos.mpr hr) (base _ hz')

theorem eq_of_conic {f g : Fn K} (hf : Conic f) (hg : Conic g)
    (e : Set.EqOn f g band) (hz : z.2 ≠ 0) : f z = g z := by
  exact cone_induction (p:=fun x => f x = g x) (fun _ h => e h)
    (by
      intro x h _ hr hx
      rw [hf (ne_zero_of_mem_band h) hr, hg (ne_zero_of_mem_band h) hr, hx]) hz

end Band

section
variable {w e : ℝ} {p : Plate K} {P : Suite K} {f g h : Fn K}

namespace Paid
theorem zero : Paid e 0 := fun _ _ => Price.zero
theorem mono (hf : Paid w f) (le : e ≤ w) : Paid e f := fun z hz => (hf z hz).mono le
theorem add (hf : Paid e f) (hg : Paid e g) : Paid e (f + g) :=
  fun z hz => (hf z hz).add (hg z hz)
theorem neg (hf : Paid e f) : Paid e (-f) := fun z hz => (hf z hz).neg
theorem sub (hf : Paid e f) (hg : Paid e g) : Paid e (f - g) :=
  fun z hz => (hf z hz).sub (hg z hz)
theorem sub_trans (hf : Paid e (f - g)) (hg : Paid e (g - h)) : Paid e (f - h) :=
  fun z hz => Price.sub_trans (hf z hz) (hg z hz)
end Paid

theorem Regular.mono (h : Regular w f) (he : w ≤ e) : Regular e f :=
  { h with
    nonneg := h.nonneg.trans he
    hol := fun z hz _ ha hx => h.hol z hz ha (fun _ ht => disc_anti he (hx ht))
    paid := h.paid.mono (neg_le_neg he) }

theorem Joint.mono {F : Family K} (h : Joint w F) (he : w ≤ e) : Joint e F :=
  { h with
    nonneg := h.nonneg.trans he
    hol := fun z hz _ ha hx => h.hol z hz ha (fun _ ht => disc_anti he (hx ht))
    paid := fun v => (h.paid v).mono (neg_le_neg he) }

theorem Regular.holAt (h : Regular w f) {z} (hz : z ∈ band) : HolAt f z := ⟨w,h.hol _ hz⟩

theorem Valid.mono (h : Valid w p) (he : w ≤ e) : Valid e p :=
  ⟨h.mix.mono he,h.graph.mono he,h.safe⟩

theorem Works.mono (h : Works w P) (he : w ≤ e) : Works e P :=
  ⟨h.mix.mono he,h.graph.mono he,h.safe⟩

theorem Valid.nonneg (h : Valid w p) : 0 ≤ w := h.mix.nonneg
theorem Works.nonneg (h : Works w P) : 0 ≤ w := h.mix.nonneg

theorem Fits.mono {U V} (h : Fits p f e U) (he : w ≤ e) (hv : V ⊆ U) : Fits p f w V :=
  fun z hz => (h z (hv hz)).mono he

end

end Plate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
