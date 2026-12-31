module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.Perturb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.API

/-!
# KRIN/PF interface

Interface local to the entropy proof. `PacketBound` is our variant of
the two main comparison estimates (`measurements:N:pf`, `measurements:N:ridge`)
combined. The formulation

* uses the statistical-budget condition via `Market.Link`, with any
  tolerance proved at pack level;
* is phrased directly for the box patterns we need and the slot counts
  converging along the scene filter.

In `PacketBound`, a majorant of the measured price on E plus a
positive-mass lower bound for a supporting price on E implies a real
inequality, uniformly in background seams, rates etc. It is an
*outer-parameter-dependent* asymptotic in scene index s for a fixed Story.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

namespace Show

variable (g : Show)

/-- Short seam length. -/
def h (s : ℕ) : ℝ := g.κ * g.H s
/-- End of short seam to end of long seam. -/
def D (s : ℕ) : ℝ := (1 - g.κ) * g.H s
/-- End of short seam to $e$. -/
def d (s : ℕ) : ℝ := (g.e - g.κ) * g.H s

lemma e_lt : g.e < 1 := g.small.trans (by norm_num)
lemma κ_pos : 0 < g.κ := sq_pos_of_pos g.epos
lemma κ_lt : g.κ < g.e := by
  calc
    g.κ = g.e * g.e := sq _
    _ < g.e := mul_lt_of_lt_one_right g.epos g.e_lt
lemma K_pos : 0 < g.K :=
  div_pos (add_pos zero_lt_one g.epos) (sub_pos.mpr g.e_lt)
lemma nonempty : g.E.Nonempty := ⟨_, g.two⟩
lemma R_pos : 0 < g.R := Nat.cast_pos.mpr (Finset.card_pos.mpr g.nonempty)

variable (s : ℕ)

lemma H_pos : 0 < g.H s := mul_pos (scale_pos _) g.Jpos
lemma h_pos : 0 < g.h s := mul_pos g.κ_pos (g.H_pos _)
lemma d_pos : 0 < g.d s := mul_pos (sub_pos.mpr g.κ_lt) (g.H_pos _)
lemma d_lt : g.d s < g.D s :=
  mul_lt_mul_of_pos_right (sub_lt_sub_right g.e_lt _) (g.H_pos _)
lemma D_pos : 0 < g.D s := (g.d_pos _).trans (g.d_lt _)

end Show

/-- Band and scales of one reading (box or physical). -/
structure Job where
  a : ℝ
  b : ℝ
  M : ℝ
  T : ℝ

def physJob (i : Story.Phys) : Job := ⟨i.r.a, i.r.b, i.M, i.T⟩

def boxJob (i : Story.Box) (j : Fin i.J) : Job :=
  ⟨(i.drawer j).a, (i.drawer j).b, i.M / i.α j, i.T / i.α j⟩

namespace Job

variable (r : Job)

structure Valid : Prop where
  a_pos : 0 < r.a
  lt : r.a < r.b
  M_nn : 0 ≤ r.M
  T_pos : 0 < r.T

variable (g : Show) (s : ℕ)

/-- Mark of sharpened profile. -/
def v : Plane := ⟨r.M + g.e * r.T, -g.d s⟩

def sharp (q : Plane) : ℝ :=
  if r.a < q.re ∧ q.re < r.b then ⟪r.v g s, q⟫ else 0

variable {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N) (ap : Apt N)

/-- Record-only part of the middle pattern, centered at the short seam end. -/
def wall (X : Type) [Finite X] (t : ℝ) : State c.D.data X :=
  putHeat c ap X 0 (t * r.M) ⊔ putHeat c ap X (-(t * g.D s)) (t * r.M)

/-- Middle pattern test given a depth function before scaling. -/
def play [Nontrivial N] [VerticalSystem] {X : Type} [Finite X]
    (w : Measurements.Reading p X) (f : Plane → ℝ) (t : ℝ) : State c.D.data X :=
  r.wall g s c ap X t ⊔ c.test ap 0 w (fun q => t * f q)

end Job

variable {N X : Type} [Finite X]

def Job.wallPack (r : Job) (g : Show) (s : ℕ) (B : Samples N) (ap : Apt N)
    (X : Type) [Finite X] (t : ℝ) : B.Pack X :=
  fun p i => (r.wall g s (B.loc p i) ap X t).val

/-- Guard records (wall plus mark). -/
def Job.guard (r : Job) (g : Show) (s : ℕ) (B : Samples N) (ap : Apt N)
    (X : Type) [Finite X] (t : ℝ) : B.Pack X :=
  r.wallPack g s B ap X t * B.record (ap.site (t • r.v g s)) id

namespace Box
variable (g : Show) (x : Story) (s : ℕ) (B : Samples N) (ap : Apt N)
  (π : ∀ i : x.BoxSlot s, X → (x.box i.1).c.letters)

def guards (t : ℝ) :=
  ∏ᶠ i : x.BoxSlot s, B.pull (π i) ((boxJob (x.box i.1) i.2.1).guard g s B ap _ t)

def walls (t : ℝ) :=
  ∏ᶠ i : x.BoxSlot s, B.pull (π i) ((boxJob (x.box i.1) i.2.1).wallPack g s B ap _ t)

def Margin (Δ : ℝ) : Prop :=
  ∀ t, 0 < t → guards g x s B ap π t ≤ B.shift (walls g x s B ap π t) (t * Δ : ℝ)

end Box

variable [VerticalSystem]

def sharpPack [Nontrivial N] (g : Show) (s : ℕ) (B : Samples N) (ap : Apt N)
    (i : Story.Box) (j : Fin i.J) (t : ℝ) : B.Pack i.c.letters :=
  fun p k => ((boxJob i j).play g s (B.loc p k) ap
    (i.c.radio ((hopper B p k).ang _)) ((boxJob i j).sharp g s) t).val

def requests [Nontrivial N] (g : Show) (x : Story) (s : ℕ)
    (B : Samples N) (ap : Apt N)
    (π : ∀ i : x.BoxSlot s, X → (x.box i.1).c.letters)
    (t : ℝ) : B.Pack X :=
  ∏ᶠ i : x.BoxSlot s, B.pull (π i) (sharpPack g s B ap (x.box i.1) i.2.1 t)

def packetBill (S : Story.Schedule) (x : Story) :=
  ∑ᶠ i, (x.box i).bill S

/-- Comparison bound for background plus simultaneous sharpened box requests.

The background herein may include physical sensors and letter scores;
everything except the sharpened box requests is abstracted out via
`Link`. -/
def PacketBound (S : Story.Schedule) : Prop :=
  ∀ (g : Show) (x : Story) (l : Filter ℕ) [l.NeBot], l ≤ atTop → x.Valid S g.E l g.e →
  ∀ ε : ℝ, 0 < ε →
  ∀ᶠ s in l, ∀ {N : Type} [Nontrivial N] (B : Samples N) (ap : Apt N)
      (_ : Nonempty (Fin 3 ↪ N))
      (M : PF.Market B) [M.Law] {X : Type} [Finite X] [Nonempty X]
      (π : ∀ i : x.BoxSlot s, X → (x.box i.1).c.letters)
      (P Q : ℝ → B.Pack X) (Δ fee : ℝ), Box.Margin g x s B ap π Δ →
      M.Link g.E P Q (Box.guards g x s B ap π) Δ fee →
    ∀ (f : ∀ p, B.sample p → ℝ), (∀ p ∈ g.E, HasBound (f p)) →
      (∀ p ∈ g.E, ∀ i, ((Q 1 * requests g x s B ap π 1) p i).price ≤ f p i) →
      ∀ p₀ ∈ g.E, ∀ τ : ℝ,
        0 < (B.mean p₀).mass {i | τ ≤ ((P g.z * requests g x s B ap π g.z) p₀ i).price} →
        (g.R / g.z) * τ ≤ (∑ p ∈ g.E, B.mean p (f p)) + fee +
          scale s * (g.K / g.J * packetBill S x + ε)

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
