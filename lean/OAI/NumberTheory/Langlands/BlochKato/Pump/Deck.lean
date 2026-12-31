module

public import OAI.NumberTheory.Langlands.BlochKato.Radar
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Ordinary
public import OAI.NumberTheory.Langlands.Degree.Potential
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Axis
import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-!
# Changing units: the raw pressure deck

For the pressure and lens estimates we work directly on the generic
lattice of one stage (a family with radar). Use a single factor `u`
going from physical lengths to calibrated units. Scores are measured
in the *latter*; thus we need to multiply physical width, charge etc. by
`u` and χ by `u²`. `phys` converts profiles the other way, e.g.
`line d` is the line model for the physical profile giving d in
calibrated units.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

structure Deck (F : Fam B.D) where
  u : ℝ
  pos : 0 < u
  radar : Radar F

namespace Deck

variable (D : Deck F)

/-! ## Physical profiles, models -/

def phys : B.D →ₗ[ℝ] B.D :=
  D.u⁻¹ • LinearMap.id

def line (d : B.D) : F.Model := F.line (D.phys d)

def tw (d : B.D) : F.Model ≃o F.Model := twist (D.phys d)

def cup (d : B.D) (x : F.Generic) : F.Model :=
  F.free.spec (D.line d) x

/-- Positive profile upgrade of the free model in [0, d]. -/
structure Filled (d : B.D) (M : F.Model) : Prop where
  nonneg : 0 ≤ d
  lo : F.free ≤ M
  hi : M ≤ D.line d

/-! ## Charges, areas -/

def g (M : F.Model) (i : Bool) : Concave (Score2 F.Generic) :=
  (M.axis i).potential.scale D.u D.pos

def pair (M : F.Model) : DegreePair (Score2 F.Generic) where
  h := D.g M false
  v := D.g M true
  nonempty := ⟨0, (M.axis _).zero_mem_dom, (M.axis _).zero_mem_dom⟩

def fee (X : Score2 F.Generic) : ℝ :=
  -(D.g F.free false X + D.g F.free true X)

def charge (M : F.Model) (i : Bool) (x : F.Generic) : ℝ :=
  D.u * (M.charge i x).toReal

def mass (M : F.Model) (i : Bool) : ℝ := D.u * M.charges i

def vector (M : F.Model) (x : F.Generic) := D.u • M.spectral x

def χ (M : F.Model) (x y : F.Generic) : ℝ :=
  D.u^2 * (M.chiOn x y).toReal

def pay (M : F.Model) : ℝ := D.χ M ⊥ ⊤

/-- Whole-area defect at a cut. -/
def split (M : F.Model) (x : F.Generic) : ℝ :=
  D.χ M ⊥ x + D.χ M x ⊤ - D.pay M

/-! ## Slope budgets -/

def Fit (X : Score2 F.Generic) (k : ℝ) : Prop :=
  ∀ i, (D.g F.free i).SlopeLe X k

structure Fine (X : Score2 F.Generic) (k : ℝ) : Prop where
  fit : D.Fit X k
  range : X.InRange (-k) k
  finite : X.FiniteStep

def Mild (M : F.Model) (x : F.Generic) (k : Bool → ℝ) : Prop :=
  ∀ i, (D.g M i).SlopeLe (.ind x) (k i)

abbrev Safe (x : F.Generic) (k : ℝ) : Prop :=
  D.Mild F.free x (fun _ => k)

/-! ## Basics -/

variable {d e : B.D} {M N : F.Model}

theorem phys_eq (d) : D.phys d = D.u⁻¹ • d := rfl

lemma upos : 0 < D.u⁻¹ := inv_pos.mpr D.pos

lemma phys_nn (h : 0 ≤ d) : 0 ≤ D.phys d := smul_nonneg D.upos.le h

lemma phys_mono : Monotone D.phys :=
  fun _ _ h => smul_le_smul_of_nonneg_left h D.upos.le

lemma phys_inf (d e) : D.phys (d ⊓ e) = D.phys d ⊓ D.phys e :=
  (OrderIso.smulRight D.upos).map_inf d e

lemma apart (h : d ⊓ e = 0) : D.phys d ⊓ D.phys e = 0 := by rw [← D.phys_inf, h, map_zero]

lemma deg (d i) : B.D.deg (D.phys d) i = D.u⁻¹ * B.D.deg d i := by rw [phys_eq, map_smul]; rfl

lemma deg_u (d i) : D.u * B.D.deg (D.phys d) i = B.D.deg d i := by
  rw [D.deg, mul_inv_cancel_left₀ D.pos.ne']

@[simp] lemma line_zero : D.line 0 = F.free := by rw [line, map_zero]; rfl

@[simp] lemma tw_zero (M) : D.tw 0 M = M := by simp [tw]

lemma tw_add (d e M) : D.tw (d+e) M = D.tw d (D.tw e M) := by rw [tw, map_add, twist_add]; rfl

lemma tw_inf (d e M) : D.tw (d ⊓ e) M = D.tw d M ⊓ D.tw e M := by
  rw [tw, D.phys_inf, twist_inf]; rfl

lemma tw_mono (h : d ≤ e) (M) : D.tw d M ≤ D.tw e M := twist_mono (D.phys_mono h) _

lemma le_tw (h : 0 ≤ d) (M) : M ≤ D.tw d M := twist_ge (D.phys_nn h) _

@[simp] lemma tw_neg (d M) : D.tw (-d) (D.tw d M) = M := by rw [← tw_add, neg_add_cancel, tw_zero]

@[simp] lemma tw_neg' (d M) : D.tw d (D.tw (-d) M) = M := by rw [← tw_add, add_neg_cancel, tw_zero]

lemma tw_le_iff : D.tw d M ≤ N ↔ M ≤ D.tw (-d) N := by rw [tw, tw, map_neg, twist_le_iff]

lemma g_eq (M i X) : D.g M i X = D.u * (M.axis i).potential X := rfl

@[simp] lemma pair_h (M) : (D.pair M).h = D.g M false := rfl

@[simp] lemma pair_v (M) : (D.pair M).v = D.g M true := rfl

@[simp] lemma g_zero (M i) : D.g M i 0 = 0 := by simp [g_eq]

@[simp] lemma g_zero_dom (M i) : 0 ∈ (D.g M i).dom := Degree.zero_mem_dom _

@[simp] lemma fee_zero : D.fee 0 = 0 := by simp [fee]

variable {D} {X : Score2 F.Generic} {k k' : ℝ}

lemma Fit.nonneg (h : D.Fit X k) : 0 ≤ k := (h false).nonneg

lemma Fit.mem (h : D.Fit X k) (i) : X ∈ (D.g F.free i).dom := (h i).mem

lemma Fit.dom (h : D.Fit X k) : X ∈ (D.pair F.free).dom := ⟨h.mem _, h.mem _⟩

lemma Fit.mono (h : D.Fit X k) (le : k ≤ k') : D.Fit X k' := fun i => (h i).mono le

lemma Fine.mono (h : D.Fine X k) (le : k ≤ k') : D.Fine X k' :=
  ⟨h.fit.mono le, ⟨(Score.constant_mono (neg_le_neg le)).trans h.range.1,
    h.range.2.trans (Score.constant_mono le)⟩, h.finite⟩

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
