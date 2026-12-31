module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Defs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Sites: the I face of the header

Cf. Za4.2, Xc, Xe2. Gentle geometry and sector hypotheses. Inside I we ask
for the full nontrapping-except-for-the-sheet condition and cone regularity
on the **fake** metric (filled holes). The sheet itself is common to both
metrics. Read it and the red ray deterministically from the actual metric.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Geometry SmoothBranching.Bichar Set Filter
open scoped Topology Matrix.Norms.Elementwise

/-- Location band in chamber I. -/
def IBand (h : Sheet) : Prop := ∀ t x, h.r t x ∈ Ioo 0.0995 0.104

/-- Select an I sheet. -/
def readSheet (g : Met) : Sheet :=
  Classical.epsilon fun h => h.Valid g ∧ IBand h

/-- Select the north polar orbit. -/
def readSrc (g : Met) : ℝ → V 3 :=
  Classical.epsilon fun q => (readSheet g).Orbit g q ∧ ∀ t, 0 < q t 0

/-- Select the south polar orbit. -/
def readSink (g : Met) : ℝ → V 3 :=
  Classical.epsilon fun q => (readSheet g).Orbit g q ∧ ∀ t, q t 0 < 0

namespace Shell

variable (s : Shell) (n : ℕ)

def sheet := readSheet s.i
def src := readSrc s.i
def sink := readSink s.i

/-- Red ray, normalized. -/
def red (t : ℝ) : Phase := s.sheet.phase t (s.src t)

/-- Contact rate on the red ray. -/
def κ : ℝ := Real.log (s.sheet.m s.i 0 (s.src 0) s.P) / s.P

/-- Contact rate on the sink ray. -/
def k : ℝ := Real.log (s.sheet.m s.i 0 (s.sink 0) s.P) / s.P

def rates (a : ℕ) : Frame.Rates := Frame.read a s.P s.i (s.red 0)

@[simp] lemma rep_sheet : (s.rep n).sheet = s.sheet := rfl
@[simp] lemma rep_src : (s.rep n).src = s.src := rfl
@[simp] lemma rep_sink : (s.rep n).sink = s.sink := rfl
@[simp] lemma rep_red : (s.rep n).red = s.red := rfl

end Shell

/-- The I sheet and sector hypotheses with given pole data.
Intended to be provided together with the other header requirements. -/
structure IFront (φ : Farm) (s : Shell)
    (h : Sheet) (src sink : ℝ → V 3) (κ : ℝ) (b : V 2) (k : ℝ) : Prop where
  setting_f : h.Setting s.fi s.P 0 Sector.R
  only_f : h.Only s.fi (shell 0 Sector.R)
  band : IBand h
  reg : h.Reg φ.θ.G
  pole_f : h.Pole s.fi s.P φ.θ.a src sink κ b k
  planned : |κ⁻¹ + 1/2 - φ.θ.Splan| < (φ.θ.S : ℝ)⁻¹
  wide : Sector.WideAt 1e-50 φ.rho s.i
  wide_f : Sector.WideAt 1e-50 φ.rho s.fi
  round : Sector.Round φ.rho s.g
  round_f : Sector.Round φ.rho s.f
  sectors : Sector.I φ.rho φ.ok h s.fi

section
variable [SiteCore]

/-- Elimination API for the I hypotheses. -/
class HeaderFace : Prop where
  sector {φ : Farm} : φ.Valid → Sector.Base φ.rho φ.ok φ.locus
  front {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    IFront φ s s.sheet s.src s.sink s.κ (s.rates φ.θ.a).b s.k
  setting {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    s.sheet.Setting s.i s.P 0 Sector.R
  only {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    s.sheet.Only s.i (shell 0 Sector.R \ s.dirty)
  pole {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    s.sheet.Pole s.i s.P φ.θ.a s.src s.sink s.κ (s.rates φ.θ.a).b s.k
  frame_red {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    Frame.Red φ.θ.a s.P s.i (s.red 0) (s.rates φ.θ.a)
  rates_κ {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    (s.rates φ.θ.a).κ = s.κ
  periodic_src {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    Function.Periodic s.src s.P
  periodic_sink {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    Function.Periodic s.sink s.P
  gentle {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    s.sheet.Gentle s.i (-1) s.κ
  gentle_f {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    s.sheet.Gentle s.fi (-1) s.κ
  strict {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    s.sheet.Strict s.i (-1) φ.θ.M
  strict_f {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    s.sheet.Strict s.fi (-1) φ.θ.M
  cone {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    Sector.Cone φ.rho φ.ok φ.locus r s.f
  readSheet_fake {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    readSheet s.fi = s.sheet
  sheet_unique {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    ∀ h : Sheet, h.Valid s.i → IBand h → h = s.sheet
  sheet_unique_f {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    ∀ h : Sheet, h.Valid s.fi → IBand h → h = s.sheet
  rep_κ {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    ∀ n : ℕ, 0 < n → (s.rep n).κ = s.κ
  rep_k {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    ∀ n : ℕ, 0 < n → (s.rep n).k = s.k
  rep_rates {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    ∀ n : ℕ, 0 < n → (s.rep n).rates φ.θ.a = s.rates φ.θ.a

namespace Farm.Valid

export HeaderFace (sector)
end Farm.Valid

namespace Header

export HeaderFace (
  front setting only pole frame_red rates_κ periodic_src periodic_sink gentle gentle_f
  strict strict_f cone readSheet_fake sheet_unique sheet_unique_f rep_κ rep_k rep_rates)

variable [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell} (hs : Header φ r s)
include hs

lemma arena_f : s.sheet.Arena s.fi s.P Sector.R s.κ :=
  ⟨hs.front.setting_f, hs.gentle_f, hs.front.only_f⟩

lemma ns : s.sheet.NS s.i 1 s.src s.sink := hs.pole.ns

lemma ns_f : s.sheet.NS s.fi 1 s.src s.sink := hs.front.pole_f.ns

lemma lives_red (t u : ℝ) : Lives s.i t (s.red t) u :=
  hs.setting.valid.lives _ _ _

lemma pRay_red (t u : ℝ) : pRay s.i t (s.red t) u = s.red u := by
  unfold Shell.red
  rw [hs.setting.valid.invariant, hs.ns.sourcePole.orbit.step]

lemma κ_pos : 0 < s.κ := hs.pole.numbers.valid.κ_pos

lemma rates_s : |(s.rates φ.θ.a).s - φ.θ.Splan| < (φ.θ.S : ℝ)⁻¹ := by
  rw [Frame.Rates.s, hs.rates_κ]
  exact hs.front.planned

end Header
end

/-! ## Probe directions

Vertices in I tube; momenta need not be normalized.
-/

section
variable (φ : Farm) (s : Shell) (z : V 4) (p : V 3)

/-- An open-sector direction avoiding the dirt in both directions. -/
structure Sight : Prop where
  tube : rad (sp z) ≤ φ.rho
  ne : p ≠ 0
  score : 0 < φ.ok (sp z) (-dir p)
  clean : ∀ ⦃d : ℝ⦄, |d| = 1 → ∀ ⦃y : V 4⦄,
    Incidence s.fi Sector.R d z (dir p) y → y ∉ s.dirty

/-- Avoid poles for the past label. -/
def Incoming : Prop :=
  s.sheet.label s.fi (z 0) (sp z, dir p) ≠ s.src (z 0) ∧
    s.sheet.label s.fi (z 0) (sp z, dir p) ≠ s.sink (z 0)

/-- Avoid poles at crossing. -/
def Outgoing : Prop :=
  ∀ ⦃y : V 4⦄, Incidence s.fi Sector.R 1 z (dir p) y → s.sheet.gap y = 0 →
    angle (sp y) ≠ s.src (y 0) ∧ angle (sp y) ≠ s.sink (y 0)

/-- A usable nonpolar direction. -/
structure Beam : Prop where
  sight : Sight φ s z p
  incoming : Incoming s z p
  outgoing : Outgoing s z p

/-- A light port vertex (no echo clearance yet). -/
def Port : Prop := rad (sp z) < φ.rho ∧ ∃ p, Sight φ s z p

end

variable {φ : Farm} {s : Shell} {z : V 4} {p q : V 3} {n : ℕ}

lemma Sight.of_dir (h : Sight φ s z p) (e : dir q = dir p) : Sight φ s z q where
  tube := h.tube
  ne := dir_eq_zero.not.mp (e ▸ (dir_eq_zero.not.mpr h.ne))
  score := by rw [e]; exact h.score
  clean := by rw [e]; exact h.clean

lemma Incoming.of_dir (h : Incoming s z p) (e : dir q = dir p) : Incoming s z q := by
  unfold Incoming; rw [e]; exact h

lemma Outgoing.of_dir (h : Outgoing s z p) (e : dir q = dir p) : Outgoing s z q := by
  unfold Outgoing; rw [e]; exact h

lemma Beam.of_dir (h : Beam φ s z p) (e : dir q = dir p) : Beam φ s z q :=
  ⟨h.sight.of_dir e, h.incoming.of_dir e, h.outgoing.of_dir e⟩

@[simp] lemma sight_rep : Sight φ (s.rep n) z p ↔ Sight φ s z p :=
  ⟨fun h => ⟨h.tube, h.ne, h.score, h.clean⟩, fun h => ⟨h.tube, h.ne, h.score, h.clean⟩⟩

@[simp] lemma incoming_rep : Incoming (s.rep n) z p ↔ Incoming s z p := Iff.rfl

@[simp] lemma outgoing_rep : Outgoing (s.rep n) z p ↔ Outgoing s z p := Iff.rfl

@[simp] lemma beam_rep : Beam φ (s.rep n) z p ↔ Beam φ s z p :=
  ⟨fun h => ⟨sight_rep.mp h.sight, h.incoming, h.outgoing⟩,
    fun h => ⟨sight_rep.mpr h.sight, h.incoming, h.outgoing⟩⟩

@[simp] lemma port_rep : Port φ (s.rep n) z ↔ Port φ s z := by simp [Port]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
