module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Neg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeVoltage

/-!
# Image of a passage

Ci. In bridge applications the Ch step kernel chain collapses to a
single longitudinal kernel (`beam`) between the two spatial sockets,
up to negligible errors. Two masks in the chain select the entering and
exiting phase-space apertures. Here we specify the form of that conclusion
and its locality properties (useful when forming many passage images).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section
section
open scoped Extensions.Matrix

open Ultra Param EAlg Bichar Code Ch
open scoped Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "yc" => Budget.level YY

def price [Built] [UIdx] (imp : Bool) (h K : ℝ) (n : Node) :=
  (K * h) * h ^ (-(layout.gain volts n + 2 * ι)) * (if imp then K⁻¹ else 1)

/-- One passage job. Only the index bounds and the interior times of
`G` are used. `D` is the price. -/
structure Scan where
  C : Studio
  F : Sym
  G : Ch.Grid
  imp : Bool
  M : Masks
  src : Face
  dst : Face
  δ : ℝ
  K : ℝ
  D : ℝ

instance : Inhabited Scan :=
  ⟨⟨⟨0,0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, false, 0, default, default, 0, 0, 0⟩⟩

/-- The trim masks (`m`, multiplied onto `Scan.M`) and resulting symbol. -/
structure Image where
  m : Masks
  B : Spool
  deriving Inhabited

abbrev Source := ℝ → V 2 → Ten ℂ

namespace Scan

variable (S : Scan) (I : Image) (s t : ℝ)

def grid := S.G.ends (S.src.center 0 + s) (S.dst.center 0 + t)

def ker : SpK := S.F.chain (S.M * I.m) S.imp (S.grid s t)

def synth (g : Source) (v : ℝ) (y : V 2) : Ten ℂ :=
  S.D • ∫ u, ∫ x, beam S.K S.δ I.B v (tx t y) u (tx s x) *ᵥ g u x

/-- Eligible mixed pair. -/
def gate (i : ℕ) : V 3 → V 3 → Prop :=
  S.F.Gate 1 (S.G.pulse S.imp i) ((S.grid s t).time i) ((S.grid s t).time (i+1))

def trim (i : ℕ) :=
  I.m i ((S.grid s t).time i) ((S.grid s t).time (i+1))

/-- Aperture distances at first and last. -/
def leftGap (x k : V 3) : ℝ :=
  let a := (S.grid s t).time S.G.lo
  let b := (S.grid s t).time (S.G.lo+1)
  sightGap S.src (S.F.S.y a b x k, k)

def rightGap (x k : V 3) : ℝ :=
  let a := (S.grid s t).time (S.G.hi-1)
  let b := (S.grid s t).time (S.G.hi-1+1)
  sightGap S.dst (x, S.F.S.p a b x k)

end Scan

variable [Scale]

@[mk_iff]
structure Opens (S : Hy Scan) (ε R : Hy ℝ) (I : Hy Image) (s t : Hy ℝ) : Prop where
  in_only (x k : Hy (V 3)) : Ev (S.gate s t S.G.lo x k) →
    Ev (S.trim I s t S.G.lo x k ≠ 0) →
    Ev (S.leftGap s t x k ≤ ε)
  in_full (x k : Hy (V 3)) : Ev (S.gate s t S.G.lo x k) →
    S.leftGap s t x k ≺[yc] 1 →
    Ev (‖k‖ ∈ Set.Icc (S.K/R) (R*S.K)) →
    Ev (S.trim I s t S.G.lo x k = 1)
  in_scale (x k : Hy (V 3)) : Ev (S.gate s t S.G.lo x k) →
    Ev (S.trim I s t S.G.lo x k ≠ 0) →
    ‖k‖ ≐[yc] S.K
  out_only (x k : Hy (V 3)) : Ev (S.gate s t (S.G.hi-1) x k) →
    Ev (S.trim I s t (S.G.hi-1) x k ≠ 0) →
    Ev (S.rightGap s t x k ≤ ε)
  out_full (x k : Hy (V 3)) : Ev (S.gate s t (S.G.hi-1) x k) →
    S.rightGap s t x k ≺[yc] 1 →
    Ev (S.trim I s t (S.G.hi-1) x k = 1)

/-- Test rewrite of the data near the input mark to high accuracy.
Compact support in `u,x`, allowed to vary but within power bounds. -/
@[mk_iff]
structure Reads (S : Hy Scan) (s η : Hy ℝ) (f : Hy VecFld) (g : Hy Source) : Prop where
  continuous : Ev (Continuous (Function.uncurry g))
  supp (u : Hy ℝ) (x : Hy (V 2)) : Ev (g u x ≠ 0) → |u| + ‖x‖ ≲[powb] 1
  moderate (u : Hy ℝ) (x : Hy (V 2)) : ‖g u x‖ ≲[powb] 1
  data (u : Hy ℝ) (x : Hy (V 2)) : Ev (|u| ≤ η/10 ∧ ‖x‖ ≤ η/10) →
    ‖f (S.src.pos s (tx u x)) - g u x‖ ≺[powb] 1

@[mk_iff]
structure ImageOK (S : Hy Scan) (ε R η : Hy ℝ) (I : Hy Image) : Prop where
  mask : AllowsAt 0 S.C I.m S.G
  middle : Ev (∀ i, i ≠ S.G.lo → i ≠ S.G.hi-1 → I.m i = 1)
  opens {s t : Hy ℝ} : s ≺[yc] 1 → t ≺[yc] 1 → Opens S ε R I s t
  spool : SpoolOK I.B
  fits : Ev (I.B.Fits (η/10))
  send {s t : Hy ℝ} : s ≺[yc] 1 → t ≺[yc] 1 →
    ∀ {f : Hy VecFld} {g : Hy Source}, Audible f → Reads S s η f g →
    ∀ {v : Hy ℝ} {y : Hy (V 2)}, Ev (|v| ≤ η ∧ ‖y‖ ≤ η) →
      ‖(S.ker I s t).send f (S.dst.pos t (tx v y)) - S.synth I s t g v y‖ ≺[powb] 1
  active {s t : Hy ℝ} : s ≺[yc] 1 → t ≺[yc] 1 →
    ∀ {f : Hy VecFld}, Audible f →
    ∀ x : Hy (V 3), 1 ≲[powb] ‖(S.ker I s t).send f x‖ →
      Ev (∃ z, ‖z‖ ≤ η/10 ∧ x = S.dst.pos t z)

/-- Target locked jet, with tolerance relative to our scale. -/
def TrueColor (target : Hy (Multiset Arg → Proc)) (I : Hy Image) : Prop :=
  ∀ s : Hy (Multiset Arg), Ev (s.card ≤ inkDepth) →
    ‖I.B.coeff s - target s‖ ≲[sub] hh ^ (1.995 * (A:ℝ))

/-- Aperture width and first frequency ratio may be requested.
Then there is a maximum patch radius; given a smaller one we choose
trim masks and obtain a symbol. The caller may specify additional
requirements (`TrueColor` for marked passage jobs). -/
def Imprints (S : Hy Scan) (extra : Hy Image → Prop := fun _ => True) : Prop :=
  ∀ {ε R : Hy ℝ}, Std YY ε → Ev (0 < ε) → Std YY R → Ev (0 < R) →
    ∃ ρ : Hy ℝ, Std YY ρ ∧ Ev (0 < ρ) ∧
      ∀ {η : Hy ℝ}, Std YY η → Ev (η ∈ Set.Ioc (0:ℝ) ρ) →
        ∃ I : Hy Image, ImageOK S ε R η I ∧ extra I

/-! ## Locality rules -/
end

attribute [mk_iff image_spool_iff] SpoolOK
attribute [mk_iff range_iff] Ch.Studio.Range
attribute [mk_iff test_iff] Ch.Studio.Test
attribute [mk_iff mask_iff] Ch.Band.MaskAt
attribute [mk_iff audible_iff] Ch.Audible

open scoped Ultra.LocalTactic

open Ultra Param Ch

@[local_rule] theorem local_range : Local YY
    (fun p : Hy (ℝ × Studio × ℝ × ℝ) =>
      @Studio.Range ⟨p.1⟩ p.2.1 p.2.2.1 p.2.2.2) := by
  simp_rw [range_iff]
  show_local

@[local_rule] theorem local_test : Local YY
    (fun p : Hy (ℝ × Studio × ℝ × ℝ × ℝ × ℝ × V 3 × V 3) =>
      @Studio.Test ⟨p.1⟩ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  simp_rw [test_iff]
  show_local

@[local_rule] theorem local_mask : Local YY
    (fun p : Hy (ℝ × ℝ × Studio × Band) =>
      @Band.MaskAt ⟨p.1⟩ p.2.1 p.2.2.1 p.2.2.2) := by
  simp_rw [mask_iff]
  show_local

@[local_rule] theorem local_allows : Local YY
    (fun p : Hy (ℝ × ℝ × Studio × Masks × Grid) =>
      @AllowsAt ⟨p.1⟩ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  show_local

@[local_rule] theorem local_audible : Local YY
    (fun p : Hy (ℝ × VecFld) =>
      @Audible ⟨p.1⟩ p.2) := by
  simp_rw [audible_iff]
  show_local

@[local_rule] theorem local_opens : Local YY
    (fun p : Hy (Scan × ℝ × ℝ × Image × ℝ × ℝ) =>
      @Opens p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  simp_rw [opens_iff]
  show_local

@[local_rule] theorem local_reads : Local YY
    (fun p : Hy (ℝ × Scan × ℝ × ℝ × VecFld × Source) =>
      @Reads ⟨p.1⟩ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  simp_rw [reads_iff]
  show_local

@[local_rule] theorem local_imageOK : Local YY
    (fun p : Hy (ℝ × Scan × ℝ × ℝ × ℝ × Image) =>
      @ImageOK ⟨p.1⟩ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  simp_rw [imageOK_iff, image_spool_iff]
  show_local

@[local_rule] theorem local_trueColor : Local YY
    (fun p : Hy (ℝ × (Multiset Arg → Proc) × Image) =>
      @TrueColor ⟨p.1⟩ p.2.1 p.2.2) := by
  show_local

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
