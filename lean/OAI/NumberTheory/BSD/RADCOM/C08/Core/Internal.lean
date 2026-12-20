module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.ST.RotationFacts

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology MeasureTheory

variable {W : Coh} {G : QGroup}

/-- Sequence of visible cuts throughout. -/
def Coh.VisibleSeq (W : Coh) (A : W.C.Ob) (x : ℝ → W.G.Cut) : Prop :=
  ∀ n, W.Visible A (x n)

namespace Rotor

variable (R : Rotor W G)

/-- Ultralimit of lengths. -/
def ulen {C : Sheet} [C.Length] (u : Ultrafilter ℝ) (x : ℝ → C.Cut) : ℝ :=
  limUnder u.toFilter (fun n => len (x n))

/-- Ultralimit of gaps. -/
def ugap {C : Sheet} [C.Length] (u : Ultrafilter ℝ) (x y : ℝ → C.Cut) : ℝ :=
  ulen u x - ulen u (x ⊓ y)

/-- Scaled discrepancy. -/
def disc (g : R.rotation.Germ) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ :=
  b * ugap g.U x y - R.leak g b A x y

/-- Surplus from degree supermodularity. -/
def surplus (W : Coh) (A : W.C.Ob) (X Y : W.G.Cut) : ℝ :=
  W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) - W.deg A X - W.deg A Y

/-- Like `Interp` but all cuts may vary, expressing that projection sends
one intersection into the other. -/
def Relay (g : R.rotation.Germ) (L b : ℝ) (A : W.C.Ob) (x y x' y' : ℝ → W.G.Cut) : Prop :=
  Tendsto (fun i =>
    let p := i.2.1
    (R.eval p i.2.2).gap
      ((R.down p L b A).map (R.spec p L A (x i.1) ⊓ R.spec p L A (y i.1)))
      (R.spec p b A (x' i.1) ⊓ R.spec p b A (y' i.1))
      / pWeight p)
    g.u.toFilter (𝓝 0)

/-- Cylinder sum for sequences. -/
def cylSeq (W : Coh) (A B : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ → W.G.Cut :=
  fun n => W.cyl A B (x n) (y n)

/-- Local lattice Atlas at a germ. `pin` specializes visible sequences;
gap gives their leak. -/
class Atlas where
  Lat (g : R.rotation.Germ) (b : ℝ) (A : W.C.Ob) : Type 1
  [rank (g b A) : RankLat (Lat g b A)]
  pin (g b A) (x : ℝ → W.G.Cut) : Lat g b A
  shorter {g L A} (b : ℝ) : Lat g L A → Lat g b A
  pin_mono (g) {b A x y} : 0 < b → W.VisibleSeq A x → W.VisibleSeq A y →
    x ≤ y → pin g b A x ≤ pin g b A y
  pin_full (g) {b A} : 0 < b → W.Bundle A →
    pin g b A (fun _ => (W.η.ob A).full) = ⊤
  len_pin (g) {b A x} : 0 < b → W.VisibleSeq A x →
    len (pin g b A x) = b * ulen g.U x
  gap_pin (g) {b A x y} : 0 < b → W.VisibleSeq A x → W.VisibleSeq A y →
    gap (pin g b A x) (pin g b A y) = R.leak g b A x y
  shorter_pin (g) {b L A x} : 0 < b → b ≤ L → W.VisibleSeq A x →
    shorter b (pin g L A x) = pin g b A x
  gap_shorter {g b L A} : 0 < b → b ≤ L → W.Bundle A → ∀ U V : Lat g L A,
    gap (shorter b U) (shorter b V) ≤ gap U V
  shorter_sup {g b L A} : 0 < b → b ≤ L → W.Bundle A → ∀ U V : Lat g L A,
    shorter b (U ⊔ V) = shorter b U ⊔ shorter b V
  relay_iff (g) {b L A x y x' y'} : 0 < b → b ≤ L →
    W.VisibleSeq A x → W.VisibleSeq A y → W.VisibleSeq A x' → W.VisibleSeq A y' →
    (R.Relay g L b A x y x' y' ↔
      shorter b (pin g L A x ⊓ pin g L A y) ≤ pin g b A x' ⊓ pin g b A y')

attribute [instance_reducible] Atlas.rank
attribute [instance] Atlas.rank

/-- Cylinder and map rules independently of Atlas. -/
class Passage : Prop where
  leak_cyl_left (g) {b A B s x y} : 0 < b →
    W.VisibleSeq A s → W.VisibleSeq B x → W.VisibleSeq B y →
    R.leak g b (A * B) (cylSeq W A B s x) (cylSeq W A B s y)
      = (W.r A - ulen g.U s) * R.leak g b B x y
  leak_cyl_right (g) {b A B x y s} : 0 < b →
    W.VisibleSeq A x → W.VisibleSeq A y → W.VisibleSeq B s →
    R.leak g b (A * B) (cylSeq W A B x s) (cylSeq W A B y s)
      = R.leak g b A x y * (W.r B - ulen g.U s)
  relay_cyl_right {g b L A B x y x' y' s} : 0 < b → b ≤ L →
    W.VisibleSeq A x → W.VisibleSeq A y → W.VisibleSeq A x' → W.VisibleSeq A y' →
    W.VisibleSeq B s → R.Relay g L b A x y x' y' →
    R.Relay g L b (A * B) (cylSeq W A B x s) (cylSeq W A B y s)
      (cylSeq W A B x' s) (cylSeq W A B y' s)
  leak_map (g) {b A B f x y} : 0 < b → W.Neutral A → W.Neutral B →
    W.Integral A B f → f.Mono → W.VisibleSeq A x → W.VisibleSeq A y →
    R.leak g b B (fun n => f.map (x n)) (fun n => f.map (y n)) = R.leak g b A x y
  relay_map {g b L A B f x y x' y'} : 0 < b → b ≤ L → W.Neutral A → W.Neutral B →
    W.Integral A B f → f.Mono →
    W.VisibleSeq A x → W.VisibleSeq A y → W.VisibleSeq A x' → W.VisibleSeq A y' →
    R.Relay g L b A x y x' y' →
    R.Relay g L b B (fun n => f.map (x n)) (fun n => f.map (y n))
      (fun n => f.map (x' n)) (fun n => f.map (y' n))

/-- Discrepancy bounds from costs. -/
class Audit : Prop where
  disc_const (g) {b A X Y} : 0 < b → W.Visible A X → W.Visible A Y →
    R.disc g b A (fun _ => X) (fun _ => Y) = 0
  disc_cheap (g : R.rotation.Germ) {b A x y} : 0 < b → W.Neutral A →
    W.VisibleSeq A x → W.VisibleSeq A y →
    W.Cheap A g.U x → W.Cheap A g.U y →
    R.disc g b A x y = 0
  /-- A lower bound on total discrepancy at every germ yields a lower
  bound for total surplus on regular sequences. -/
  lower {b} {u : Ultrafilter ℝ} (N : ℕ) {A : W.C.Ob} (x y : ℕ → ℝ → W.G.Cut) :
    0 < b → u.toFilter ≤ atTop →
    (∀ i < N, ∀ n, W.Reg A (x i n)) → (∀ i < N, ∀ n, W.Reg A (y i n)) →
    ∀ f : Z G → ℝ, Integrable f (kappa G) →
      (∀ g : R.rotation.Germ, g.U = u →
        f g.z ≤ ∑ i ∈ Finset.range N, R.disc g b A (x i) (y i)) →
      ∀ s < ∫ z, f z ∂kappa G,
        ∀ᶠ n in u.toFilter, s < ∑ i ∈ Finset.range N, surplus W A (x i n) (y i n)

/-- General profile fusion. Both thresholds only required on
`0 < D`. -/
class Fuse : Prop where
  fusion (g) {T : Kernel W G} (P Q D : Profile G) {L b : ℝ} :
    T.Input R → 0 < b → b ≤ L →
    (∀ z, 0 < D z → D z + b / z.R ≤ min (P z + Q z) (L / z.R)) →
    T.Fusion R g P Q D L b

end Rotor

namespace C08.CoreTasks

/-!
Each task assumes the prior rule sets it can use. `coreTheory`
does the wiring.
-/

def Atlas : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law],
    Nonempty R.Atlas

def Passage : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law],
    R.Passage

def Audit : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law] [R.Atlas],
    R.Audit

def Action : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [R.Atlas] [R.Passage] [R.Audit],
    R.ActionRules

def Fuse : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [R.Atlas] [R.Audit],
    R.Fuse

def Kernels : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [R.Atlas] [R.Passage] [R.Audit] [R.ActionRules] [R.Fuse],
    R.KernelRules

def Gain : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [R.Atlas] [R.Passage] [R.Audit] [R.ActionRules] [R.Fuse] [R.KernelRules],
    R.GainRules

def Focus : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [R.Atlas] [R.Passage] [R.Audit] [R.ActionRules] [R.Fuse] [R.KernelRules] [R.GainRules],
    R.FocusRules

theorem coreTheory (atlas : Atlas) (passage : Passage) (audit : Audit)
    (action : Action) (fuse : Fuse) (kernel : Kernels) (gain : Gain) (focus : Focus) :
    CoreTheory := by
  suffices ∀ {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law],
      R.ActionRules ∧ R.KernelRules ∧ R.GainRules ∧ R.FocusRules from
    ⟨fun R _ => (this R).1, fun R _ => (this R).2.1,
     fun R _ => (this R).2.2.1, fun R _ => (this R).2.2.2⟩
  intro W _ G R _
  obtain ⟨_⟩ := atlas W G R
  have := passage W G R
  have := audit W G R
  have a := action W G R
  have := fuse W G R
  have k := kernel W G R
  have d := gain W G R
  exact ⟨a, k, d, focus W G R⟩

end C08.CoreTasks
end OAI.NumberTheory.BSD.RADCOM
