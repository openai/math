module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Profit
public import OAI.NumberTheory.Langlands.BlochKato.SW.Power
public import OAI.NumberTheory.Langlands.BlochKato.Theater.Defs

/-!
# Projection environment

At calibrated widths in a theater. The marker chart with hall frame;
projection + payload state gives our assay screen. Also ray tills via
the ray eyes. This file states the response seam.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] [NeZero n]
  {r : Roll K} {R : Theater B.C r}

abbrev Wave.engine (W : Wave B) (R : Theater B.C r) (i) := R (W.k i)

structure Env (H : Hall B T) (W : Wave B) (R : Theater B.C r) where
  loom : Cal.Loom (pattern B) W.k (fun i => (W.engine R i).X)
  frame : Frame (ReelIx n T)

namespace Env

open Probability.Langlands

variable (E : Env H W R)

structure Sound : Prop where
  sw : B.SW
  hall : H.Sound
  theater : Theater.Good R B.D 1
  calibrated : Calibrated (pattern B) W.U W.k 1 (W.engine R) W.pick E.loom
  F : (E.frame : Matrix _ _ ℂ) = H.panel.F
  G : ((E.frame⁻¹ : Frame _) : Matrix _ _ ℂ) = H.panel.G

lemma acquire (h : B.SW) (hh : H.Sound) (ht : Theater.Good R B.D 1) :
    ∃ (W : Wave B) (E : Env H W R), E.Sound := by
  obtain ⟨I,U,k,pick,l,hl⟩ := ht.acquire (valid_pattern h)
  have hv (i) : (H.volume i : ℂ) ≠ 0 := by exact_mod_cast (hh.seat i.1.1).pos.ne'
  let F : Frame (ReelIx n T) :=
    ⟨H.panel.F,H.panel.G,
      by simp [Hall.panel, diagonal_mul_diagonal, mul_inv_cancel₀ (hv _)],
      by simp [Hall.panel, diagonal_mul_diagonal, inv_mul_cancel₀ (hv _)]⟩
  exact ⟨⟨I,U,k,pick⟩,⟨l,F⟩,h,hh,ht,hl,rfl,rfl⟩

def point (x : Return n T) := E.frame • Cov.exp (-x)

def center (i : W.I) (x : Return n T) : State (W.engine R i).X (DeckTape B T (W.k i)) :=
  E.loom i H.panel.stack (E.point x)

abbrev Payloads (W : Wave B) (R : Theater B.C r) :=
  ∀ i, State (W.engine R i).X (Voice B (W.k i))

variable (y : Payloads W R)

abbrev screen (i : W.I) :
    Chart (W.engine R i).X (Tape B T (W.k i)) (Return n T) :=
  SW.screen _ E.center y i

def read (i : W.I) {Ω} (e : Eye (W.engine R i).X Ω)
    (z : Ω) (t : Tone (Tape B T (W.k i))) (x : Return n T) :=
  e.J ((E.screen y i).pt x) t z - e.J ((E.screen y i).pt 0) t z

def till (p) : Till W p T where
  rate i := (W.engine R i).X.rate
  read i z t := E.read y i ((W.engine R i).ray p t) z

end Env

def Wave.eye (W : Wave B) (R : Theater B.C r) (i) (a : Patch) :
    Eye (W.engine R i).X (W.X a i) :=
  match a with
  | .rel => (W.engine R i).rel
  | .axis j p => (W.engine R i).axis j p

def Env.readAt (E : Env H W R) (y : Env.Payloads W R) (a) (x) (i) (z : W.X a i) :=
  E.read y i (W.eye R i a) z (H.sound a z) x

structure Heard (E : Env H W R) (y : Env.Payloads W R) (S : Shadow H W) : Prop where
  valid : S.Valid
  rates (a) : a ∈ H.patches → W.U.Rates (W.μ a) (E.readAt y a) (S.R a)
  till (p) : p ∈ H.primes → (E.till y p).Valid S

/-- Response theorem to be proved. -/
def ResponseLaw : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] [NeZero n]
    {r : Roll K} {R : Theater B.C r}
    (E : Env H W R), E.Sound → ∀ y, ∃ S, Heard E y S

end OAI.NumberTheory.Langlands.BlochKato.SW
