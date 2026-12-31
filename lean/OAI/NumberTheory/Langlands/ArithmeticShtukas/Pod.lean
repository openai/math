module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.DiskChart.Disk
public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Wires.Size

/-!
# Pod of through matrices

A notion of polynomial through matrix on a disk chart in a fixed cloud. Polynomials
come in levels; we write `P.At n f` when the family is at level n, `P.Poly f` when it
is at some level. These are the inputs for slot interpolation and the disk-diagram
presentation theory in Paper 5: an additive category represented at each point.

Along with the pod come basic rank readings at a Gauss point (specified by
`D.read`, a simultaneous limit) and control by them.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter Topology
open scoped Ac

/-- Polynomial apparatus at all levels in a cloud. -/
structure Pod (B : Cloud) (D : DiskChart) where
  /-- A family is polynomial at a given level. -/
  At (n : ℕ) {X Y : B.N} (f : D.Pt → B.W.Mat X Y) : Prop
  grow {m n : ℕ} (h : m ≤ n) {X Y : B.N} {f : D.Pt → B.W.Mat X Y} : At m f → At n f
  at_const (n : ℕ) {X Y : B.N} (f : B.W.Mat X Y) : At n (fun _ => f)
  at_seq {n : ℕ} {X Y Z : B.N} {f : D.Pt → B.W.Mat X Y} {g : D.Pt → B.W.Mat Y Z} :
    At n f → At n g → At n (fun z => f z ≫ₐ g z)
  at_add {n : ℕ} {X Y : B.N} {f g : D.Pt → B.W.Mat X Y} :
    At n f → At n g → At n (fun z => f z + g z)
  at_wl {n : ℕ} {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (Z : B.N) :
    At n f → At n (fun z => B.R.active.wl Z (f z))
  at_wr {n : ℕ} {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (Z : B.N) :
    At n f → At n (fun z => B.R.active.wr (f z) Z)
  at_move {n : ℕ} {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (m : B.S.Move) :
    At n f → At n (fun z => B.R.stored.move m (f z))
  at_rot {n : ℕ} {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (g : D.Spin) :
    At n f → At n (fun z => f (D.rot g z))
  tiny {n : ℕ} {X Y : B.N} {f : D.Pt → B.W.Mat X Y} :
    At n f → ∃ r, B.S.Tiny r ∧ ∀ z, B.R.stored.Supports r (f z)
  /-- The action at level n uses only the indicated finite representatives. -/
  reps (n : ℕ) (g : D.Spin) :
    ∃ h ∈ D.patch n, ∀ {X Y : B.N} {f : D.Pt → B.W.Mat X Y},
      At n f → ∀ z, f (D.rot g z) = f (D.rot h z)

namespace Pod

variable {B : Cloud} {D : DiskChart} {X Y Z : B.N} {n : ℕ}

variable (P : Pod B D)

/-- Polynomial at some level. -/
def Poly (f : D.Pt → B.W.Mat X Y) : Prop := ∃ n, P.At n f

variable {P} {f : D.Pt → B.W.Mat X Y}

lemma At.mono (hf : P.At n f) {m : ℕ} (h : n ≤ m) : P.At m f := P.grow h hf

lemma At.poly (hf : P.At n f) : P.Poly f := ⟨_, hf⟩

lemma poly_const (P : Pod B D) (f : B.W.Mat X Y) : P.Poly (fun _ => f) :=
  (P.at_const 0 f).poly

lemma Poly.seq (hf : P.Poly f) {g : D.Pt → B.W.Mat Y Z} (hg : P.Poly g) :
    P.Poly (fun z => f z ≫ₐ g z) := by
  obtain ⟨m, hf⟩ := hf; obtain ⟨n, hg⟩ := hg
  exact (P.at_seq (hf.mono (le_max_left m n)) (hg.mono (le_max_right ..))).poly

lemma Poly.add (hf : P.Poly f) {g} (hg : P.Poly g) :
    P.Poly (fun z => f z + g z) := by
  obtain ⟨m, hf⟩ := hf; obtain ⟨n, hg⟩ := hg
  exact (P.at_add (hf.mono (le_max_left m n)) (hg.mono (le_max_right ..))).poly

lemma Poly.wl (hf : P.Poly f) (Z : B.N) :
    P.Poly (fun z => B.R.active.wl Z (f z)) := hf.imp fun _ => P.at_wl Z

lemma Poly.wr (hf : P.Poly f) (Z : B.N) :
    P.Poly (fun z => B.R.active.wr (f z) Z) := hf.imp fun _ => P.at_wr Z

lemma Poly.move (hf : P.Poly f) (m : B.S.Move) :
    P.Poly (fun z => B.R.stored.move m (f z)) := hf.imp fun _ => P.at_move m

lemma Poly.rot (hf : P.Poly f) (g : D.Spin) :
    P.Poly (fun z => f (D.rot g z)) := hf.imp fun _ => P.at_rot g

lemma Poly.tiny (hf : P.Poly f) : ∃ r, B.S.Tiny r ∧ ∀ z, B.R.stored.Supports r (f z) :=
  hf.elim fun _ h => P.tiny h

variable (P)

/-- Image length reading at valuation c, width d. -/
def gauss (_P : Pod B D) (c d : ℝ) (f : D.Pt → B.W.Mat X Y) : ℝ :=
  D.read c (fun z => B.W.crk d (f z))

/-- Gauss properties of polynomial ranks. -/
structure Law : Prop where
  upper {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (hf : P.Poly f)
      {c : ℝ} (hc : 0 < c) (d : ℝ) (z : D.Pt) (hz : c ≤ D.val z) :
    B.W.crk d (f z) ≤ P.gauss c d f
  lim {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (hf : P.Poly f)
      {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun z => B.W.crk d (f z)) (D.gauss c).f (𝓝 (P.gauss c d f))
  cont {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (hf : P.Poly f)
      {c : ℝ} (hc : 0 < c) (d : ℝ) :
    ContinuousAt (fun r => P.gauss r d f) c
  rot {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (hf : P.Poly f)
      {c : ℝ} (hc : 0 < c) (d : ℝ) (g : D.Spin) :
    P.gauss c d (fun z => f (D.rot g z)) = P.gauss c d f

end Pod
end OAI.NumberTheory.Langlands.ArithmeticShtukas
