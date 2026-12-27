module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Step


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open P3.Paired CategoryTheory Limits SharedCat

variable {P : Config}
section Basic
variable {C : Type*} [Category* C] [Preadditive C] [HasLimitsOfSize.{0,0} C]
variable {X : Sys P C}

/-- A choice of formal faces, the completion of the underlying slice. -/
abbrev Expansion (l : X.Laws) := Slice.Completion l.toLaws

variable {l : X.Laws}

namespace Expansion
variable (F : Expansion l)

/-- Epic evaluations from formal faces. -/
def Epic : Prop := ∀ a : Test P, Epi (F.eval a Finset.Subset.rfl)

abbrev desk (n : ℤ) := F.diagram.obj (Relay.initial n)

/-- Evaluation at a center of [n]. -/
def probe (k : ℕ) (n : ℤ) (i : Center n) : F.desk n ⟶ X.cell k n i :=
  F.eval (P.cell k n i) Finset.Subset.rfl

/-- Cube cochains of formal faces. -/
abbrev complex : CochainComplex C ℤ := (cube ℕ).cochain F.diagram

/-- Project to [n]. -/
def select (n : ℤ) : F.complex.X n ⟶ F.desk n :=
  (cube ℕ).π F.diagram n (Relay.initial n)

end Expansion

/-- A readout from tier k at [n]. -/
structure Stencil (X : Sys P C) (k : ℕ) (n : ℤ) (A : C) where
  entry (i : Center n) : X.cell k n i ⟶ A

namespace Stencil
variable {k : ℕ} {n : ℤ} {A : C} (u : Stencil X k n A)

/-- Readout on formal face, using only the zone part of each center. -/
def localize (F : Expansion l) : F.desk n ⟶ A :=
  ∑ i, F.probe k n i ≫ X.zone k n i ≫ u.entry i

/-- Readout on cube term. -/
def face (F : Expansion l) : F.complex.X n ⟶ A :=
  F.select n ≫ u.localize F

/-- Readout via delayed evaluation. -/
def delayed (s : Script P) {R : ℤ → C} (L : Lines X R) (S : Sums R) :
    (S n).pt ⟶ A :=
  ∑ i, s.spot L S k n i ≫ u.entry i

end Stencil

namespace Script
variable (s : Script P) (F : Expansion l)

def row {R : ℤ → C} (L : Lines X R) (S : Sums R) (n : ℤ) :
    F.desk n ⟶ (S n).pt :=
  ∑ i, F.probe 1 n i ≫ s.read L S n i

def project {R : ℤ → C} (L : Lines X R) (S : Sums R) (n : ℤ) :
    F.complex.X n ⟶ (S n).pt :=
  F.select n ≫ s.row F L S n

end Script
end Basic

namespace Script
variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
variable {X : Sys P C} {l : X.Laws}
variable (s : Script P) (F : Expansion l)

/-- Outcome for a chosen realization: quasi-isomorphism via the
local projection formula, delayed evaluation, and strict identities
transferred through delayed evaluation. -/
structure Prediction (Y : Pair C ℤ) (L : Lines X Y.R) (S : Sums Y.R) : Prop where
  projects : ∃ q : F.complex ⟶ Y.complex' S, (∀ n, q.f n = s.project F L S n) ∧ QuasiIso q
  route (q : F.complex ⟶ Y.complex' S) (hq : ∀ n, q.f n = s.project F L S n)
      {Z : CochainComplex C ℤ} (f : F.complex ⟶ Z) (k : ℕ)
      (u : ∀ n, Stencil X k n (Z.X n)) (hf : ∀ n, f.f n = (u n).face F) :
    ∃ g : Y.complex' S ⟶ Z, (∀ n, g.f n = (u n).delayed s L S) ∧
      ∃ H : Homotopy f (q ≫ g), ∀ (i j : ℤ) (w : (S j).pt ⟶ Z.X j)
        (_ : f.f j = q.f j ≫ w),
        H.hom i j = q.f i ≫ (Y.shiftIterHomotopy S (k+1)).hom i j ≫ w
  back {k : ℕ} {n : ℤ} {A : C} (u : Stencil X k n A) (v : (S n).pt ⟶ A)
      (h : u.face F = s.project F L S n ≫ v) :
    u.delayed s L S = (Y.shiftIter S (k+1)).f n ≫ v

/-- Correctness for a chosen expansion; universal in the choice
of realization and sums. -/
structure Correct : Prop where
  sound : s.Sound X
  prediction {Y : Pair C ℤ} {L : Lines X Y.R} (h : s.Realizes Y L) (S : Sums Y.R) :
    s.Prediction F Y L S

namespace Prediction

variable {s} {F} {Y : Pair C ℤ} {L : Lines X Y.R} {S : Sums Y.R}
variable (h : s.Prediction F Y L S)

def projection : F.complex ⟶ Y.complex' S where
  f n := s.project F L S n
  comm' i j hij := by
    obtain ⟨q,hq,_⟩ := h.projects
    rw [← hq, ← hq]
    exact q.comm' i j hij

@[simp] lemma projection_f (n) : (projection h).f n = s.project F L S n := rfl

instance : QuasiIso h.projection := by
  obtain ⟨q,hq,k⟩ := h.projects
  have : q = h.projection := by ext n; exact hq n
  exact this ▸ k

variable {Z : CochainComplex C ℤ} (f : F.complex ⟶ Z) {k : ℕ}
variable (u : ∀ n, Stencil X k n (Z.X n)) (hf : ∀ n, f.f n = (u n).face F)

def via : Y.complex' S ⟶ Z where
  f n := (u n).delayed s L S
  comm' i j hij := by
    obtain ⟨g,hg,_⟩ := h.route h.projection h.projection_f f k u hf
    rw [← hg, ← hg]
    exact g.comm' i j hij

@[simp] lemma via_f (n) : (h.via f u hf).f n = (u n).delayed s L S := rfl

lemma routed_relative :
    ∃ H : Homotopy f (h.projection ≫ h.via f u hf), ∀ (i j : ℤ) (w : (S j).pt ⟶ Z.X j)
      (_ : f.f j = h.projection.f j ≫ w),
      H.hom i j = h.projection.f i ≫ (Y.shiftIterHomotopy S (k+1)).hom i j ≫ w := by
  obtain ⟨g,hg,H⟩ := h.route h.projection h.projection_f f k u hf
  have : g = h.via f u hf := by ext n; exact hg n
  exact this ▸ H

lemma routed : Nonempty (Homotopy f (h.projection ≫ h.via f u hf)) :=
  (h.routed_relative f u hf).nonempty

end Prediction
end Script
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
