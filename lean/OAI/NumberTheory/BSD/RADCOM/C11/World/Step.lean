module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.SamplePlanes
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EILimitDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Ultra
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps

/-!
# C₀: a limit of centered and uncentered planes from samples

`Step f β` is the limit data, with validity over `s : ℕ → Sample C β`.
The cone map `f` is intended to be an exact, monoidal, rank-preserving,
KB-linear equivalence.

`Step.Valid` encompasses both

* per-stage and asymptotic facts, especially tight EI nets
  on word columns; and
* limit facts, especially `Plane.Valid` (centered) and
  relaxation links (`Plane.Link`) to stage systems.

Use together with B₀ (`Sample.ValidSeq`, strict chains).
Arithmetic not part of this structure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter
open scoped Topology

namespace C11

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.Linear KB] {β : Beta}

/-- Tight EI net over word columns. -/
structure Plane.Net (u : Ultrafilter ℕ)
    {X : ℕ → C.Ob} (w : ∀ i, Plane β (X i)) (e : ℕ → β.Euler (Fin 2))
    (E : β.Euler (Fin 2)) : Prop where
  tendsto_e : Tendsto e u (𝓝 E)
  stage (i) : (w i).WithEI (e i)
  net {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (q : ℕ → I → UQuat) {A : ∀ i, ((X i).word I).Col} {n : ℕ}
    (h : ∀ i, Nat.card (A i).I = n) :
    Deg.EINet u (fun i => ((w i).phase (q i)).lat (A i)) (fun i => (e i).amp I (A i))
      ((n : ℝ) • E.word I)
  tight {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (q : ℕ → I → UQuat) {A : ∀ i, ((X i).word I).Col} {n : ℕ}
    (h : ∀ i, Nat.card (A i).I = n) :
    Deg.EITight u (fun i => ((w i).phase (q i)).lat (A i))

namespace Sample
variable [C.Ab]

structure Graded (s : Sample C β) : Prop where
  fil : s.fil.Chain
  unc : s.plane.words.Grades s.fil 0 s.unc.words
  cen : s.plane.words.Grades s.fil s.shift s.cen.words
  link_unc (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Chart.GradeLink (s.fil.power I) (s.plane.chart I) 0 (s.unc.chart I)
  link_cen (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Chart.GradeLink (s.fil.power I) (s.plane.chart I) (fun x _ => -s.wordG x) (s.cen.chart I)
  letter_unc (p) : Chart.GradeLink s.fil (s.plane.words.letter p) 0 (s.unc.words.letter p)
  letter_cen (p) :
    Chart.GradeLink s.fil (s.plane.words.letter p) (s.shift p) (s.cen.words.letter p)

structure WorldSeq (u : Ultrafilter ℕ) (s : ℕ → Sample C β)
    (E : β.Euler (Fin 2)) : Prop where
  graded (i) : (s i).Graded
  plane : Plane.Net u (fun i => (s i).plane) (fun i => (s i).e) E
  unc : Plane.Net u (fun i => (s i).unc) (fun i => (s i).e) E
  cen : Plane.Net u (fun i => (s i).cen) (fun i => (s i).centeredE) 0

end Sample
end C11

namespace Sheet.Map.UPLink

variable {ι : Type*} [Small.{1} ι] [UPTheory] {u : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Reg]
  [∀ i, (C i).Length] [∀ i, (C i).ProductLength]
variable {D : Sheet} [D.Tensor] {f : (UP u C).Map D} [f.Sym]

def word (l : f.UPLink) (I : Type) [Fintype I] : f.UPLink :=
  Finset.univ.ten fun _ : I => l

@[simp, wt] theorem src_word (l : f.UPLink) (I : Type) [Fintype I] :
    (l.word I).src = fun i => (l.src i).word I := by
  funext i
  unfold word Ob.word; rw [← Finset.ten_toList, ← Finset.ten_toList]
  induction (Finset.univ (α := I)).toList <;> simp [*]

@[simp, wt] theorem tgt_word (l : f.UPLink) (I : Type) [Fintype I] :
    (l.word I).tgt = l.tgt.word I := by
  unfold word Ob.word; rw [← Finset.ten_toList, ← Finset.ten_toList]
  induction (Finset.univ (α := I)).toList <;> simp [*]

theorem word_unary (l : f.UPLink) : l.word Unit = l := Finset.ten_univ_unique _ ()

end Sheet.Map.UPLink

namespace C11

variable [UPTheory] {u : Ultrafilter ℕ}
variable {C D : Sheet} [C.Tensor] [D.Tensor] [C.Length]

structure Step (f : (UP u (fun _ => C)).Map D) (β : Beta) where
  /-- Base letter link. -/
  l : f.UPLink
  /-- Uncentered limit world. -/
  unc : Plane β l.tgt
  /-- Centered limit world (neutral). -/
  cen : Plane β l.tgt
  /-- Limit Euler, uncentered. -/
  e : β.Euler (Fin 2)

variable {f : (UP u (fun _ => C)).Map D} {β : Beta}
variable [C.Rectangle] [C.Ab] [C.ProductLength] [f.Sym] [f.PP]

/-- Limit linkage. `lower` is a nonnegative convenience lemma.
We use over a base link with source literally the stages' letter family. -/
structure Plane.Link (l : f.UPLink)
    {X : ℕ → C.Ob} (w : ∀ i, Plane β (X i)) (v : Plane β l.tgt) : Prop where
  src : l.src = X
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Chart.UltraLink (l.word I) (fun i => (w i).chart I) (v.chart I)
  phase {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (q : I → UQuat) : Chart.UltraLink (l.word I) (fun i => (w i).phase q) (v.phase q)
  lower {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {m a A} (h : (l.word I).Col m (a : ∀ i, ((X i).word I).Col) A)
    {xs x} (hx : m.Cut xs x)
    (hxs : ∀ᶠ i in u, ((w i).chart I).Reg (a i) (xs i) ∧
      0 ≤ ((w i).chart I).deg (a i) (xs i)) :
    (v.chart I).Reg A x ∧ 0 ≤ (v.chart I).deg A x

namespace Step

variable [C.Complete] [C.Linear KB] [D.Rectangle] [D.Length] [D.Complete] [D.Linear KB]
  [D.Linear ℂ]

/-- C₀. -/
structure Valid (w : Step f β) (s : ℕ → Sample C β) : Prop where
  seq : Sample.WorldSeq u s w.e
  unc : w.unc.WithGood w.e
  cen : w.cen.Valid
  scalars_unc : w.unc.words.Scalars ℂ
  scalars_cen : w.cen.words.Scalars ℂ
  link_unc : Plane.Link w.l (fun i => (s i).unc) w.unc
  link_cen : Plane.Link w.l (fun i => (s i).cen) w.cen

end Step
end C11
end OAI.NumberTheory.BSD.RADCOM
