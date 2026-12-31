module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Drive
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CGSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Support

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression
open Filter Mask NC Cal
open scoped FastCore

variable {D : Dim} {ι : Type}

abbrev Machine (D : Dim) (k : Knobs) :=
  Mealy k.segments (Cmd D.d)

/-- The factors are indexed right-to-left in chronological time
(index zero happens last; product in index order). -/
abbrev Factors (n : ι → ℕ) := (x : ι × State) × Fin (n x.1)

structure Batch (D : Dim) (ι : Type) where
  n : ι → ℕ
  cmp : ι → ℕ
  amp : ι → ℕ
  drive : Drive D (Factors n)

namespace Batch

variable (b : Batch D ι)

abbrev len : ι × State → ℕ :=
  b.n ∘ Prod.fst

def N (s : Factors b.n) : ℝ :=
  b.n s.1.1

def count (j : ι → ℕ) (s : Factors b.n) : ℝ :=
  if s.2.val = j s.1.1 then b.N s else 0

/-- Respond to erasing memory, leaving pointer intact. -/
def reset (s : Factors b.n) (mem : ℕ) : Factors b.n :=
  ⟨(s.1.1, s.1.2.1, mem), s.2⟩

abbrev ctx (C : Ctx (ι × State)) : Ctx (Factors b.n) :=
  C.widen (Fin ∘ b.len) (fun _ q => q.val)

abbrev model {l : Filter (ι × State)} (M : Model D l) :=
  M.reindex (tendsto_widen_fst (J := Fin ∘ b.len))

variable {k : Knobs} (C : Ctx ι) (B : ι → Machine D k)

def width (s : Factors b.n) := (B s.1.1).width

/-- The tiny parameter governing erasure interpolation. -/
def delta (k : Knobs) (n : ℕ) :=
  scaleL n ^ (-(k.lo 14500 / k.K))

def δ (k : Knobs) (s : Factors b.n) :=
  delta k (C.n s.1.1)

def Erasures (M : Model D C.l) : Prop :=
  let l := (b.ctx (callCtx C B)).l
  let M' := b.model (M.calls B)
  ∃ U : Factors b.n → Finset (Fin k.segments),
    (∀ᶠ s in l, (U s).card ≤ 6 * k.K) ∧
    ∀ (a : ℚ) (z : D.Z) (x : D.NB), x ∈ D.nbDom →
      Mask.Erasures l (fun _ => x) (b.width B)
        (fun s mem => b.drive.freeze M' a z (b.reset s mem)) U (b.δ C k) (M'.w 1)

structure Good (M : Model D C.l) : Prop where
  length : ∀ᶠ i in C.l, b.n i ≤ (1 : ℝ) + scaleL (C.n i) ^ (k.lo 31400)
  designated : ∀ᶠ i in C.l, b.cmp i < b.n i ∧ b.amp i < b.n i
  runs : Runs (.rate (k.lo 26800)) (callCtx C B) b.len
  drive : b.drive.Good (b.model (M.calls B)) b.N (b.count b.cmp) (b.count b.amp)
  locality : b.Erasures C B M
  prediction : GPred (b.ctx (callCtx C B)) (k.lo 26800) (k.hi 26800) b.drive.germ

def flow {l : Filter (ι × State)} (M : Model D l) : LGEnd l D.phaseDom :=
  LMap.vprod b.len (b.drive.flow (b.model M))

structure Compressed (M : Model D C.l) (H : NHam D (calls C.l B)) : Prop where
  tick : (M.calls B).Tick 1 H
  mark : (M.calls B).Mark 1 H
  deg : H.totalDegree ≤ k.ord 12500
  sparse : CG.Local B (k.ord 28300 * k.K) H
  pred (v) : GPred (callCtx C B) (k.lo 26000) (k.hi 26000) (H.coeff v)
  near : LMap.Near (fun z => scaleL (C.n z.1) ^ (-k.tick))
    (b.flow (M.calls B)) ((M.calls B).exp H).val

end Batch

def Spec : Prop :=
  ∀ (D : Dim) (ι : Type), ∀ᶠ k in hierarchy, ∀ (C : Ctx ι) (M : Model D C.l)
    (B : ι → Machine D k) (b : Batch D ι),
    M.Accurate C k → b.Good C B M → ∃ H, b.Compressed C B M H

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression
