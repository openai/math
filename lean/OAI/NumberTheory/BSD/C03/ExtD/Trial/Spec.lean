module
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Defs
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR
open Filter Topology

variable {I : Input}

/-- Ultralimit trial with a cut-limit operation. -/
structure Limit {ι : Type 1} (u : Ultrafilter ι) (T : ι → Trial I) where
  trial : Trial I
  err : trial.err = 0
  lim {x : I.S.Obj} : (∀ i, (T i).Cut x) → trial.Cut x
  len_lim {x} (U : ∀ i, (T i).Cut x) :
    Tendsto (fun i => len (U i)) u (𝓝 (len (lim U)))
  lim_old {x} (U : (I.m.obj x).Cut) :
    lim (fun i => (T i).A.old U) = trial.A.old U
  lim_inf {x} (U V : ∀ i, (T i).Cut x) :
    lim (fun i => U i ⊓ V i) = lim U ⊓ lim V
  lim_right {x} (y : I.S.Obj) (U : ∀ i, (T i).Cut x) :
    lim (fun i => (T i).A.right y (U i)) = trial.A.right y (lim U)
  lim_comap {x y : I.S.Obj} (f : x ⟶ₚ y) (U : ∀ i, (T i).Cut y) :
    lim (fun i => ((T i).A.model.map f).comap (U i)) = (trial.A.model.map f).comap (lim U)
  d_lim {x} (U : ∀ i, (T i).Cut x) {a : ι → ℝ} {b : ℝ} (ha : Tendsto a u (𝓝 b))
    (h : ∀ᶠ i in (u : Filter ι),
      ((T i).cost.d x).reg (U i) ∧ a i ≤ ((T i).cost.d x).d (U i)) :
    (trial.cost.d x).reg (lim U) ∧ b ≤ (trial.cost.d x).d (lim U)

/-- Embedding of trial cuts giving nondecrease of ranks (in fact equality)
and of degrees, respecting old cuts and some basic operations. -/
structure Growth (T T' : Trial I) where
  cut {x : I.S.Obj} : T.Cut x → T'.Cut x
  len_cut {x} (U : T.Cut x) : len (cut U) = len U
  cut_old {x} (U : (I.m.obj x).Cut) : cut (T.A.old U) = T'.A.old U
  cut_inf {x} (U V : T.Cut x) : cut (U ⊓ V) = cut U ⊓ cut V
  cut_right {x} (y : I.S.Obj) (U : T.Cut x) :
    cut (T.A.right y U) = T'.A.right y (cut U)
  cut_comap {x y : I.S.Obj} (f : x ⟶ₚ y) (U : T.Cut y) :
    cut ((T.A.model.map f).comap U) = (T'.A.model.map f).comap (cut U)
  reg_cut {x} {U : T.Cut x} : (T.cost.d x).reg U → (T'.cost.d x).reg (cut U)
  d_cut {x} {U : T.Cut x} :
    (T.cost.d x).reg U → (T.cost.d x).d U ≤ (T'.cost.d x).d (cut U)

/-- The penalty call values are stable if growing (into a trial with no error)
cannot increase them. -/
def Stable (T : Trial I) {x : I.S.Obj} (p : Penalty (T.Cut x)) : Prop :=
  ∀ {T' : Trial I}, T'.err = 0 → ∀ (g : Growth T T') (s : ℝ),
    ((T'.cost.d x).penalize (p.push g.cut)).call s ≤ ((T.cost.d x).penalize p).call s

/-- Result of conditioning by slope bins of width `ε`, with `t₀` the threshold
where we want an exact calculation for a prefix of the bins. -/
structure Condition (T : Trial I) {x : I.S.Obj} (p : Penalty (T.Cut x)) (ε t₀ : ℝ) where
  ι : Type
  [finite : Fintype ι]
  m : ι → ℝ
  y : ι → ℝ
  pos i : 0 < m i
  mass : ∑ i, m i = (I.m.obj x).vol
  moment : ∑ i, m i * y i = ((T.cost.d x).penalize p).d ⊤
  calls s : ∑ i, m i * max (y i - s) 0 ≤ ((T.cost.d x).penalize p).call s
  abs_le (i) {c} : (T.cost.d x).Bounded c → |y i| ≤ c + p.mass
  trial : ι → Trial I
  err i : (trial i).err = ε
  grade (i : ι) {z : I.S.Obj} : T.Cut (x ⊗ₚ z) → (trial i).Cut z
  grade_mono (i) {z} : Monotone (grade i (z := z))
  len_grade {z} (U : T.Cut (x ⊗ₚ z)) : ∑ i, m i * len (grade i U) = len U
  reg_grade (i) {z U} : (T.cost.d (x ⊗ₚ z)).reg U → ((trial i).cost.d z).reg (grade i U)
  d_grade {z U} : (T.cost.d (x ⊗ₚ z)).reg U →
    ((T.cost.d (x ⊗ₚ z)).penalize (p.push (T.A.right z))).d U ≤
      ∑ i, m i * (((trial i).cost.d z).d (grade i U) + y i * len (grade i U))
  dot (i : ι) {z : I.S.Obj} : T.Cut z → (trial i).Cut z
  grade_left (i) {z} (U : T.Cut z) : grade i (T.A.left x U) = dot i U
  dot_old (i) {z} (U : (I.m.obj z).Cut) : dot i (T.A.old U) = (trial i).A.old U
  dot_right (i) {z} (w : I.S.Obj) (U : T.Cut z) :
    dot i (T.A.right w U) = (trial i).A.right w (dot i U)
  dot_comap (i) {z w : I.S.Obj} (f : z ⟶ₚ w) (U : T.Cut w) :
    dot i ((T.A.model.map f).comap U) ≤ ((trial i).A.model.map f).comap (dot i U)
  before : Finset ι
  prefix_disc {z} (U : T.Cut z) :
    ∑ i ∈ before, m i * (len (dot i U) - len U) =
      T.A.disc (((T.cost.d x).penalize p).weak t₀) U
  covariance {z} (U : T.Cut z) :
    (∀ s, T.A.disc (((T.cost.d x).penalize p).weak s) U ≤ 0) →
      ∑ i, m i * (y i * (len (dot i U) - len U)) ≤ 0

attribute [instance] Condition.finite

class Ops : Prop where
  limit {I : Input} {ι : Type 1} (u : Ultrafilter ι) (T : ι → Trial I)
    (free : ∃ n : ι → ℕ, Tendsto n u atTop)
    (vanish : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (u : Filter ι), (T i).err ≤ ε) :
    Nonempty (Limit u T)
  condition {I : Input} {T : Trial I} {x : I.S.Obj} {p : Penalty (T.Cut x)} {ε : ℝ}
    (he : T.err = 0) (hs : T.Stable p) (hε : 0 < ε) (hle : ε ≤ 1) (t₀ : ℝ) :
    Nonempty (Condition T p ε t₀)

end OAI.NumberTheory.BSD.C03.ExtD.Trial
