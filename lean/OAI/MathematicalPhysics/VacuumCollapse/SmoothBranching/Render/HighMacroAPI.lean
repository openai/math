module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Linearized parametrix with restored levels

Internal API of the C-method solver. See V.C2, Ma2, Zb, Xf1. As there,
one choice works for many levels and a range of adjusted operators
(`modOp`, updating only the principal part). Output has one order
extra in the metric, and arbitrarily good launch regularity.

In addition to crude boundedness and smoothness we get an approximate
right inverse near the reference family. The error is small simultaneously
at requested pairs of levels: low and weighted high. This allows
the same solution procedure to restore high regularity when available;
in particular the reference family needn't have such high regularity in vacuum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
open scoped ModuleShortcut

section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Mode} {l : ℕ} {s t r : ℝ}

theorem hLoc_valid : (hLoc (n := n) (E := E) s).Valid := loc_valid _

theorem ctrlH_valid : (ctrlH c l s).Valid :=
  (hLoc_valid.prod launchC_valid).prod ((capG_valid hLoc_valid).prod hLoc_valid)

theorem forceH_valid : (forceH c s).Valid :=
  hLoc_valid.prod (capG_valid hLoc_valid)

theorem hLoc_mono (h : s ≤ t) {f : V n → E} (hf : hLoc t f r) : hLoc s f r :=
  LocBall.wmono hf (Micro.sob_mono h)

theorem ctrlH_mono (h : s ≤ t) {x : Ctrl} (hx : ctrlH c l t x r) : ctrlH c l s x r :=
  ⟨⟨hLoc_mono (by linarith) hx.1.1, hx.1.2⟩,
    ⟨hx.2.1.1, hLoc_mono h hx.2.1.2⟩, hLoc_mono (by linarith) hx.2.2⟩

theorem forceH_mono (h : s ≤ t) {x : Force} (hx : forceH c t x r) : forceH c s x r :=
  ⟨hLoc_mono h hx.1, hx.2.1, hLoc_mono (by linarith) hx.2.2⟩

theorem hLoc_drop (h : s ≤ t) : Drop (hLoc (n := n) (E := E) t) (hLoc s) :=
  .of_ball hLoc_valid hLoc_valid fun _ _ => hLoc_mono h

theorem ctrlH_drop (h : s ≤ t) : Drop (ctrlH c l t) (ctrlH c l s) :=
  .of_ball ctrlH_valid ctrlH_valid fun _ _ => ctrlH_mono h

theorem forceH_drop (h : s ≤ t) : Drop (forceH c t) (forceH c s) :=
  .of_ball forceH_valid forceH_valid fun _ _ => forceH_mono h

end

namespace High

/-- Sobolev gauge for a principal increment. -/
abbrev metricH (s : ℝ) : Gauge Tensor := hLoc (s + 1)

abbrev ctrlMix (c : Mode) (l : ℕ) (δ a s : ℝ) : Gauge Ctrl :=
  mixG δ (ctrlH c l a) (ctrlH c l s)

abbrev metricMix (δ a s : ℝ) : Gauge Tensor :=
  mixG δ (metricH a) (metricH s)

abbrev forceMix (c : Mode) (δ a s : ℝ) : Gauge Force :=
  mixG δ (forceH c a) (forceH c s)

/-- An operator with principal parameter. -/
abbrev Parametrix := Data → Tensor → Force →ₗ[ℝ] Ctrl

def Parametrix.err (Q : Parametrix) (d : Data) (j : Tensor) (f : Force) : Force :=
  f - modOp d j (Q d j f)

/-- Allowed levels and data for a weighted estimate. -/
structure Weighted (c : Mode) (p k : ℕ) (K : Set Data) (d : Hy Data)
    (δ : Hy ℝ) (a s : ℝ) : Prop where
  low : a ∈ Icc (baseLevel : ℝ) (baseLevel + 30 : ℝ)
  high : s ∈ Icc a (k : ℝ)
  near : NearData c p k K d
  pos : Ev (0 < δ)
  tiny : δ ≺ 1
  top : δ • d ≺₀g[dataC c (8 + ⌈s⌉₊)] 1

/-- Laws for `Q`, using a finite list `S` of requested Sobolev levels.
`S` only matters for the error estimates.

Below level 20 we explicitly require membership at level 20, to work
just with classically regular fields. -/
structure ParametrixLaw (c : Mode) (p k : ℕ) (K : Set Data)
    (S : Finset ℝ) (ε : ℝ) (Q : Parametrix) : Prop where
  shift (i : ℤ) (d : Data) (j : Tensor) (f : Force) :
    Q (scroll (i*p) d) (scroll (i*p) j) (scroll (i*p) f) = scroll (i*p) (Q d j f)
  bound_low {d : Hy Data} {j : Hy Tensor}
    (hd : NearData c p k K d) (hj : j ≺₀g[metricH baseLevel] 1)
    (l : ℕ) {s : ℝ} (hs : 1/2 ≤ s)
    {f : Hy Force} (hm : Ev ((forceH c 20).mem f))
    {r : Hy ℝ} (hf : f ≲g[forceH c s] r) :
    Q d j f ≲g[ctrlH c l s] r
  lip {d : Hy Data} {j j' : Hy Tensor} {η : Hy ℝ}
    (hd : NearData c p k K d)
    (hj : j ≺₀g[metricH baseLevel] 1)
    (hj' : j' ≺₀g[metricH baseLevel] 1)
    (hdiff : j - j' ≲g[metricH baseLevel] η)
    (l : ℕ) {s : ℝ} (hs : 20 ≤ s)
    {f : Hy Force} {r : Hy ℝ} (hf : f ≲g[forceH c (s+1)] r) :
    Q d j f - Q d j' f ≲g[ctrlH c l s] (η * r)
  smooth {d : Hy Data} {j : Hy Tensor}
    (hd : NearData c p k K d) (hj : j ≺₀g[metricH baseLevel] 1)
    (l D : ℕ) {s : ℝ} (hs : 20 ≤ s) :
    Ev (∀ f, (forceH c (s+D)).mem f →
      (((dataC c (baseReg c k)).prod (metricH baseLevel)).prod
        (forceH c (s+D))).SmoothNear
        (ctrlH c l s) D (fun a => Q a.1.1 a.1.2 a.2) ((d, j), f))
  contract {d : Hy Data} {δ : Hy ℝ} {a s : ℝ}
    (hw : Weighted c p k K d δ a s)
    (ha : a ∈ S) (hs : s ∈ S)
    {j : Hy Tensor} (hj : j ≺₀g[metricMix δ a s] 1) :
    Ev (∀ ⦃f : Force⦄ ⦃r : ℝ⦄, forceMix c δ a s f r →
      forceMix c δ a s (Q.err d j f) (ε * r))
  contract_low {d : Hy Data} (hd : NearData c p k K d)
    {s : ℝ} (hs : s ∈ S) (h : s ∈ Icc (1/2 : ℝ) (baseLevel + 30 : ℝ)) :
    Ev (∀ ⦃f : Force⦄, (forceH c 20).mem f → ∀ ⦃r : ℝ⦄, forceH c s f r →
      forceH c s (Q.err d 0 f) (ε * r))

class MacroAPI : Prop where
  parametrix {c : Mode} {p k : ℕ} {K : Set Data}
    (hs : Setup c p k K) (S : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q, ParametrixLaw c p k K S ε Q
  mod_bound {c : Mode} {p k : ℕ} {K : Set Data}
    (hs : Setup c p k K) {d : Hy Data} {δ : Hy ℝ} {a s : ℝ}
    (hw : Weighted c p k K d δ a s)
    {j : Hy Tensor} (hj : j ≺₀g[metricMix δ a s] 1)
    {x : Hy Ctrl} {r : Hy ℝ}
    (hx : x ≲g[ctrlMix c (30 + k) δ (a+1) (s+1)] r) :
    modOp d j x ≲g[forceMix c δ a s] r
  mod_lip {c : Mode} {p k : ℕ} {K : Set Data}
    (hs : Setup c p k K) {d : Hy Data} {δ : Hy ℝ} {a s : ℝ}
    (hw : Weighted c p k K d δ a s)
    {j j' : Hy Tensor} {η : Hy ℝ}
    (hj : j ≺₀g[metricMix δ a s] 1)
    (hj' : j' ≺₀g[metricMix δ a s] 1)
    (hdiff : j - j' ≲g[metricMix δ a s] η)
    {x : Hy Ctrl} {r : Hy ℝ}
    (hx : x ≲g[ctrlMix c (30 + k) δ (a+1) (s+1)] r) :
    modOp d j x - modOp d j' x ≲g[forceMix c δ a s] (η * r)

namespace ParametrixLaw

variable {c : Mode} {p k : ℕ} {K : Set Data}
  {S : Finset ℝ} {ε : ℝ} {Q : Parametrix}
  (h : ParametrixLaw c p k K S ε Q)
include h

theorem bound {d : Hy Data} {j : Hy Tensor}
    (hd : NearData c p k K d) (hj : j ≺₀g[metricH baseLevel] 1)
    (l : ℕ) {s : ℝ} (hs : 20 ≤ s)
    {f : Hy Force} {r : Hy ℝ} (hf : f ≲g[forceH c s] r) :
    Q d j f ≲g[ctrlH c l s] r :=
  h.bound_low hd hj l (by linarith)
    (hf.mem.mono (forceH_drop hs).mem) hf

end ParametrixLaw

end High

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
