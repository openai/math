module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGlideDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpatDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolCalc

/-!
# Single-scale consequences of the smooth and two-lane calculi

* `ZoomPDO` operators give kernels obeying the single-scale calculus
  (`Snap`) at that scale. Often convenient is the `Focus` variant with
  frequency support conditions on the symbol. We include here some
  spatial spectral results obtained by applying this with an extra time
  variable.
* `Fresco` operators sandwiched with focus operators: also get `Snap` if
  the completion symbols match on the wall. Separately the limited
  regularity still gives off-diagonal decay between frequency bands,
  and H¹ estimates.
* `Paired` operators from full to temporal lane: again get sandwich
  `Snap` under matching, with a version of the off-diagonal decay.

In the setting of ADS, e.g. `Fresco` will apply to the order-zero K of
the quadratic action and `Paired` will apply to the order-1/2 map from
waves to the unknowns (Xlocal). This API gives kernel estimates and
principal parts needed for localized oscillatory estimates (Xflat, Xray).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section

variable {I J : Type}

/-- Expand the frequency variable (in a symbol) by a factor p.
`p` is the annular scale; this normalizes frequency. -/
def expand {E : Type} (p : ℝ) (a : ESU → V 4 → E) (x : ESU) (ξ : V 4) : E :=
  a x (p • ξ)

/-- A `ZoomPDO` with symbol supported in the annulus and smooth at all
frequencies. Uses unscaled frequency. Designed for p ≥ 1. -/
structure Focus [HPeriod] [Fintype I] [Fintype J]
    (b : Budget) (A p : Hy ℝ) (X : Hy (COp I J)) (a : Hy (FSym I J)) : Prop where
  zoom : ZoomPDO b A p X a
  supp : ∃ L : ℝ, 1 ≤ L ∧ Ev (∀ x ξ, a x ξ ≠ 0 →
    p ≤ L * rad ξ ∧ rad ξ ≤ L * p)
  per : Ev (∀ ξ, Per (fun x => a x ξ))
  jet (s : Hy Patch) (x ξ : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) :
    AllJetAt b A (fun z : V 4 × V 4 => expand p a (s.pt z.1) z.2) (x,ξ)

end

/-! ## Smooth -/

class Glide.ZoomTheory : Prop where
  swift [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ}
      {X : Hy (COp I J)} (h : ZoomSmooth b A p X) (hp : Ev (1 ≤ p)) (n : ℕ) :
    Swift .cyl b A p n X

  snap [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ} {X : Hy (COp I J)}
      {a : Hy (FSym I J)} (h : ZoomPDO b A p X a) (hp : Ev (1 ≤ p)) (n k : ℕ) :
    Snap .cyl b A p 1 n k X (expand p (cutLow a))

namespace ZoomSmooth
export Glide.ZoomTheory (swift)
end ZoomSmooth

namespace ZoomPDO
export Glide.ZoomTheory (snap)
end ZoomPDO

class Glide.FocusTheory : Prop where
  snap [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ} {X : Hy (COp I J)}
      {a : Hy (FSym I J)} (h : Focus b A p X a) (hp : Ev (1 ≤ p)) (n k : ℕ) :
    Snap .cyl b A p 1 n k X (expand p a)

  adjust [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b b' : Budget} {A B p : Hy ℝ}
      {X : Hy (COp I J)} {a : Hy (FSym I J)}
      (h : Focus b A p X a) (hb : b ≤ b') (hA : A ≲[b'] B) :
    Focus b' B p X a
  mono [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B p : Hy ℝ}
      {X : Hy (COp I J)} {a : Hy (FSym I J)} (h : Focus b A p X a) (hA : A ≲[b] B) :
    Focus b B p X a
  congr [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ}
      {X X' : Hy (COp I J)} {a a' : Hy (FSym I J)}
      (h : Focus b A p X a) (hx : Ev (X = X')) (ha : Ev (a = a')) :
    Focus b A p X' a'
  scale [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p q : Hy ℝ}
      {X : Hy (COp I J)} {a : Hy (FSym I J)}
      (h : Focus b A p X a) (hp : Ev (1 ≤ p)) (hq : Ev (1 ≤ q))
      (hpq : p ≲[.base] q) (hqp : q ≲[.base] p) :
    Focus b A q X a

  zero [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ}
      : Focus (I:=I) (J:=J) b A p 0 0
  add [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ}
      {X X' : Hy (COp I J)} {a a' : Hy (FSym I J)}
      (h : Focus b A p X a) (h' : Focus b A p X' a') :
    Focus b A p (X + X') (a + a')
  sub [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ}
      {X X' : Hy (COp I J)} {a a' : Hy (FSym I J)}
      (h : Focus b A p X a) (h' : Focus b A p X' a') :
    Focus b A p (X - X') (a - a')
  smul [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ} {X : Hy (COp I J)}
      {a : Hy (FSym I J)} (h : Focus b A p X a) (c : Hy ℂ) :
    Focus b (‖c‖ * A) p (c • X) (c • a)
  dag [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A p : Hy ℝ} {X : Hy (COp I J)}
      {a : Hy (FSym I J)} (h : Focus b A p X a) :
    Focus b A p X† (fun x ξ => (a x ξ)ᴴ)
  mul [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget} {A C p : Hy ℝ}
      {X : Hy (COp I J)} {R : Hy (COp K I)} {a : Hy (FSym I J)} {v : Hy (FSym K I)}
      (h : Focus b A p X a) (g : Focus b C p R v) (hp : Ev (1 ≤ p)) :
    Focus b (A * C) p (X ⊚ R) (fun x ξ => a x ξ * v x ξ)
  mul_principal [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget}
      {A C p : Hy ℝ} {m : ℝ} {X : Hy (COp I J)} {R : Hy (COp K I)} {a : Hy (FSym I J)}
      {v : Hy (FSym K I)} (h : Focus b A p X a) (g : Principal b C m R v)
      (hg : Ev (FrameHomog m v)) (hp : Ev (1 ≤ p)) :
    Focus b (A * C * p^m) p (X ⊚ R) (fun x ξ => a x ξ * v x ξ)

  mul_focus [HPeriod] {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : Budget}
      {A C p : Hy ℝ} {m : ℝ} {X : Hy (COp I J)} {R : Hy (COp K I)} {a : Hy (FSym I J)}
      {v : Hy (FSym K I)} (h : Principal b A m X a) (ha : Ev (FrameHomog m a))
      (g : Focus b C p R v) (hp : Ev (1 ≤ p)) :
    Focus b (A * C * p^m) p (X ⊚ R) (fun x ξ => a x ξ * v x ξ)

  focus_lam [HPeriod] {I : Type} [Fintype I] {b : Budget} {p : Hy ℝ} [DecidableEq I] {χ : ℝ → ℝ}
      (hχ : RingCut χ) (hp : Ev (1 ≤ p)) :
    Focus b 1 p
      (MatOp.diag (fun i : CIdx × I => χ (lam i.1 / p)))
      (fun _ ξ => χ (rad ξ / p) • 1)

  focus_lam_mul [HPeriod] {I : Type} [Fintype I] {b : Budget} {p : Hy ℝ}
      [DecidableEq I] {χ g : ℝ → ℝ}
      (hχ : RingCut χ) (hg : ContDiff ℝ ∞ g) (hp : Ev (1 ≤ p)) :
    Focus b 1 p
      (MatOp.diag (fun i : CIdx × I => ((χ (lam i.1 / p) * g (tau i.1.1 / p) : ℝ) : ℂ)))
      (fun _ ξ => (χ (rad ξ / p) * g (-ξ 0 / p)) • 1)

  focus_csp [HPeriod] {b : Budget} {p : Hy ℝ} {f : Sense → ℝ → ℝ → ℂ}
      (hf : ∀ s, ContDiff ℝ ∞ (Function.uncurry (f s)))
      (hs : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ s t r, f s t r ≠ 0 → |t| ≤ L₀ ∧ L₀⁻¹ ≤ r ∧ r ≤ L₀)
      (hp : Ev (1 ≤ p)) :
    Focus b 1 p (csp fun s i n => f s (tau i/p) (n/p))
      (fun _ => waveMat (fun s t r => f s (t/p) (r/p))) ∧
    Focus b 1 p (projectTT ⊚ csp fun s i n => f s (tau i/p) (n/p))
      (fun _ ξ => ttMat (space ξ) * waveMat (fun s t r => f s (t/p) (r/p)) ξ)

namespace Focus
export Glide.FocusTheory (snap adjust mono congr scale zero add sub smul dag mul mul_principal)
end Focus

namespace Principal
export Glide.FocusTheory (mul_focus)
end Principal

export Glide.FocusTheory (focus_lam focus_lam_mul focus_csp)

/-! ## Spatial -/

class Glide.SpatialTheory : Prop where
  snap_ring [HPeriod] {I : Type} [Fintype I] {b : Budget} {p : Hy ℝ} {k : ℕ}
      [DecidableEq I] {χ : ℝ → ℝ}
      (hχ : RingCut χ) (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .space b 1 p 1 n k (ringOp (I:=I) χ p) (fun _ ξ => χ (rad ξ) • 1)

  snap_sp [HPeriod] {b : Budget} {p : Hy ℝ} {k : ℕ} {f : Sense → ℝ → ℂ}
      (hf : ∀ s, ContDiff ℝ ∞ (f s))
      (hs : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ s r, f s r ≠ 0 → L₀⁻¹ ≤ r ∧ r ≤ L₀)
      (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .space b 1 p 1 n k (sp fun s l => f s (l / p))
      (fun _ ξ => senseDiag (fun s => f s (rad ξ))) ∧
    Snap .space b 1 p 1 n k (sprojectTT ⊚ sp fun s l => f s (l / p))
      (fun _ ξ => ttMat ξ * senseDiag (fun s => f s (rad ξ)))

export Glide.SpatialTheory (snap_sp)

/-! ## Off-diagonal estimates and sandwiches -/

/-- Separation by a factor at least 2, one set lower than the other. -/
def lamGap (S T : Set ℝ) : Prop :=
  ∃ r : ℝ, 1 ≤ r ∧
    ((S ⊆ Set.Iic r ∧ T ⊆ Set.Ici (2*r)) ∨
      (T ⊆ Set.Iic r ∧ S ⊆ Set.Ici (2*r)))

section

variable [Period] {I J : Type}

open Classical in
/-- Sharp spectral cutoff. -/
def lamSlice (S : Set ℝ) : COp I I :=
  MatOp.diag fun i => if lam i.1 ∈ S then 1 else 0

open Classical in
theorem lamSlice_ap (S) (x : CField I) (i) :
    lamSlice S x i = if lam i.1 ∈ S then x i else 0 := by
  rw [lamSlice, MatOp.diag_ap]
  split <;> simp

theorem lamSlice_mul_ap {S T : Set ℝ} (X : COp I J) {x : CField I}
    (hx : ∀ i, x i ≠ 0 → lam i.1 ∈ T) :
    (lamSlice S ⊚ X ⊚ lamSlice T) x = lamSlice S (X x) := by
  have e : lamSlice T x = x := by
    classical
    funext i
    rw [lamSlice_ap]; split
    · rfl
    · exact (not_ne_iff.mp (mt (hx i) ‹_›)).symm
  unfold lamSlice at *
  rw [MatOp.diag_mul_ap, MatOp.mul_diag_ap, e]

end

class Glide.FrescoTheory : Prop where
  omb [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {X : Hy (COp I J)}
      {Y : Hy (Bool → COp I J)} (h : Fresco b A X Y) : OMB b 1 1 X A
  omb_one [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ}
      {X : Hy (COp I J)} {Y : Hy (Bool → COp I J)}
      (h : Fresco b A X Y) : OMB b (full 1) (full 1) X A
  omb_neg_one [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ}
      {X : Hy (COp I J)} {Y : Hy (Bool → COp I J)}
      (h : Fresco b A X Y) : OMB b (full (-1)) (full (-1)) X A

  gap [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {X : Hy (COp I J)}
      {Y : Hy (Bool → COp I J)} (h : Fresco b A X Y) {S T : Hy (Set ℝ)} (hs : Ev (lamGap S T)) :
    OMB b (full (-1)) (full 1) (lamSlice S ⊚ X ⊚ lamSlice T) A

  snap [HPeriod] {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] {b : Budget}
      {A B C p : Hy ℝ} {X : Hy (COp I J)} {R : Hy (COp K I)} {P : Hy (COp J L)}
      {Y : Hy (Bool → COp I J)} {d : Hy (Bool → FSym I J)} {u : Hy (FSym J L)} {v : Hy (FSym K I)}
      (h : Fresco b A X Y)
      (hd : ∀ s : Bool, Principal b A 0 (Y s) (d s))
      (hh : ∀ s : Bool, Ev (FrameHomog 0 (d s)))
      (hw : Ev (∀ x, ESU.z x = 0 → ∀ ξ, ξ ≠ 0 → d true x ξ = d false x ξ))
      (hl : Focus b B p P u) (hr : Focus b C p R v)
      (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .cyl b (B * A * C) p 1 n 1 (P ⊚ X ⊚ R)
      (expand p fun x ξ => u x ξ * d (decide (0 ≤ ESU.z x)) x ξ * v x ξ)

  sewn [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {X : Hy (COp I J)}
      {Y : Hy (Bool → COp I J)} (h : Fresco b A X Y) :
    Sewn b A 0 .T .T 2 X Y

namespace Fresco
export Glide.FrescoTheory (omb omb_one omb_neg_one gap snap sewn)
end Fresco

class Glide.PairedTheory : Prop where
  gap [HPeriod] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {m : ℝ} {k : ℕ}
      {X : Hy (COp I J)} {Y : Hy (Bool → COp I J)}
      (h : Paired b A m .F .T k X Y) {S T : Hy (Set ℝ)} (hs : Ev (lamGap S T)) :
    OMB b (full (m-k)) 1 (lamSlice S ⊚ X ⊚ lamSlice T) A

  snap [HPeriod] {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] {b : Budget}
      {A B C p : Hy ℝ} {m : ℝ} {k : ℕ} {X : Hy (COp I J)} {R : Hy (COp K I)} {P : Hy (COp J L)}
      {Y : Hy (Bool → COp I J)} {d : Hy (Bool → FSym I J)} {u : Hy (FSym J L)} {v : Hy (FSym K I)}
      (h : Paired b A m .F .T k X Y) (hk : 1 ≤ k)
      (hd : ∀ s : Bool, Principal b A m (Y s) (d s))
      (hh : ∀ s : Bool, Ev (FrameHomog m (d s)))
      (hw : Ev (∀ x, ESU.z x = 0 → ∀ ξ, ξ ≠ 0 → d true x ξ = d false x ξ))
      (hl : Focus b B p P u) (hr : Focus b C p R v)
      (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .cyl b (B * A * C * p ^ m) p 1 n 1 (P ⊚ X ⊚ R)
      (expand p fun x ξ => u x ξ * d (decide (0 ≤ ESU.z x)) x ξ * v x ξ)

namespace Paired
export Glide.PairedTheory (gap snap)
end Paired

/-! ## Contract -/

class GlideAPI : Prop where
  zoom : Glide.ZoomTheory
  focusTheory : Glide.FocusTheory
  spatial : Glide.SpatialTheory
  fresco : Glide.FrescoTheory
  paired : Glide.PairedTheory

attribute [instance] GlideAPI.zoom GlideAPI.focusTheory GlideAPI.spatial GlideAPI.fresco GlideAPI.paired

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
