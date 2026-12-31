module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Jaw.Shadow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Dispute

/-!
# Fusion

Given two intermediate tables ("responses") with zero at
opposite pivots, and the ordinary table. Their sum should equal
the ordinary table. It's already true on the margins; distribute
the defect to the two tables by a slope cut on the last argument.
This completes the induction step for the auxiliary tables,
including their display despite split ambiguity.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

/-- A pair of cubes. Our σ labels what the paper would call the
auxiliary table with superscript −σ. -/
abbrev Duo := Bool → Cube

def both (f : Duo) := f true + f false

lemma pair_sum (f : Duo) (σ) : f σ + f (!σ) = both f := by
  cases σ; exact add_comm ..; rfl

namespace Jaw

variable (J : Jaw) (s : Finset ℕ)

/-- Certificate for the pair of auxiliary tables. -/
structure Cert (g : Duo) (C : ℝ) (d : ℕ) : Prop where
  solid (σ ε) : Solid s (g σ ε)
  display (σ ε) : J.Show s d (g σ ε)
  quality {c : Pixel} {a e x z} : Row c.v s a e x z → J.Slots s x →
    ∀ σ, J.Quality s σ (g σ) C a c x z

/-- Input data: responses f σ (zero anchor); certificates for their margins m. -/
structure Launch (f : Duo) (m : ℕ → Duo) (C : ℝ) (d : ℕ) : Prop where
  fine : J.Fine s
  edge (σ) : Edge s (f σ) (fun i => m i σ)
  anchor (σ) : f σ (J.pivot s σ) = 0
  child : ∀ i ∈ s, J.Cert (s.erase i) (m i) C d

variable {J s} {f : Duo} {m : ℕ → Duo} {C : ℝ} {d : ℕ}

lemma Cert.mono (h : J.Cert s f C d) {B k} (l : C ≤ B) (u : d ≤ k) :
    J.Cert s f B k := ⟨h.solid, fun _ _ => (h.display ..).mono u, fun row bins σ =>
      (h.quality row bins σ).mono l⟩

namespace Launch

variable (h : J.Launch s f m C d)
include h

lemma both_edge : Edge s (both f) (fun i => both (m i)) :=
  (h.edge true).add (h.edge false)

lemma solid (σ ε) : Solid s (f σ ε) :=
  (h.edge σ).solid (p := J.pivot s σ) (by rw [h.anchor]; exact .zero)
    (fun i hi => (h.child i hi).solid σ) ε

lemma display (σ ε) : J.Show s (d+1+s.card) (f σ ε) :=
  (h.edge σ).display (p := J.pivot s σ) (by rw [h.anchor]; exact Display.zero)
    (fun i hi => (h.child i hi).display σ) ε

variable {c : Pixel} {a e x z : _} (row : Row c.v s a e x z) (bins : J.Slots s x)
include row bins

lemma quality (σ) : ∀ i ∈ s, J.Quality (s.erase i) σ (m i σ) C a c x (x i*z) :=
  fun i hi => (h.child i hi).quality (row.erase hi) (bins.erase i) σ

lemma active {σ} (go : Shift c J.aisle σ (J.focus s) (-J.μ) z) :
    Sharp s (f σ) ((C+2)*J.θ) J.b a c x z :=
  active_sharp h.fine row bins (h.edge σ) (h.quality row bins σ)
    go (by rw [h.anchor]; rfl)

end Launch

def defect (f : Duo) (o : Cube) := o - both f

def fusion (f : Duo) (o : Cube) (i : Chart) (t : ℝ) : Duo :=
  fun σ ε => f σ ε + last i t (!σ) (defect f o ε)

structure Dock (J : Jaw) (s : Finset ℕ) (f : Duo) (m : ℕ → Duo) (C : ℝ) (d : ℕ)
    (o : Cube) (t : ℝ) : Prop extends Launch J s f m C d where
  near : |t-J.focus s| ≤ J.μ
  far : J.μ/2 ≤ |t|
  edge_o : Edge s o (fun i => both (m i))
  solid_o (ε) : Solid s (o ε)
  display_o (ε) : J.Show s d (o ε)
  sharp_o {c : Pixel} {a e x z} : Row c.v s a e x z →
    Sharp s o ((C+2)*J.θ) J.b a c x z
  off {a : ℕ → ℝ} : ∑ i ∈ s, a i = 1 → Off s ((C+2)*J.θ) J.b a

namespace Dock

variable {o : Cube} {t : ℝ} (h : J.Dock s f m C d o t)
include h

lemma defect_solid (ε) : Solid s (defect f o ε) :=
  (h.solid_o ε).sub ((h.solid true ε).add (h.solid false ε))

lemma edge_fusion (σ) : Edge s (fusion f o J.aisle t σ) (fun i => m i σ) := by
  have e : Edge s (defect f o) 0 :=
    (h.edge_o.sub h.both_edge).change (by simp)
  constructor
  · intro ε η eq
    rw [fusion,fusion,(h.edge σ).congr eq,e.congr eq]
  · intro i hi ε
    rw [fusion,fusion,add_add_add_comm,(h.edge σ).total hi,add_eq_left]
    funext D k w x z
    exact e.total_val hi ..

lemma both_fusion : both (fusion f o J.aisle t) = o := by
  funext ε
  rw [both,Pi.add_apply,fusion,fusion,add_add_add_comm]
  rw [show (!false) = !(!true) from rfl, (h.defect_solid ε).lasts]
  rw [defect,both,Pi.sub_apply,Pi.add_apply,add_sub_cancel]

lemma held (ε) : Held J s t (defect f o ε) := by
  intro c a x z row bins border
  have ha (σ) := h.active row bins
    (Shift.loose (border.side σ) h.near row.right row.tail row.cap)
  exact sub_eq_zero.mpr ((h.sharp_o row).agree h.edge_o
    ((ha true).add (ha false)) h.both_edge (h.off (by simpa using row.total)) ε)

lemma display_fusion (σ ε) :
    J.Show s (d+1+s.card+1+1+1+1) (fusion f o J.aisle t σ ε) := by
  have u : J.Show s (d+1+s.card+1+1) (defect f o ε) :=
    ((h.display_o ε).mono (by omega)).sub ((h.display true ε).add (h.display false ε))
  exact ((h.display σ ε).mono (by omega)).add
    (Held.show_last (h.held ε) (h.defect_solid ε) h.far u _)

section

variable {c : Pixel} {a e x z : _} (row : Row c.v s a e x z) (bins : J.Slots s x)
include row

lemma trigger (σ) :
    Shift c J.aisle σ (J.focus s) (-J.μ) (fin c.D J.aisle t σ z) :=
  Shift.loose (fin_bound c.D _ _ _ _) h.near (row.right.fin ..) row.tail row.cap

lemma dark {σ} (high : Shift c J.aisle σ (J.focus s) (2*J.μ) z) :
    c.eval (fusion f o J.aisle t σ (J.pivot s σ)) x z = 0 := by
  have zero : fin c.D J.aisle t (!σ) z = 0 :=
    Shift.vanish (c := c) (a := 2*J.μ) (Bound.fin high _ _)
      (h.trigger row _) (by linarith [J.μ_pos])
  rw [fusion,h.anchor,zero_add]
  unfold Pixel.eval last
  rw [zero]
  exact (h.defect_solid _).endZero c x

include bins in
lemma sharp (σ) :
    Sharp s (fusion f o J.aisle t σ) ((C+2)*J.θ) J.b a c x z := by
  let y b := fin c.D J.aisle t b z
  have R (b) : Row c.v s a e x (y b) := row.last (row.right.fin ..)
  have at_side (b) := h.active (R b) bins (h.trigger row b)
  intro i hi r d ε n
  change c.eval (f σ ε) x z +
    (c.eval (o ε) x (y (!σ)) - c.eval (both f ε) x (y (!σ))) = 0
  rw [h.sharp_o (R _) hi d ε n, ← pair_sum f σ]
  change _ + (_ - (c.eval (f σ ε) x (y (!σ)) + c.eval (f (!σ) ε) x (y (!σ)))) = 0
  rw [at_side (!σ) hi d ε n,add_zero,zero_sub,← sub_eq_add_neg,
      ← (h.solid σ ε).endSub, show z-y (!σ) = y σ from
        sub_eq_of_eq_add (fins' ..).symm]
  exact at_side σ hi d ε n

end

theorem certificate {N} (n : s.card ≤ N) (hC : 0 ≤ C) :
    J.Cert s (fusion f o J.aisle t) (boost N C) (d+N+5) where
  solid σ ε := (h.solid σ ε).add ((h.defect_solid ε).endLast _ _ _)
  display σ ε := (h.display_fusion σ ε).mono (by omega)
  quality row bins σ := establish h.fine row bins n hC (h.edge_fusion σ)
    (h.quality row bins σ) (h.sharp row bins σ) (h.dark row)

end Dock

end Jaw

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
