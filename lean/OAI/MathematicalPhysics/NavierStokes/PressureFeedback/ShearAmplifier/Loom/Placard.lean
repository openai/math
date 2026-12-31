module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.ApertureScript
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Theory
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Placing on disjoint windows

A station-indexed family (ordinary finite) times a script index
(hyperfinite). Piecewise placements use sums over both, preserving
joint near-internality and with no payment for index sizes due to
sparsity. And we use a short smooth taper `shade` repeatedly.
See also `Taper` below for extending from a lot.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol
open PressureLaw

variable [Scale]

/-! ## Shading -/

/-- Smooth threshold through [a,a+.0005]. -/
def shade (a : 𝓡) := cramp a 0.0005

abbrev level : Set 𝓡 := Icc 0 1

lemma shade_range (a x) : shade a x ∈ level :=
  ⟨cstep_nonneg _, cstep_le_one _⟩

section
variable {a x y : 𝓡}

lemma level_zero : (0 : 𝓡) ∈ level := ⟨le_rfl, zero_le_one⟩

lemma level_mul (hx : x ∈ level) (hy : y ∈ level) : x * y ∈ level :=
  ⟨mul_nonneg hx.1 hy.1, ProductBound.le_one hx.2 hy.1 hy.2⟩

lemma shade_le (hx : x ≤ a) : shade a x = 0 := cramp.left (by positivity) hx
lemma shade_ge (hx : a + 0.0005 ≤ x) : shade a x = 1 := cramp.right (by positivity) hx
lemma shade_lt (hx : shade a x ≠ 0) : a < x :=
  lt_of_not_ge fun h => hx (shade_le h)

lemma lose (h : ‖y - x‖ < 1) : x - 0.001 < y := by
  refine sub_lt_comm.mp (col_lt (by positivity) ?_)
  rw [norm_sub_rev]
  exact h.trans_le (by norm_num)

lemma persists (hx : 0.001 ≤ x) (h : ‖y - x‖ < 1) : y ≠ 0 :=
  ((sub_nonneg.mpr hx).trans_lt (lose h)).ne'

lemma shade_through (hx : a + 0.002 ≤ x) (h : ‖y - x‖ < 1) : shade a y = 1 :=
  shade_ge (le_trans (by
    rw [le_sub_iff_add_le, add_assoc]; exact le_trans (by gcongr; norm_num) hx) (lose h).le)

end

lemma shade_tab (a) : Tab (Box.jet univ {v | ‖v‖ ≤ 1}) (shade a) 1 :=
  .of_jet (cramp.reg _ _) zero_le_one fun _ _ => cramp.jetNorm (by norm_num)

variable {X ι : Type} [Index ι]

section
variable {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {U P : Set X} {A : ℝ}

lemma tab_shade {f : X → 𝓡} (hf : Tab (Box.jet U P) f 1) (a) :
    Tab (Box.jet U P) (fun x => shade a (f x)) 1 :=
  (shade_tab a).jet_comp_ball hf

lemma bill_shade {f : ι → X → 𝓡} (hf : Bill (Box.jet U P) f 1) (a) :
    Bill (Box.jet U P) (fun i x => shade a (f i x)) 1 :=
  (Bill.const (shade_tab a)).jet_comp_ball hf

lemma bill_mask {b : Box X} {f g : ι → X → 𝓡} (hf : Bill b f 1) (hg : Bill b g A) :
    Bill b (fun i x => f i x * g i x) A :=
  (hf.mul hg).mono (one_mul _).le

end

/-!
## Extending from a lot

Lots are workspaces `s.U`. Multiply by a cutoff (smooth collar
threshold, `taper`), supported here and hence muting across the other
lots. The fee bills themselves extend by this trick.
-/

namespace Taper

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [ModelVectorSpace Y Y₀] {A : ℝ}

private lemma spill {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [ModelVectorSpace X X₀] {b : Box X} {V W : Set X} {g : X → 𝓡} {f : ι → X → Y}
    (h : Bill b f A) (m : Tab b g 1) (u : OpenRep b.U) (v : OpenRep V)
    (cover : W ⊆ b.U ∪ V) (z : ∀ x ∈ V, g x = 0) :
    Bill { b with U := W } (fun i x => g x • f i x) A :=
  have j := ((Bill.const m).smul h).mono (one_mul _).le
  (j.union ((Bill.zero.mono h.nonneg).congr v.isOpen (fun _ _ hx => by rw [z _ hx, zero_smul]))
    u v).restrict ⟨cover, .rfl, fun _ => .rfl, .inl ⟨.rfl, le_rfl⟩⟩

variable [FinalInsertion.Collars] {s : FinalInsertion.Station} {x : AsymptoticVector3}

def taper (s : FinalInsertion.Station) (x : AsymptoticVector3) := shade 0.0005 (s.collar x)

lemma keep (h : 0.001 ≤ s.collar x) : taper s x = 1 :=
  shade_ge (le_trans (by norm_num) h)

private abbrev wing (s : FinalInsertion.Station) := s.collar ⁻¹' Iio 0.0005

private lemma fade (h : x ∈ wing s) : taper s x = 0 := shade_le (le_of_lt h)

wvariable FinalInsertion.CollarLaw

private lemma wingOpen (s) : OpenRep (wing s) :=
  (OpenRep.Iio _).preimage (FinalInsertion.CollarLaw.reg _).ni

section
variable [FinalInsertion.StationLaw]

private lemma cover (x s) : x ∈ s.U ∨ x ∈ wing s := by
  by_cases h : s.collar x = 0
  · exact Or.inr (h.trans_lt (by positivity))
  exact Or.inl (FinalInsertion.Station.of_collar h)

lemma off (h : x ∉ s.U) : taper s x = 0 :=
  fade ((cover x s).resolve_left h)

end

abbrev width := KernelSynthesis.steps 0.01 800.2

variable [HarmonicTransfer.FarApart]

lemma collar (s : FinalInsertion.Station) : Tab (Box.jet univ width) s.collar 1 :=
  .of_jet (FinalInsertion.CollarLaw.reg _) zero_le_one fun x _ =>
    (FinalInsertion.CollarLaw.jet _ _).mono_set fun v h =>
      ⟨h.1.trans (by tfast), h.2.trans (by tfast)⟩

lemma tab (s : FinalInsertion.Station) : Tab (Box.jet univ width) (taper s) 1 :=
  tab_shade (collar s) _

variable [FinalInsertion.StationLaw] {P W : Set AsymptoticVector3}

lemma spatial {f : ι → AsymptoticVector3 → Y} (sub : P ⊆ width) (h : Bill (Box.jet s.U P) f A) :
    Bill (Box.jet W P) (fun i x => taper s x • f i x) A :=
  spill h ((tab s).restrict (.jet (subset_univ _) sub))
    (FinalInsertion.StationLaw.openU s) (wingOpen s) (fun _ _ => cover ..) (fun _ => fade)

lemma full {T I : Set 𝓡} {f : ι → FieldOn Y} (sub : P ⊆ width) (op : OpenRep I)
    (h : Bill ((Drum.space T P ∅ 0).box ⟨I, s.U⟩) f A) :
    Bill ((Drum.space T P ∅ 0).box ⟨I, W⟩) (fun i q => taper s q.2 • f i q) A :=
  spill h (Tab.static ((tab s).restrict (.jet (subset_univ _) sub)))
    (op.prod (FinalInsertion.StationLaw.openU s)) (op.prod (wingOpen s))
    (fun _ h => (cover _ s).imp (And.intro h.1) (And.intro h.1))
    (fun _ h => fade h.2)

end Taper

/-! ## Shown fields -/

variable {σ : Type} [Fintype σ]

/-- Sum of the sector terms, finite × hyperfinite. -/
def shown (f : σ → ι → X → 𝓡) (x : X) := ∑ i, total fun j => f i j x

variable {P : σ → ι → X → Prop}

omit [Scale] [Index ι] [Fintype σ] in
/-- Disjoint placement sites. -/
def Sites (P : σ → ι → X → Prop) :=
  ∀ ⦃x i j i' j'⦄, P i j x → P i' j' x → i = i' ∧ j = j'

/-- Supported on those sites. -/
def Local (P : σ → ι → X → Prop) (f : σ → ι → X → 𝓡) :=
  ∀ i j x, f i j x ≠ 0 → P i j x

variable {f : σ → ι → X → 𝓡} {x : X}

lemma shown_zero (h : ∀ i j, f i j x = 0) : shown f x = 0 := by
  simp [shown,h,total_zero]

lemma shown_nonzero (h : shown f x ≠ 0) : ∃ i j, f i j x ≠ 0 := by
  by_contra! k
  exact h (shown_zero k)

lemma Sites.eqn (p : Sites P) (hf : Local P f) {i j} (hx : P i j x) :
    shown f x = f i j x := by
  rw [shown, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact total_single j (fun _ h => by_contra fun hn => h (p (hf _ _ _ hn) hx).2)
  · intro i' _ h
    have z (j') : f i' j' x = 0 := by_contra fun hn => h (p (hf _ _ _ hn) hx).1
    simp only [z,total_zero]

lemma Sites.test (p : Sites P) (hf : Local P f) {q : 𝓡 → Prop}
    (hz : q 0) (hx : ∀ i j, P i j x → q (f i j x)) : q (shown f x) := by
  by_cases h : shown f x = 0
  · rwa [h]
  obtain ⟨i,j,hn⟩ := shown_nonzero h
  have hs := hf _ _ _ hn
  rw [p.eqn hf hs]
  exact hx i j hs

variable {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
variable {U D : Set X} {A : ℝ} [Nonempty σ]

lemma Sites.tab (p : Sites P) (hu : DiscRegion 𝓡 U D)
    (hf : Local P f) (hb : ∀ i, Bill (Box.jet U D) (f i) A) :
    Tab (Box.jet U D) (shown f) A :=
  .sum (hb Classical.ofNonempty).nonneg fun i _ =>
    (hb i).jet_sparse hu fun x _ j j' h h' => (p (hf i j x h) (hf i j' x h')).2

lemma Sites.bill {κ : Type} [Index κ] (p : Sites P) (hu : DiscRegion 𝓡 U D)
    {f : σ → ι → κ → X → 𝓡} (hf : ∀ k, Local P (fun i j => f i j k))
    (hb : ∀ i, Bill (Box.jet U D) (Function.uncurry (f i)) A) :
    Bill (Box.jet U D) (fun k => shown (fun i j => f i j k)) A :=
  ⟨.sum fun i _ =>
    ((hb i).store.pull (Change.id.snd.prod Change.id.fst)).total hu.isOpen,
   fun k => p.tab hu (hf k) (fun i => (hb i).pull (Change.id.prod (Change.const k)))⟩

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
