module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Airway
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Airmail

/-!
# Air edge geometry at shallow width
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]
  (g : Gazette K E p)
  {I : Type} [Fintype I]
  {J : Finset ℕ} {z x y : ℕ}

variable {a : Seam K} {l c C : ℝ}

theorem Air.sash (h : Air a l c C) (hc : 0 < c) : a.Sash l (l+1/25) (c/4) :=
  ⟨h.nn,by linarith,by linarith,by linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)],h.bound,
    fun z hz => Ioo_subset_Icc_self (h.ray z hz)⟩

theorem Air.postcard (h : Air a l c C) (hc : 0 < c) : Postcard a := by
  refine ⟨l,c/4,h.nn,by linarith,by linarith,by linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)],h.bound,?_⟩
  intro z hz
  obtain ⟨i,j⟩ := h.ray z hz
  exact ⟨by linarith, by linarith⟩

variable {g} {P : Packets K} {b : ℕ → ℝ}

theorem icicle_bump (h : y ≠ x) (r : ℝ) : icicle ((P.bed b).bump x r) y = -(b y) := by
  simp [icicle,headroom,polarity,Bed.bump_rug,h]

omit [Fintype I] in
theorem Air.injects [ForestTheorem]
    (h : Air a l c C) (ne : x ≠ y) (hp : (rat p).toPlace ∈ g.S)
    (pos : ∀ i, 0 < b i) (hy : b y = 1)
    {B : g.Room I x} {r} (rep : B.Y.Repair p ((P.bed b).bump x r))
    (e : ℝ) :
    ∀ᶠ d in atTop, g.Injects B {seam x y a} (g.line x d e) := by
  have hearth := Climate.hearth rep.flat
    (Climate.canopy_bump rep pos (show x ∈ ({x} : Finset ℕ) by simp))
  obtain ⟨_,bid⟩ := h.bid P ((P.bed b).bump x r)
    (fun _ _ _ j => j) (fun _ => rfl) x y (by rw [icicle_bump ne.symm,hy])
  rw [show ({seam x y a} : Set (Paint K)) = insert (seam x y a) ∅ by ext; simp]
  exact slipway_deep (erased_nonempty hp) x e
    (t := (P.bed b).bump x r) (fun _ => rfl)
    (P := fun q => g.Injects B _ q) (hearth.ice ne h.nn bid)


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
