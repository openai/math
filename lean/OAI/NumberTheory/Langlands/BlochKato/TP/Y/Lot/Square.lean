module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Triangle.Slack
import Mathlib.Tactic.Linarith

/-!
# Critical slots and triangular interpolation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot

open Pad Mark Triangle

section

variable {P : Type} [AddCommGroup P] [Module ℝ P]
variable {N : Type} [CompleteLattice N]
variable (L : Lot P) (D : Set (Cost P)) (W : Cost P → N)
  (Y : Mark (Cost P) N)

/-- Triangular budgets. -/
def left : Mark (Cost P) N := (nick W L.x L.a).triM (nick W L.y L.b)

/-- Target triangulating the root pin with the y mark (seam or pin). -/
def core : Mark (Cost P) N := (nick W L.x L.p).triM Y

/-- Joint read kernel, widened separately each component. -/
def slot (s t : I) : N := (nick W L.x L.p).far D s ⊔ Y.far D t

variable [Lattice P]

/-- Critical widths complementary to the joint read kernel. -/
structure Square : Prop where
  valid : Valid W Y
  base : L.d ∈ D
  dir : DirectedOn (· ≤ ·) D
  disj (s t) : Disjoint (W (L.box s t)) (L.slot D W Y s t)
  spans (s t) : widen D W ≤ W (L.box s t) ⊔ L.slot D W Y s t

variable {L W D Y}

omit [Lattice P] in
lemma core_far_le {s t : I} {r : ℝ} (h : (s : ℝ) + t < r) :
    (L.core W Y).far D r ≤ L.slot D W Y s t :=
  far_split _ _ _ (lo s) (lo t) h

end

namespace Square


variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths}
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ}
variable {L : Lot P} {D : Set (Cost P)} {Y : Mark (Cost P) (Submodule E.R G)}
variable (hs : L.Square D W Y)
variable (hl : L.Proper A w)
variable (H : Dock A w E W c)

/-- Triangle of critical prefixes. -/
def triangle : Triangle E.R G where
  L s t := W (L.box s t)
  J := L.slot D W Y
  grow hs ht := H.mono (hl.grow hs ht)
  shrink ha hb := sup_le_sup
    ((nick_valid H.mono L.x hl.pa.fst).far_anti D ha)
    (hs.valid.far_anti D hb)
  disj := hs.disj
  critical s t := (show W (L.box 1 1) ≤ widen D W by
    rw [box_one]; exact widen.reach W hs.base).trans (hs.spans s t)
  narrow s t := by
    have ax := (hl.pa.symm.smul (lo s)).symm.smul (sub_nonneg.mpr (hi s))
    have split := H.stair (x := L.x) (d := L.box s t) ax
      (by rw [map_smul, smul_eq_mul, hl.wide_x])
    rw [box_add_x] at split
    rw [← nick_eq W _ _ _ (lo s)] at split
    have le : nick W L.x L.p (L.box 1 t) s ≤ (nick W L.x L.p).far D s :=
      ((nick_valid H.mono L.x hl.pa.fst).mono s (hl.bound 1 t)).trans
        (widen.reach (fun d => nick W L.x L.p d s) hs.base)
    exact split.trans (sup_le_sup le_rfl (le.trans le_sup_left))
  width_zero := H.bot (x := L.x) (by
    rw [hl.wide_x, show ((0 : I) : ℝ) = 0 from rfl, zero_mul])
  height_zero := H.bot (x := L.y) (by
    rw [hl.wide_y, show ((0 : I) : ℝ) = 0 from rfl, zero_mul])

def measure : (hs.triangle hl H).Measure where
  d := size E
  V := A.vol w L.d * c
  mono := H.size_mono
  bot := size_bot E
  law := H.size_add
  box s t := (H.mass _).trans (by rw [hl.vol, mul_assoc])

lemma left_eq :
    (hs.triangle hl H).left 1 = L.left W L.d 1 := by
  ext z
  rw [Triangle.mem_left, Lot.left, triM, Mark.mem_tri, nick_zero, nick_zero]
  change (z ∈ W (L.box 1 1) ∧
    ∀ s t : I, s ≤ 1 → 1 < (s : ℝ) + t →
      z ∈ W (L.box s 1) ⊔ W (L.box 1 t)) ↔ _
  rw [box_one]
  constructor
  · rintro ⟨hz, hf⟩
    refine ⟨hz, hz, fun i j hi hj hij => ?_⟩
    rw [nick_eq _ _ _ _ hi, nick_eq _ _ _ _ hj]
    let s : I := ⟨1-i, by linarith, by linarith⟩
    let t : I := ⟨1-j, by linarith, by linarith⟩
    have h := hf s t (top _) (show 1 < 1-i + (1-j) by linarith)
    rwa [box_x, box_y, show 1 - (s : ℝ) = i from sub_sub_cancel ..,
      show 1 - (t : ℝ) = j from sub_sub_cancel ..] at h
  · rintro ⟨hz, _, hf⟩
    refine ⟨hz, fun s t _ h => ?_⟩
    have hi := sub_nonneg.mpr (hi s)
    have hj := sub_nonneg.mpr (Triangle.hi t)
    rw [box_x, box_y, ← nick_eq W _ _ _ hi, ← nick_eq W _ _ _ hj]
    exact hf _ _ hi hj (by linarith)

include hs hl H

lemma solves {r : ℝ} (hr : r < 1) :
    widen D W ≤ L.left W L.d 1 ⊔ (L.core W Y).far D r := by
  obtain ⟨s,hrs,hs1⟩ := exists_between hr
  have hX := nick_valid H.mono L.x hl.pa.fst
  have hL := (nick_valid H.mono L.x hl.pa.snd).triangle (nick_valid H.mono L.y hl.nn)
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
    ((hs.triangle hl H).interpolate s hs1 (hs.spans 1 1 hz))
  rw [hs.left_eq] at hx
  have hy' : y ∈ widen D W := by
    have := sub_mem hz (widen.reach W hs.base (hL.le L.d 1 hx))
    simpa using this
  refine Submodule.add_mem_sup hx (hX.tri_far ⟨_, hs.base⟩ hs.dir hs.valid hrs ?_)
  rw [Mark.mem_tri, hX.far_zero, hs.valid.far_zero]
  refine ⟨hy', hy', fun i j hi hj hij => ?_⟩
  exact (hs.triangle hl H).mem_right.mp hy
    ⟨i, hi, by linarith⟩ ⟨j, hj, by linarith⟩ hij

lemma strip {δ : ℝ} (hδ : 0 ≤ δ) {K : Submodule E.R G}
    (left : K ≤ L.left W L.d 1)
    (right : ∀ s t : I, (s : ℝ) + t < 1 - δ → K ≤ L.slot D W Y s t) :
    size E K ≤ δ * (A.vol w L.d * c) := by
  rw [← hs.left_eq hl H] at left
  apply (hs.measure hl H).strip_full hδ left
  intro x hx
  exact (hs.triangle hl H).mem_right.mpr (fun s t h => right s t h hx)

end Square

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot
