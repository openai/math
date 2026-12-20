module

public import OAI.NumberTheory.BSD.C08.Split.Gadget.Prescribe
public import OAI.NumberTheory.BSD.C08.Slot.Joint
public import OAI.NumberTheory.BSD.C08.Slot.Action
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs
public import OAI.NumberTheory.BSD.Cat.Arrow.Proj

import OAI.NumberTheory.BSD.MRP.Catalyst.Split
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Pi

/-!
# Banks of sites and slope descent

* Random tags and branching.
* Placing tests by slots.
* Banks of sites, score, debt and spectator operations.
* Descent from a seed to a state ready for gadget construction.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof

open Finset
open scoped BigOperators
open HeckeWeil.AR ShaFiniteness Stage Stage.Obj

variable {C : Stage} {X Y : C.Obj} {I : Type} [Fintype I]

namespace Test

variable (t : Test X I)

/-- Branch on the tag then apply the given endomorphism. -/
def branch (f : I → (X ⟶ₒ X)) : X ⟶ₒ X := ∑ i, f i * t.p i

lemma branch_const (a : X ⟶ₒ X) : t.branch (fun _ => a) = a := by
  rw [branch, ← mul_sum, total, mul_one]

lemma branch_map (F : (X ⟶ₒ X) →+* (Y ⟶ₒ Y)) (f) :
    F (t.branch f) = (t.via F).branch (fun i => F (f i)) := by
  simp only [branch, map_sum, map_mul, via_p]

lemma mul_branch (a : X ⟶ₒ X) (f) :
    a * t.branch f = t.branch (fun i => a * f i) := by
  simp only [branch, mul_sum, mul_assoc]

lemma branch_sub (f g) :
    t.branch f - t.branch g = t.branch (fun i => f i - g i) := by
  simp only [branch, sub_mul, sum_sub_distrib]

lemma branch_p (f) (i) : t.branch f * t.p i = f i * t.p i := by
  rw [branch, sum_mul, sum_eq_single_of_mem i (mem_univ _)]
  · rw [mul_assoc, t.ortho.sq]
  · intro _ _ h; rw [mul_assoc, t.ortho.mul h, mul_zero]

lemma branch_mul_branch (f g) (hg : ∀ i, Commute (t.p i) (g i)) :
    t.branch f * t.branch g = t.branch (fun i => f i * g i) := by
  rw [mul_branch, branch]
  conv_rhs => rw [branch]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, ← (hg i).eq, ← mul_assoc, branch_p,
    mul_assoc, (hg i).eq, ← mul_assoc]

variable [C.Full]

lemma len_branch_map (f) (hf : ∀ i, Commute (t.p i) (f i)) (U : X.Cut)
    (hu : ∀ i, (t.p i).Stable U) :
    len ((t.branch f).map U) = ∑ i, len ((f i).map ((t.p i).map U)) := by
  have eq (i) : (t.branch f).map ((t.p i).map U) = (f i).map ((t.p i).map U) := by
    rw [← Hom.mul_map, branch_p, Hom.mul_map]
  calc
    _ = len (⨆ i, (t.branch f).map ((t.p i).map U)) := by
      rw [← Hom.map_iSup, Ortho.iSup_map t.total hu]
    _ = _ := by
      simp_rw [eq]
      apply t.blocks.len_iSup
      intro i
      rw [← Hom.mul_map, ← (hf i).eq, Hom.mul_map]
      exact Hom.map_le_range ..

end Test

/-- Objects of all positive volumes. -/
def Scales (C : Stage) : Prop := ∀ x : ℝ, 0 < x → ∃ X : C.Obj, X.vol = x

/-- Uniform tags for branching. -/
structure Sampler (C : Stage) (I : Type) [Fintype I] where
  Tag : C.Obj
  vol : Tag.vol = 1
  test : Test Tag I
  weight (i) : len (test.p i).range = (Fintype.card I : ℝ)⁻¹

private def piTest [DecidableEq I] (A : I → C.Obj) : Test (C.pi A) I where
  p i := (single A i).comp (eval A i)
  ortho := {
    sq i := Hom.ext fun _ => by simp
    mul h := Hom.ext fun _ => by simp [h]
  }
  total := Hom.ext fun x => by rw [Hom.sum_apply]; exact sum_single x

theorem sampler (hc : Scales C) (I : Type) [Fintype I] [Nonempty I] :
    Nonempty (Sampler C I) := by
  classical
  have h : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨X, hx⟩ := hc _ (inv_pos.mpr h)
  let A (_ : I) := X
  refine ⟨⟨C.pi A, ?_, piTest A, fun i => ?_⟩⟩
  · unfold A
    rw [vol_pi, sum_const, card_univ, nsmul_eq_mul]
    rw [hx, mul_inv_cancel₀ h.ne']
  · have left : Function.LeftInverse (eval A i) (single A i) := single_apply_same i
    change len ((single A i).comp (eval A i)).range = _
    rw [← Hom.map_top, Hom.comp_map, Hom.map_top (eval A i),
      Hom.range_eq_top.mpr left.surjective, Hom.len_map_of_injective left.injective]
    exact hx


-- Use the standing category assumptions throughout.
set_option linter.unusedSectionVars false

variable [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol] [Slot.Core C]

variable {Z T : C.Obj}

section slots

/-- Scaling is determined by the volume equation even with zero volumes. -/
lemma len_slot (p : Slot X Y) {r : ℝ} (h : Y.vol = X.vol * r)
    (U : X.Cut) : len (p.cut U) = len U * r := by
  rw [p.len_cut]
  rcases eq_or_ne X.vol 0 with hz | hz
  · have : len U = 0 := le_antisymm
      ((len_mono (show U ≤ ⊤ from le_top)).trans hz.le) (len_nonneg _)
    rw [this, zero_mul, zero_mul]
  · rw [mul_left_cancel₀ hz (p.vol.symm.trans h)]

lemma len_slot_eq (p : Slot X Y) (h : Y.vol = X.vol)
    (U : X.Cut) : len (p.cut U) = len U := by
  rw [len_slot p (r := 1) (by rwa [mul_one]), mul_one]

lemma gap_slot (p : Slot X Y) {r : ℝ} (h : Y.vol = X.vol * r)
    (U V : X.Cut) : gap (p.cut U) (p.cut V) = gap U V * r := by
  rw [gap_eq, ← p.cut_inf, len_slot p h, len_slot p h, gap_eq, sub_mul]

namespace Test

def place (t : Test X I) (p : Slot X Y) : Test Y I := t.via p.end

variable (t : Test X I) (p : Slot X Y)

lemma place_p (i) : (t.place p).p i = p.end (t.p i) := rfl

lemma place_place (q : Slot Y Z) :
    (t.place p).place q = t.place (q.comp p) := by
  apply Test.ext
  funext i
  rw [place_p, place_p, place_p, Slot.comp_end]

lemma place_block (i) :
    (t.place p).block i = p.cut (t.block i) := (p.cut_range _).symm

lemma place_mask (J : Set I) :
    (t.place p).blocks.mask J = p.cut (t.blocks.mask J) := by
  simp only [Blocks.mask, Slot.cut_iSup]
  exact iSup_congr fun i => iSup_congr fun _ => place_block ..

end Test

def SplitCut (U : X.Cut) : Prop := ∃ f : X ⟶ₒ X, f.IsProj U

theorem split_slot [MRP.Catalyst C] (U : X.Cut) :
    ∃ Z : C.Obj, Z.vol = 1 ∧ SplitCut ((Slot.left X Z).cut U) := by
  obtain ⟨Z,hz,h⟩ := ((MRP.eventually_vol_one C).and
    (MRP.Catalyst.eventually_proj_tens U)).exists
  refine ⟨Z,hz,?_⟩
  rw [Slot.left_cut, ← tensRight_cut]
  exact h

end slots

variable {n m D L : ℕ}

/-- The local measurement machine (without values). -/
structure Device (T : C.Obj) (L : ℕ) where
  vol : T.vol = 1
  test : Test (T ⊗ₒ T) (Fin L)

/-- A bank of n sites. -/
structure Bank (T : C.Obj) (n : ℕ) (X : C.Obj) where
  site : Fin n → Slot T X
  joint : Slot.Joint site

abbrev Sample (n L : ℕ) := Fin n × Fin L

namespace Bank

variable (b : Bank T n X) (d : Device T L)

def post (p : Slot X Y) : Bank T n Y := ⟨_, b.joint.post p⟩

lemma post_site (p : Slot X Y) (i) : (b.post p).site i = p.comp (b.site i) := rfl

def edge (e : Edge n) : Test X (Fin L) :=
  d.test.place (b.joint.pair e.i e.j e.ne)

def link (i : Fin n) : Test (X ⊗ₒ T) (Fin L) :=
  d.test.place ((b.site i).tens (Slot.id T))

lemma post_edge (p : Slot X Y) (e : Edge n) :
    (b.post p).edge d e = (b.edge d e).place p := by
  rw [edge, edge, Test.place_place, Slot.comp_pair]
  rfl

lemma post_link (p : Slot X Y) (i) :
    (b.post p).link d i = (b.link d i).place (p.tens (Slot.id T)) := by
  rw [link, link, Test.place_place, ← Slot.tens_comp, Slot.id_comp, post_site]

/-- Raw rate, before dividing by length of the state cut. -/
def score (U : X.Cut) : ℝ :=
  𝔼 z : Sample n L, len (((b.link d z.1).p z.2).map ((Slot.left X T).cut U))

/-- Excess at one site. Bounds any leakage of a link projector. -/
def excess (U : X.Cut) (i : Fin n) : ℝ :=
  (b.link d i).excess ((Slot.left X T).cut U)

lemma excess_nonneg (U : X.Cut) (i) : 0 ≤ b.excess d U i :=
  Test.excess_nonneg ..

lemma leak_link (U : X.Cut) (i l) :
    leak ((Slot.left X T).cut U) ((b.link d i).p l) ≤ b.excess d U i :=
  Test.leak_le ..

lemma score_nonneg (U : X.Cut) : 0 ≤ b.score d U :=
  expect_nonneg fun _ _ => len_nonneg _

section
variable [NeZero n] [NeZero L]

lemma score_le (U : X.Cut) : b.score d U ≤ len U :=
  expect_le univ_nonempty fun _ _ =>
    (Hom.len_map_le ..).trans (len_slot_eq _ (by simp [d.vol]) _).le

lemma mean_excess (U : X.Cut) :
    𝔼 i, b.excess d U i = L * b.score d U - len U := by
  unfold excess Test.excess
  rw [expect_sub_distrib, Fintype.expect_const,
    len_slot_eq _ (by simp [d.vol]), score]
  conv_rhs => rw [← univ_product_univ, expect_product, mul_expect]
  refine congrArg (· - len U) (expect_congr rfl fun i _ => ?_)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))]

lemma score_lower (U : X.Cut) : len U / L ≤ b.score d U := by
  rw [div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos L)), ← sub_nonneg,
    ← mean_excess]
  exact expect_nonneg fun _ _ => b.excess_nonneg ..

end

lemma score_slot (p : Slot X Y) {r : ℝ} (h : Y.vol = X.vol * r) (U : X.Cut) :
    (b.post p).score d (p.cut U) = b.score d U * r := by
  unfold score
  rw [expect_mul]
  refine expect_congr rfl fun z _ => ?_
  rw [post_link, Test.place_p]
  have move :
      (Slot.left Y T).cut (p.cut U) =
        (p.tens (Slot.id T)).cut ((Slot.left X T).cut U) := by
    rw [← Slot.comp_cut, ← Slot.comp_cut, Slot.tens_comp_left]
  rw [move, ← Slot.cut_map, len_slot _ (r := r) (by simp [d.vol,h])]

variable (g : Graph n D m) (w : Script D m L)

/-- Loss against one prescription. -/
def owing (U : X.Cut) (z : Idx D m) : ℝ :=
  gap U ((b.edge d (g.edge z)).block (w z))

def debt (U : X.Cut) : ℝ := ∑ z, b.owing d g w U z

def cost (U : X.Cut) : ℝ := b.debt d g w U + X.vol / base L ^ (D*m)

lemma debt_nonneg (U : X.Cut) : 0 ≤ b.debt d g w U :=
  sum_nonneg fun _ _ => gap_nonneg ..

lemma debt_le_cost [NeZero L] (U : X.Cut) : b.debt d g w U ≤ b.cost d g w U :=
  le_add_of_nonneg_right (div_nonneg X.vol_nonneg (pow_pos (base_pos L) _).le)

lemma cost_mono : Monotone (b.cost d g w) :=
  fun _ _ h => add_le_add (sum_le_sum fun _ _ => gap_mono_left h _) le_rfl

lemma cost_slot (p : Slot X Y) {r : ℝ} (h : Y.vol = X.vol * r) (U : X.Cut) :
    (b.post p).cost d g w (p.cut U) = b.cost d g w U * r := by
  unfold cost debt
  rw [h, mul_div_right_comm, add_mul, sum_mul]
  simp only [owing, post_edge, Test.place_block, gap_slot p h]

/-- Terminal state. No significant score improvement subject to the new budget. -/
def Terminal (U : X.Cut) (ζ : ℝ) : Prop :=
  ∀ (Y : C.Obj) (c : Bank T n Y) (V : Y.Cut) (v : ℝ), len V ≤ v →
    c.cost d g w V ≤ (b.cost d g w U + D) * v →
    b.score d U * len V - ζ * v ≤ c.score d V

/-- State with estimates ready for scene recovery. -/
structure Calm (U : X.Cut) (η : ℝ) : Prop where
  mass : len U = 1
  volume : X.vol ≤ inflation L D ^ m
  debt : b.debt d g w U / m ≤ η
  excess : 𝔼 i, b.excess d U i ≤ η

section descent

variable [NeZero n] [NeZero L] [MRP.Catalyst C]

private lemma rescale (hc : Scales C) (U : X.Cut) {r : ℝ} (hr : 0 < r) :
    ∃ (Y : C.Obj) (p : Slot X Y), Y.vol = X.vol * r ∧ SplitCut (p.cut U) := by
  obtain ⟨Z,hz⟩ := hc _ hr
  obtain ⟨S,hs,h⟩ := split_slot ((Slot.left X Z).cut U)
  exact ⟨_, (Slot.left _ S).comp (Slot.left X Z), by simp [hz,hs],
    by rwa [Slot.comp_cut]⟩

private abbrev States (T : C.Obj) (n : ℕ) :=
  (X : C.Obj) × Bank T n X × X.Cut

private def profile (hc : Scales C) : Profile (States T n) where
  mass s := len s.2.2
  score s := s.2.1.score d s.2.2
  cost s := s.2.1.cost d g w s.2.2
  mark s := SplitCut s.2.2
  nonneg _ := score_nonneg ..
  le _ := score_le ..
  scale := by
    rintro ⟨X,b,U⟩ r hr
    obtain ⟨Y,p,h,hp⟩ := rescale hc U hr
    exact ⟨⟨Y,b.post p,p.cut U⟩, hp, len_slot p h U,
      score_slot b d p h U, cost_slot b d g w p h U⟩

/-- Slope descent from a low-leakage seed satisfying all prescriptions. -/
theorem descend (hc : Scales C)
    {ζ η : ℝ} (hζ : 0 < ζ) (sz : Size D n m ζ η)
    (U : X.Cut) (hx : X.vol = 1)
    (mass : 1 ≤ len U * base L ^ (D*m))
    (pin : ∀ z, U ≤ (b.edge d (g.edge z)).block (w z))
    (low : ∀ i, b.excess d U i ≤ η * len U) :
    ∃ (Y : C.Obj) (c : Bank T n Y) (V : Y.Cut),
      SplitCut V ∧ c.Terminal d g w V ζ ∧ c.Calm d g w V η := by
  have pos := pow_pos (base_pos L) (D*m)
  have hu : 0 < len U := pos_of_mul_pos_left (one_pos.trans_le mass) pos.le
  have cost₀ : b.cost d g w U ≤ len U := by
    have hd : b.debt d g w U = 0 := sum_eq_zero fun z _ => gap_of_le (pin z)
    rw [cost, hd, hx, zero_add, div_le_iff₀ pos]
    exact mass
  have lp : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have score₀ : b.score d U ≤ (η + 1) / L * len U := by
    have h : 𝔼 i, b.excess d U i ≤ η * len U :=
      expect_le univ_nonempty fun i _ => low i
    rw [mean_excess] at h
    rw [div_mul_eq_mul_div, le_div_iff₀' lp, add_mul, one_mul]
    exact sub_le_iff_le_add.mp h
  obtain ⟨⟨Y,c,V⟩,split,hv,hs,hc',term⟩ :=
    (profile d g w hc).finish D hζ ⟨X,b,U⟩ hu cost₀ score₀
  change len V = 1 at hv
  change c.cost d g w V ≤ _ at hc'
  refine ⟨Y,c,V,split,fun Z a W => term ⟨Z,a,W⟩,hv,?_,?_,?_⟩
  · exact sz.volume ((le_add_of_nonneg_left (c.debt_nonneg d g w V)).trans hc')
  · exact (div_le_div_of_nonneg_right ((c.debt_le_cost d g w V).trans hc')
      (Nat.cast_nonneg m)).trans sz.debt
  · rw [mean_excess, hv, sub_le_iff_le_add, ← le_div_iff₀' lp]
    exact hs

end descent

end Bank
end OAI.NumberTheory.BSD.C08.Split.GadgetProof
