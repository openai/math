module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site
public import OAI.NumberTheory.Langlands.Shutter.Facets
import Mathlib.Tactic.Linarith

/-!
# Interpolation axes

Positive width. Filling stencils, their shutters. Stable subcuts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric Shutter
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
variable {X : C} {ι : Type} [Fintype ι]

/-- Stencil filling an axis of width w. -/
structure Stencil (w : ℝ) (ι : Type) [Fintype ι] where
  pt : ι → Site
  inj : Function.Injective pt
  d : ι → ℝ
  nn (i) : 0 ≤ d i
  sum : ∑ i, d i = w

lemma Stencil.le {w} (s : Stencil w ι) (i) : s.d i ≤ w :=
  (Finset.single_le_sum (fun j _ => s.nn j) (Finset.mem_univ i)).trans s.sum.le

/-- Axis of packets. Depths d are absolute; all real depths, clipped. -/
structure MDS (X : C) where
  w : ℝ
  pos : 0 < w
  pkt : Site → ℝ → Sb X
  mono (P) : Monotone (pkt P)
  mass (P x) : rk (pkt P x) = max 0 (min w x)/w * rk (⊤ : Sb X)
  fill {ι : Type} [Fintype ι] (s : Stencil w ι) :
    ⨆ i, pkt (s.pt i) (s.d i) = ⊤

namespace MDS
variable (a : MDS X)

def clip (x) := max 0 (min a.w x)

def rel (x) := a.clip x / a.w

lemma clip_nn (x) : 0 ≤ a.clip x := le_max_left ..
lemma clip_le (x) : a.clip x ≤ a.w := max_le a.pos.le (min_le_left ..)
lemma clip_eq {x} (lo : 0 ≤ x) (hi : x ≤ a.w) : a.clip x = x := by
  rw [clip,min_eq_right hi,max_eq_right lo]

lemma rank (P x) : rk (a.pkt P x) = a.rel x * rk (⊤ : Sb X) := a.mass P x

lemma bot (P) {x} (h : x ≤ 0) : a.pkt P x = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [a.mass,max_eq_left (le_trans (min_le_right ..) h),zero_div,zero_mul,Sb.rk_bot]

lemma top (P) {x} (h : a.w ≤ x) : a.pkt P x = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [a.mass,min_eq_left h,max_eq_right a.pos.le,div_self a.pos.ne',one_mul]

lemma pkt_clip (P x) : a.pkt P (a.clip x) = a.pkt P x := by
  rcases le_total x 0 with h|h
  · rw [clip,max_eq_left (le_trans (min_le_right ..) h),a.bot _ le_rfl,a.bot _ h]
  rcases le_total x a.w with k|k
  · rw [a.clip_eq h k]
  rw [clip,min_eq_left k,max_eq_right a.pos.le,a.top _ le_rfl,a.top _ k]

lemma clip_rev (x) : a.clip (a.w-x) = a.w - a.clip x := by
  unfold clip
  have h : Antitone (fun x => a.w-x) := fun _ _ k => sub_le_sub_left k _
  change 0 ⊔ _ = a.w-(_ ⊔ (_ ⊓ _))
  rw [h.map_sup,h.map_inf, sub_zero,sub_self,sup_inf_left,sup_eq_right.mpr a.pos.le]

lemma sum_share (s : Stencil a.w ι) (t) : ∑ i, a.rel (s.d i) * t = t := by
  have h i : a.clip (s.d i) = _ := a.clip_eq (s.nn i) (s.le i)
  simp only [←Finset.sum_mul,rel,h,div_eq_mul_inv,s.sum,mul_inv_cancel₀ a.pos.ne',one_mul]

def tiles (s : Stencil a.w ι) : Facets X ι :=
  Facets.ofRank _ (a.fill s) (by rw [Finset.sum_congr rfl (fun _ _ => a.rank ..),a.sum_share])

lemma part (s : Stencil a.w ι) (i) : (a.tiles s).part i = a.pkt (s.pt i) (s.d i) := rfl

def Stable (U : Sb X) :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (s : Stencil a.w ι), (a.tiles s).Holds U

lemma stable_of (U) (h : ∀ P x, rk (a.pkt P x ⊓ U) = a.rel x * rk U) : a.Stable U := by
  intro ι _ s
  exact (a.tiles s).holds_of_rank (by simp only [part,h,sum_share,le_rfl])

variable {a} {U V : Sb X}

lemma Stable.inf (h : a.Stable U) (k : a.Stable V) : a.Stable (U ⊓ V) :=
  fun _ _ s i => (h s i).inf (k s i)

lemma Stable.sup (h : a.Stable U) (k : a.Stable V) : a.Stable (U ⊔ V) :=
  fun _ _ s i => (h s i).sup (k s i)

lemma stable_iInf {α : Sort*} {f : α → Sb X} (h : ∀ i, a.Stable (f i)) :
    a.Stable (⨅ i, f i) := fun _ _ s i => keeps_iInf (fun j => h j s i)

lemma stable_iSup {α : Sort*} {f : α → Sb X} (h : ∀ i, a.Stable (f i)) :
    a.Stable (⨆ i, f i) := fun _ _ s i => keeps_iSup (fun j => h j s i)

variable (a) {P Q : Site}

def pair (ne : P ≠ Q) (x : ℝ) : Stencil a.w Bool where
  pt := Bool.rec P Q
  inj := by rintro (_|_) (_|_) <;> simp [ne,Ne.symm ne]
  d := Bool.rec (a.clip x) (a.clip (a.w-x))
  nn := by rintro (_|_) <;> exact a.clip_nn _
  sum := by simp [a.clip_rev]

lemma pair_lit (ne : P ≠ Q) (x) :
    ((a.tiles (a.pair ne x)).tab false).lit = a.pkt P x :=
  a.pkt_clip ..

lemma pair_dim (ne : P ≠ Q) (x) :
    ((a.tiles (a.pair ne x)).tab false).dim = a.pkt Q (a.w-x) := by
  rw [Facets.dim,←pkt_clip]
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨_|_,k⟩
    exact (k rfl).elim
    exact le_rfl
  · exact le_iSup_of_le ⟨true,by decide⟩ le_rfl

def flip (ne : P ≠ Q) (x : ℝ) : Shutter X where
  lit := a.pkt P x
  dim := a.pkt Q (a.w-x)
  split := by rw [←a.pair_lit ne,←a.pair_dim ne]; exact Shutter.split _

lemma flip_eq (ne : P ≠ Q) (x) :
    a.flip ne x = (a.tiles (a.pair ne x)).tab false :=
  Shutter.ext (a.pair_lit ..).symm (a.pair_dim ..).symm

lemma Stable.flip {a : MDS X} (h : a.Stable U) (ne : P ≠ Q) (x) :
    (a.flip ne x).Keeps U := by rw [flip_eq]; exact h _ _

/-- External shutter to axis. -/
def External (b : Shutter X) := ∀ P x, b.Keeps (a.pkt P x)

variable {a} {b : Shutter X}

lemma External.flip (h : a.External b) (ne : P ≠ Q) (x) : b.Compat (a.flip ne x) :=
  ⟨h .., h ..⟩

lemma External.tiles (h : a.External b) (s : Stencil a.w ι) (i) :
    b.Compat ((a.tiles s).tab i) :=
  (a.tiles s).compatible (fun _ => h ..) _

lemma External.stable (h : a.External b) : a.Stable b.lit := fun _ _ s i => (h.tiles s i).symm.1

/-- Axis independence. -/
def Cross (a c : MDS X) := ∀ P x, a.Stable (c.pkt P x)

variable {c : MDS X}

lemma Cross.tiles (h : a.Cross c) (s : Stencil a.w ι) (i) : c.External ((a.tiles s).tab i) :=
  fun P x => h P x s i

lemma Cross.flip (h : a.Cross c) (ne : P ≠ Q) (x) : c.External (a.flip ne x) :=
  fun _ _ => (h _ _).flip ne x

lemma Cross.symm (h : a.Cross c) : c.Cross a := by
  intro P x
  by_cases ne : P ≠ .infinity
  · exact (h.flip ne x).stable
  exact (h.flip (show P ≠ .origin by rw [not_not.mp ne]; simp) x).stable

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS
