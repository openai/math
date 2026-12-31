module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import Mathlib.Tactic.Linarith

/-!
# Plates: wiring with an arbitrary spectator

For elimination, we will manipulate systems of cuts on `H A`, where
`H` is a spectator. Normally it will be a neutral rank-one bundle,
but during constructions we need other ranks too. We develop a calculus
of elementary moves on the spectator:

* Annex an old wire B, replacing H by H B.
* Replace H by a subobject.
* Replace H by a quotient.
* Merge two spectators by direct sum.
* Limit.

Here we start with background and a notion of flatness for named cuts
on wires with spectator (a "sheet"). This is the pure rank setting.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile

open scoped Ac

variable {C G : Ac.{0}} [Tensor C] [Tensor G] [Abel G] [Measured G] [TensorMeasured G]
variable (F : TFun C G) {I : C → Type} {H K : G} {A B : C}

/-- The system of cuts on the combined plates. -/
abbrev plates (H : G) : RankPP C ℝ :=
  ((WireSys.ofCategory G).toRankPP.pull (tLeft H)).pull F.toAF

abbrev Cut (H : G) (A : C) := (plates F H).pred A

/-- The tensor calculus on the combined plates. -/
abbrev ten (H : G) : TensorPP (plates F H).toRawPP :=
  ((WireSys.ofCategory G).ten.spectate H).pull F

theorem rk_top (H : G) (A : C) :
    rk (⊤ : Cut F H A) = len G H * len G (F A) :=
  (Sb.rk_top _).trans (len_tObj ..)

theorem rk_cyl (B : C) (p : Cut F H A) :
    rk ((ten F H).cyl B p) = rk p * len G (F B) := by
  let W := WireSys.ofCategory G
  exact ((W.toRankPP.pull (tLeft H)).rk_map_hom (F.mul A B)
    ((W.ten.spectate H).cyl (F B) p)).trans
      ((W.rk_cyl12 ..).trans (congrArg _ (WireSys.mass_ofCategory ..)))

theorem rk_lcyl (A : C) (q : Cut F H B) :
    rk ((ten F H).lcyl A q) = rk q * len G (F A) := by
  rw [TensorPP.lcyl, (plates F H).rk_map_hom, rk_cyl]

/-- Broadcast old cuts. -/
abbrev castIn (H : G) : F.wireSys.Hom (plates F H) :=
  ((WireSys.ofCategory G).ten.lcylMate H).pull F.toAF

/-- A list of named cuts. -/
abbrev Sheet (I : C → Type) (H : G) := ∀ {A : C}, I A → Cut F H A

/-- Baseline ranks. -/
abbrev Plan (I : C → Type) := ∀ {A : C}, I A → ℝ

/-- Compatible with the given names. -/
def Fits (r : Plan I) (s : Sheet F I H) (p : Cut F H A) : Prop :=
  ∀ B (i : I B), rk ((ten F H).rect p (s i)) = rk p * r i

/-- Good sheets: the cuts have the prescribed ranks, are semiflat,
and satisfy the independence rule amongst themselves. -/
structure Good (r : Plan I) (s : Sheet F I H) : Prop where
  top {A : C} : Fits F r s (⊤ : Cut F H A)
  flat {A B : C} (p : Cut F H A) (i : I B) :
    rk ((ten F H).rect p (s i)) ≤ rk p * r i
  fits {A : C} (i : I A) : Fits F r s (s i)

variable {F} {r : Plan I} {s : Sheet F I H}

theorem fits_top_iff :
    (∀ {A}, Fits F r s (⊤ : Cut F H A)) ↔
      (∀ {A} (i : I A), rk (s i) = len G H * r i) := by
  have hm : len G (F (tUnit C)) = 1 :=
    ((len G).iso F.unit).symm.trans (len_tUnit G)
  constructor
  · intro h A i
    simpa only [TensorPP.top_rect, rk_lcyl, rk_top, hm, mul_one] using
      (h (A := tUnit C) _ i)
  · intro h A B i
    rw [TensorPP.top_rect, rk_lcyl, rk_top, h, mul_right_comm]

theorem Good.rank (h : Good F r s) (i : I A) :
    rk (s i) = len G H * r i :=
  fits_top_iff.mp h.top i

theorem Good.closed (h : Good F r s) {p q : Cut F H A}
    (hp : Fits F r s p) (hq : Fits F r s q) :
    Fits F r s (p ⊓ q) ∧ Fits F r s (p ⊔ q) := by
  have hle {B} (i : I B) :
      rk (p ⊔ q) * r i + rk (p ⊓ q) * r i ≤
        rk ((ten F H).rect (p ⊔ q) (s i)) + rk ((ten F H).rect (p ⊓ q) (s i)) := by
    rw [← add_mul, rk_sup_add_rk_inf, add_mul, ← hp, ← hq, ← rk_sup_add_rk_inf]
    apply add_le_add <;> apply rk_mono
    · exact sup_le ((ten F H).rect_mono le_sup_left le_rfl)
        ((ten F H).rect_mono le_sup_right le_rfl)
    · unfold TensorPP.rect
      rw [TensorPP.cyl_inf]
      exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right)
  constructor <;> intro B i <;>
    linarith only [hle i, h.flat (p ⊔ q) i, h.flat (p ⊓ q) i]

variable (F)

/-- Compatibility of cut operations from one plate to another.
A fragment of the tensor predicate calculus. -/
structure Regular (f : ∀ {A}, Cut F H A → Cut F K A) : Prop where
  sends {A B : C} (g : Mor A B) {p q} (le : (plates F H).map g p ≤ q) :
    (plates F K).map g (f p) ≤ f q
  cyl {A : C} (B : C) (p : Cut F H A) : f ((ten F H).cyl B p) = (ten F K).cyl B (f p)
  castIn {A : C} (x : F.wireSys.pred A) : f (castIn F H x) = castIn F K x

namespace Regular

variable {F} {f : ∀ {A}, Cut F H A → Cut F K A} (h : Regular F f)
include h

theorem mono : Monotone (f (A := A)) := by
  intro p q le
  simpa only [(plates F K).map_aid] using
    (h.sends (aid A) (p := p) (q := q) (by rwa [(plates F H).map_aid]))

theorem pre (g : Mor A B) (q : Cut F H B) :
    f ((plates F H).pre g q) ≤ (plates F K).pre g (f q) :=
  (plates F K).map_le_iff.mp (h.sends g ((plates F H).map_le_iff.mpr le_rfl))

theorem iso (e : IsoA A B) (p : Cut F H A) :
    f ((plates F H).map e.hom p) = (plates F K).map e.hom (f p) := by
  refine le_antisymm ?_ (h.sends e.hom le_rfl)
  rw [(plates F K).map_hom, ← (plates F K).map_le_iff]
  exact h.sends e.inv ((plates F H).map_inv_hom e p).le

theorem lcyl (A : C) (q : Cut F H B) :
    f ((ten F H).lcyl A q) = (ten F K).lcyl A (f q) := by
  rw [TensorPP.lcyl, h.iso, h.cyl]
  rfl

theorem seq {L : G} {g : ∀ {A}, Cut F K A → Cut F L A} (hg : Regular F g) :
    Regular F (fun p => g (f p)) where
  sends u _ _ le := hg.sends u (h.sends u le)
  cyl B p := by rw [h.cyl, hg.cyl]
  castIn x := by rw [h.castIn, hg.castIn]

end Regular

/-- Regular operation, promoting a good sheet and respecting compatibility. -/
structure Advances (r : Plan I) (s : Sheet F I H)
    (f : ∀ {A}, Cut F H A → Cut F K A) : Prop extends Regular F f where
  good : Good F r (fun i => f (s i))
  fits {A : C} {p : Cut F H A} (hp : Fits F r s p) :
    Fits F r (fun i => f (s i)) (f p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile
