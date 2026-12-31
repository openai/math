module

import Mathlib.Algebra.Order.Archimedean.Real.Basic

public import OAI.NumberTheory.Langlands.AG.GD.TileTransfer
import OAI.LinearAlgebra.Langlands.PointedCone.IntegralCone

/-!
# Relating tiles and positivity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open LinearAlgebra.Langlands

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {r e : EPicR G} {x : X.Pt} {U : Set X.Pt}

def cutMonoid (G : GD X) (x : X.Pt) : AddSubmonoid (EPic G) where
  carrier := {a | ∃ U, x ∈ U ∧ a.Cut U}
  zero_mem' := ⟨univ, mem_univ _, .zero⟩
  add_mem' := by
    rintro _ _ ⟨U, hu, h⟩ ⟨V, hv, h'⟩
    exact ⟨U ∩ V, ⟨hu, hv⟩, h.add h'⟩

def cutCone (G : GD X) (x : X.Pt) : PointedCone ℝ (EPicR G) :=
  PointedCone.hull ℝ (RealCoeff.of '' G.cutMonoid x)

lemma cutCone_of_iff {a : EPic G} :
    RealCoeff.of a ∈ G.cutCone x ↔ ∃ U, x ∈ U ∧ EPicR.Shade (RealCoeff.of a) U := by
  refine (PointedCone.one_tmul_mem_hull (G.cutMonoid x) a).trans ⟨?_,?_⟩
  · rintro ⟨n, hn, U, hx, hu⟩
    exact ⟨U, hx, EPicR.shade_of.mpr ⟨n, hn, hu⟩⟩
  · rintro ⟨U, hx, hu⟩
    obtain ⟨n, hn, h⟩ := EPicR.shade_of.mp hu
    exact ⟨n, hn, U, hx, h⟩

lemma cutCone_iff (hr : RealCoeff.Rational r) :
    r ∈ G.cutCone x ↔ ∃ U, x ∈ U ∧ r.Shade U := by
  obtain ⟨n, hn, a, e⟩ := hr
  rw [← (G.cutCone x).smul_mem_iff (show (0:ℝ) < n by exact_mod_cast hn),
      Nat.cast_smul_eq_nsmul, e, cutCone_of_iff, ← e]
  simp only [EPicR.Shade.nsmul_iff hn]

lemma cut_mem (h : r.Shade U) (hx : x ∈ U) : r ∈ G.cutCone x :=
  (cutCone_iff h.rational).mpr ⟨_, hx, h⟩

lemma weak_dual_dual (h : r ∈ G.weak) (hx : Reduced X) (hp : G.PrincipalPoint x)
    (f : EPicR G →ₗ[ℝ] ℝ) (hf : ∀ y ∈ G.cutCone x, 0 ≤ f y) :
    0 ≤ f r := by
  let b : G.Bill := {
    src := X
    groupoid := G
    f := 𝟙 X
    map := refl G
    reduced := hx
    generic := x
    principal := hp
    charge := f
    nonneg := fun L s hs hx => hf _ (cut_mem
      (EPic.cut_cls.mpr ⟨s, hs, rfl⟩).shade hx)
  }
  rw [← linePull_refl r]
  exact h b

lemma tile_weak [ChartedAPI k] (h : G.Tile r) (hb : G.TileBase) : r ∈ G.weak := by
  rw [mem_weak_iff]
  intro x
  obtain ⟨u, eu, hp⟩ := hb.hull_point x
  have cl := G.isClosed_hull {x}
  have st := G.stable_hull {x}
  obtain ⟨U, hu, hU⟩ := (h.red hb st cl).patch (hb.obj.red cl.isLocallyClosed) hp
  rw [← eu]
  exact (weakAt_red_iff st cl u r).mp (hU.shade.weakAt hu)

variable [Clear k] [ChartDimAPI k] [AmpleAPI]

lemma tile_positive (h : G.Tile r) (hb : G.TileBase) : r ∈ G.positive := by
  refine PointedCone.mem_algInterior_of_integral ?_
  intro a; induction a using EPic.inductionOn with
  | cls L =>
    have he := tile_transfer h hb _ (cart_refl _) hb.obj L (tileAmple_id _ _)
    obtain ⟨n, hn, ht⟩ := ((eventually_gt_atTop (0:ℕ)).and he).exists
    rw [EPicR.pull_id] at ht
    exact ⟨n, by exact_mod_cast hn,
      by rw [Nat.cast_smul_eq_nsmul, add_comm]; exact tile_weak ht hb⟩

lemma Patch.interior (h : G.Patch e U) (hb : G.TileBase)
    (hp : G.PrincipalPoint x) (hx : x ∈ U) :
    e ∈ (G.cutCone x).algInterior := by
  refine PointedCone.mem_algInterior_of_integral ?_
  intro a; induction a using EPic.inductionOn with
  | cls L =>
    obtain ⟨n, W, hw, hs⟩ := h.perturb hb hp hx L
    refine ⟨(n:ℝ)+1, by positivity, ?_⟩
    rw [add_smul, one_smul, Nat.cast_smul_eq_nsmul, add_comm, ← add_assoc]
    exact (G.cutCone x).add_mem (cut_mem hs hw) (cut_mem h.shade hx)

lemma Patch.absorb (h : G.Patch e U) (hb : G.TileBase)
    (hp : G.PrincipalPoint x) (hx : x ∈ U)
    (hr : RealCoeff.Rational r) {n : ℕ} (hn : 0 < n)
    (hw : n • r + -(e + e) ∈ G.weak) :
    ∃ W, x ∈ W ∧ G.Patch r W := by
  have he := h.shade.rational
  have hq : RealCoeff.Rational (e + (n • r + -(e+e))) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact he.add ((hr.smul _).add (he.add he).neg)
  have hi := PointedCone.add_dualDual_mem_algInterior (h.interior hb hp hx)
    (weak_dual_dual hw hb.obj.reduced hp)
  obtain ⟨V, hv, hs⟩ := (cutCone_iff hq).mp (PointedCone.mem_of_mem_algInterior hi)
  have hs' := h.shade.add hs
  rw [← add_assoc, add_comm (n • r), add_neg_cancel_left] at hs'
  exact ⟨U ∩ V, ⟨hx, hv⟩, h.smaller hb.obj ((EPicR.Shade.nsmul_iff hn).mp hs') inter_subset_left⟩

lemma tile_of_positive (h : G.Tiled) (hb : G.TileBase) (hr : RealCoeff.Rational r)
    (hp : r ∈ G.positive) : G.Tile r := by
  obtain ⟨e, he⟩ := h
  obtain ⟨a, ha, h⟩ := hp (-(e+e))
  obtain ⟨n, han⟩ := exists_nat_gt a
  have hn : 0 < n := by exact_mod_cast ha.trans han
  have hw := PointedCone.absorb_larger (positive_weak hp) h han.le
  rw [Nat.cast_smul_eq_nsmul] at hw
  refine ⟨hr, ?_⟩
  intro Y H f F hc hy hf y hpy
  obtain ⟨U, hu, hU⟩ := he.test F hc hy hf y hpy
  exact hU.absorb (hb.pull F hc hy) hpy hu (hr.map _) hn
    (by rw [← map_add, ← map_neg, ← map_nsmul, ← map_add]; exact weak_pull F hw)

end OAI.NumberTheory.Langlands.AG.GD
