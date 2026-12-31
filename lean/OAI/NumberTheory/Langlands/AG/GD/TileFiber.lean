module

public import OAI.NumberTheory.Langlands.AG.TileClearing
public import OAI.NumberTheory.Langlands.AG.Charted.PerfectPresentation
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# From fiberwise sections to weak classes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function Filter _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

open scoped TensorProduct

private lemma move_tensor {M N : QC X} {A} {x x' : X A} (e : x = x')
    (v : M.obj x) (w : N.obj x) :
    (M.tensor N).move e (v ⊗ₜ[A] w) = M.move e v ⊗ₜ[A] N.move e w := by
  cases e
  rfl

variable [ProperDescent k] {f : Y ⟶ X}

section
variable {F : Map H G f} {y : Y.Pt} {U : Set X.Pt}

private lemma step [ChartedAPI k] (hb : G.TileBase) (hc : F.Cart)
    (hy : Reduced Y) (hu : UniversallyClosed f) (ho : Surjective (ptMap f))
    (L : ELine G) {s : (L.pull F).sheaf.val.Sec}
    (hs : (L.pull F).sheaf.Inv s) (hn : y ∈ s.nonvanishing)
    (he : ∀ (K : Type) [Field K] [Algebra k K] (a b : Y (CommAlgCat.of k K))
      (e : f.app a = f.app b), point (f.app a) ⊥ ∈ U →
      L.sheaf.val.move e (s.eval a) = s.eval b)
    {l : EPic G} {V} (h : l.Cut V) (hx : ptMap f y ∈ V) (hv : V ⊆ U) :
    ∃ V', EPic.Cut (l + L.cls) V' ∧ ptMap f y ∈ V' ∧ V' ⊆ U := by
  obtain ⟨M, rfl, t, ht, rfl⟩ := h
  obtain ⟨w, ew⟩ := ProperDescent.sec hb.obj.perfectPresentation hu ho hy
    (M.mul L).isLine.isBundle ((t.pull f).tensor s) (by
      intro A hA a b e
      let := hA.toField
      change (M.sheaf.val.tensor L.sheaf.val).move e
        (t.eval (f.app a) ⊗ₜ[A] s.eval a) =
        t.eval (f.app b) ⊗ₜ[A] s.eval b
      erw [move_tensor, t.move_eval]
      by_cases hU : point (f.app a) ⊥ ∈ U
      · rw [he A a b e hU]; rfl
      · have hz : t.eval (f.app b) = 0 := by
          rw [← not_ne_iff, ← t.point_mem_nonvanishing_bot M.isLine.isBundle]
          rw [e] at hU
          exact fun h => hU (hv h)
        rw [hz, TensorProduct.zero_tmul, TensorProduct.zero_tmul]; rfl)
  have ew' : (w.pull f).nonvanishing =
      ptMap f ⁻¹' t.nonvanishing ∩ s.nonvanishing := by
    rw [ew]
    exact ((t.pull f).nonvanishing_tensor s (L.pull F).isLine.isBundle).trans (by
      rw [t.nonvanishing_pull M.isLine.isBundle])
  refine ⟨_, (M.mul L).cut_supported hc hb.arr ?_ ew'
    (fun _ _ => ho _), ⟨_, ⟨hx, hn⟩, rfl⟩, image_subset_iff.mpr (fun _ h => hv h.1)⟩
  rw [ew]
  exact inv_mul_pull F M L (ht.pull F) hs

end

lemma tile_fiber [Clear k] [ChartDimAPI k] [AmpleAPI]
    (h : G.Tiled) (hb : G.TileBase) (F : Map H G f) (hc : F.Cart)
    (hy : Reduced Y) (hu : UniversallyClosed f) (ho : Surjective (ptMap f))
    {y} (hp : G.PrincipalPoint (ptMap f y)) (L : ELine G)
    {s : (L.pull F).sheaf.val.Sec} (hs : (L.pull F).sheaf.Inv s) (hn : y ∈ s.nonvanishing)
    {U} (hst : G.Stable U) (hop : IsOpen U) (hx : ptMap f y ∈ U)
    (he : ∀ (K : Type) [Field K] [Algebra k K] (a b : Y (CommAlgCat.of k K))
      (e : f.app a = f.app b), point (f.app a) ⊥ ∈ U →
      L.sheaf.val.move e (s.eval a) = s.eval b) :
    EPicR.cls L ∈ G.weakAt (ptMap f y) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨V, hv, hV, hsub⟩ := tile_inside hr hb hp hst hop hx
  obtain ⟨_, _, l, _, hl⟩ := hV.shade
  have aux (n : ℕ) :
      ∃ W, EPic.Cut (l + n • L.cls) W ∧ ptMap f y ∈ W ∧ W ⊆ U := by
    induction n with
    | zero => rw [zero_smul, add_zero]; exact ⟨V, hl, hv, hsub⟩
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      obtain ⟨_, h, hw, hsub⟩ := ih
      exact step hb hc hy hu ho L hs hn he h hw hsub
  intro b eb
  by_contra! hh
  obtain ⟨n, hn⟩ := exists_nat_gt (b.eval (RealCoeff.of l) / -b.eval (EPicR.cls L))
  rw [div_lt_iff₀ (neg_pos.mpr hh), mul_neg, lt_neg_iff_add_neg] at hn
  obtain ⟨_, h, hw, _⟩ := aux n
  have h' := h.weakAt hw b eb
  rw [map_add, map_nsmul, map_add, map_nsmul, nsmul_eq_mul] at h'
  exact hn.not_ge h'

end OAI.NumberTheory.Langlands.AG.GD
