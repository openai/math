module

public import OAI.NumberTheory.Langlands.AG.Canopy
public import OAI.NumberTheory.Langlands.AG.QIdeal.CartierTest

/-!
# Coordinate transformation on an equator

For an error-controlled paid combination the *vectors* transform exactly
where the base error vanishes (adapted from `Wing.Fire.Torch.Passage`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory QC Space
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
  {s : EStamp G} {ι : Type} {A B : CommAlgCat.{0} k}
open Wing QIdeal


variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CartierAPI] [ChartedAPI k]

structure EStamp.Cover (s : EStamp G) : Prop where
  charts : Charted G.arr
  dense : Dense (ptMap G.src ⁻¹' s.ideal.good)

lemma EStamp.slip (c : s.Cover) (τ : (unit G.arr).Sec)
    (u : ((QC.pull G.src).obj s.L.val.sheaf).Sec)
    (v : ((QC.pull G.tgt).obj s.L.val.sheaf).Sec)
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (a : G.arr A) (d : A),
      s.ideal.val (G.src.app a) = Ideal.span {d} →
        (τ.eval a : A) * d ∣
          (s.e.hom.app (G.tgt.app a) (v.eval a) : A) - (s.e.hom.app (G.src.app a) (u.eval a) : A))
    (a : G.arr A) (ha : τ.eval a = 0) :
    v.eval a = (u.map (gildStep s.L.sheaf)).eval a := by
  let t := s.stamp.pull G.tgt
  have hd : Dense t.ideal.good := by
    change Dense (s.ideal.pull G.tgt).good
    rw [← s.invariant,s.ideal.good_pull]
    exact c.dense
  refine sub_eq_zero.mp (t.zero_bound p c.charts hd (v - u.map _) τ ?_ a ha)
  intro B _ b d e
  change (s.ideal.pull G.tgt).val b = _ at e
  rw [← s.invariant] at e
  have i : G.Edge b _ _ := ⟨rfl,rfl⟩
  let z : s.L.sheaf.val.obj (G.tgt.app b) := v.eval b
  change _ ∣ (s.e.hom.app (G.tgt.app b) (z - s.L.sheaf.act i (u.eval b)) : B)
  erw [Hom.app_sub, s.e.app_act]
  exact h b d e


namespace Canopy

variable (d : Canopy s (Option ι)) (c : s.Cover)

include p c

lemma north_act [Finite ι]
    (h : (d.cost none).pull G.src = (d.cost none).pull G.tgt)
    {x y : X A} {a} (e : G.Edge a x y) (u) :
    d.north.app y (s.beam.act e u) = d.north.app x u := by
  rcases e with ⟨rfl,rfl⟩
  let e : G.Edge a _ _ := ⟨rfl,rfl⟩
  have hw : (d.v none).eval (G.tgt.app a) = s.L.sheaf.act e ((d.v none).eval _) := by
    refine s.slip p c 0 ((d.v none).pull G.src) ((d.v none).pull G.tgt) ?_ a rfl
    intro B _ b _ _
    refine ⟨0,?_⟩
    rw [mul_zero]
    exact sub_eq_zero.mpr (congrArg (·.eval b) h.symm)
  exact (congrArg _ hw).trans
    (EQC.happ_act s.L.bund (EQC.unit G) e u _)


variable [Fintype ι]

omit p c in
private def move (b : ι → (unit G.arr).Sec) :
    ((QC.pull G.src).obj s.L.val.sheaf).Sec where
  eval {A} a := ∑ j, ((b j).eval a : A) • ((d.v (some j)).pull G.src).eval a
  naturality {_ _ _ _} φ e := by
    change ((QC.pull G.src).obj s.L.val.sheaf).mapL φ e _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smulₛₗ]
    exact congrArg₂ _ ((b j).naturality φ e) (((d.v (some j)).pull G.src).naturality φ e)

lemma east_act
    (τ : (unit G.arr).Sec) (i : ι) (b : ι → (unit G.arr).Sec)
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (a : G.arr A) (r : A),
      s.ideal.val (G.src.app a) = Ideal.span {r} →
        (τ.eval a : A) * r ∣ (d.cost (some i)).eval (G.tgt.app a) -
          ∑ j, ((b j).eval a : A) * (d.cost (some j)).eval (G.src.app a))
    {x y : X A} {a} (e : G.Edge a x y) (z : τ.eval a = 0) (u) :
    d.east.app y (s.beam.act e u) i =
      ∑ j, ((b j).eval a : A) * d.east.app x u j := by
  rcases e with ⟨rfl,rfl⟩
  let e : G.Edge a _ _ := ⟨rfl,rfl⟩

  have hm {D} (t : G.arr D) (u : s.L.val.sheaf.obj (G.src.app t) →ₗ[D] D) :
      u ((d.move b).eval t) = ∑ j, ((b j).eval t : D) * u ((d.v (some j)).eval (G.src.app t)) := by
    change u (∑ j, ((b j).eval t : D) • ((d.v (some j)).eval (G.src.app t))) = _
    simp only [map_sum,map_smul,smul_eq_mul]
  have hw : (d.v (some i)).eval (G.tgt.app a) = s.L.sheaf.act e ((d.move b).eval a) := by
    refine s.slip p c τ _ ((d.v (some i)).pull G.tgt) ?_ a z
    intro B _ t r hr
    specialize h t r hr
    erw [← hm t (s.e.hom.appL (G.src.app t))] at h
    exact h
  exact (congrArg _ hw).trans ((EQC.happ_act s.L.bund (EQC.unit G) e u _).trans (hm a u))

end OAI.NumberTheory.Langlands.AG.Canopy
