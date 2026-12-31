module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.RelA.Rank
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Ring

/-!
# Transferring liftability

Compare an additive functor reflecting rationality and preserving rank to
another one scaling rank and changing degree affinely in a controlled way.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap

open scoped Ac

variable {R S : Arith} (m : AddMap R S)

theorem bundle_bipIso (A B : R.Bundle) :
    (m.bundle (A.bip B)).map ((m.bundle A).bip (m.bundle B)) (m.c.bipIso _ _).hom =
      (m.g.bipIso _ _).hom := by
  rw [show (m.c.bipIso A.obj B.obj).hom = bip.lift (m.c.map bip.fst) (m.c.map bip.snd) from rfl,
    Bundle.map_lift, bundle_map, bundle_map, Bundle.map_fst, Bundle.map_snd]
  rfl

theorem d_relMap (A B : R.Bundle) (r : RelA A.gen B.gen) :
    ((m.bundle A).bip (m.bundle B)).d (m.g.relMap r).sb =
      (m.bundle (A.bip B)).d (m.g.sub r.sb) := by
  rw [AF.sb_relMap, ← bundle_bipIso, Bundle.d_map_iso]

theorem sub_isSat {A : R.Bundle} {x : A.Cut} {X : Sb A.obj} (hx : A.IsSat x X) :
    (m.bundle A).IsSat (m.g.sub x) (m.c.sub X) := by
  have := hx.2
  refine ⟨by rw [fiber_sub, hx.1], ?_⟩
  exact IsBundle.of_iso (m.exactC.rightExact.quotComp_isIso X).iso

theorem d_sub_of_isSat {A : R.Bundle} {x : A.Cut} {X : Sb A.obj} (hx : A.IsSat x X) :
    (m.bundle A).d (m.g.sub x) = S.deg (m.c X.obj) := by
  rw [(m.sub_isSat hx).d_eq]
  exact congrArg _ (S.deg_iso (m.exactC.leftExact.objComp_isIso X).iso.symm)

theorem rank_dom_quot {k : ℝ} (hk : ∀ X, S.rank (m.g X) = k * R.rank X) {X Y : R.G}
    (r : RelA X Y) :
    S.rank (m.g.relMap r).dom.quot = k * R.rank r.dom.quot := by
  rw [← m.exactG.sub_rel_dom]
  exact (S.rank_iso (m.exactG.rightExact.quotComp_isIso r.dom).iso).trans (hk _)

theorem rank_mulVal {k : ℝ} (hk : ∀ X, S.rank (m.g X) = k * R.rank X) {X Y : R.G}
    (r : RelA X Y) :
    S.rank (m.g.relMap r).mulVal.obj = k * R.rank r.mulVal.obj := by
  rw [← m.exactG.sub_rel_mulVal]
  exact (S.rank_iso (m.exactG.leftExact.objComp_isIso r.mulVal).iso.symm).trans (hk _)

variable (A B : R.Bundle) (r : RelA A.gen B.gen)

private theorem rank_diff : R.rank r.sb.obj - R.rk A.obj =
    R.rank r.mulVal.obj - R.rank r.dom.quot := by
  have e : R.rank r.sb.obj = R.rank r.dom.obj + R.rank r.mulVal.obj :=
    r.len_eq_dom (len R.G)
  have e' : R.rank r.dom.obj + R.rank r.dom.quot = R.rk A.obj :=
    ((len R.G).sb_add_quot r.dom).trans (R.rank_iso A.iso.symm)
  rw [e, ← e']
  ring

private noncomputable def charge : EReal :=
  ((m.bundle A).bip (m.bundle B)).d (m.g.relMap r).sb - (m.bundle A).deg

private theorem charge_eq {X : Sb (A.bip B).obj} (hx : (A.bip B).IsSat r.sb X) :
    charge m A B r = ↑(S.deg (m.c X.obj) - S.deg (m.c A.obj)) := by
  rw [charge, d_relMap, m.d_sub_of_isSat hx, EReal.coe_sub]
  rfl

private theorem charge_comp {T : Arith} (n : AddMap R T)
    {a b : ℝ} (he : ∀ X, T.deg (n.c X) = a * S.deg (m.c X) + b * R.rk X)
    (hm : m.ReflectsRat)
    (hr : charge m A B r ≠ ⊥) :
    charge n A B r = (a : EReal) * charge m A B r +
      ↑(b * (R.rank r.mulVal.obj - R.rank r.dom.quot)) := by
  have h : (A.bip B).Rational r.sb := by
    apply hm
    apply Bundle.d_ne_bot.mp
    contrapose! hr
    rw [charge, d_relMap, hr]
    simp
  have hx := h.isSat
  rw [charge_eq _ _ _ _ hx, charge_eq _ _ _ _ hx, ← rank_diff A B r]
  have hk := Bundle.rank_fiber (A.bip B) ((A.bip B).sat r.sb)
  rw [hx.1] at hk
  rw [he, he, hk, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post

open Filter Topology

variable {I : Type} {U : UFrame I} {R S T : I → Arith}
variable {m : ∀ i, AddMap (R i) (S i)} (n : ∀ i, AddMap (R i) (T i))
variable {A B : ∀ i, (R i).Bundle} {r : RelSeq A B}

/-- Transfer liftability for additive functors of controlled relative price. -/
theorem Liftable.transfer (h : Liftable m U r)
    (hm : ∀ i, (m i).ReflectsRat) (hr : ∀ i X, (S i).rank ((m i).g X) = (R i).rank X)
    {k a b : I → ℝ} {k₀ a₀ b₀ : ℝ}
    (hk : Tendsto k U.f (𝓝 k₀)) (ha : Tendsto a U.f (𝓝 a₀)) (hb : Tendsto b U.f (𝓝 b₀))
    (hn : ∀ i X, (T i).rank ((n i).g X) = k i * (R i).rank X)
    (he : ∀ i X, (T i).deg ((n i).c X) = a i * (S i).deg ((m i).c X) + b i * (R i).rk X) :
    Liftable n U r := by
  have hone (i X) : (S i).rank ((m i).g X) = 1 * (R i).rank X := by rw [hr, one_mul]
  have hd : Tendsto (fun i => (R i).rank (r i).dom.quot) U.f (𝓝 0) := by
    refine h.domain.congr fun i => ((m i).rank_dom_quot (hone i) _).trans (one_mul _)
  have hu : Tendsto (fun i => (R i).rank (r i).mulVal.obj) U.f (𝓝 0) := by
    refine h.unique.congr fun i => ((m i).rank_mulVal (hone i) _).trans (one_mul _)
  constructor
  · have ht := hk.mul hd
    rw [mul_zero] at ht
    exact ht.congr fun i => ((n i).rank_dom_quot (hn i) _).symm
  · have ht := hk.mul hu
    rw [mul_zero] at ht
    exact ht.congr fun i => ((n i).rank_mulVal (hn i) _).symm
  have hx : Tendsto (fun i => (m i).charge (A i) (B i) (r i)) U.f (𝓝 0) := h.degree
  have ht := (EReal.continuousAt_mul (p := (a₀,0)) (by simp) (by simp) (by simp)
    (by simp)).tendsto.comp ((EReal.tendsto_coe.mpr ha).prodMk_nhds hx)
  have hv := EReal.tendsto_coe.mpr (hb.mul (hu.sub hd))
  rw [sub_zero, mul_zero, EReal.coe_zero] at hv
  rw [mul_zero] at ht
  have fin := (EReal.continuousAt_add (p := (0,0)) (by simp) (by simp)).tendsto.comp
    (ht.prodMk_nhds hv)
  rw [zero_add] at fin
  exact fin.congr' ((hx.eventually (eventually_ne_nhds (show (0 : EReal) ≠ ⊥ by simp))).mono
    fun i hi => ((m i).charge_comp (A i) (B i) (r i) (n i) (he i) (hm i) hi).symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post
