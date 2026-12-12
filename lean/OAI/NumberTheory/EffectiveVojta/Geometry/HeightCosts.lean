module

public import OAI.NumberTheory.EffectiveVojta.Geometry.GenericPointInequality
import Mathlib.Algebra.Algebra.Hom.Rat
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise

/-!
# Frame prices

If `x` is centered at `z`, then a nonvanishing section regular at `z.support` has
(trimmed) log size at most that of a local frame. This is enough to
identify `Price` for generating tuples. Prices for tensor quotients
follow, as does descent along a proper morphism.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Geometry
open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
  {X Y : Scheme.{0}} {x : X.pt (M.ty F)} {v : M.Place F}

public lemma exists_center {k : Type} [Field k] [NumberField k]
    (π : X ⟶ Sp k) [IsProper π] (x : X.pt (M.ty F)) (v : M.Place F) :
    ∃ z : X.pt v.O, z.map (algebraMap v.O (M.ty F)) = x := by
  let i := (π.pt x).toRingHom
  have hi (a) : i a ∈ v.O :=
    v.algebraic_mem_O (IsAlgebraic.algHom i.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic a))
  obtain ⟨z, -, hz⟩ := (π.existsUnique_val (Sp.pt (i.codRestrict v.O hi)) x (by
    rw [Sp.pt_map]
    exact (Sp.pt_toRingHom _).symm)).exists
  exact ⟨z, hz⟩

public lemma eval_unit_ne_zero {K : Type} [Field K] (x : X.pt K) (u : X.Rawˣ) : x.eval u ≠ 0 :=
  (u.isUnit.map x.eval).ne_zero

variable {z : X.pt v.O} {L : X.Line} {s : X.Raw} {u : X.Rawˣ}

public lemma trim_eval_unit
    (hz : z.map (algebraMap v.O (M.ty F)) = x)
    (hs : X.RegAt z.support s) (hs' : IsUnit (s z.support)) :
    x.eval s ≠ 0 ∧ v.trim (M.logAbs (x.eval s) v) = 0 := by
  rw [← hz, z.eval_map_of_reg _ _ hs]
  exact (v.isUnit_O _).mp (hs'.map z.evalOs)

public lemma trim_eval_le_frame
    (hz : z.map (algebraMap v.O (M.ty F)) = x)
    (hs : L.RegAt z.support s) (hs' : x.eval s ≠ 0)
    (hu : L.RegAt z.support u.val) :
    v.trim (M.logAbs (x.eval s) v) ≤ v.trim (M.logAbs (x.eval u) v) := by
  let t := (u⁻¹).val * s
  have ht : X.RegAt z.support t := hu.frame_iff'.mp hs
  have ht' : x.eval t ≠ 0 := by
    unfold t; rw [map_mul]
    exact mul_ne_zero (eval_unit_ne_zero x _) hs'
  rw [← show u.val * t = s from u.mul_inv_cancel_left s, map_mul,
    M.logAbs_mul (eval_unit_ne_zero x _) ht', Cost.add_apply, map_add]
  refine add_le_of_nonpos_right (v.mem_O.mp ?_)
  rw [← hz, z.eval_map_of_reg _ _ ht]
  exact (z.eval t).property

private lemma trim_eval_eq_frame
    (hz : z.map (algebraMap v.O (M.ty F)) = x)
    (hs : L.RegAt z.support s) (hs' : IsUnit (s z.support))
    (hu : L.RegAt z.support u.val) :
    x.eval s ≠ 0 ∧ v.trim (M.logAbs (x.eval s) v) = v.trim (M.logAbs (x.eval u) v) := by
  let t := (u⁻¹).val * s
  have ht : X.RegAt z.support t := hu.frame_iff'.mp hs
  obtain ⟨ht', h⟩ := trim_eval_unit hz ht
    ((Pi.isUnit_iff.mp (u⁻¹).isUnit z.support).mul hs')
  rw [← show u.val * t = s from u.mul_inv_cancel_left s, map_mul,
    M.logAbs_mul (eval_unit_ne_zero x _) ht', Cost.add_apply, map_add, h, add_zero]
  exact ⟨mul_ne_zero (eval_unit_ne_zero x _) ht', rfl⟩

/-- A tuple generating `L` computes its price as projective height.
`g` is the cost of the evaluated tuple, scaled globally by `u`. -/
public lemma AdelicPrice.generated
    {ι : Type*} (s : ι → X.Raw) (reg : ∀ i, L.Reg (s i))
    (gen : ∀ p, ∃ i, IsUnit (s i p))
    (u : M.ty F) (hu : u ≠ 0)
    (g : M.Cost F) (hg : ∀ v, IsGreatest {r | ∃ i, x.eval (s i) ≠ 0 ∧
      M.logAbs (u * x.eval (s i)) v = r} (g v)) :
    AdelicPrice x L (M.mean g) := by
  refine ⟨g - M.logAbs u, ?_, ?_⟩
  · rw [M.mean_sub, M.mean_logAbs, sub_zero]
  · intro v z hz t ht
    rw [Cost.sub_apply, map_sub]
    apply le_antisymm
    · -- No section contributes more than the frame.
      obtain ⟨i, hi, he⟩ := (hg v).1
      rw [← he, M.logAbs_mul hu hi, Cost.add_apply, map_add, add_sub_cancel_left]
      exact trim_eval_le_frame hz (reg i _) hi ht
    · -- Some section contributes exactly the frame.
      obtain ⟨i, hi⟩ := gen z.support
      obtain ⟨h, he⟩ := trim_eval_eq_frame hz (reg i _) hi ht
      rw [le_sub_iff_add_le', ← he, ← map_add]
      apply v.trim_mono
      exact (hg v).2 ⟨i, h, by rw [M.logAbs_mul hu h, Cost.add_apply]⟩

open Vojta Vojta.Comparison

public lemma Price.descend (f : Y ⟶ X) [IsProper f]
    {y : Y.pt (M.ty F)} {L : X.Modules} {h : M.R}
    (hp : Price y (pb f L) h) :
    Price (f.pt y) L h := by
  intro A r
  obtain ⟨g, hg, hc⟩ := hp (r.pull f)
  refine ⟨g, hg, ?_⟩
  intro v z hz u hu
  obtain ⟨w, rfl, hw⟩ := (f.existsUnique_val z y hz.symm).exists
  rw [y.eval_pt f]
  exact hc v w hw (Units.map f.rawMap.toMonoidHom u) (hu.pull f _)

public lemma Price.cancel {L P N : X.Modules} {p n : M.R}
    (hP : Price x P p) (hN : Price x N n)
    (hNline : Vojta.IsLine N) (hiso : Nonempty (Vojta.tensor L N ≅ P)) :
    Price x L (p - n) := by
  intro A r
  obtain ⟨B, r'⟩ := isLine_iff_exists_representation.mp hNline
  obtain ⟨g, rfl, hg⟩ := hN r'
  obtain ⟨k, rfl, hk⟩ := hP ((r.mul r').trans hiso.some)
  refine ⟨k - g, M.mean_sub .., ?_⟩
  intro v z hz u hu
  obtain ⟨t, ht⟩ := B.exists_frame' z.support
  rw [Cost.sub_apply, map_sub, hg v z hz t ht, hk v z hz (u * t) (hu.mul ht),
    Units.val_mul, map_mul, M.logAbs_mul (eval_unit_ne_zero x _) (eval_unit_ne_zero x _),
    Cost.add_apply, map_add, add_sub_cancel_right]

end OAI.NumberTheory.EffectiveVojta.Geometry
