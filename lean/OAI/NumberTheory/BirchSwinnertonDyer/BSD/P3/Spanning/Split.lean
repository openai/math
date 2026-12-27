module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.SpanningRefAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Shear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
open _root_.CategoryTheory CategoryTheory Limits Common Selmer Sequences Raw CRep

variable {K : Type} [Field K] [NumberField K] [Places K]
    (A : AV K) (p : Nat.Primes) (r : Ref K)

omit [Places K] in
private lemma cyclicLift (j : ℕ) (a : ZMod (p.val ^ j) →+ A.galPts.H1) :
    ∃ b : ZMod (p.val ^ j) →+ A.galPts.Z1, ∀ x, H1.mk (b x) = a x := by
  obtain ⟨x, hx⟩ := (A.kummerPow_obs_exact p j (a 1)).mp (by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero])
  obtain ⟨z, rfl⟩ := H1.mk_surjective x
  let w := (A.galPts.ctorsIncl _).Z1 ((TC A p j).abZ1.symm z)
  have h : H1.mk w = a 1 := hx
  let f : ℤ →+ A.galPts.Z1 := AddMonoidHom.mk' (fun t => t • w) (fun _ _ => add_smul _ _ _)
  have hf : f ↑(p.val ^ j) = 0 := by
    change (_ : ℤ) • w = 0
    rw [natCast_zsmul]
    exact Z1.ext (fun g => ntors.smul_val (z g))
  refine ⟨ZMod.lift _ ⟨f, hf⟩, ?_⟩
  intro v
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective v
  rw [ZMod.lift_coe]
  change H1.mk (t • w) = _
  rw [map_zsmul, h, ← map_zsmul, zsmul_eq_mul, mul_one]

lemma primaryLift [Finite (body p A.Sha)] :
    ∃ b : body p A.Sha →+ A.galPts.Z1, ∀ x, H1.mk (b x) = x.val.val := by
  classical
  obtain ⟨_, ι, _, d, _, ⟨e⟩, _⟩ := elementary_exists p A.Sha
  let a : ((i : ι) → ZMod (p.val ^ d i)) →+ A.galPts.H1 :=
    AddMonoidHom.mk' (fun y => (e.symm y).val.val) (fun _ _ => by rw [map_add]; rfl)
  choose b hb using fun i => cyclicLift A p (d i)
    (a.comp (AddMonoidHom.single (fun j => ZMod (p.val ^ d j)) i))
  refine ⟨AddMonoidHom.mk' (fun x => ∑ i, b i (e x i)) ?_, fun x => ?_⟩
  · intro x y
    simp [Finset.sum_add_distrib]
  · change H1.mk (∑ i, b i (e x i)) = _
    rw [map_sum]
    simp only [hb, AddMonoidHom.comp_apply]
    rw [← map_sum]
    refine (congrArg a (Finset.univ_sum_single (e x))).trans ?_
    change (e.symm (e x)).val.val = _
    rw [e.symm_apply_apply]

variable (b : body p A.Sha →+ A.galPts.Z1) (hb : ∀ x, H1.mk (b x) = x.val.val)

private def includeBody (i : ℕ) : layer p A.Sha i →+ body p A.Sha :=
  AddSubgroup.inclusion (layer_le_body ..)

private def lev (i : ℕ) (x : layer p A.Sha i) : (TC A p i).Z1 :=
  let z := b (includeBody A p i x)
  have hz : p.val ^ i • z = 0 := by
    unfold z; rw [← map_nsmul, ← map_nsmul, ntors.smul, map_zero, map_zero]
  Z1.mk (fun g => ⟨z g, DFunLike.congr_fun hz g⟩)
    (z.continuous.subtype_mk _) (fun g h => Subtype.ext (z.mul g h))

include hb in
private lemma lev_obs (i : ℕ) (x : layer p A.Sha i) :
    A.galPts.ctorsObs p i (H1.mk (lev A p b i x)) = x.val.val :=
  hb (includeBody A p i x)

private lemma lev_add (i : ℕ) (x y : layer p A.Sha i) :
    lev A p b i (x + y) = lev A p b i x + lev A p b i y := by
  refine Z1.ext fun g => Subtype.ext ?_
  change b (includeBody A p i (x + y)) g = _
  rw [map_add, map_add]
  rfl

private lemma lev_up {i j : ℕ} (a : i ≤ j) (x : layer p A.Sha i) :
    (raise A p a).Z1 (lev A p b i x) =
      lev A p b j (AddSubgroup.inclusion (mono_ntors _ _ a) x) := rfl

private lemma lev_down {i j : ℕ} (a : i ≤ j) (x : layer p A.Sha j) :
    (lower A p a).Z1 (lev A p b j x) =
      lev A p b i (drop p _ a x) := by
  have h := map_nsmul b (p.val ^ (j - i)) (includeBody A p j x)
  exact Z1.ext fun g => Subtype.ext (DFunLike.congr_fun h.symm g)

theorem split [Finite (body p A.Sha)] : Nonempty (moves A p r).Split := by
  obtain ⟨b, hb⟩ := primaryLift A p
  let f (i : ℕ) : layer p A.Sha i →+ classicalSel A p i r :=
    AddMonoidHom.mk'
      (fun x => ⟨H1.mk (lev A p b i x), (mem_sel A p r _).mpr (by
        rw [lev_obs A p b hb]; exact x.val.prop)⟩)
      (fun x y => Subtype.ext (by
        change H1.mk (lev A p b i (x + y)) = _
        rw [lev_add, map_add]
        rfl))
  refine ⟨⟨fun i => arrow (f i), fun i => ?_, ?_, ?_⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Subtype.ext ?_)
    change (A.selmerPowObs p i r (f i x)).val.val = x.val.val
    rw [GS.selmerPowObs_val]
    exact lev_obs A p b hb i x
  · exact fun a => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (congrArg H1.mk (lev_up A p b a x))
  · exact fun a => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (congrArg H1.mk (lev_down A p b a x))

theorem sharp {C : Type*} [Category* C] [Abelian C] (D : Screen (sequences A p r) C) :
    D.Sharp (moves A p r) := by
  have := A.mordellWeil K
  intro d x l l' a a' m N e
  have := (sequences A p r).finite_t m
  have := (D.settled x e).sha.finite
  obtain ⟨k⟩ := split A p r
  exact D.sharp _ k x a a' e

variable {A p} {S : Finset Nat.Primes} {X : Atlas K S} {C : P4.Context}
  {D : Sheet C} {J : Finset ℝ}

theorem actual_sharp (h : X.Comparison D J) (hJ : 2 ≤ J.card)
    (ready : Ready A p S) (codes : ∀ n, (ready.kummer n X.ref).Codes) :
    (actual h hJ ready codes).Sharp (moves A p X.ref) :=
  sharp A p X.ref (actual h hJ ready codes)

open scoped Formal.Lengths in
theorem formal_sharp (h : X.FComparison D J) (hJ : 2 ≤ J.card)
    (ready : Ready A p S) (codes : ∀ n, (ready.kummer n X.ref).Codes) :
    (formal ready h hJ codes).Sharp (moves A p X.ref) :=
  sharp A p X.ref (formal ready h hJ codes)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
