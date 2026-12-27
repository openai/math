module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RightImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Const
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Geometric

/-!
# Lisse cohomology of smooth proper families

For a smooth proper map and a prime p invertible on the base,
`R_lisse_impl` proves that the derived pushforward of the constant
sheaf ℚₚ/ℤₚ is lisse. Proper and smooth base change applied to the
same square give the projection formula used in `shuttle`. At a
geometric point, this identifies stalk cohomology with global
cohomology after tensoring with the skyscraper there. Applying this
description after étale localization shows that transport along
each jet is bijective on stalk cohomology.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory Function

variable {X S Y : Land} {p : Nat.Primes} {f : S ⟶ X}
    {A B : Box X} {e : pull f A ⟶ U p S}

/-- Projection by A (the cohomology complex), for *arbitrary* j
and unit coefficients. Go around both sides of a base-change square,
using proper and smooth base change respectively. -/
private theorem shuttle (v : X.Inv p) (hs : SM f) (hf : Proper f)
    (he : Cart f e) {j : Y ⟶ X} {β : pull j B ⟶ U p Y} (hβ : Cart j β) :
    Cart j (A := B ⊙[p] A) (β ▷[p] pull j A) := by
  obtain ⟨T, a, b, sq⟩ := hf.ft.pb j
  have k₀ := (he.pbc v hf (primary_U p _) sq).core p
  have k₁ := he.project hf.ft (pbc v hf) B
  have bc : BC sq.flip.w (U p Y) := bc_smooth v hs sq.flip (primary_U p Y)
  have k₂ := (Cart.whisker_switch (p := p) (A := U p S) (bc.cart hβ).deg).mp
    ((bc.cart hβ).core p)
  have k := (k₁.comp k₂).rebase sq.w
  apply k₀.comp_iff.mp
  erw [pb_whiskerRight (p := p) (B := pull j A) b β, exchange_left (hβ.deg.pb b)]
  erw [← Category.assoc, ← shiftCart_apply sq.w, shiftCart_whiskerLeft p sq.w B e,
    Category.assoc, ← whiskerRight_comp, shiftCart_apply sq.flip.w,
    reindex_trans_assoc, reindex_refl, Category.id_comp] at k
  exact k

variable {x y : X.Pt}

/-- Surjective at the target and injective on the classes represented
by global (derived) sections. -/
private def Test (A : Box X) (t : Jet x y) : Prop :=
  Surjective (A.fly t).H ∧ ∀ s : constant X ℤ ⟶ A,
    globalAt y s = 0 → globalAt x s = 0

private theorem fly_globalAt (t : Jet x y) (s : constant X ℤ ⟶ A) :
    (A.fly t).H (globalAt x s) = globalAt y s := by
  rw [← fly_H]
  exact fly_gl (globalEdge s).gl t

private theorem detect (t : Jet x y) {W : Box X} {i : A.raw W} (ci : i.Closed 0)
    {β : (pull y.asArrow W).raw (pull y.asArrow A)} (cβ : β.Closed 0)
    (h : Cart y.asArrow (dcl β))
    (r : (W.stalk x).Hom (A.stalk x)) (hr : r.comp (ci.hom x) = (A.stalk x).id)
    (eq : (A.fly t).comp r = (cβ.hom (center y.color)).comp (W.fly t)) : Test A t := by
  let c := center y.color
  -- The target stalk cohomology of A is exactly global sections of W!
  have bij : Bijective (fun s => (cβ.hom c).H (globalAt (A := W) y s)) := by
    have eq : (fun s => (cβ.hom c).H (globalAt (A := W) y s)) =
        globalAt (A := pull y.asArrow A) c ∘ (fun s => pb y.asArrow s ≫ dcl β) := by
      funext s
      refine (((globalAt_comp _ _ _).trans (cβ.Hmap_dcl _ _)).trans ?_).symm
      exact congrArg _ (globalAt_pb y.asArrow s c)
    rw [eq]
    exact (ac_globalAt (pull y.asArrow A) c).comp (h.bij (constant _ ℤ))
  constructor
  · intro a
    obtain ⟨s, rfl⟩ := bij.2 a
    refine ⟨r.H (globalAt x s), ?_⟩
    rw [← DG.Hom.comp_apply, ← DG.Hom.H_comp, eq, DG.Hom.H_comp,
      DG.Hom.comp_apply]
    exact congrArg (cβ.hom c).H (fly_globalAt t s)
  · intro s hs
    have e : s ≫ dcl i = 0 := by
      apply bij.1
      simp only [globalAt_comp, hs, map_zero]
    rw [← DG.id_apply _ (globalAt x s), ← DG.Hom.H_id, ← hr,
      DG.Hom.H_comp, DG.Hom.comp_apply, ← ci.Hmap_dcl, ← globalAt_comp, e]
    simp

private theorem germ_whisker (p : Nat.Primes) (C : Box X) {u : A.raw B}
    (d : u.Closed 0) (x) :
    (boxdot.closed_whiskerRight (p := p) (B := C) d).hom x =
      dgCot.map p (d.hom x) (C.stalk x).id := by
  ext a
  have eq := boxdot.map_germ (p := p) d (closed_rid C) x a
  rw [boxdot.map, boxdot.whiskerLeft_rid] at eq
  exact eq

private theorem test_boxdot (t : Jet x y)
    {β : (pull y.asArrow B).raw (pull y.asArrow (U p X))}
    (k : RawCart y.asArrow β)
    (h : Cart y.asArrow (A := boxdot p B A)
      (dcl (boxdot.whiskerRight p (pull y.asArrow A) β))) :
    Test (boxdot p (U p X) A) t := by
  let i : (U p X).raw B := k.lift (rid _)
  have di : i.Closed 0 := k.closed_lift (closed_rid _)
  let c := center y.color
  let s := (k.closed.hom c).comp (B.fly t)
  have ef : (U p X).fly t = ((U p X).stalk x).id := fly_constant _ t
  have es : s.comp (di.hom x) = ((U p X).stalk x).id := by
    ext a
    change β c (B.fly t (i x a)) = a
    rw [i.fly, ef]
    exact congrArg (fun u => u c a) (k.fac (C := U p X) (rid _))
  refine detect t (boxdot.closed_whiskerRight di)
    (boxdot.closed_whiskerRight k.closed) h (dgCot.map p s (A.stalk x).id) ?_ ?_
  · rw [germ_whisker p A di]
    ext a
    erw [DG.Hom.comp_apply, dgCot.map_map, es]
    exact dgCot.map_id a
  · erw [fly_boxdot, fly_boxdot, germ_whisker p (pull y.asArrow A) k.closed, ef]
    ext a
    erw [DG.Hom.comp_apply, DG.Hom.comp_apply, dgCot.map_map, dgCot.map_map]
    rfl

private theorem test_smooth (v : X.Inv p) (hs : SM f) (hf : Proper f)
    (he : Cart f e) (d : A.IsDivisible) (t : Jet x y) :
    Test (boxdot p (U p X) A) t := by
  let j := y.asArrow
  apply test_boxdot t (cartPush j (U p _))
  have k := cartPush j (U p _)
  have i := ac_unit_inj p (center y.color)
  have := isIso_fromRaw p (k.inj i).divisible d
  have := isIso_fromRaw p (isDivisible_U p _) (d.pull j)
  -- (opposite direction).
  refine (shuttle v hs hf he (k.cart i)).transfer
    (boxdot.closed_whiskerRight k.closed).deg_dcl
    (fromRaw p _ _) (fromRaw p (U p _) _) ?_
  rw [pb_fromRaw]
  exact fromRaw_whiskerRight k.closed.cyc

private theorem lisse_of_test
    (h : ∀ {Y} (g : Y ⟶ X), ∀ {x y} (t : Jet x y), Test (pull g A) t) :
    Lisse A := by
  intro x y t
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun a => ?_), (h (𝟙 X) t).1⟩
  refine realizeGlobal A (fun x a => ∀ y (t : Jet x y), (A.fly t).H a = 0 → a = 0) ?_ x a y t
  intro Y g hg s z
  refine hg.jet_ind z _ (fun w u => ?_)
  rw [fly_map]
  exact fun ha => (h g u).2 s ((fly_globalAt u s).symm.trans ha)

private theorem lisse_smooth (v : X.Inv p) (hs : SM f) (hf : Proper f)
    (he : Cart f e) (d : A.IsDivisible) : A.Lisse := by
  have := (boxdot.qi_unit d.divMod (he.primary (primary_U p _))).iso
  rw [lisse_iff, ← (bij_Hmap (dcl (boxdot.unit p A))).lives_iff, ← lisse_iff]
  apply lisse_of_test
  intro Y g x y t
  obtain ⟨T, a, b, sq⟩ := hf.ft.pb g
  exact test_smooth (v.pull g) (hs.bc sq) (hf.bc sq)
    (he.pbc v hf (primary_U p _) sq) (d.pull g) t

public theorem R_lisse_impl (v : X.Inv p) (hs : SM f) (hf : Proper f) :
    Lisse (R f (U p S)) := by
  have h := lisse_smooth v hs hf ((cartR f (U p S)).base₀ (deg_infIn _).inv₀)
    (divisible_inflate _)
  exact fun _ _ t => (qi_fly_inflate _ t).mp (h t)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
