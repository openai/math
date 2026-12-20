module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.Et.Tuft
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.ZTrace

import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.NumberTheory.Transcendence.Deep.Et.IntegralBC
import OAI.NumberTheory.Transcendence.Deep.Et.TuftGlobal

/-!
# Computing the contribution of a finite fiber

For a finite scheme over a strict local base, cohomology with constant
coefficients can be read off from the closed points. The trace of
pullback is a fixed-point count.

This handles both the local terms at geometric points (trace on
coefficients) and the boundary terms in the excision triangle.
-/

public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

variable {V U T W : Scheme.{0}} {k : Type} [Field k]

/-- Points over the given point. -/
abbrev Slots (f : V ⟶ U) (x : Sp k ⟶ U) :=
  {y : Sp k ⟶ V // y ≫ f = x}

/-- Points over the given point, fixed in the semilinear sense. -/
abbrev Hits (f : V ⟶ U) (x : Sp k ⟶ U)
    (a : V ⟶ V) (σ : k →+* k) :=
  {y : Slots f x // y.val ≫ a = Sp.map σ ≫ y.val}


namespace Slot

variable {f : V ⟶ U} {x : Sp k ⟶ U}

lemma finite [IsAlgClosed k] [IsFinite f] : Finite (Slots f x) := by
  have := IntegralProof.finite_lift (f := f) (Scheme.GeomPt.of x)
  exact Finite.of_injective (β := (Scheme.GeomPt.of x).Lift f)
    (fun y : Slots f x => ⟨y.1,y.2⟩)
    (fun _ _ h => Subtype.ext (congrArg OverPoint.Lift.hom h))

variable (A : Type*) [AddCommGroup A]

lemma vanish (q : W ⟶ T) [IsIntegralHom q] {z : T} (hz : IsStrictCenter z)
    {i : ℤ} (hi : i ≠ 0) : Subsingleton (Et.cohom A W i) := by
  have := IsTuft.of_integral q hz
  exact Et.cohom_tuft A hi


private lemma lc_bij [IsTuft W] {I : Type*} [Finite I] (p : I → W.GeomPt)
    (hp : Set.BijOn (fun i => (p i).center) Set.univ (closedPoints W)) :
    Bijective (fun s : LocallyConstant W A => fun i => s (p i).center) := by
  let B := CxSh.const (EtSite W)
    (Cx.mk (fun _ => .of A) (fun _ => 0) (fun _ _ _ => rfl))
  let e : LocallyConstant W A ≃ B.globalCx.E 0 := EtSite.constGlobalEquiv W
  exact (CxSh.tuft_finite (A := B) (i := 0) p hp).comp e.bijective

private def readOut (s : W) : Et.cohom A W 0 →+ A where
  toFun c := (Et.lcEquiv W A).symm c s
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl

private lemma read_pull (g : V ⟶ W) (c : Et.cohom A W 0) (s : V) :
    readOut A s ((Et.pull A g).H 0 c) = readOut A (g s) c := by
  obtain ⟨c,rfl⟩ := (Et.lcEquiv W A).surjective c
  rw [Et.pull_lcEquiv]
  simp only [readOut, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.symm_apply_apply]
  rfl

private lemma class_read (g : Sp k ⟶ W) (c : Et.cohom A W 0) :
    Et.constClass (Sp k) (readOut A (g default) c) = (Et.pull A g).H 0 c := by
  rw [← read_pull]
  generalize (Et.pull A g).H 0 c = a
  obtain ⟨a,rfl⟩ := (Et.bijective_constClass (Sp k) A).2 a
  rw [← Et.lcEquiv_const a]
  simp only [readOut, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.symm_apply_apply]
  exact (Et.lcEquiv_const a).symm


variable {z : Sp k ⟶ T} {u : T ⟶ U} {l : W ⟶ V} {q : W ⟶ T}

private def within (pb : IsPullback l q f u) (e : z ≫ u = x)
    (i : Slots f x) : Sp k ⟶ W :=
  pb.lift i.val z (i.property.trans e.symm)

/-- Evaluating at points above the center. -/
def coords (pb : IsPullback l q f u) (e : z ≫ u = x) :
    Et.cohom A W 0 →+ (Slots f x → A) :=
  AddMonoidHom.pi fun i => readOut A (within pb e i default)


lemma coords_post {B : Type*} [AddCommGroup B]
    (pb : IsPullback l q f u) (e : z ≫ u = x)
    (g : A →+ B) (c : Et.cohom A W 0) (i) :
    coords B pb e ((Et.post W g).H 0 c) i = g (coords A pb e c i) := by
  apply (Et.bijective_constClass (Sp k) B).1
  change Et.constClass _ (readOut _ (within pb e i default) _) =
    Et.constClass _ (g (readOut _ (within pb e i default) _))
  rw [← Et.post_constClass g, class_read, class_read,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← Et.post_pull, Cx.Hom.comp_H]
  rfl

lemma coords_bijective [IsAlgClosed k] [IsFinite f]
    (pb : IsPullback l q f u) (hz : IsStrictCenter (z default)) (e : z ≫ u = x) :
    Bijective (coords A pb e) := by
  subst x
  have : IsFinite q := MorphismProperty.of_isPullback pb inferInstance
  have := IsTuft.of_integral q hz
  have : Finite (Slots f (z ≫ u)) := finite
  let y := Scheme.GeomPt.of z
  let v : Slots f (z ≫ u) ≃ (y.push u).Lift f :=
    ⟨fun i => ⟨i.val,i.property⟩, fun t => ⟨t.hom,t.fac⟩, fun _ => rfl, fun _ => rfl⟩
  let a : Slots f (z ≫ u) → y.Lift q := fun i => ⟨within pb rfl i,pb.lift_snd ..⟩
  have ha : Bijective a := by
    apply ((OverPoint.Lift.equiv y pb).bijective.of_comp_iff' _).mp
    have : (OverPoint.Lift.equiv y pb) ∘ a = v :=
      funext fun i => OverPoint.Lift.ext (pb.lift_fst ..)
    rw [this]
    exact v.bijective
  change IsStrictCenter y.center at hz
  exact (lc_bij A (fun i => (a i).up)
    ((hz.bijOn q).comp (Set.bijOn_univ.mpr ha))).comp
    (Et.lcEquiv W A).symm.bijective

lemma finite_H [IsAlgClosed k] [IsFinite f] [Finite A]
    (pb : IsPullback l q f u) (hz : IsStrictCenter (z default)) :
    Finite (Et.cohom A W 0) :=
  have : Finite (Slots f (z ≫ u)) := finite
  Finite.of_injective _ (coords_bijective A pb hz rfl).1


private def readMap {I : Type*} (n : ℕ) (p : I → I) :
    (I → ZMod n) →+ (I → ZMod n) :=
  AddMonoidHom.pi (fun i => Pi.evalAddMonoidHom _ (p i))

private lemma tr_read {I : Type*} [Finite I] (n : ℕ) (p : I → I) :
    ztr n (readMap n p) = (Nat.card {i // p i = i} : ZMod n) := by
  classical
  have := Fintype.ofFinite I
  rw [ztr_pi, Nat.card_eq_fintype_card]
  change ∑ i : I, (Pi.single i 1 : I → ZMod n) (p i) = _
  simp [Pi.single_apply, Fintype.card_subtype]


lemma zfree [IsAlgClosed k] [IsFinite f]
    (pb : IsPullback l q f u) (hz : IsStrictCenter (z default)) (n : ℕ) :
    ZFree n (Et.cohom (ZMod n) W 0) :=
  have : Finite (Slots f (z ≫ u)) := finite
  (zfree_pi _ _).of_equiv
    (AddEquiv.ofBijective _ (coords_bijective _ pb hz rfl)).symm

lemma trace [IsAlgClosed k] [IsFinite f]
    (pb : IsPullback l q f u) (hz : IsStrictCenter (z default)) (e : z ≫ u = x)
    {a : V ⟶ V} {b : T ⟶ T} {r : W ⟶ W} {σ : k →+* k}
    [IsIso (Sp.map σ)]
    (ha : r ≫ l = l ≫ a) (hb : r ≫ q = q ≫ b) (hs : z ≫ b = Sp.map σ ≫ z)
    (n : ℕ) :
    ztr n ((Et.pull (ZMod n) r).H 0) = (Nat.card (Hits f x a σ) : ZMod n) := by
  let g := within pb e
  let h (i) := inv (Sp.map σ) ≫ g i ≫ r
  have fst (i) : g i ≫ l = i.val := pb.lift_fst ..
  have snd (i) : g i ≫ q = z := pb.lift_snd ..
  have over (i) : h i ≫ q = z := by
    unfold h
    rw [Category.assoc, Category.assoc, hb, ← Category.assoc (g _), snd, hs, IsIso.inv_hom_id_assoc]

  let p : Slots f x → Slots f x := fun i =>
    ⟨h i ≫ l, by rw [Category.assoc, pb.w, ← Category.assoc, over, e]⟩
  have lift (i) : g (p i) = h i := pb.hom_ext (fst _) ((snd _).trans (over _).symm)
  have : Finite (Slots f x) := finite
  refine (ztr_conj (zfree pb hz n) (coords_bijective _ pb hz e) (g := readMap n p) ?_).trans ?_
  · intro c
    funext i
    change readOut _ (g i default) _ = readOut _ (g (p i) default) c
    rw [read_pull, lift]
    unfold h
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Subsingleton.elim (inv (Sp.map σ) default) default]
  rw [tr_read]
  refine congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight (fun i => ?_)))
  rw [Subtype.ext_iff]
  change h i ≫ l = _ ↔ _
  unfold h
  rw [Category.assoc, Category.assoc, ha, ← Category.assoc (g _), fst, IsIso.inv_comp_eq]


end Slot
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
