module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassTrade
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassPushBound
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassBound

/-!
# Trade by a radicial push

Given f finite flat of constant rank and radicial, an input class A with
charge pulled from the target, and a test scheme S mapping to the source,
compare

* pull of A to S,
* pull of f_* A to S.

The slab S ×_Y X is a nil thickening of S, allowing estimation of bounds
after a fixed shift, and Euler comparison with a neutral correction.
-/

open CategoryTheory Limits Filter OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.TC

variable {S X Y Z : Scheme.{0}} {k : Type} [Field k]
    [EtIntegralBC.{0}] [EtIntegralBC.{1}]

private lemma retract {p : Z ⟶ S} [UniversallyInjective p] (hp : p.TCFinite)
    (j : S ⟶ Z) (e : j ≫ p = 𝟙 _)
    (π : S ⟶ Sp k) [IsProper π] {L : S.Line} (pol : L.Polarized) :
    ∀ᶠ c in atTop, ∀ {A : Z.TC} {g : S.Gerb}, A.Charge (p.gerbMap g) →
      Trade π L c g (j.tcMap A) (p.tcPush A) (p.tcPush 1) := by
  have := hp.finite
  have : IsClosedImmersion j :=
    have : IsClosedImmersion (j ≫ p) := by rw [e]; infer_instance
    .of_comp j p
  have : Surjective j :=
    ⟨fun z => ⟨p z,p.injective (by rw [← Hom.comp_apply, e]; rfl)⟩⟩
  have cancel (U : S.TC) : j.tcMap (p.tcMap U) = U := by rw [← comp_tcMap, e, id_tcMap]
  obtain ⟨x,_,nil⟩ := bound_nil (pol.pull p) j
  obtain ⟨y,_,push⟩ := hp.bound (pol.pull p) pol Nat.zero_lt_one (by rw [pow_one])
  filter_upwards [eventually_ge_atTop (x+y)] with c hc A g h
  have pre : (j.tcMap A).Charge g := by
    have a := h.pull j
    rwa [← Hom.gerbMap_comp, e, gerbMap_id] at a
  have neu {U : S.TC} (hu : U.Charge g⁻¹) : (p.tcMap U * A).Neutral := by
    simpa [Neutral] using (hu.pull p).mul h
  refine ⟨pre,h.push hp,neutral_one.push hp,?_,?_⟩
  · intro U b hu bd
    rw [← hp.proj']
    refine (push (nil (b := b) (neu hu) ?_) (d := b+x) (by simp)).mono (by omega)
    rw [map_mul, cancel, ← MonoidHom.comp_apply, ← Hom.comp_lineMap, e]
    simpa using bd
  · intro U hu
    have n : (U * j.tcMap A).Neutral := by simpa [Neutral] using hu.mul pre
    rw [← hp.proj', ← hp.proj', mul_one,
      hp.euler π (neu hu), hp.euler π (n.pull p)]
    exact euler_nil _ j (neu hu) (n.pull p) (by rw [cancel, map_mul, cancel])

public lemma trade_radicial [Nonempty S] {f : X ⟶ Y} [UniversallyInjective f]
    (hf : f.TCFinite) (i : S ⟶ X) (q : S ⟶ Y) (w : i ≫ f = q)
    (π : S ⟶ Sp k) [IsProper π] {L : S.Line} (pol : L.Polarized) :
    ∀ᶠ c in atTop, ∀ {A : X.TC} {g : Y.Gerb}, A.Charge (f.gerbMap g) →
      Trade π L c (q.gerbMap g)
        (i.tcMap A) (q.tcMap (f.tcPush A)) (q.tcMap (f.tcPush 1)) := by
  have sq := IsPullback.of_hasPullback f q
  let j := sq.lift i (𝟙 S) (by rw [w, Category.id_comp])
  have := MorphismProperty.of_isPullback (P := @UniversallyInjective) sq inferInstance
  filter_upwards [retract (hf.pull sq) j (sq.lift_snd ..) π pol] with c hc A g h
  rw [← show j ≫ _ = i from sq.lift_fst .., comp_tcMap,
    hf.bc sq, hf.bc sq, map_one]
  apply hc
  rw [← Hom.gerbMap_comp, ← sq.w, Hom.gerbMap_comp]
  exact h.pull _

end AlgebraicGeometry.Scheme.TC
