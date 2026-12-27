module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Coupon.Floss

/-!
# From bolts to fields: agreement over the mint open
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology


namespace Bolt
open Fabric

variable {X U : QP ℚ} {e : U ⟶ X} {P : Fabric X → Prop}

@[instance_reducible] def field : Bolt e P ⥤ Fabric X :=
  showBase ⋙ Tint.field

@[instance_reducible] def cloth : Bolt e P ⥤ Fabric U :=
  field ⋙ pulling e

variable {A B : Bolt e P} {x : U.space.All}

theorem cloth_lit (h : A.tag.lit) {v : U.space.All → ℂ} :
    (cloth.obj A).Valid v x ↔ AlgAt v x := by
  constructor
  · intro hv
    exact Lifted.rec (F := A.base.fabric) (u := e) (x := x)
      (motive := fun v _ => AlgAt v x)
      (fun k => ((A.trivial x h).mp k).comp e.hom)
      (fun _ eqn ih => ih.congr (EventuallyEq.symm eqn))
      (fun _ _ i j => i.add j)
      (fun hr _ ih => hr.mul ih) hv
  · intro hv
    have k : (cloth.obj A).Valid (1 : U.space.All → ℂ) x :=
      A.base.fabric.valid_rebase e ((A.trivial x h).mpr AlgAt.one)
    have m : (cloth.obj A).Valid (v * 1) x := (cloth.obj A).smul hv k
    exact (congrArg (fun v' : U.space.All → ℂ => (cloth.obj A).Valid v' x) (mul_one v)).mp m

theorem quiet (h : ¬ A.tag.lit) : (cloth.obj A).Null := by
  intro x v hv
  exact Lifted.rec (F := A.base.fabric) (u := e) (x := x)
    (motive := fun v _ => (v x : ℂ) = 0)
    (fun k => (A.blank x h k).self_of_nhds)
    (fun _ eqn ih => eqn.self_of_nhds.symm.trans ih)
    (fun _ _ i j => add_eq_zero_iff_eq_neg.mpr (i.trans (by rw [j, neg_zero])))
    (fun {r _} _ _ ih => mul_eq_zero_of_right (r x) ih) hv

theorem pack (A : Bolt e P) : (cloth.obj A).Pack := by
  by_cases h : A.tag.lit
  · rw [show cloth.obj A = plain U from Fabric.ext rfl .rfl .rfl
      (heq_of_eq (funext fun _ => funext fun _ => propext (cloth_lit h)))]
    exact ribbon_plain.pack
  · exact (quiet h).pack

theorem floss (e : U ⟶ X) (P) : Coupon.Floss (aces e P) e field :=
  ⟨fun _ _ _ _ _ h => (Short.short h).field, fun A => A.pack⟩

theorem cloth_map (f : A ⟶ B) (h : A.tag.lit) (x) (z : ℂ) :
    ((cloth.map f).atPt x z : ℂ) = (rest.map f).val x * z := by
  change Tint.pad (showBase.map f) (e.hom.allApp x) * z = _
  rw [Tint.pad, _root_.ite_eq_left (show _ ∈ (showBase.obj A).D from (A.mem x).mpr h)]
  rfl

end Bolt

namespace Tone
open Fabric

variable {U X : QP ℚ}

/-- Interpretation as actual trivial or zero bundles. -/
structure Played (S : Tone U ⥤ Fabric U) where
  ribbon (A) : (S.obj A).Ribbon
  inc (A) : S.obj A ⟶ plain U
  val {A B} (f : A ⟶ B) x v :
    ((inc B).atPt x ((S.map f).atPt x v) : ℂ) =
      f.val x * ((inc A).atPt x v : ℂ)
  on (A) : A.lit → IsIso (inc A)
  quiet (A) : ¬ A.lit → ∀ x, Subsingleton ((S.obj A).fiber x)

namespace Played
variable {S : Tone U ⥤ Fabric U} (R : Played S)
variable {A B C : Tone U}

def coord (A) (x) : (S.obj A).fiber x →ₗ[ℂ] ℂ := (R.inc A).atPt x

theorem val_eq (f : A ⟶ B) (x) (v) :
    R.coord B x ((S.map f).atPt x v) = f.val x * R.coord A x v :=
  R.val f x v

theorem bij (h : A.lit) (x) : Function.Bijective (R.coord A x) :=
  have := R.on A h
  (clean_iso (R.inc A)).bijective (R.ribbon A) ribbon_plain x

theorem inj (A : Tone U) (x) : Function.Injective (R.coord A x) := by
  by_cases h : A.lit
  · exact (R.bij h x).injective
  · exact fun _ _ _ => (R.quiet A h x).elim ..

include R

theorem iso_first {f : A ⟶ B} (h : Short A B C f.val) (x) :
    Function.Bijective ((S.map f).atPt x) := by
  by_cases ha : A.lit
  · refine ⟨fun u v m => R.inj A x (mul_left_cancel₀ (h.nonzero ha x) ?_),fun v => ?_⟩
    · rw [←R.val_eq f,←R.val_eq f, m]
    obtain ⟨u,r⟩ := (R.bij ha x).surjective ((f.val x)⁻¹ * R.coord B x v)
    exact ⟨u,R.inj B x (by rw [R.val_eq,r,mul_inv_cancel_left₀ (h.nonzero ha x)])⟩
  · exact ⟨fun _ _ _ => (R.quiet A ha x).elim ..,
      fun _ => ⟨0,(R.quiet B (ha ∘ h.iff.mpr) x).elim ..⟩⟩

theorem ses {f : A ⟶ B} {g : B ⟶ C} (h : (aces U).short f g) (x) :
    SES ((S.map f).atPt x) ((S.map g).atPt x) :=
  have iso := R.iso_first h x
  have ss := R.quiet C (Short.not h) x
  ⟨iso.injective,fun _ => ⟨0,ss.elim ..⟩,fun v => iff_of_true (ss.elim ..) (iso.surjective v)⟩

variable {e : U ⟶ X} {P : Fabric X → Prop}

/-- The tone model maps to the restricted fabric,
by inclusion in its padded fibers. -/
def em (a : Bolt e P) : (Bolt.rest ⋙ S).obj a ⟶ Bolt.cloth.obj a where
  atPt := R.coord a.tag
  valid' {v x} hv := by
    by_cases h : a.tag.lit
    · exact (Bolt.cloth_lit h).mpr ((R.inc a.tag).valid hv)
    · refine (Bolt.cloth.obj a).cong ((Bolt.cloth.obj a).zero x) ?_
      exact .of_forall fun y => show 0 = R.coord a.tag y (v y) by
        rw [(R.quiet _ h y).elim (v y) 0,map_zero]

def embed : (Bolt.rest (e := e) (P := P) ⋙ S) ⟶ Bolt.cloth where
  app := R.em
  naturality a b f := by
    refine Fabric.hom_ext fun x z => ?_
    by_cases h : a.tag.lit
    · rw [comp_atPt,LinearMap.comp_apply,comp_atPt,LinearMap.comp_apply]
      exact (R.val_eq (Bolt.rest.map f) x z).trans (Bolt.cloth_map f h x _).symm
    · rw [show z = 0 from (R.quiet _ h x).elim ..,map_zero,map_zero]

theorem clean (a : Bolt e P) : Clean (R.embed.app a) := by
  constructor
  · intro x v _ h
    exact h.mono fun y k => R.inj a.tag y (k.trans (map_zero _).symm)
  · intro x v hv
    by_cases h : a.tag.lit
    · have := R.on a.tag h
      exact (clean_iso (R.inc a.tag)).2 ((Bolt.cloth_lit h).mp hv)
    · exact ⟨0,(S.obj a.tag).zero x, ((Bolt.cloth.obj a).event hv).mono fun _ hy =>
        (map_zero (_ : (S.obj a.tag).fiber _ →ₗ[ℂ] _)).trans
          (Bolt.quiet h hy).symm⟩
end Played
end Tone


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
