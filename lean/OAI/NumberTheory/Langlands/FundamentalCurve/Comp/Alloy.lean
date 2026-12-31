module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate.Season

/-!
# Mating an external horizontal axis
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open Shutter Toric MDS
variable {B : Base} [Coherent B.R] (A C : B.R.Bundle)

lemma ambL_keeps (x : Shutter A.gen) (y : C.Cut) :
    (x.map (ambL A C)).Keeps (ambR A C y) := by
  apply keeps_of_split
  let p := Sb.pair A.gen C.gen
  refine ge_of_eq ?_
  change p.rect x.lit y ⊔ p.rect x.dim y = p.right y
  rw [←p.sup_rect,x.lit_sup_dim,p.top_rect]

lemma ambR_keeps (x : A.Cut) (y : Shutter C.gen) :
    (y.map (ambR A C)).Keeps (ambL A C x) := by
  apply keeps_of_split
  rw [inf_comm, inf_comm (dim _)]
  let p := Sb.pair A.gen C.gen
  refine ge_of_eq ?_
  change p.rect x y.lit ⊔ p.rect x y.dim = p.left x
  rw [←p.rect_sup,y.lit_sup_dim,p.rect_top]

lemma ambL_stable (a : MDS A.gen) (y) :
    (a.map (ambL A C)).Stable (ambR A C y) := by
  apply stable_of
  intro P x
  change rk (ambL A C (a.pkt P x) ⊓ ambR A C y) = a.rel x * _
  rw [amb_rk, a.rank, mul_assoc,(ambR A C).rk_apply]
  rfl

lemma ambR_stable (a : MDS C.gen) (x) :
    (a.map (ambR A C)).Stable (ambL A C x) := by
  apply stable_of
  intro P y
  change rk (ambR A C (a.pkt P y) ⊓ ambL A C x) = a.rel y * _
  rw [inf_comm,amb_rk,mul_comm,a.rank, mul_assoc,(ambL A C).rk_apply]
  rfl

lemma amb_cross (a : MDS A.gen) (c : MDS C.gen) :
    (a.map (ambL A C)).Cross (c.map (ambR A C)) :=
  fun _ _ => ambL_stable ..

variable {a : MDS A.gen} {b : BaseGeo A.gen} (fit : a.Fit b) (c : MDS C.gen)

def alloy (fit : a.Fit b) (c : MDS C.gen) : Mate (b.map (ambL A C)) where
  v := a.map (ambL A C)
  h := c.map (ambR A C)
  cross := amb_cross A C a c
  fv := fit.map _
  fh := ⟨fun _ => ambR_stable .., fun _ _ _ => ambL_keeps ..⟩

lemma alloy_joint {F} (v : Firm A a b F) (h : Fair C c) :
    Mate.Joint (A.tensor C) (alloy A C fit c) F := by
  intro i u y z hi hu hy hz
  convert (v.quoted hi hu hy).tensor ((h.quoted hz).reindex (fun P : Sites F => P.val))
    using 1
  · funext P
    change (a.map _).ray _ i u _ y ⊓ ambR A C (c.pkt _ z) = _
    rw [ray_map,amb_inf]
    rfl
  · funext P
    rw [mul_add]
    rfl

open Filter
variable [∀ v : B.R.Place, v.canSpec.Good] [NeedleAPI]

lemma alloy_weather {F} (v : Firm A a b F) (h : Fair C c)
    (sv : ∀ᶠ v : FinPlace F in cofinite, ∃ π, Slab A a b v π)
    (sh : ∀ᶠ v : FinPlace F in cofinite, HF C c v) :
    Nonempty (Reel.Weather (A.tensor C) (alloy A C fit c).reel F) := by
  refine ⟨Mate.season _ (alloy A C fit c)
    (v.map (carries_L A C)) (h.map (carries_R A C)) (alloy_joint A C fit c v h) ?_⟩
  filter_upwards [sv,sh] with v s t
  obtain ⟨_,k⟩ := s
  exact Mate.axis _ _ (k.map (carries_L ..)) (t.map (carries_R ..))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
