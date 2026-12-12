module

import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Purity
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RepresentationSum
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieProduct
public import OAI.AlgebraicGeometry.ZilberPink.Period.Pair

/-!
# Purity under pairing
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Period QGrp Filter _root_.Topology PeriodBounds.MarkedSystems

attribute [local instance 100] LieRing.ofAssociativeRing

lemma sumRep_both {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {G H : QGrp} (f : G.Rep m) (g : H.Rep n) (x : G) (y : H) :
    (sumRep f g).rep (both x y) = glSum (f.rep x, g.rep y) := by
  change (sumRep f g (both x y)).val = _
  rw [sumRep_apply,fst_both,snd_both]
  rfl

namespace Purity

variable {D K : QGrp}

lemma Test.push {u : ℂˣ →* D} (t : Test u) (f : D.Hom K) (n : f.hom.comp u ≠ 1) :
    Test (f.hom.comp u) where
  ne := n
  regular := f.regular.comp t.regular
  gal σ z := by rw [MonoidHom.comp_apply, t.gal, f.gal]; rfl

lemma Extends.push {u : ℂˣ →* D} {d : D} (e : Extends u d) (f : D.Hom K) :
    Extends (f.hom.comp u) (f d) := by
  obtain ⟨g,r,b⟩ := e
  exact ⟨_,f.regular.comp r,fun t => by rw [Function.comp_apply,b,map_mul,map_mul,map_inv]; rfl⟩

variable {n : Type} [Fintype n] [DecidableEq n] {H J : Hall}
  {ρ : D.Rep n} {w : ℂˣ →* GL n ℂ}
-- qualify for clash with QGrp.Panel
local notation "Cloth" => PeriodBounds.MarkedSystems.Panel

lemma Clear.pull {V : Cloth 2 H n} (c : Clear ρ w V) (f : Pass J H) :
    Clear ρ w (V.pull f) where
  red := c.red
  regular := c.regular
  gal := c.gal
  wt s := c.wt (f.lift s)
  clearAt s E fin h := by
    have h' (a) : H.loc (f.lift s) a ∈ E := by rw [f.loc_lift]; exact h _
    have eqn (σ hσ) : (V.pull f).tr s s (loop h σ hσ) =
        V.tr (f.lift s) (f.lift s) (loop h' σ hσ) := by
      -- As SpreadDescent.Companion ArithmeticSystem.pull_wind
      change (V.toArithmeticSystem.pull f).tr .. = _
      erw [loop,ArithmeticSystem.pull_tr, Pass.sendLift, f.send_via]; rfl
    have r := c.clearAt _ _ fin h'
    constructor
    · intro σ hσ z hz; rw [eqn]; exact r.graded σ hσ z hz
    · intro u t
      obtain ⟨σ,hσ,z,d,a,b,e⟩ := r.escape u t
      exact ⟨σ,hσ,z,d,a,by rw [eqn]; exact b,e⟩

variable {m : Type} [Fintype m] [DecidableEq m] {τ : K.Rep m} {v : ℂˣ →* GL m ℂ}

def sumW (w : ℂˣ →* GL n ℂ) (v : ℂˣ →* GL m ℂ) :=
  glSum.comp (w.prod v)

lemma Graded.sum {g h z d k} (a : Graded ρ w g z d) (b : Graded τ v h z k) :
    Graded (sumRep ρ τ) (sumW w v) (glSum (g,h)) z (both d k) := by
  unfold Graded at *
  rw [sumRep_both]
  change Tendsto _ _ (𝓝 (glSum (w z,v z) * _))
  rw [← map_mul]
  refine ((regular_glSum.continuous_euclidean.tendsto _).comp (a.prodMk_nhds b)).congr ?_
  intro t
  change _ = glSum (w t,v t) * _ * (glSum (w t,v t))⁻¹
  rw [← map_mul,← map_inv,← map_mul]; rfl

lemma ClearAt.sum {V : ArithmeticSystem 2 H n} {Y : ArithmeticSystem 2 H m} {s E h}
    (a : ClearAt ρ w V s E h) (b : ClearAt τ v Y s E h) :
    ClearAt (sumRep ρ τ) (sumW w v) (V.sum Y) s E h where
  graded σ hσ z hz := by
    obtain ⟨_,d⟩ := a.graded σ hσ z hz
    obtain ⟨_,k⟩ := b.graded σ hσ z hz
    rw [ArithmeticSystem.sum_tr,dyad,map_glSum]
    exact ⟨_,d.sum k⟩
  escape u t := by
    by_cases hf : fst.hom.comp u = 1
    · have hs : snd.hom.comp u ≠ 1 := fun e => t.ne (MonoidHom.ext fun z =>
        QGrp.pair_ext (by
          rw [MonoidHom.one_apply,map_one]
          exact DFunLike.congr_fun hf z) (by
          rw [MonoidHom.one_apply,map_one]
          exact DFunLike.congr_fun e z))
      obtain ⟨σ,hσ,z,k,hz,g,n⟩ := b.escape _ (t.push snd hs)
      obtain ⟨d,r⟩ := a.graded σ hσ z hz
      refine ⟨σ,hσ,z,both d k,hz,?_,fun e => n ?_⟩
      · rw [ArithmeticSystem.sum_tr,dyad,map_glSum]; exact r.sum g
      · simpa only [snd_both] using e.push snd
    · obtain ⟨σ,hσ,z,d,hz,r,n⟩ := a.escape _ (t.push fst hf)
      obtain ⟨k,g⟩ := b.graded σ hσ z hz
      refine ⟨σ,hσ,z,both d k,hz,?_,fun e => n ?_⟩
      · rw [ArithmeticSystem.sum_tr,dyad,map_glSum]; exact r.sum g
      · simpa only [fst_both] using e.push fst

lemma Clear.sum {V : Cloth 2 H n} {Y : Cloth 2 H m}
    (a : Clear ρ w V) (b : Clear τ v Y) :
    Clear (sumRep ρ τ) (sumW w v) (V.sum Y) where
  red := red_pair a.red b.red
  regular := regular_glSum.comp (a.regular.prodMk b.regular)
  gal σ z := by
    change glSum (w (twist σ z),v (twist σ z)) = twist σ (glSum (w z,v z))
    rw [twist_glSum,a.gal,b.gal]
  wt s := by
    obtain ⟨_,r⟩ := a.wt s
    obtain ⟨_,t⟩ := b.wt s
    exact ⟨_,((regular_glSum.continuous_euclidean.tendsto _).comp (r.prodMk_nhds t)).congr
      (fun z => by
        change _ = glSum (w z,v z) * ((V.fiber s).sum (Y.fiber s)).action _
        rw [MHS.sum_action,← map_mul]; rfl)⟩
  clearAt s E fin h := (a.clearAt s E fin h).sum (b.clearAt s E fin h)

lemma pair {i j k : FI} {X : AffineSystem i} {Y : AffineSystem j} (hx : Purity X) (hy : Purity Y)
    (e : k ≃ i ⊕ j) : Purity (X.pair (k := k) Y e) := by
  obtain ⟨_,_,_,a⟩ := hx
  obtain ⟨_,_,_,b⟩ := hy
  let d := Period.duo X.H Y.H
  exact ⟨_,_,_,(a.pull d.left).sum (b.pull d.right)⟩
