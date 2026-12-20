module

public import OAI.NumberTheory.EllipticRank.Ambient.Playhouse
public import OAI.NumberTheory.RankCircuits.Rectangle.Boot

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX

set_option synthInstance.maxSize 4096

section Relabel
variable {G : Scale} {K : Sig G} {P P' : NSA.Obj.{0}}
  {m : HFinset P} {m' : HFinset P'}
  [G.Light m] [G.Light m'] {d d' : G.R}

abbrev gaugeLike
    (g : QGauge G P m d K)
    (f : P' → P)
    (h : P'=P) (hf : ∀ x, f x = itransport P' P h x)
    (marks : ∀ x, x ∈ m' ↔ f x ∈ m)
    (e : d'=d) :
    QGauge G P' m' d' K where
  C := g.C
  H := g.H
  red p := g.red (f p)
  legal_red := by
    have : Legal f := by
      rw [funext hf]
      legal
    legal
  depth_nonneg := e.symm ▸ g.depth_nonneg
  free_red mp _ _ := by rw [e]; exact g.free_red ((marks _).mp mp) _
  red_off mp _ U := g.red_off (mt (marks _).mpr mp) U
  red_carries p := g.red_carries (f p)
  δ := g.δ
  δ_nonneg := g.δ_nonneg
  lip := g.lip
  lip_nonneg := g.lip_nonneg
  ht := g.ht
  ht_isWeight := g.ht_isWeight
  ht_change := g.ht_change
  ht_grade := by
    subst P' d'
    have : f = fun x => x := by
      rw [funext hf]
      funext x
      standardize; rfl
    subst f
    have : m' = m := by
      standardize with marks
      exact Finset.ext marks
    subst m'
    exact @g.ht_grade

end Relabel

namespace Playhouse
variable (z : Playhouse) (v : View)
open FQ

@[internal] def label (p : HPrime) : (z.input v).P := ★(p)

set_option allowUnsafeReducibility true
attribute [local reducible] FQ.Input.marks FQ.Input.D frameOf snapshot sceneOf

theorem label_mem (p : HPrime) :
    p ∈ (z.raw v).primes ↔ z.label v p ∈ (z.input v).marks := by
  pstd; rfl

theorem D_eq : (z.input v).D = 2*(z.raw v).bar := by pstd; rfl

theorem depth_eq :
    (z.raw v).G.res (z.input v).D = 2*(z.raw v).B := by
  rw [z.D_eq]
  unfold Params.B
  rw [Scale.res_mul, Scale.res_ofNat] <;> trop

instance fin : HFinite z.sound.L := z.sound.fin
instance ne : Nonempty z.sound.L := z.sound.nonempty
instance test : Testable z.sound.L := z.sound.test_L

instance light_r : StageSize.R.Light z.sound.primes := (z.raw .mid).r_small
instance light_u : StageSize.U.Light z.sound.primes := (z.raw .mid).small

instance primes_light : (z.raw v).G.Light (z.raw v).primes := (z.raw v).g_small

instance marks_light : (z.input v).G.Light (z.input v).marks := (z.input v).marks_light

instance : (z.showing .high).Airy := z.airy _
instance : (z.input .high).G.Light (z.input .high).marks := z.marks_light _
instance : (z.raw .high).G.Light (z.raw .high).primes := z.primes_light _
instance : (z.showing .mid).Airy := z.airy _
instance : (z.input .mid).G.Light (z.input .mid).marks := z.marks_light _
instance : (z.raw .mid).G.Light (z.raw .mid).primes := z.primes_light _

instance : StageSize.floorG.Light z.sound.primes := z.finish.g_small

abbrev gauge :
    QGauge (z.raw v).G hPrimes (z.raw v).primes (2*(z.raw v).B) (z.input v).sig :=
  gaugeLike (z.fuel v).toQGauge (z.label v) (by pstd; rfl) (by pstd; intro; rfl)
    (z.label_mem v) (z.depth_eq v).symm

abbrev pairing :
    Low.Pairing (z.gauge v).C (z.gauge v).H (@(z.gauge v).red) (@(z.gauge v).ht) where
  cold := (z.fuel v).compiler.cold
  hot := (z.fuel v).compiler.hot
  price := (z.fuel v).compiler.price
  reduce := by
    intro I P d a g p U ig la lp fast
    exact (z.fuel v).compiler.reduce g (z.label v ∘ p) ig la (by unfold Function.comp; legal) fast

-- Test inference and automation after unpacking.
example : HFinite (z.raw v).L := inferInstance
example : Testable (z.raw v).L := inferInstance
example : (z.raw v).r.Light (z.raw v).primes := inferInstance
example : Testable (z.input v).loc := inferInstance
example : (z.showing v).Airy := inferInstance
example : (z.gauge v).H.Rolls := inferInstance
example : Legal (@(z.gauge v).red) := by legal

example : (ScaleSeq.EjS 50).Light z.sound.primes := inferInstance
example : (z.raw .high).G.Light (z.raw .high).primes := inferInstance
example : (z.input .high).G.Light (z.input .high).marks := inferInstance
example : (z.showing .high).Airy := inferInstance
example : (z.gauge .high).H.Rolls := inferInstance
example : Legal (@(z.gauge .high).red) := by legal

theorem δ : (z.gauge v).δ = v.level.res ((ScaleSeq.Ej 15)⁻¹) := by
  change (z.fuel v).δ = (z.input v).G.res _
  rw [(z.fuel v).δ_eq, (z.input v).d_eq, (z.coin v).1]

theorem lip : (z.gauge v).lip = v.level.res (ScaleSeq.Ej 16) := by
  change (z.fuel v).lip = (z.input v).G.res _
  rw [(z.fuel v).lip_eq, (z.coin v).2]

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
