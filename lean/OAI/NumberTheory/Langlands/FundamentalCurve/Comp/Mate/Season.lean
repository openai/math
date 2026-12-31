module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Firm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.AxisContact

/-!
# Seasons on mated axes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open Toric Shutter MDS Reel

namespace Mate

section
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {b : BaseGeo X} (m : Mate b)

def loupe (i u y z P) := m.v.ray b i u P y ⊓ m.h.pkt P z

lemma sight {a : MDS X} (k : a.Fit b) (P t x) :
    k.spool.sight P t x = a.pkt (aim P t) x := by
  cases t
  · rfl
  · change a.pkt _ (a.w-(a.w-x)) = _
    rw [sub_sub_cancel]
    rfl

lemma beam (i u P t y) :
    m.reel.beamV i u P t y = m.v.ray b i u (aim P t) y := by
  rw [beamV,reel,sight,ray,BaseGeo.room, inf_assoc]

lemma spot (i u P y z) :
    m.reel.spot i u P y z = m.loupe i u y z P.s := by
  rw [spot_eq,beam]
  rfl

lemma ray (i u P y) : m.h.Stable (m.v.ray b i u P y) :=
  (m.cross.symm _ _).inf (m.fh.room ..)

lemma size (i u) :
    ∃ d, 0 ≤ d ∧ ∀ P, ∀ y ∈ Set.Icc 0 m.v.w, ∀ z ∈ Set.Icc 0 m.h.w,
      rk (m.loupe i u y z P) = y*z*d := by
  refine ⟨rk (b.room i u) / m.v.w / m.h.w, div_nonneg
    (div_nonneg (rk_nonneg _) m.v.pos.le) m.h.pos.le, ?_⟩
  intro P y hy z hz
  rw [loupe,inf_comm,(m.ray ..).share,MDS.ray,(m.fv.room ..).share,
    rel,rel,clip_eq _ hy.1 hy.2,clip_eq _ hz.1 hz.2]
  ring

end

variable {B : Base} [Coherent B.R] (A : B.R.Bundle) {b : BaseGeo A.gen}
  (m : Mate b) {F : LField}

lemma aim_over {P : Station} (p : P.Over F) (t) : (aim P t).Over F :=
  match t with
  | false => p
  | true => Site.over_infinity

variable [∀ v : B.R.Place, v.canSpec.Good]

lemma axis {v : FinPlace F} {π} (k : Slab A m.v b v π) (h : HF A m.h v) :
    AxisContact A m.reel v where
  switch P p t z l d _ := by
    obtain ⟨Q,q,n,far⟩ := exists_far v (aim_over p t)
    refine ⟨m.h.flip n z, sight m.fh .., h.clear.pair (aim_over p t) q n far z .., ?_⟩
    intros
    rw [beam]
    exact (m.ray ..).flip ..
  hor := by
    intro Q P q p t _ _ z z' zz l d _ low
    simp only [reel,sight]
    exact h.contact q (aim_over p t) zz low
  tri := by
    intro Q P q p _ c i u y e hi hu l d ld low
    rw [beam]
    exact k.tri m.fv q p c hi hu ld
      (fun _ _ nn lt => (beam ..).ge.trans (m.reel.beam_fan _ _ nn lt)) low
  full := by
    intro i u hi hu
    refine ⟨_,mul_nonneg (b.positive.le.trans hi.1)
      (mul_nonneg (div_nonneg hu b.pos.le) k.nonneg),?_⟩
    intro Q P q p t _ c y y' l d ld low
    rw [beam,beam]
    exact k.full m.fv q (aim_over p t) c hi hu ld low

/-- Joint price law over F. -/
def Joint (F : LField) :=
  ∀ ⦃i u y z⦄, i ≤ b.freq → 0 ≤ u → y ∈ Set.Icc 0 m.v.w → z ∈ Set.Icc 0 m.h.w →
  Quote A (fun P : Sites F => m.loupe i u y z P.val)
    (fun P => P.val.height * (i.hi*(m.v.w-y)+(m.h.w-z)))

variable [NeedleAPI]

open Filter in
def season (v : Firm A m.v b F) (h : Fair A m.h) (joint : Joint A m F)
    (g : ∀ᶠ v : FinPlace F in cofinite, AxisContact A m.reel v) :
    Weather A m.reel F where
  ok v := AxisContact A m.reel v
  good := g
  pixel _ _ _ _ :=
    (((v.pkt ..).inf (v.pkt ..)).inf ((h.rational ..).inf (h.rational ..))).inf (v.bin _)
  known := by
    intros
    rw [spot]
    exact ((v.pkt ..).inf ((v.age ..).inf (v.bin ..))).inf (h.rational ..)
  mass := by
    intro i u _ _
    obtain ⟨d,n,w⟩ := m.size i u
    refine ⟨d,n,fun P y hy z hz => ?_⟩
    rw [spot]
    exact w _ y hy z hz
  quote := by
    intro i u y z hi hu hy hz
    obtain ⟨c,w⟩ := (joint hi hu hy hz).bound
    refine ⟨c,fun P p => ?_⟩
    rw [spot,← mul_assoc]
    exact w ⟨P.s,p⟩
  no_loss := by
    intro v k P p _ _ _ _ _ pos
    exact k.no_loss p pos _ _
  coarse := by
    intro v k Q P q p _ c _ _ _ _ _ _ _ hi hu hs low cov
    exact k.coarse q p c hi hu hs low cov
  sharp k := k.sharp

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
