module
public import OAI.NumberTheory.EllipticRank.Low.Render
public import OAI.NumberTheory.EllipticRank.Low.Amounts

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}

namespace Portal
variable [C.Rolls] [D.Rolls]

variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : X ⟶ₕ Y} {f : x ⟶ₕ y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}

theorem Gentle.mono (h : b.Gentle) (m : a.Maps b F f) (e : F.Injective) :
    a.Gentle where
  roll hU k := by
    simpa only [← Hom.image_roll,e.preimage_image,(m.mono e).preimage_image]
      using m.preimage (h.roll (m.image hU) k)
  back hU k := by
    simpa only [Hom.preimage_back,e.preimage_image,(m.mono e).preimage_image]
      using m.preimage (h.back (m.image hU) k)

theorem Gentle.epi (h : a.Gentle) (m : a.Maps b F f) (e : F.Surjective) :
    b.Gentle where
  roll hV k := by
    simpa only [Hom.image_roll,e.image_preimage,(m.epi e).image_preimage]
      using m.image (h.roll (m.preimage hV) k)
  back hV k := by
    simpa only [← Hom.preimage_back,e.image_preimage,(m.epi e).image_preimage]
      using m.image (h.back (m.preimage hV) k)

theorem Gentle.obj (h : a.Gentle) (k : a.Matches U u) : k.obj.Gentle :=
  h.mono k.inc U.inc_injective
theorem Gentle.quo (h : a.Gentle) (k : a.Matches U u) : k.quo.Gentle :=
  h.epi k.proj U.proj_surjective

theorem Gentle.free (h : a.Gentle) (k : a.Matches U u)
    {B s M m} (d : t.Fix B s) (n : t.Span M m) (p : U.Free B M) :
    u.Free s m where
  nonneg := t.fix0.le d p.nonneg
  dim_roll r := by
    obtain ⟨R,hR⟩ := t.lift_fix r
    exact (h.roll k hR).dim.eq (((d.sub (hR.max t.fix0)).max t.fix0).times n)
      (p.dim_roll R)
end Portal
