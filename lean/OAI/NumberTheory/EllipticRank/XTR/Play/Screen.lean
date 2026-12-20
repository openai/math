module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Fits
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Project
public import OAI.NumberTheory.EllipticRank.XTR.Stack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Dither

def tilt (G : Scale) [Deep G] : Tilt G :=
  ⟨QN 509800000,by trop,by xtrop +cash⟩

@[scoped trop_trigger Tilt.B] theorem tilt_B :
    (tilt G).B = G.res (Q 509800000) := rfl

theorem col : pound.Mod (hcard (tilt G).Col) := by
  rw [hcard_hFin]; dsimp [tilt,Tilt.m]; xtrop +cash

scoped instance : ledgerD.Small (tilt G).Col :=
  Scale.small_hFin (by dsimp [tilt,Tilt.m]; xtrop +cash)

class Cloudy (I : NSA.Obj.{0}) : Prop where
  fits : Fits I

scoped instance {I : NSA.Obj.{0}} [Cloudy I] : Cloudy ((tilt G).Hand I) :=
  ⟨Cloudy.fits.arr col⟩

scoped instance {I : NSA.Obj.{0}} [Cloudy I] [HFinite I] :
    Testable ((tilt G).Hand I) := Cloudy.fits.test

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {s : Tray (room Ω pos)}

/-- Dither available given packing. -/
theorem screen [Cloudy Ω]
    (pack : s.Packed (peak G)) (big : (tilt G).B⁻¹ ≺ₐ[peak G] s.share) :
    Nonempty (Projector (peak G) s (tilt G)) := by
  have : Cloudy (Half Ω) := ⟨fits_bit.prod Cloudy.fits⟩
  have : Cloudy (Draw Ω) := ⟨Cloudy.fits.prod Cloudy.fits⟩
  have row : pound.Mod (hcard (tilt G).Row) := by
    rw [hcard_hFin]; dsimp [tilt,Tilt.m]; xtrop +cash
  have : Testable (tilt G).Mat := ((fits_bit.arr row).arr col).test
  exact pack.project _ big

/-- Requirement on the fixed space (for vertical transport). -/
structure Solid (O V : C.Obj) : Prop where
  stack : Stack O V
  mass : ¬ledgerD.Tiny V.dim.val

theorem Solid.project {O} (h : Solid O V) (P : Projector (peak G) s (tilt G))
    (big : (tilt G).B⁻¹ ≺ₐ[peak G] s.share) :
    Solid O P.screen.obj := by
  refine ⟨(h.stack.power _).sector _,?_⟩
  unfold Tray.share at big
  rw [room_mass] at big
  xrtrop only [h.mass,P.error,P.codec.many,big,pos,(tilt G).MB]

end OAI.NumberTheory.RankCircuits.XTR.Player
