module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FrameFamily

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Restriction of formal expansions to the invertible locus
-/

open PowerSeries Matrix

namespace ArcCoordinates

variable {K L : Type} [Field K] [Field L] {Y : Type*} {I n : Type}

def cut (w : ArcCoordinates K L Y I) (P : Y → Prop) (h : P w.here) : ArcCoordinates K L {y // P y} I :=
  { w with x := fun y => w.x y.val, here := ⟨_,h⟩ }

variable {w : ArcCoordinates K L Y I} {P : Y → Prop} {h : P w.here} {a : I → K}

def ArcPoint.uncut {σ : K →+* L} (d : (w.cut P h).ArcPoint a σ) : w.ArcPoint a σ :=
  ⟨d.s,d.y.val,d.on_arc⟩

variable [CharZero K] [Fintype I]
variable {g : Y → Matrix n n L} {dg : I → Y → Matrix n n L}

lemma MatrixExpansion.cut (c : w.MatrixExpansion g dg) :
    (w.cut P h).MatrixExpansion (fun y => g y.val) (fun i y => dg i y.val) := by
  intro i j a
  obtain ⟨p,dp,hp⟩ := c i j a
  exact ⟨p,dp,fun σ s => (hp.along σ s).pull ArcPoint.uncut,
    fun i σ s => (hp.deriv i σ s).pull ArcPoint.uncut,hp.chain⟩

lemma MatrixExpansion.expand (c : w.MatrixExpansion g dg) (hw : (w.cut P h).Wide) {G dG}
    (t : (w.cut P h).ArcMatrix a (fun y => g y.val) (fun i y => dg i y.val) G dG) (σ) (s : σ ∈ w.picks) :
    MatrixSpecialization σ (fun d : w.ArcPoint a σ => d.s) G (fun d => g d.y) := by
  obtain ⟨_,_,b⟩ := c.arcMatrix a
  rw [(t.spec _ w.member).eq ((b.spec _ w.member).pull ArcPoint.uncut) (hw a) (fun _ => rfl)]
  exact b.spec σ s

end ArcCoordinates
