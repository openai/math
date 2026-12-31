module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Cutting
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Trace

/-!
# Through a point of the paired scan
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

open Projector

variable {t : Twin} {ι : Type} [Fintype ι] {d : ι → ℕ} {s : Lab.Stencil ι t.face}
variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
variable (W : u.Awake t.face (joint r)) (v : JointWord a t)
variable (p : Tracer a t d s) (q : Tracer o t d s)
variable (z : Probe.Line ℚ d)
variable (n : Mint (mirror e t))

variable [CanvasLaw]

/-- Transplanted right spotlight frame. -/
abbrev Spun :=
  Light.Frame (light q (back n)) (glowing p (front (plugged t u) n))
    ((logbook a t).post (e.pass t.face (joint r)).h)

/-- Right spotlight frame transplanted; a point value agrees along a strip. -/
def Lace (y : DrawHere o t (back n)) : Prop :=
  ∃ (hz : (coreFilm p).live (trunk v) z)
    (hz' : (coreFilm q).live (trunk (W.echo v)) z)
    (f : Spun (u := u) p q n)
    (d : (bridge e t).Band) (b : Strip d (sap p v z) (sap q (W.echo v) z))
    (ok : Holds (ocean a t) (sap p v z)),
    (f.iso _ z hz).hom ≫ payment (plugged t u) n b ok =
      (Light.trace (light q (back n)) z).map (carried v W).hom ≫
        ((barkFrame q y).iso _ z hz').hom

variable (a₀ : Polished a t) (o₀ : Polished o t) (g₀ : Timber a t)
    (c : s.Covers t.face.cone) (h : (atelier a t).High p)
    (m : n.Good 1)
include W a₀ o₀ g₀ c h m

private theorem over_point
    (x : DrawHere a t (front (plugged t u) n))
    (f : Spun (u := u) p q n) (hz : (coreFilm p).live (trunk v) z) :
    ∃ j : Light.trace (light p (front (plugged t u) n)) z ≅
        (e.pass t.face (joint r)).h ⋙ Light.trace (light q (back n)) z,
      j.hom.app _ ≫ (f.iso _ z hz).hom = ((barkFrame p x).iso _ z hz).hom :=
  trace_point (A := (jointDock a t).scene) (D := (jointDock o t).D)
    (m := .direct) (f := cutting a t) a₀.choose_spec.ready g₀
    c m.metal (glowing_positive _ h (front (plugged t u) n))
    (shines p a₀ (good_front (plugged t u) m))
    (shines q o₀ (good_back m)) W.runs (barkFrame p x) f _ _ hz

variable {σ : Strait t}

theorem window_pair
    (x : DrawHere a t (front (plugged t u) n))
    (y : DrawHere o t (back n))
    (wide : σ.Wide (costAt p v z))
    (eq : costAt q (W.echo v) z = costAt p v z)
    (l : Lace W v p q z n y) :
    ∃ (X : Visit σ v (front (plugged t u) n))
      (Y : Visit σ (W.echo v) (back n)),
      Calculates W _ n X Y ∧ X.p = slot p z ∧ Y.p = slot q z := by
  obtain ⟨hz,hz',f,_,b,ok,h'⟩ := l
  obtain ⟨j,hj⟩ := over_point W v p q z n a₀ o₀ g₀ c h m x f hz
  have hx := (trunk_live p v z).mpr hz
  have hy := (trunk_live _ _ _).mpr hz'
  let X : Visit σ v _ := ⟨good_front (plugged t u) m,x,_,wide,hx⟩
  have wo : σ.Wide (costAt q (W.echo v) z) := eq.symm ▸ wide
  let Y : Visit σ (W.echo v) _ := ⟨good_back m,y,slot q z,wo,hy⟩
  obtain ⟨i,e⟩ := paste_trace (F := (e.pass t.face (joint r)).h)
    (l := X.win.look) (r := Y.win.look) (carried v W).hom
    X.win.center Y.win.center (expose p (front (plugged t u) n) z) (expose q (back n) z)
    (payment (plugged t u) n b ok) (f.iso _ z hz)
    (barkFrame_iso p _ _ x hx) (barkFrame_iso q _ _ y hy) h' j hj
  exact ⟨X,Y,⟨eq,i,_,b,ok,e⟩,rfl,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
