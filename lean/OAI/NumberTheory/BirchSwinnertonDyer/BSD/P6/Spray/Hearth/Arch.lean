module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth.Fibre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Orientation

/-!
# Oriented fibre trivializations

We verify orientation of the product chart w.r.t. complex orientations
(the chart need not be holomorphic), in the chosen structure on the vertical torus.
This will let us use a single calibration sign per weight.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open BSD.Common Filter _root_.Topology Topology
open scoped BSD.Common.Analytic
open Esis Edge Garden

namespace Hearth

variable {D t : ℕ}

theorem bend_preserves (x : HolPlane t) (hx : 0 < x.1.im) :
    (Salon (HolPlane t)).orientation.PreservesAt
      (Salon (HolPlane t)).orientation bend x := by
  have hx₀ : 0 < ((Complex.I,0) : HolPlane t).1.im := by simp
  have h : (Salon (HolPlane t)).orientation.PreservesAt
      (Salon (HolPlane t)).orientation bend (Complex.I,0) := by
    rw [Scene.orientation_salon]
    refine ⟨(bend_iso _ hx₀).choose_spec.smooth,?_⟩
    erw [D_bend (t := t)]
    exact Axis.preserves_id _
  exact h.propagate high_connected hx₀ bend_iso x hx

private theorem cancel {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Stage X} {B : Stage Y} {C : Stage Z}
    {a : A.Orientation} {b : B.Orientation} {c : C.Orientation}
    {f : X → Y} {g : Y → Z} {x}
    (hf : a.PreservesAt b f x) (hg : a.PreservesAt c (g ∘ f) x) :
    b.PreservesAt c g (f x) := by
  obtain ⟨s,hs⟩ := hf.localIso
  have hg' : a.PreservesAt c (g ∘ f) (s (f x)) := hs.eq.symm ▸ hg
  refine ((hf.symm hs).trans hg').congr ?_
  filter_upwards [hs.right] with y hy using congrArg g hy

variable [Tall D] (r : ℚ →+* ℂ) (M : Label D)

/-- Our phase-marked product chart is positive. -/
theorem ch_preserves (x : ℂ × Jar t) (hx : 0 < x.1.im) :
    ((Salon ℂ).orientation.prod (cellar t).orientation).PreservesAt
      ((vine D t).scene r).orientation (Function.uncurry (ch r M)) x := by
  obtain ⟨y,rfl⟩ := productChart_surjective x
  rw [← Scene.orientation_prod]
  refine cancel (productChart_iso y).choose_spec.preservesAt ?_
  refine Stage.Orientation.SignedAt.congr ?_
    (productChart_trans M (book D t r) (fun z v _ => (book_ch r M (z,v)).symm) y hx).symm
  exact (bend_preserves y hx).trans
    ((book D t r).iso M (bend y) hx).choose_spec.preservesAt

variable {r M} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Positive window in the upper half-plane giving a single-valued chart. -/
structure Sill (r : ℚ →+* ℂ) (M : Label D) (a : Axis E) where
  param : E → ℂ
  high (x) : 0 < (param x).im
  preserves : a.room.Preserves (Salon ℂ).orientation param
  inj : Function.Injective (rootPt r M ∘ param)

theorem exists_sill (r : ℚ →+* ℂ) (M : Label D) (a : Axis E)
    (hd : 2 = Module.finrank ℝ E) (z : ℂ) (hz : 0 < z.im) :
    ∃ w : Sill r M a, w.param 0 = z := by
  obtain ⟨g,hg⟩ := local_rootPt r M hz
  have hs : {y : ℂ | 0 < y.im ∧ g (rootPt r M y) = y} ∈ 𝓝 z :=
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).and hg.left
  obtain ⟨p,hp,hpres,hzero,hr⟩ :=
    (Salon ℂ).orientation.exists_window a hs (Complex.finrank_real_complex.trans hd)
  refine ⟨⟨p,fun x => (hr ⟨x,rfl⟩).1,hpres,?_⟩,hzero⟩
  intro x y e
  exact hp.inj <| (hr ⟨x,rfl⟩).2.symm.trans ((congrArg g e).trans (hr ⟨y,rfl⟩).2)

namespace Sill

variable {a : Axis E} (w : Sill r M a)

def lower (x : E) := rootPt r M (w.param x)

def upper (x : E × Jar t) := ch r M (w.param x.1) x.2

lemma upper_lower (x : E × Jar t) :
    (foot D t).hom.app r (w.upper x) = w.lower x.1 :=
  foot_ch _ _ (w.high _) _

lemma lower_preserves :
    a.room.Preserves ((vine D 0).scene r).orientation w.lower :=
  fun x => (w.preserves x).trans (local_rootPt r M (w.high x)).choose_spec.preservesAt

lemma upper_preserves :
    (a.room.prod (cellar t).orientation).Preserves
      ((vine D t).scene r).orientation w.upper :=
  fun x => ((w.preserves x.1).prod ((cellar t).orientation.preserves_id x.2)).trans
    (ch_preserves r M _ (w.high x.1))

lemma lower_window :
    (Room E).Window ((vine D 0).scene r).toStage w.lower :=
  ⟨w.inj, fun x => (w.lower_preserves x).localIso⟩

lemma upper_window :
    ((Room E).prod (cellar t).toStage).Window ((vine D t).scene r).toStage w.upper := by
  refine ⟨?_,fun x => (w.upper_preserves x).localIso⟩
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  have e := congrArg ((foot D t).hom.app r) h
  rw [upper_lower, upper_lower] at e
  obtain rfl : x = y := w.lower_window.inj e
  exact Prod.ext rfl (inj_ch _ _ (w.high x) h)

lemma upper_image (x : E) (p : (vine D t).space.pt r) :
    (foot D t).hom.app r p = w.lower x ↔ ∃ u, w.upper (x,u) = p :=
  fiber_ch r M (w.high x) p

end Sill

end Hearth

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
