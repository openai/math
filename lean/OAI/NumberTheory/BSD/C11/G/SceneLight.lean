module
public import OAI.NumberTheory.BSD.C11.G.Lens
public import OAI.NumberTheory.BSD.C11.G.Scene
public import OAI.NumberTheory.BSD.C11.G.Agree
public import OAI.NumberTheory.BSD.C11.G.FrameLevel

/-! # Passing from frames to presentations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open ShaFiniteness Stage Palette.Window Paints

variable {C : Stage} [C.Full] {W : C.Obj}
variable {J : Type} [Fintype J]
variable {b : Wiring} {r : ℕ} {D : QColumn (J × Fin 2) W} {flip : Bool}

private lemma dom {R : (Palette.sheets W).Domain} (h : R ≤ D.domain) (z) :
    R ≤ (D.probe z).chart.domain := by rw [D.domain_probe]; exact h

private lemma win {R : (Palette.sheets W).Domain} (h : R ≤ D.domain) (z) :
    (D.chart.windows h).probe z = (D.probe z).chart.windows (dom h z) :=
  D.chart.probe_windows h z

namespace Seed
variable (s : Seed b r D)

/-- The associated presentations. -/
def present : Present (C.copies b.All W) (C.copies (Fin r) W) :=
  s.f.present (s.valid 0).exact

lemma mark (i j) :
    s.present.mark i j = (b.put W i j).map (s.f.mark i j) :=
  s.f.present_mark _ i j

lemma cross (i j) :
    s.present.cross i j = hit W (b.crossKey i j) :=
  s.f.present_cross _ i j

lemma graph_zero (β : Set.Ioc (0 : ℝ) 1)
    (ht : (D.copies (Fin r)).d ⊤ = 0) (i j) :
    let mix := (D.d ((Sheet.copies W b.All).pair (Sheet.copies W (Fin r)))).plane β
    mix.reg (s.present.graph i j) ∧ mix.dm (s.present.graph i j) = 0 := by
  refine QDegree.plane_zero _ _ (fun x => ?_)
  have h := s.valid x
  rw [win] at h
  rw [← D.d_probe]
  apply h.graph_zero (Sheet.copies W (Fin r)) (D.probe (broadcast J x)) (dom s.h _) i j
  · rw [D.copies_probe]
    exact s.zero _ _ _
  · rw [D.d_probe, QDegree.d_probe, ← QColumn.copies, ht, QHerm.eval_zero]

end Seed

namespace Scene
variable (s : Scene b r D flip)

/-- The associated presentations. -/
def present : Present (C.copies b.All W) s.Y :=
  s.f.present (s.valid 0).exact

lemma mark (i j) :
    s.present.mark i j = (b.put W i j).map (s.f.mark i j) :=
  s.f.present_mark _ i j

lemma cross (i j) :
    s.present.cross i j = hit W (b.crossKey i j) :=
  s.f.present_cross _ i j

variable {β : Set.Ioc (0 : ℝ) 1} {E : PlaneDegree β (C.copies b.All W).Cut}
variable (ag : ∀ x, Agrees ((D.copies b.All).probe (broadcast J x)) (E.pp (Herm.outer x)))

private lemma val (x) :
    s.f.Valid s.y ((D.probe (broadcast J x)).chart.windows (dom s.h _)) :=
  win s.h (broadcast J x) ▸ s.valid x

private lemma lv (x i j) :
    ∃ F, Level ((D.copies b.All).probe (broadcast J x))
      (((D.chart.windows s.h).probe (broadcast J x)).d s.y.expr)
      F (s.present.q i j) := by
  rw [win, ← D.copies_probe, Chart.windows_d]
  exact ⟨_, (s.val x).level _ (dom s.h _) i j⟩

private lemma slider (x i j) (hne : ¬(i = true ∧ j = false)) :
    Slider ((D.copies b.All).probe (broadcast J x))
      (s.present.q i j) s.present.base := by
  rw [← D.copies_probe]
  exact (s.val x).slider _ (dom s.h _) i j hne

include ag

lemma accord : Accord flip s.present E where
  bot := by
    rw [← E.reg_pp (Herm.outer 0)]
    exact (ag 0).reg (s.lv 0 true false).choose_spec.bot
  top := by
    rw [← E.reg_pp (Herm.outer 0)]
    exact (ag 0).reg (s.lv 0 true false).choose_spec.top
  slider i j hne := (s.slider (Plane.transverse flip i j) i j hne).extends_degree
    (fun _ => (ag _).reg) (fun _ => (ag _).d)
  degree i j := by
    let x := Plane.transverse flip i j
    have k := (s.lv x true false).choose_spec
    simp only [probeTrans, Present.base]
    rw [(ag x).d k.top, (ag x).d k.bot, (ag x).d (s.lv x i j).choose_spec.bot,
      ← D.copies_probe]
    exact (s.val x).degree _ (dom s.h _) i j (by rw [D.copies_probe]; exact s.zero i j)

lemma resolved {Ω : Type} [MeasurableSpace Ω] {z : Label s.Y.Cut Ω} {g : Ω → Plane}
    (score : s.Scored z g) (x) :
    ((s.accord ag).target.pp (Herm.outer x)).Resolved z (fun ω => (g ω).quad x) :=
  ((s.accord ag).agrees (Plane.outer_nonneg x) (ag x)
    (s.lv x true false).choose_spec).resolved (score x)

end Scene
end OAI.NumberTheory.BSD.C11.G
