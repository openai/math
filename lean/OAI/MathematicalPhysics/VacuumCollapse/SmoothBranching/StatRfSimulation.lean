module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StageVertex.StatRfPorts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Wire
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor

/-!
# Raw vertex estimates for operators with radial leakage control

We transfer the estimates for quadratic and cubic vertices
from the standard torus case. Using a simulation, filtered vertices
factor exactly through those of a wider torus system. The adapters
preserve all the estimates needed here, including estimates of
negligibility when triangle inequalities fail. For linear estimates
and stability estimates, which can involve more than one snapshot, we use instead
the direct argument available in the general paint case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace StageVertex

open Stat Stat.Rf Micro Ultra
open Stat.Power (Radial Leak)
open scoped FastInstances

/-!
# Simulating torus systems

At an arbitrary snapshot in time, represent the nonlinear vertices of an atlas system
exactly via the vertices of a surrogate system with purely standard pseudo-
differential slots. The surrogate is allowed to depend on that time. We use
the shared bus lemma for all system slots simultaneously, and take the slot
paths to be constant in the surrogate, since only this snapshot is needed.
-/

section
open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {I J : Type} [Fintype I] [Fintype J] {a : Paint} {X : Indices}

structure Simulation (a : Paint) (s : Hy (Sys I X)) (t : Hy ℝ) extends Bus a I where
  r : Hy (Sys Y X)
  station : Station r
  Q [UIdx] (x y) : s.Q t x y = D (r.Q t (E x) (E y))
  T [UIdx] (x y z) : s.T t x y z = D (r.T t (E x) (E y) (E z))

private def slot (A : FOp 3 I J) : Slot I J :=
  ⟨fun _ => A, fun _ _ => 0⟩

theorem simulation [QTAPI] [a.Law] [Leak a]
    {s : Hy (Sys I X)} (h : Coat a s) (t : Hy ℝ) : Nonempty (Simulation a s t) := by
  obtain ⟨b, ⟨l, hl, el⟩, ⟨u, hu, eu⟩, ⟨v, hv, ev⟩, ⟨w, hw, ew⟩,
    ⟨z, hz, ez⟩⟩ :=
    ((Bus.read (h.L.ink t)).and ((Bus.read (h.U₀.ink t)).and ((Bus.read (h.U₁.ink t)).and
      ((Bus.write (h.V₀.ink t)).and (Bus.write (h.V₁.ink t)))))).exists_bus
  let r : Hy (Sys b.Y X) :=
    ⟨0, slot l, slot u, slot v, slot w, slot z, s.c₀, s.c₁, s.c₂, 0, 0, 0, 0, 0, 0, 0, 0⟩
  refine ⟨b, r, ⟨fun _ => hl, fun _ => hu, fun _ => hv, fun _ => hw, fun _ => hz,
    h.q₀, h.q₁, h.q₂, h.t₀, h.t₁, h.t₂⟩, ?_, ?_⟩
  · intro _ x y
    have eq (i j) : s.rawQ t i j = b.D (r.rawQ t (b.E i) (b.E j)) := by
      simp only [Sys.rawQ, el, eu, ev, ew, ez, LinearMap.add_apply, map_add, atom₂_apply]
      rfl
    simp only [Sys.Q, sym₂_apply, eq, map_smul, map_add]
  · intro _ x y a
    have eq (i j k) : s.rawT t i j k = b.D (r.rawT t (b.E i) (b.E j) (b.E k)) := by
      simp only [Sys.rawT, el, eu, ev, ew, ez, LinearMap.add_apply, map_add, atom₃_apply]
      rfl
    simp only [Sys.T, sym₃_apply, eq, map_smul, map_add]

end

/-!
# Raw estimates
-/

section

open Stat.Freq (N)

private theorem ext_fin {X Y Z : Type} {T U : Vertex X Y Z}
    {s t : Set (X × Y)} (hs : s.Finite) (ht : t.Finite)
    (h : InSupp s T) (g : InSupp t U)
    (e : ∀ x y, fire T x y = fire U x y) : T = U :=
  (h.mono Set.subset_union_left).ext (g.mono Set.subset_union_right) (hs.union ht)
    (by rintro k ⟨i,j⟩ _; simpa only [fire_unit, mat] using congrFun (e (unit i) (unit j)) k)

variable [Freq] {I : Type} [Fintype I] {a : Paint} {X : Indices}
    {s : Hy (Sys I X)} {t p q r : Hy ℝ}
    {A B C D : Hy (FOp 3 I I)}

namespace Simulation

variable (w : Simulation a s t)

private theorem vertex (i : Plug w.E p A) (j : Plug w.E q B) (k : Socket w.D C) :
    Ev (k.g ∘ₗ w.r.vertex wide.N t i.f j.f k.f ∘ₗ crossOp i.g j.g = s.vertex N t A B C) := by
  filter_upwards [i.eqn, j.eqn, k.eqn, i.fin, j.fin, i.gate.box, j.gate.box,
    Freq.huge.one_lt, wide.huge.one_lt] with _ hi hj hk fi fj bi bj hn hw
  obtain ⟨_, pi, ti⟩ := fi
  obtain ⟨_, pj, tj⟩ := fj
  refine ext_fin ((finite_fball _).prod (finite_fball _)) (pi.prod pj)
    (((bi.1.crossOp bj.1).comp _).comp _) (s.inSupp_vertex _ _ ti tj) fun x y => ?_
  rw [fire_post, fire_pre_cross, w.r.fire_vertex hw.le, s.fire_vertex hn.le]
  simp only [Sys.q, ports_apply, w.Q, hi, hj, hk]

private theorem cubic (i : Plug w.E p A) (j : Plug w.E q B)
    (k : Plug w.E r C) (l : Socket w.D D) :
    Ev (∀ x y z, l.g (l.f (w.r.c wide.N t (i.f (i.g x)) (j.f (j.g y)) (k.f (k.g z)))) =
      D (s.c N t (A x) (B y) (C z))) := by
  filter_upwards [i.eqn, j.eqn, k.eqn, l.eqn] with _ hi hj hk hl x y z
  simp only [Sys.c, ports_apply, w.T, hi, hj, hk, hl]

variable {o : Hy ℝ} [VertexAPI]

private theorem split (i : Plug w.E p A) (j : Plug w.E q B) (k : Plug w.E r C) (l : Socket w.D D)
    {cost : Hy ℝ} (h : SplitPrice p q r o
      (fun x y z => l.f (w.r.c wide.N t (i.f x) (j.f y) (k.f z))) cost) :
    SplitPrice p q r o (fun x y z => D (s.c N t (A x) (B y) (C z))) cost := by
  obtain ⟨Y, α, β, ha, hb, e⟩ := h
  refine ⟨Y, α ∘ₗ crossOp i.g j.g, l.g ∘ₗ β ∘ₗ onSnd Y k.g, ?_, ?_, ?_⟩
  · simpa only [mul_one] using ha.pre_cross i.gate.boxed i.gate.obd j.gate.boxed j.gate.obd
  · simpa only [one_mul, mul_one] using
      (hb.pre_snd k.gate.boxed k.gate.obd).post l.gate.boxed l.gate.obd
  · filter_upwards [w.cubic i j k l, e] with _ hc he x y z
    rw [fire_post, fire_pre_snd, fire_pre_cross, he]
    exact hc x y z

private theorem surrogate [Later] [QTAPI] : @RawNonlinear w.Y X wide w.r :=
  @Wire.nonlinear w.Y X _ wide _ _ wide_later _ w.station

end Simulation

variable [QTAPI] [a.Law]

private theorem lin_ink (h : Coat a s) (t : Hy ℝ) : InkOp a sharp 1 (s.lin N t) := by
  have g : InkOp a sharp 0 (lpLow (I := I) (N^2)) := .of_std Wire.capPass.zeroth
  unfold Sys.lin
  exact (g.comp (((h.smooth_H 0).ink t).comp g)).cong_order (by rw [zero_add, add_zero])

public theorem paint_raw [Leak a] [VertexAPI] [Later] (h : Coat a s) : Raw s where
  lin_sob t := (lin_ink h t).ord.bd
  lin_decay t := Leak.decay (lin_ink h t)
  lin_peak t p _ A g := by
    simpa only [Real.rpow_one] using ink_peak (lin_ink h t) g
      (Freq.huge.one_lt.mono fun hn u =>
        ((s.box_lin hn.le t).2.write (A u)).finSupp (finite_fball _)) le_rfl
  mask t _ _ _ _ _ _ _ _ ha hb hc := by
    obtain ⟨w⟩ := simulation h t
    obtain ⟨i⟩ := w.enc.plug ha
    obtain ⟨j⟩ := w.enc.plug hb
    obtain ⟨k, hk⟩ := w.dec.out hc
    have f := @RawNonlinear.mask _ _ wide _ w.surrogate
    have g := ((f t i.band j.band hk).pre_cross
      i.gate.boxed i.gate.obd j.gate.boxed j.gate.obd).post k.gate.boxed k.gate.obd
    simp only [mul_one, one_mul] at g
    exact g.congr (w.vertex i j k)
  peak t _ _ _ _ _ _ _ ha hb hc := by
    obtain ⟨w⟩ := simulation h t
    obtain ⟨i⟩ := w.enc.plug ha
    obtain ⟨j⟩ := w.enc.plug hb
    obtain ⟨k, hk⟩ := w.dec.full hc
    have f := @RawNonlinear.peak _ _ wide _ w.surrogate
    have g := ((f t i.band j.band (show Pass k.f from hk.symm ▸ Pass.id)).pre_cross
      i.gate.obd (i.peak le_rfl) j.gate.obd (j.peak le_rfl)).post k.gate.obd
    simp only [mul_one, one_mul] at g
    exact g.congr (w.vertex i j k)
  split t _ _ _ _ _ _ _ _ _ _ _ ha hb hc hd := by
    obtain ⟨w⟩ := simulation h t
    obtain ⟨i⟩ := w.enc.plug ha
    obtain ⟨j⟩ := w.enc.plug hb
    obtain ⟨k⟩ := w.enc.plug hc
    obtain ⟨l, hl⟩ := w.dec.out hd
    have f := @RawNonlinear.split _ _ wide _ w.surrogate
    exact w.split i j k l (f t i.band j.band k.band hl)
  c_peak t _ _ _ _ _ _ _ _ _ _ _ _ _ x y z ha hb hc bd hx hy hz := by
    obtain ⟨w⟩ := simulation h t
    obtain ⟨i⟩ := w.enc.plug ha
    obtain ⟨j⟩ := w.enc.plug hb
    obtain ⟨k⟩ := w.enc.plug hc
    obtain ⟨l, hl⟩ := w.dec.full .id
    have f := @RawNonlinear.c_peak _ _ wide _ w.surrogate
    have g := (l.gate.obd.mono bd).ap₁ (f t i.band j.band k.band bd
      (i.peak bd hx) (j.peak bd hy) ((k.gate.obd.mono bd).ap₁ hz))
    simp only [one_mul] at g
    have e := w.cubic i j k l
    have hlf : ∀ [UIdx], l.f = LinearMap.id := by intro u; exact congrFun hl u
    simp only [hlf] at e
    exact g.congr (e.mono fun he => he x y z)
  lin_tiny t := Mismatch.lin_tiny (Leak.decay (lin_ink h t))
  vertex_tiny t _ _ _ _ _ _ _ _ _ x ha hb hc he hx := by
    obtain ⟨w⟩ := simulation h t
    obtain ⟨i⟩ := w.enc.plug ha
    obtain ⟨j⟩ := w.enc.plug hb
    obtain ⟨k, hk⟩ := w.dec.annulus hc
    have f := @RawNonlinear.vertex_tiny _ _ wide _ w.surrogate
    have g := k.gate.tiny (narrow_fuzz (f t i.band j.band hk (he ∘ triangle_wide)
      (wide_mod (i.gate.cross j.gate hx))))
    exact .trans (.of_eq ((w.vertex i j k).mono fun he => LinearMap.congr_fun he.symm x)) g
  c_tiny t _ _ _ _ _ _ _ _ _ _ _ _ x y z ha hb hc hd he hx hy hz := by
    obtain ⟨w⟩ := simulation h t
    obtain ⟨i⟩ := w.enc.plug ha
    obtain ⟨j⟩ := w.enc.plug hb
    obtain ⟨k⟩ := w.enc.plug hc
    obtain ⟨l, hl⟩ := w.dec.annulus hd
    have f := @RawNonlinear.c_tiny _ _ wide _ w.surrogate
    have g := l.gate.tiny (narrow_fuzz (f t i.band j.band k.band hl (he ∘ quad_wide)
      (wide_mod (i.gate.moderate hx)) (wide_mod (j.gate.moderate hy)) (wide_mod (k.gate.moderate hz))))
    exact .trans (.of_eq ((w.cubic i j k l).mono fun he => (he x y z).symm)) g

  lin_mod t _ g₀ :=
    (h.stable_lin (t' := t) (by simp only [sub_self]; exact .zero) ⟨g₀, .refl _⟩).1
  q_mod t _ _ g₀ g :=
    (h.stable_q (t' := t) (by simp only [sub_self]; exact .zero)
      ⟨g₀, .refl _⟩ ⟨g, .refl _⟩).1
  c_mod t _ _ _ g₀ g k :=
    (h.stable_c (t' := t) (by simp only [sub_self]; exact .zero)
      ⟨g₀, .refl _⟩ ⟨g, .refl _⟩ ⟨k, .refl _⟩).1
  lin_fuzz t g₀ f := (h.stable_lin t ⟨g₀, f⟩).2
  q_fuzz t g₀ g e f := (h.stable_q t ⟨g₀, e⟩ ⟨g, f⟩).2
  c_fuzz t g₀ g k d e f := (h.stable_c t ⟨g₀, d⟩ ⟨g, e⟩ ⟨k, f⟩).2

end

end StageVertex
end

section
namespace Stat

open Micro
namespace Rf
public theorem mkRaw [QTAPI] [VertexAPI] : RawAPI := ⟨fun h => StageVertex.paint_raw h.coat⟩
end Rf

end Stat
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.mkRaw

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
