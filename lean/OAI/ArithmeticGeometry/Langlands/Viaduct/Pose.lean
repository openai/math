module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Core
public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.WireLabel

/-!
# Compact motion in the joint position (P5, bridge_base)

`Pose` records two copies of the horizontal system M, identified with a shift g.
Also its scalar subsystem C, not moved. We aim to prove P5 bridge:comparison by an
abstract result in this setup, assuming in particular `Test` and `Sums` relative to C.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

variable {W : Ac.{0}} [Tensor W] {H L M C : WireSys W}
variable {Ω : Type} [TopologicalSpace Ω] (J : Joint H L Ω)
variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]

/-- Regular label on a positive wire in M. -/
structure Gauge (a : M.RightAct K) {X : W} (q : M.Label X K) : Prop where
  pos : 0 < M.mass X
  cell (k : K) {s : Set K} (hs : MeasurableSet s) :
    a.act k (q.cell s) = q.cell ((· * k⁻¹) ⁻¹' s)

/-- Horizontal identification in J: M embeds both high and low,
    with the low differing from the high by a compact shift.
    In particular the two agree on C. -/
structure Pose (c : C.Emb M) (i : M.Emb H) (j : M.Emb L)
    (a : M.RightAct K) (g : Ω → K) : Prop where
  gauge : ∃ X : W, ∃ q : M.Label X K, Gauge a q
  fixed (k : K) {X : W} (x : C.pred X) : a.act k (c x) = c x
  continuous : Continuous g
  shift (ω : Ω) {X : W} (x : M.pred X) :
    J.right ω (j x) = J.left ω (i (a.act (g ω) x))

namespace Pose

variable {J} {c : C.Emb M} {i : M.Emb H} {j : M.Emb L}
  {a : M.RightAct K} {g : Ω → K}

theorem agree (p : Pose J c i j a g) : J.Agree (i.comp c) (j.comp c) :=
  fun ω _ x => by rw [WireSys.Emb.comp_app, WireSys.Emb.comp_app, p.shift, p.fixed]

theorem shift_inv (p : Pose J c i j a g) (ω : Ω) {X : W} (x : M.pred X) :
    J.left ω (i x) = J.right ω (j (a.act (g ω)⁻¹ x)) := by
  rw [p.shift, a.act_act_inv]

theorem swap [IsTopologicalGroup K] (p : Pose J c i j a g) :
    Pose J.swap c j i a (fun ω => (g ω)⁻¹) :=
  ⟨p.gauge, p.fixed, p.continuous.inv, p.shift_inv⟩

end Pose
end OAI.ArithmeticGeometry.Langlands.Viaduct
