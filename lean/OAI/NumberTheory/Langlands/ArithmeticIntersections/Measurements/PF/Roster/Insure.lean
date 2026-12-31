module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Stretch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Registrar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Insurance against color changes

There is a fixed cost for changing from zero color to unit color,
scaling linearly in color. This cost is independent of clock positions,
and zero for neutral ports.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac NNReal PrimeCentral
variable {B : Base} {N L M : Type}
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {X : Roster B N} {r : Account}

namespace Roster

open Analysis.Langlands

private lemma runs {C : Ac.{0}} [Tensor C] {A : Ports C} {good}
    (h : A.Good good) (c d) :
    Runnable good (A.paint c) (A.paint d) (fun _ : L => aid _) :=
  ⟨h,h,fun _ => (Runs.id A).recolor _ _⟩

variable (X) [Finite L]

private lemma gate_leaf (x : arena B) {a b}
    (h : Bundle.SlopesIn x a b) (s : ℝ) (c d : ℝ≥0) :
    X.generic.arrow (.leaf x s c) (.leaf x s d) (fun _ : L => aid _) ≤
      Probe.scalar (X.f.m * max (((c : ℝ) - d) * a) (((c : ℝ) - d) * b) : ℝ) := by
  have hr {I : Type} : Runnable (C := arena B) Bundle.BoundedSlopes
      (.leaf x 0 c) (.leaf x 0 d) (fun _ : I => aid _) :=
    runs (A := .leaf x 0 c) (fun _ => h.boundedSlopes) c d
  have e := X.generic.vert_arrow s (hr (I := L))
  change _ = X.generic.arrow (.leaf x (0+s) c) (.leaf x (0+s) d) _ at e
  rw [zero_add] at e
  rw [← e, ← X.generic.pull_arrow (hr (I := Unit)) (fun _ : L => ()), Probe.pull_const,
    X.generic.point_arrow (hr (I := Unit)), X.generic.vert_scalar]
  exact Probe.scalar_mono ((wExtend_mono (X.law.palette h c d)).trans (wExtend_coe _).le)

private abbrev gate (A : Ports (arena B)) (c d : ℝ≥0) : Probe X.generic.data L :=
  X.generic.arrow (A.paint c) (A.paint d) (fun _ => aid _)

private lemma gate_pair {A C : Ports (arena B)}
    (h : A.Good Bundle.BoundedSlopes) (k : C.Good Bundle.BoundedSlopes) (c d) :
    gate (L := L) X (A ⊗ₚ C) c d = gate X A c d * gate X C c d := by
  have e := X.generic.arrow_tensor (runs (L := L) h c d) (runs k c d)
  simp only [tMap_aid] at e
  exact e

private lemma gate_bound (A : Ports (arena B)) (h : A.Good Bundle.BoundedSlopes) (c d) :
    ∃ K : ℝ, (A.Good Bundle.Neutral → K = 0) ∧ ∀ (f : ℝ → ℝ) (t : ℝ≥0),
      gate (L := L) X (A.mapTime f) (t*c) (t*d) ≤ Probe.scalar (t * K : ℝ) := by
  induction A using Ports.induction with
  | one =>
    refine ⟨0,fun _ => rfl,fun f t => ?_⟩
    rw [mul_zero, EReal.coe_zero, Probe.scalar_zero]
    exact X.generic.arrow_one.le
  | leaf x s p =>
    have : ∃ a b, Bundle.SlopesIn x a b ∧ (Bundle.Neutral x → a = 0 ∧ b = 0) := by
      by_cases hx : Bundle.Neutral x
      · exact ⟨0,0,hx.slopesIn,fun _ => ⟨rfl,rfl⟩⟩
      · obtain ⟨a,b,k⟩ := h ()
        exact ⟨a,b,k,fun y => (hx y).elim⟩
    obtain ⟨a,b,k,hn⟩ := this
    refine ⟨X.f.m * max (((c : ℝ) - d) * a) (((c : ℝ) - d) * b),?_,?_⟩
    · intro ha; obtain ⟨rfl,rfl⟩ := hn (ha ()); simp
    · intro f t
      refine (gate_leaf X x k (f s) (t*c) (t*d)).trans ?_
      rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, mul_assoc, mul_assoc (t : ℝ),
        ← mul_max_of_nonneg _ _ (show 0 ≤ (t : ℝ) from t.prop),
        mul_left_comm (X.f.m : ℝ)]
  | pair A C ih ik =>
    have ha : A.Good Bundle.BoundedSlopes := fun i => h (.inl i)
    have hc : C.Good Bundle.BoundedSlopes := fun i => h (.inr i)
    obtain ⟨i,ni,hi⟩ := ih ha
    obtain ⟨j,nj,hj⟩ := ik hc
    refine ⟨i+j,?_,?_⟩
    · intro n
      rw [ni (fun i => n (.inl i)),nj (fun i => n (.inr i)),zero_add]
    · intro f t
      change gate X (A.mapTime f ⊗ₚ C.mapTime f) _ _ ≤ _
      rw [gate_pair X (A := A.mapTime f) (C := C.mapTime f) ha hc, mul_add,
        EReal.coe_add, Probe.scalar_add]
      exact mul_le_mul' (hi f t) (hj f t)

set_option backward.isDefEq.respectTransparency.types false in
private lemma cross (x : Play B N L) (c d) :
    X.generic.ofTrial (x.paint c) ≤
    gate X x.A c d * (X.generic.ofTrial (x.paint d) * gate X x.B d c) := by
  have h : Legal (C := arena B) Bundle.BoundedSlopes
      (x.A.paint d) (x.B.paint c) x.F x.s x.f :=
    { x.legal with runs := fun l i => (x.legal.runs l i).recolor _ _ }
  have a := X.generic.arrow_token_seq (runs x.legal.source c d) h
  have b := X.generic.token_arrow_seq (x.legal.paint d) (runs x.legal.target d c)
  simp only [Mor.aid_seq, Mor.seq_aid] at a b
  rw [Scene.ofTrial_eq, Scene.ofTrial_eq]
  exact a.trans (mul_le_mul' le_rfl b)

theorem insure (x : Play B N L) :
    ∃ K : ℝ, (Neutral x → K = 0) ∧
    ∀ {u : ℝ} (hu : 0 ≤ u) (t : ℝ≥0),
      (X.generic.ofTrial ((x.dilated hu).paint 0)).shift (-(t * K) : ℝ) ≤
        X.generic.ofTrial ((x.dilated hu).paint t) := by
  obtain ⟨i,ni,hi⟩ := gate_bound (L := L) X x.A x.legal.source 0 1
  obtain ⟨j,nj,hj⟩ := gate_bound (L := L) X x.B x.legal.target 1 0
  refine ⟨i+j, fun h => by rw [ni h.1,nj h.2,zero_add], fun {u} hu t => ?_⟩
  rw [Probe.shift_le_iff, EReal.coe_neg, neg_neg, Probe.shift_eq, mul_add, EReal.coe_add,
    Probe.scalar_add, mul_left_comm]
  specialize hi (u * ·) t
  specialize hj (u * ·) t
  simp only [mul_zero, mul_one] at hi hj
  exact (cross X (x.dilated hu) 0 t).trans (mul_le_mul' hi (mul_le_mul' le_rfl hj))

end Roster
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
