module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.VerticalBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! # A numerical certificate on product wire cuts
The degree equality on a square reads as exact addition of saturations. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


variable {A : T.Atlas} {w : NNReal}

abbrev Date.lift (a : Date A L w) : Profile T.K := a.f.pull L.proj

omit [B.R.NeutralTensor] in
theorem Date.mass (a : Date A L w) : a.lift.mass = a.f.mass :=
  a.f.mass_pull L.proj L.proj_surjective

omit [B.R.NeutralTensor] in
theorem Date.room (a : Date A L w) : a.lift.mass < w := a.mass.trans_lt a.broad

def Fair {C : Type} [Lattice C] (d : C → EReal) (p q : C) : Prop :=
  (d p).toReal + (d q).toReal = (d (p ⊔ q)).toReal + (d (p ⊓ q)).toReal

variable {R : Arith}

theorem fair_iff {V : R.Bundle} {p q : V.Cut} (hp : V.Rational p) (hq : V.Rational q) :
    Fair V.d p q ↔ V.sat p ⊔ V.sat q = V.sat (p ⊔ q) := by
  rw [Fair, hp.d_eq, hq.d_eq, (hp.sup hq).d_eq, (hp.inf hq).d_eq, hp.sat_inf hq]
  simp only [EReal.toReal_coe]
  rw [← R.deg_sup_add_deg_inf, add_left_inj]
  exact ⟨fun h => Bundle.eq_sat_of_d_le (by rw [V.fiber_sup,hp.fiber_sat,hq.fiber_sat])
    (by rw [(hp.sup hq).d_eq,h]),
    fun h => by rw [h]⟩

variable (A) [A.Valid]

structure Solid (y : ι) (L : T.Level) : Prop where
  kernel {w : NNReal} (d : Date A L w) :
    T.d y (A.kernel y w.property d.lift) ≠ ⊥
  degree {w : NNReal} (d : Date A L w)
      {X : _} {x : (T.prod ι).pred X} (hx : T.d y x ≠ ⊥) :
    let j := A.jet y w d.lift x
    let k := A.kernel y w.property d.lift
    T.d y j ≠ ⊥ ∧
    (T.d y j).toReal - (T.d y ((A.vertical y).den w d.lift X)).toReal =
      rk x * -(T.d y k).toReal + d.f.moment * (T.d y x).toReal
  eval {w : NNReal} (d : Date A L w)
      {X : _} {x : (T.prod ι).pred X} (hx : T.d y x ≠ ⊥)
      {k : ℝ} (hk : T.SlopeLower y x k) (hw : d.lift.mass < w + k) :
    Fair (T.d y) (A.sections y w.property x) ((A.vertical y).den w d.lift X)
  restrict {w : NNReal} {a b : Date A L w} (h : a.Earlier b)
      {X : _} {x : (T.prod ι).pred X} (hx : T.d y x ≠ ⊥) :
    Fair (T.d y) (A.jet y w b.lift x) ((A.vertical y).den w a.lift X)

open _root_.MeasureTheory in
theorem arc_kernel_congr {f g : Profile T.K}
    (hf : (A.vertical y).Ready (TimeGroup.kappa T.K) w f)
    (hg : (A.vertical y).Ready (TimeGroup.kappa T.K) w g)
    (e : f.toFun =ᵐ[TimeGroup.kappa T.K] g.toFun) :
    (A.vertical y).kernel w f = (A.vertical y).kernel w g := by
  refine dist_le_zero.mp ((hf.dist_kernel_le hg).trans ?_)
  rw [integral_congr_ae (g := fun _ => 0) ?_, integral_zero, mul_zero]
  filter_upwards [e] with z hz
  rw [hz, sub_self, abs_zero]

namespace Date.Earlier
variable {A} {a b : Date A L w} (h : a.Earlier b)
include h
omit [A.Valid] [B.R.NeutralTensor] in
theorem split :
    ∃ f : Profile T.K, f ≤ b.lift ∧ f.toFun =ᵐ[TimeGroup.kappa T.K] a.lift.toFun := by
  have h' := (TimeGroup.kappa_preserving L.proj L.proj_surjective).quasiMeasurePreserving
  refine ⟨a.lift ⊓ b.lift, inf_le_right, ?_⟩
  filter_upwards [h'.ae h] with z hz
  exact min_eq_left hz

variable (v : A.VerticalLaws y)
include v

theorem restrict (x : (T.prod ι).pred X) :
    A.jet y w b.lift x ⊔ (A.vertical y).den w a.lift X =
      A.jet y w a.lift x := by
  obtain ⟨f, hle, he⟩ := h.split
  have ea : Arc.Earlier f b.lift := ⟨f.nonneg,f.measurable,hle⟩
  have P := v.ready b.room.le
  have F := P.earlier ea
  have Q := v.ready a.room.le
  have en := F.wCut_congr_ae Q he (⊥ : (T.prod ι).pred X)
  rw [F.wCut_bot, Q.wCut_bot] at en
  unfold Atlas.jet
  rw [← en, P.restrict ea ⟨P.nonneg,P.measurable,le_rfl⟩, F.wCut_congr_ae Q he]

theorem kernel_le :
    A.kernel y w.property b.lift ≤ A.kernel y w.property a.lift := by
  obtain ⟨f, hle, he⟩ := h.split
  have ea : Arc.Earlier f b.lift := ⟨f.nonneg,f.measurable,hle⟩
  have P := v.ready b.room.le
  have F := P.earlier ea
  rw [← v.kernel, ← v.kernel, ← arc_kernel_congr _ F (v.ready a.room.le) he]
  exact P.kernel_le ea

end Date.Earlier
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
