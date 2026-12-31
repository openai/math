module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replica
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Cylinders, amplification and replica comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem Bundle.act_faithful (A : R.Bundle) (ha : 0 < A.rank) :
    (tLeft A.obj).Faithful := by
  rw [A.rank_eq_rk] at ha
  rw [(R.exact_left _).faithful_iff]
  intro X hx
  change IsZeroA (A.obj ⊗ₒ X) at hx
  let e := hx.iso (IsZeroA.zero _)
  have h := R.rk_iso e
  rw [R.rk_tensor, show R.rk 0 = 0 by simp] at h
  have hz := (mul_eq_zero.mp h).resolve_left ha.ne'
  have := R.rk_eq_zero.mp hz
  rw [← R.deg_eq_zero]
  have h := R.deg_iso e
  rw [R.deg_tensor, R.deg_zero, hz, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left ha.ne'

private theorem via {X Y : R.C} (e : IsoA X Y) {U V : Sb X} :
    e.hom.push U ≤ e.hom.push V ↔ U ≤ V := e.sub.le_iff_le

theorem Ideal.act_order (I J : R.Ideal) (A : R.Bundle) (ha : 0 < A.rank) :
    I.act A.obj ≤ J.act A.obj ↔ I ≤ J := by
  rw [I.cyl, J.cyl, via, (A.act_faithful ha).sub_le_sub, I.sub_order]

namespace Replica

variable (f g : Replica R)

theorem cylinder :
    f.Below g ↔
      f.sub.tensor (⊤ : Sb g.target.obj) ≤ (⊤ : Sb f.target.obj).tensor g.sub := by
  rw [Sb.tensor_top, Sb.top_tensor]; rfl

theorem cylinder' :
    f.Below g ↔
      (⊤ : Sb g.target.obj).tensor f.sub ≤ g.sub.tensor (⊤ : Sb f.target.obj) := by
  rw [cylinder, ← via (tBraid ..), Sb.braid_push_tensor, Sb.braid_push_tensor]

theorem below_ideal (I : R.Ideal) :
    f.Below I.replica ↔ f.sub ≤ I.act f.target.obj := by
  erw [cylinder, ← via (tRUnit f.target.obj), Sb.runit_push_tensor, Sb.top_tensor, I.cyl]
  rfl

theorem ideal_below (I : R.Ideal) :
    I.replica.Below f ↔ I.act f.target.obj ≤ f.sub := by
  erw [cylinder', ← via (tRUnit f.target.obj), Sb.runit_push_tensor, Sb.top_tensor, I.cyl]
  rfl

/-- Amplify on the left with an independent bundle. -/
@[instance_reducible]
def lift (A : R.Bundle) : Replica R :=
  ⟨A.tensor f.target, (tLeft A.obj).sub f.sub⟩

private theorem lift_sub (A : R.Bundle) :
    (f.lift A).sub = (⊤ : Sb A.obj).tensor f.sub := (Sb.top_tensor ..).symm

theorem lift_left {A : R.Bundle} (h : 0 < A.rank) : (f.lift A).Below g ↔ f.Below g := by
  rw [cylinder, cylinder, lift_sub, ← Sb.top_tensor_top A.obj,
    ← via (tAssoc ..), Sb.assoc_push_tensor, Sb.assoc_push_tensor,
    Sb.top_tensor, Sb.top_tensor, (A.act_faithful h).sub_le_sub]

theorem lift_right {A : R.Bundle} (h : 0 < A.rank) : g.Below (f.lift A) ↔ g.Below f := by
  rw [cylinder', cylinder', lift_sub, ← Sb.top_tensor_top A.obj,
    ← via (tAssoc ..), Sb.assoc_push_tensor, Sb.assoc_push_tensor,
    Sb.top_tensor A.obj, Sb.top_tensor A.obj, (A.act_faithful h).sub_le_sub]
/-- The mass is preserved under tensor-lift, for good replicas. -/
private theorem billing {X : R.C} {x : Sb X} (f : Replica R) (A : R.Bundle)
    (ha : 0 < A.rank) (iso : IsoA x.quot (A.obj ⊗ₒ f.quot)) :
    (IsTorsion x.quot ↔ IsTorsion f.quot) ∧
    (IsTorsion f.quot → R.deg x.quot = A.rank * R.deg f.quot) := by
  constructor
  · rw [← R.rk_eq_zero, ← R.rk_eq_zero, R.rk_iso iso, R.rk_tensor,
      ← A.rank_eq_rk, mul_eq_zero, or_iff_right ha.ne']
  · intro h
    rw [R.deg_iso iso]
    exact (IsBoundedSize.degree R).tensor A f.quot

private def billLeft (f : Replica R) (A : R.Bundle) :
    IsoA ((tLeft A.obj).sub f.sub).quot (A.obj ⊗ₒ f.quot) :=
  ((R.rightExact_left _).quotComp_isIso _).iso

private def billRight (f : Replica R) (A : R.Bundle) :
    IsoA ((tRight A.obj).sub f.sub).quot (A.obj ⊗ₒ f.quot) :=
  ((tRight_rightExact _).quotComp_isIso _).iso.trans (tBraid ..)
variable {f g}

private theorem rank_t (A B : R.Bundle) : (A.tensor B).rank = A.rank * B.rank :=
  R.rank_tensor ..

theorem Good.lift (hf : f.Good) {A : R.Bundle} (ha : 0 < A.rank) :
    (f.lift A).Good ∧ (f.lift A).mass = f.mass := by
  obtain ⟨h,k⟩ := billing f A ha (billLeft f A)
  refine ⟨⟨(rank_t ..).symm ▸ mul_pos ha hf.1, h.mpr hf.2⟩, ?_⟩
  unfold mass
  erw [k hf.2, rank_t A, mul_div_mul_left _ _ ha.ne']

theorem Good.transfer (hf : f.Good) (h : f.Below g) (hg : 0 < g.target.rank) :
    g.Good ∧ g.mass ≤ f.mass := by
  obtain ⟨lt,l⟩ := billing g _ hf.1 (billLeft ..)
  obtain ⟨rt,r⟩ := billing f _ hg (billRight ..)
  have := rt.mpr hf.2
  have a := Sb.quotOfLE_epic h
  have k := lt.mp (IsTorsion.of_epic a)
  refine ⟨⟨hg,k⟩,(div_le_div_iff₀ hg hf.1).mpr ?_⟩
  rw [mul_comm, mul_comm (R.deg f.quot), ← r hf.2, ← l k]
  exact (IsBoundedSize.degree R).toIsTorsionSize.le_of_epic a

theorem quot_eq_of_weight {X : R.C} {x y : Sb X} (h : x ≤ y)
    (t : IsTorsion x.quot) (k : R.deg x.quot ≤ R.deg y.quot) : x = y := by
  let a := Sb.quotOfLE h
  have iso : a.Monic := by
    rw [Mor.monic_iff_ker]
    have z := R.deg_exact ⟨a.ker.incl_monic,a.exact_ker,Sb.quotOfLE_epic h⟩
    have t : IsZeroA a.ker.obj :=
      R.deg_eq_zero.mp (le_antisymm (by linarith) (R.deg_nonneg _))
    rw [← a.ker.range_incl, t.eq_from a.ker.incl, Mor.range_zero]
  have c := iso.ker_seq x.proj
  erw [Sb.proj_quotOfLE, y.ker_proj, x.ker_proj] at c
  exact c.symm

@[instance_reducible]
private def both (f g : Replica R) : Replica R :=
  ⟨g.target.tensor f.target, (f.lift g.target).sub ⊓ (tRight f.target.obj).sub g.sub⟩

private theorem pair (hg : 0 < g.target.rank)
    {k : Replica R} (h : k.Below f) (i : k.Below g) :
    k.Below (both f g) := by
  change _ ≤ (tLeft k.target.obj).sub (_ ⊓ _)
  rw [(R.exact_left _).sub_inf]
  refine le_inf ((lift_right _ _ hg).mpr h) ?_
  rw [← Sb.tensor_top, ← Sb.top_tensor, ← Sb.tensor_top,
    ← Sb.top_tensor_top g.target.obj, ← Sb.assoc_push_tensor, ← Sb.assoc_push_tensor]
  exact Mor.push_mono _ (Sb.tensor_mono ((k.cylinder g).mp i) le_rfl)

/-- Comparison through near-sharp lower bounds. -/
theorem Good.squeeze (hf : f.Good) (hg : 0 < g.target.rank)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : Replica R,
      k.Good ∧ k.mass ≤ f.mass + ε ∧ k.Below f ∧ k.Below g) :
    f.Below g := by
  have squeeze ε (hε : 0 < ε) : (both f g).Good ∧ (both f g).mass ≤ f.mass + ε := by
    obtain ⟨k,hk,m,l,r⟩ := h ε hε
    obtain ⟨t,q⟩ := hk.transfer (pair hg l r) (by
      exact (rank_t ..).symm ▸ mul_pos hg hf.1)
    exact ⟨t,q.trans m⟩
  have ok := (squeeze 1 one_pos).1
  have b : (both f g).mass ≤ (f.lift g.target).mass :=
    ((le_of_forall_pos_le_add fun ε hε => (squeeze ε hε).2).trans (hf.lift hg).2.ge)
  have e : (both f g).sub = (f.lift g.target).sub :=
    quot_eq_of_weight inf_le_left ok.2 ((div_le_div_iff_of_pos_right ok.1).mp b)
  rw [cylinder', Sb.top_tensor, Sb.tensor_top]
  exact e.ge.trans inf_le_right
theorem change_target (e : IsoA f.target.obj g.target.obj)
    (s : e.hom.push f.sub = g.sub) (k : Replica R) :
    (f.Below k ↔ g.Below k) ∧ (k.Below f ↔ k.Below g) := by
  rw [cylinder, cylinder g, cylinder' k, cylinder' k]
  simp_rw [← via (e.tensor (IsoA.refl k.target.obj))]
  have q := e.hom_epic.range
  simp only [show (e.tensor (IsoA.refl k.target.obj)).hom = e.hom ⊗ₐ aid _ from rfl,
    Sb.push_tensor, Mor.aid_push, s,
    e.hom.push_top, q, iff_self, and_self]

theorem replace_ideal (I : R.Ideal) (hf : 0 < f.target.rank) (h : I.act _ = f.sub)
    (g : Replica R) :
    (f.Below g ↔ I.replica.Below g) ∧ (g.Below f ↔ g.Below I.replica) := by
  have t := change_target (f := I.replica.lift f.target) (g := f)
    (tRUnit _) ((I.cyl _).symm.trans h) g
  rw [← lift_left I.replica _ hf, ← lift_right I.replica _ hf]
  exact ⟨t.1.symm,t.2.symm⟩

end Replica

namespace Ideal

variable (I J : R.Ideal)

theorem pre_good : I.replica.Good :=
  ⟨show 0 < R.rank _ from R.rank_unit.symm ▸ one_pos,I.torsion⟩

theorem pre_mass : I.replica.mass = I.mass := by
  change I.mass / R.rank (tUnit R.G) = _
  rw [R.rank_unit, div_one]

theorem pre_below : I.replica.Below J.replica ↔ I ≤ J := by
  erw [Replica.below_ideal, J.act_unit]
  exact I.sub_order J

theorem squeeze
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : Replica R,
      k.Good ∧ k.mass ≤ I.mass + ε ∧ k.Below I.replica ∧ k.Below J.replica) :
    I ≤ J := by
  rw [← pre_below]
  apply I.pre_good.squeeze J.pre_good.1
  rwa [I.pre_mass]

theorem replica_mass {f : Replica R} (hf : 0 < f.target.rank) (h : I.act _ = f.sub) :
    f.mass = I.mass := by
  rw [Replica.mass, Replica.quot, ← h,
    (IsBoundedSize.degree R).toIsTorsionSize.ideal_act, mul_div_cancel_left₀ _ hf.ne']
  rfl

end Ideal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
