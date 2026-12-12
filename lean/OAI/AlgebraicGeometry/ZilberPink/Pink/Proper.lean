module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.ArithTransport
public import Mathlib.Topology.Covering.Quotient
import OAI.NumberTheory.Transcendence.Groups.Arith.Neat

/-!
# Proper free action at crisp levels
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped PointedDomain
namespace PointedDomain
variable {m : PointedDomain} {K : m.Level}

theorem proper (m : PointedDomain) (hz : m.P.Centerless) (K : m.Level) :
    ProperlyDiscontinuousSMul (m.deck K) m.dom where
  finite_disjoint_inter_image {C D} c d := by
    have aux (S : Set (m.deck K)) (h : (Set.range (Subtype.val : S → _)).Finite) : S.Finite := by simpa using h
    apply aux
    refine m.arithTransport K ⊥ (fun x => x.val.val.val) (fun x => x.val.property) c d ?_ _ ?_
    · rintro ⟨g,y,⟨x,hx,rfl⟩,hy⟩
      exact ⟨1,one_mem _, one_mem _, x,hx,by rw [mul_one]; exact hy⟩
    · rintro x y ⟨s,hs,e⟩
      rw [(QGrp.QSub.mem_bot _).mp hs,inv_one,one_mul,hz,Subgroup.mem_bot,inv_mul_eq_one] at e
      exact Subtype.ext (Subtype.ext e)

theorem IntegralNeat.free (k : m.IntegralNeat K) {g} (hg : g ∈ m.Gamma K) {x} (h : m.act g x = x) : g = 1 := by
  have := m.proper k.centerless K
  let S := MulAction.stabilizer (m.deck K) x
  have : Finite S := (ProperlyDiscontinuousSMul.finite_stabilizer x).to_subtype
  let a : S := ⟨⟨⟨g,m.Gamma_moves K hg⟩,hg⟩,h⟩
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite a)
  have eg : g.val ^ n = 1 := congrArg (fun t : S => t.val.val.val.val) he
  exact Subtype.ext ((k.neat g hg).mem_of_pow_mem zClosed_subgroup_bot hn eg)

theorem IntegralNeat.cancel (k : m.IntegralNeat K) : IsCancelSMul (m.deck K) m.dom where
  right_cancel' a b x h := by
    let g := a⁻¹ * b
    refine inv_mul_eq_one.mp (show g = 1 from
      Subtype.ext (Subtype.ext (k.free g.property (x := x) ?_)))
    change (a⁻¹ * b) • x = x
    rw [mul_smul, ← h, inv_smul_smul]
