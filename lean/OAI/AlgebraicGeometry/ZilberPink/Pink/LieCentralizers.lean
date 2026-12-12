module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AdjointQuotient
public import OAI.AlgebraicGeometry.ZilberPink.Pink.SubgroupComponents
import OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup

/-!
# Centralizers of Lie elements

Reduce to centralizers of singleton in GL using a scalar shift.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable {G : QGrp}

def keep (X : G.lie) : Subgroup (GL G.n ℂ) where
  carrier := {g | g ∈ G.sub ∧ Commute g.val X.val}
  one_mem' := ⟨one_mem _,Commute.one_left _⟩
  mul_mem' h k := ⟨mul_mem h.1 k.1,h.2.mul_left k.2⟩
  inv_mem' h := ⟨inv_mem h.1,h.2.units_inv_left⟩

lemma keep_le (X : G.lie) : keep X ≤ G.sub := fun _ h => h.1

lemma mem_keep (X : G.lie) (g : G) : g.val ∈ keep X ↔ G.ad g X = X := by
  rw [ad,adjointRep_apply,← Subtype.coe_inj,coe_lieConj,Units.mul_inv_eq_iff_eq_mul]
  exact ⟨fun h => h.2,fun h => ⟨g.property,h⟩⟩

private lemma keep_eq (X : G.lie) :
    ∃ a : GL G.n ℂ, keep X = G.sub ⊓ Subgroup.centralizer {a} ∧
      ∀ b, b * X.val = X.val * b ↔ b * a.val = a.val * b := by
  obtain ⟨z,hz⟩ := (Matrix.finite_spectrum X.val).exists_notMem
  obtain ⟨a,e⟩ := spectrum.notMem_iff.mp hz
  have h (b) : b * X.val = X.val * b ↔ b * a.val = a.val * b := by
    rw [e,mul_sub,sub_mul,Algebra.commutes,sub_right_inj]
  refine ⟨a,Subgroup.ext fun g => ?_,h⟩
  rw [Subgroup.mem_inf,Subgroup.mem_centralizer_singleton_iff,Units.ext_iff,
    Units.val_mul,Units.val_mul,← h]
  rfl

lemma keep_closed (X : G.lie) : ZClosed (SetLike.coe (keep X)) := by
  obtain ⟨a,h,-⟩ := keep_eq X
  rw [h]
  exact G.closed.inter (zClosed_centralizer _)

lemma keep_lie (X Y : G.lie) : Y ∈ G.slice (keep X) ↔ ⁅Y,X⁆ = 0 := by
  obtain ⟨a,h,e⟩ := keep_eq X
  change Y.val ∈ lieOf _ ↔ _
  rw [h,G.api.lieOf_inf (zClosed_centralizer _),LieSubalgebra.mem_inf,
    and_iff_right Y.property,mem_lieOf_centralizer]
  simp only [mem_singleton_iff,forall_eq]
  rw [
    Units.mul_inv_eq_iff_eq_mul, eq_comm,← e,← Subtype.coe_inj]
  exact sub_eq_zero.symm

lemma keep_lie_self (X : G.lie) : X ∈ G.slice (keep X) := (keep_lie _ _).mpr (lie_self _)

def keeper {X : G.lie} (d : IsRationalPoint ℚ X.val) : G.QSub where
  sub := keep X
  le := keep_le X
  closed := keep_closed X
  rational := by
    intro σ hσ g hg
    refine ⟨G.rational σ hσ hg.1,?_⟩
    change twist σ g.val * X.val = X.val * twist σ g.val
    rw [← d σ hσ,← twist_mul,← twist_mul,hg.2.eq]

lemma comm_leaf {X : G.lie} (d : IsRationalPoint ℚ X.val) :
    ∃ S : G.QSub, S.Conn ∧ X ∈ S.skin ∧ ∀ a b : S.group, Commute a b := by
  let K := keeper d
  let Z := K.group.core
  let S : G.QSub := { Z with le := Z.le.trans K.le }
  refine ⟨S.component,S.conn_component,?_,?_⟩
  · rw [S.skin_component]
    obtain ⟨y,h⟩ := (K.mem_skin _).mp (keep_lie_self X)
    have i := K.inc.inj_d K.injective
    have hy : y ∈ Z.skin :=
      (core_skin _).mpr fun g => i (by
        rw [K.inc.d_ad,h]
        exact (mem_keep X _).mp g.property)
    rw [← h]
    change (K.inc.d y).val ∈ lieOf Z.sub
    rw [K.d_inc]
    exact hy
  · have l : S.component.sub ≤ Z.sub := (QSub.le_iff _ _).mp (S.component_le)
    intro a b
    exact Subtype.ext ((mem_subgroupCenter.mp (l b.property)).2 _ (Z.le (l a.property)))
