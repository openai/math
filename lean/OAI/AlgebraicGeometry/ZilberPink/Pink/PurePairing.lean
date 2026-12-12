module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PurePolarization
import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalFiltration
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Still
import OAI.NumberTheory.Transcendence.Groups.Hodge.Encoding

/-!
# Polarized pure Hodge structure

Via `OAI.NumberTheory.Transcendence.MumfordTate.Spec.View.Still` (compare, with snippets adapted here, `OAI.NumberTheory.Transcendence.MumfordTate.Spec.View.PureFor.pairing`;
here no Pan underlying).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set PositiveForms OAI.NumberTheory.Transcendence.MumfordTate Spec
open OAI.NumberTheory.Transcendence.MumfordTate.Spec.View (Still)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain.Lens
open scoped ComplexOrder
variable {m : PointedDomain} (l : m.Lens)

private lemma still (p : m.Prime) (x) :
    ∃ X : RSys ⊤ HT m.P.n, Still X 0 l.B ∧ m.flag x = X.F id := by
  have w := (m.h x).rationalW m.P.id (fun σ z => by rw [(p.seed x).weight,(p.seed x).weight,QGrp.gal_one])
  obtain ⟨M,-,e,a⟩ := (m.D.varnish x.val).exists_mhs m.P.id w
  have t (z) : M.sys.T z = (m.h x z⁻¹).val := a z
  refine ⟨M.sys, ⟨M.sys_hasMHS.isMHS,fun z => ?_,⟨?_,?_⟩⟩,
    (M.sys_hasMHS.F_eq.trans e).symm⟩
  · rw [id,t,show (z,z)⁻¹ = (z⁻¹,z⁻¹) from rfl,(p.seed x).weight,zpow_zero,one_smul]; rfl
  · rw [View.line_zero,RSys.lineTwist_unit]
    refine ⟨l.rat,isRationalPoint_top _,fun z => ?_⟩
    rw [RSys.dual_T,glDual_val,t]
    let g := m.h x z⁻¹
    nth_rw 2 [← l.paired g]
    change _ = _ * (g.val.valᵀ * _ * _)
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one,one_mul]
    rfl
  · rw [t]
    change (l.B * m.P.mat (m.h x iDel⁻¹)).PosDef
    rw [map_inv, inv_eq_of_mul_eq_one_right (p.J_sq x)]
    exact l.pos x

lemma pairing (p : m.Prime) :
    ∃ B : Pairing m.P.n,
      B.IsRat ∧ (∀ g, B.Isom (m.movesMat g)) ∧ (∀ x, B.Pure (m.flag x)) := by
  obtain ⟨l⟩ := p.lens
  obtain ⟨X,s,e⟩ := l.still p m.pt
  obtain ⟨i,hi⟩ := s.mhs.opposed.topF
  obtain ⟨j,hj⟩ := s.mhs.opposed.botF
  let L := i.natAbs + j.natAbs
  refine ⟨⟨l.B,s.herm,l.isUnit,L⟩,l.rat,fun g => ?_,fun x => ?_⟩
  · change (m.P.mat g.val)ᴴ * _ * _ = _
    rw [p.herm]
    exact l.paired g.val
  obtain ⟨g,-,rfl⟩ := transitive m.pt x
  obtain ⟨Y,t,h⟩ := l.still p (g • m.pt)
  have w : Y.F id = push (m.movesMat g) (X.F id) := by rw [← h,flag_push,e]
  rw [h]
  refine ⟨l.symm, Y.anti_F _, ?_, ?_, fun k => ?_,fun k u v hu hv => ?_,t.pos⟩
  · have r : Y.F id i = ⊤ := by
      rw [w,push,hi,Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (mulVec_surjective_iff_isUnit.mpr g.val.val.isUnit)
    exact top_unique (r.ge.trans (Y.anti_F id (show -(L:ℤ) ≤ i by omega)))
  · have r : Y.F id j = ⊥ := by rw [w,push,hj,Submodule.map_bot]
    exact bot_unique ((Y.anti_F id (show j ≤ (L:ℤ)+1 by omega)).trans r.le)
  · have c := t.compl k
    rw [zero_add] at c
    exact c
  · exact (t.mem_F_iff _ _).mp hv u (by simpa)
