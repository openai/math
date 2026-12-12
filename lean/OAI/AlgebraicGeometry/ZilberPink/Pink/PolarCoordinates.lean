module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.OrthogonalGauge
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ExponentialClosure
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Continuous polar coordinates on a pure domain
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set NormedSpace OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain.OrthogonalGauge
variable {m : PointedDomain} {x : m.dom} (s : OrthogonalGauge x)

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma heights :
    ∃ H : m.dom → m.P.Mat, Continuous H ∧ H x = 0 ∧
      ∀ y, (H y).IsHermitian ∧ cexp (H y) = s.f (mirror y * mirror x) := by
  let g y := s.f (mirror y * mirror x)
  have c : Continuous (fun y => (g y).val) :=
    Units.continuous_val.comp (s.continuous.comp (continuous_mirror.mul continuous_const))
  have p (y) : IsStrictlyPositive (g y).val := by
    refine ⟨?_,(g y).isUnit⟩
    obtain ⟨a,-,rfl⟩ := transitive x y
    have eq : g (a • x) = s.f a * star (s.f a) := by
      unfold g
      rw [s.ad, ← map_mul,mirror_smul]
      simp only [mul_assoc]
    rw [eq]
    exact mul_star_self_nonneg _
  exact ⟨_, CFC.continuousOn_log.comp_continuous c (fun y => ⟨(p y).isSelfAdjoint,(g y).isUnit⟩),
    by simp only [Function.comp_apply,g,s.prime.sq,map_one,Units.val_one,CFC.log_one],fun y => ⟨IsSelfAdjoint.log, Units.ext (CFC.exp_log _ (p y))⟩⟩

private lemma arc (X : m.P.Mat) (h : X.IsHermitian) (g : m.moves) (e : cexp X = s.f g)
    (t : ℝ) :
    let y := (MulAut.conj s.O).symm (cexp (t • X))
    y ∈ m.P.sub ∧ twist cc y = y := by
  let w := s.O⁻¹
  let w' := twist cc w
  let a := (MulAut.conj s.O).symm
  let b := MulAut.conj w'
  let Z : Set (GL m.P.n ℂ × GL m.P.n ℂ) := {z | a z.1 ∈ m.P.sub} ∩ {z | b z.2 = a z.1}
  have aa (y) : a y = w * y * w⁻¹ := by simp [a,w]
  have ra : Regular a := ((regular_const.mul regular_id).mul regular_const).congr fun y => (aa y).symm
  have rb : Regular b := (regular_const.mul regular_id).mul regular_const
  have z : ZClosed Z := (m.P.closed.preimage (ra.comp regular_fst)).inter
    ((rb.comp regular_snd).zClosed_eq (ra.comp regular_fst))
  have v (y) : (y,twist cc y) ∈ Z ↔ a y ∈ m.P.sub ∧ twist cc (a y) = a y := by
    rw [aa,twist_mul,twist_mul,twist_inv, ← aa]
    rfl
  refine (v _).mp (ExponentialClosure.arc h z (fun k => (v _).mpr ?_) t)
  rw [e,← map_pow]
  have u : a (s.f (g ^ k)) = (g ^ k).val.val := (MulAut.conj s.O).symm_apply_apply _
  rw [u]
  exact ⟨(g ^ k).val.property, congrArg Subtype.val (m.P.real_iff.mp
    (s.prime.moves_real (g ^ k).property))⟩

include s in
lemma isolated : ∀ᶠ y in nhds x, mirror y = mirror x → y = x := by
  filter_upwards [stride_act x] with y hy e
  have q (z : m.dom) : m.D.h z.val score = (mirror z).val := by
    rw [score_eq,map_mul]
    change m.h z _ * _ = _
    rw [(s.prime.seed z).weight,one_mul]
    rfl
  have w : stride x y = 1 := calc
    _ = stride x x := by
      show m.D.P.ex (((m.D.armature x.val).cut (m.D.h y.val score * _)).1) = m.D.P.ex _
      rw [show m.D.h y.val score = m.D.h x.val score by rw [q,q,e]]; rfl
    _ = 1 := congrArg Subtype.val (m.D.stride_self x.val _)
  rw [w,act_one] at hy
  exact hy.symm

lemma recover (g : m.dom → m.moves) (c : Continuous g) (e : g x = 1)
    (r : ∀ y, g y * g y = mirror y * mirror x)
    (a : ∀ y, star (s.f (g y)) = s.f (g y)) (y) :
    g y • x = y := by
  let h z := (g z)⁻¹ • z
  have he (z) : mirror (h z) = mirror x := by
    have t := s.inj ((s.ad _).symm.trans (a z))
    have b : mirror z = g z * g z * mirror x := by rw [r,mul_assoc,s.prime.sq,mul_one]
    dsimp only [h]
    rw [mirror_smul,b, ← mul_assoc,inv_mul_cancel_left,inv_inv]
    nth_rw 1 [← t]
    rw [mul_assoc (_ * _) (mirror x) (mirror x), s.prime.sq,mul_one,inv_mul_cancel_right]
  have := m.continuous_act
  have := m.t2
  have := m.connected
  have d : Continuous h := c.inv.smul continuous_id
  have cl : IsClopen {z | h z = x} :=
    ⟨isClosed_eq d continuous_const, isOpen_iff_mem_nhds.mpr fun z hz =>
      (((d.tendsto z).mono_right (le_of_eq (congrArg _ hz))).eventually
        s.isolated).mono fun y hy => hy (he y)⟩
  have ey : h y = x := (cl.eq_univ ⟨x,by simp [h,e]⟩).ge trivial
  exact (congrArg (g y • ·) ey).symm.trans (smul_inv_smul _ _)

open scoped Matrix.Norms.Operator in
lemma beams :
    ∃ (g : ℝ × m.dom → m.moves) (X : m.dom → m.P.Mat),
      Continuous g ∧ (∀ y, (X y).IsHermitian) ∧
      (∀ t y, s.f (g (t,y)) = cexp (t • X y)) ∧ (∀ y, g (0,y) = 1) ∧
      (∀ y, g (1,y) • x = y) := by
  obtain ⟨H,c,e,h⟩ := s.heights
  let X y := (2⁻¹ : ℝ) • H y
  have herm (y) : (X y).IsHermitian := (IsSelfAdjoint.all _).smul (h y).1
  let d (p : ℝ × m.dom) := cexp (p.1 • X p.2)
  let l := (MulAut.conj s.O).symm
  have v (p : ℝ × m.dom) : l (d p) ∈ m.P.sub ∧ twist cc (l (d p)) = l (d p) := by
    simp only [d,X,smul_smul]
    exact s.arc _ (h p.2).1 _ (h p.2).2 _
  let f (p) : m.P.pts ℝ := ⟨⟨_,(v p).1⟩,m.P.real_iff.mpr (Subtype.ext (v p).2)⟩
  have cd : Continuous d :=
    Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
      (exp_continuous.comp (continuous_fst.smul ((c.const_smul (2⁻¹ : ℝ)).comp continuous_snd)))
  have cf : Continuous f := ((continuous_const.mul cd).mul continuous_const).subtype_mk _ |>.subtype_mk _
  have zero : cexp (0 : m.P.Mat) = 1 := Units.ext exp_zero
  have ef (y) : f (0,y) = 1 :=
    Subtype.ext (Subtype.ext (show l (d (0,y)) = 1 by simp [d,zero]))
  have := m.connected
  have w p : (f p).val ∈ m.moves := by
    apply s.prime.warm_le
    rw [mem_warm, ← ef x]
    exact cf.mapsTo_connectedComponent _ (by simp)
  let g p : m.moves := ⟨_,w p⟩
  have cg : Continuous g := (continuous_subtype_val.comp cf).subtype_mk _
  have gd p : s.f (g p) = d p := (MulAut.conj s.O).apply_symm_apply _
  have gy y : s.f (g (1,y)) = cexp (X y) := by rw [gd]; simp [d]
  refine ⟨g,X,cg,herm,fun _ _ => gd _,fun y => Subtype.ext (congrArg (fun z : m.P.pts ℝ => z.val) (ef y)),
    s.recover _ (cg.comp (continuous_const.prodMk continuous_id')) ?_ (fun y => s.inj ?_) ?_⟩
  · exact s.inj (show s.f (g (1,x)) = s.f 1 by rw [gy]; simp [X,e,zero])
  · rw [map_mul,gy, ← (h y).2]
    refine Units.ext ?_
    change exp (X y) * exp (X y) = exp (H y)
    exact (NormedSpace.exp_add_of_commute (Commute.refl (X y))).symm.trans
      (congrArg exp (by unfold X; rw [← add_smul]; norm_num))
  · intro y
    rw [gy]
    exact Units.ext (IsSelfAdjoint.exp (herm y))

end PointedDomain.OrthogonalGauge

lemma PointedDomain.Prime.contractible {m : PointedDomain} (p : m.Prime) : ContractibleSpace m.dom := by
  obtain ⟨s⟩ := p.optic m.pt
  obtain ⟨g,-,c,-,-,e,h⟩ := s.beams
  have := m.continuous_act
  refine (contractible_iff_id_nullhomotopic _).mpr
    ⟨m.pt,.symm ⟨⟨⟨fun z => g (z.1.val,z.2) • m.pt,
      (c.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).smul
        continuous_const⟩,fun y => ?_,h⟩⟩⟩
  change g (0,y) • _ = m.pt
  rw [e,one_smul]
