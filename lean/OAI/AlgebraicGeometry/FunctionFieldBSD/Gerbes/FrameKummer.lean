module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.KummerComplex
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Line

/-!
# The Kummer boundary reads out curvature

The conventions are: transport has positive sign (principal-line
transport reads as δ₀ of a unit). Curvature is **negative**
coboundary, matching the definition `KummerRoot.c1` with its minus.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge

open _root_.AlgebraicGeometry Scheme OAI.NumberTheory.Transcendence CategoryTheory Mu Function

open KummerRoot OAI.NumberTheory.Transcendence.PeriodRelations.Picard

attribute [local irreducible] CxSh.god

variable {X : Scheme.{0}} {n : ℕ}

lemma d0_zero (u : X.Rawˣ) :
    (d0 X (zeroEt u)).toMul = Units.map X.rawR0.toMonoidHom u := by
  refine Units.ext (R0.ext fun p => ?_)
  change _ = p.r0 (X.rawR0 u.val)
  rw [eval_d0,eval_rawR0]
  rfl

lemma d1_frame (L : X.Line) :
    (d1 X (frameEtCo L)).toMul = (X.tl L).unit := by
  refine Units.ext (R1.ext_etale fun x => ?_)
  obtain ⟨V,hx,u,e⟩ := line_local L x
  refine ⟨_,V.ι,inferInstance,by rwa [V.range_ι],?_⟩
  change (Units.map V.ι.r1.toMonoidHom _).val = (V.ι.tlMap (X.tl L)).mat
  rw [← d1_pull]
  change (d1 _ ((unitsArrow _).d1 _)).toMul.val = _
  rw [zeroEt_frame V.ι L u (by rw [e]; exact reg_principalLine _ u),
    ← GerbBridge.δ0, d0_zero, Hom.tlMap_tl,e,tl_principalLine]
  rfl

lemma frame_rep (L : X.Line) :
    ∃ c, (U X).Cycle c ∧ (U X).cl c = frameEt L ∧ trace1 c = X.tl L := by
  refine ⟨(read1 X).symm (frameEtCo L),?_,?_,?_⟩
  · change d12 _ _ = 0
    apply (read2 X).injective
    rw [d12,read2_d,AddEquiv.apply_symm_apply,map_zero,δ1_frameEtCo]
  · exact (frameEt_cl L).symm
  · rw [trace1, AddEquiv.apply_symm_apply,d1_frame]
    rfl

lemma one_add_one_eq_two_int : (1:ℤ) + 1 = 2 := by decide

lemma c1_eq (z : On n X) (L : X.Line) :
    z.c1 L = -(ses z).δ one_add_one_eq_two_int (frameEt L) := by
  have h := (z.ses.single 0).rg.naturality (ses z)
    (AbSh.single.toConst _ _ _).rg (.id _) (.id _)
    (by rw [inc,Cx.Hom.comp_assoc,← CxSh.Hom.rg_comp, AbSh.single.fromConst_toConst,
      CxSh.Hom.rg_id, Cx.Hom.comp_id, Cx.Hom.id_comp]) rfl one_add_one_eq_two_int (frameEt L)
  rw [Cx.Hom.id_H] at h
  exact congrArg Neg.neg h.symm

/-- If T is a strict root, its curvature represents c₁. -/
lemma carries_curv (z : On n X) (L : X.Line) {T : X.TL}
    (h : T^n = X.tl L) :
    Carries (inc z) T.curv (z.c1 L) := by
  obtain ⟨c,hc,e,r⟩ := frame_rep L
  obtain ⟨t,rfl⟩ := trace1_bijective.2 T
  rw [← trace1_nsmul,← power_f,← r] at h
  obtain rfl := trace1_bijective.1 h
  obtain ⟨x,hx⟩ := ((ses z).exact _ (d12 _ t)).mp
    (by rw [d12,← (power n X).comm]; exact hc)
  have cx := (ses z).cycle_of_lift one_add_one_eq_two_int hx
  refine ⟨-x,cx.neg,?_,?_⟩
  · rw [c1_eq,← e, (ses z).δ_cl one_add_one_eq_two_int hx,Cx.cl_neg cx]
  · rw [map_neg,hx]
    exact (curb_trace t).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge
