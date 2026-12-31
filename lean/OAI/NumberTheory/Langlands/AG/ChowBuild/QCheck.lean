module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QTop
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QCompat
public import OAI.NumberTheory.Langlands.AG.Duality

/-!
# Integral testing and fundamental classes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)] 
variable [QP X] [QP Y] {i : ℤ}

section
variable [QOps k]

lemma qFlat_eval (f : Y ⟶ X) (hf : Flat f) {d} (hd : FibersPureDim f d)
    (z : G.all X) :
    (qFlat f d).eval (G.rr X z) =
      G.rr Y (gradePart (G.grading X) (G.grading Y) (-d) (G.pull f _ _) z) :=
  qFlat_act hf hd (.id_horiz f) z

variable [GBasic k] [SoberAPI k]
lemma qFlat_top (f : Y ⟶ X) (hf : Flat f) {d} (hd : FibersPureDim f d)
    (h : Bounded X i) :
    (qFlat f d).eval (topClass X i) = topClass Y (i + d) := by
  rw [topClass, topClass, rrClass, rrClass, G.proj_rr, qFlat_eval f hf hd,
    (G.filt_pull hf hd).leading (G.split X) (G.split Y) (G.cl_le h.unit),
    G.pull_cl hf (Set.subset_univ _) (unit_coh X),sub_neg_eq_add,G.proj_rr]
  rfl

end

variable [Refinement k] [GPushAPI k] [RedAPI k]

lemma whole_ext {f : Y ⟶ X} {α β : Op f}
    (h : ∀ (T U : Space k) [QP T] [QP U] (u : T ⟶ X) (v : U ⟶ Y) (g : U ⟶ T)
      (q : IsPullback v g f u) i, Whole T i →
      α.act q (topClass T i) = β.act q (topClass T i)) :
    α = β := by
  apply ext_rr
  intro T U _ _ u v g q z
  suffices hh : α.act q = β.act q by rw [hh]
  apply (CycleAPI.split T).map_ext
  intro i x hx
  rw [ch_grade_span] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ h1 h2 => rw [map_add,map_add,h1,h2]
  | smul _ _ _ h1 => rw [map_smul,map_smul,h1]
  | mem x hx =>
    obtain ⟨x,-,rfl⟩ := hx
    obtain ⟨S,_,j,hj,w,e⟩ := from_whole x
    obtain ⟨V,_,_,p⟩ := obtain_pb g j
    have := Refinement.pullback p
    rw [← e]
    have r := p.paste_horiz q
    rw [α.natural r q hj.bproper rfl rfl p.w,
      β.natural r q hj.bproper rfl rfl p.w,h _ _ _ _ _ r _ w]

lemma whole_id_ext {α β : Op (𝟙 X)}
    (h : ∀ (T : Space k) [QP T] (u : T ⟶ X) i, Whole T i →
      α.act (.id_vert u) (topClass T i) = β.act (.id_vert u) (topClass T i)) :
    α = β := by
  apply whole_ext
  intro T _ _ _ u _ _ sq i ht
  obtain ⟨_,e,g⟩ := sq.exists_lift u (𝟙 T) (by simp)
  rw [α.act_transport (.id_vert u) sq e g,β.act_transport (.id_vert u) sq e g,h _ _ _ ht]

lemma whole_id_ext_local [QOps k] [GBasic k] [SoberAPI k] [GLengthAPI k]
    {α β : Op (𝟙 X)} (ha : α.HasDegree 0) (hb : β.HasDegree 0)
    (h : ∀ (T : Space k) [QP T] (u : T ⟶ X) i, Whole T i →
      ∃ (U : Space k) (_ : QP U) (j : U ⟶ T),
        Flat j ∧ FibersPureDim j 0 ∧ Whole U i ∧
        α.act (.id_vert (j ≫ u)) (topClass U i) =
          β.act (.id_vert (j ≫ u)) (topClass U i)) :
    α = β := by
  apply whole_id_ext
  intro T _ u i ht
  obtain ⟨U,_,j,hj,hd,hw,g⟩ := h _ u i ht
  have l : (qFlat j 0).eval (topClass T i) = topClass U i := by
    simpa using qFlat_top j hj hd ht.bound
  have e (a : Op (𝟙 X)) (ha : a.HasDegree 0) : ∃ r : ℚ,
      a.act (.id_vert u) (topClass T i) = r • topClass T i ∧
      a.act (.id_vert (j ≫ u)) (topClass U i) = r • topClass U i := by
    obtain ⟨r,hr⟩ := ht.span (z := a.act _ (topClass T i)) (by
      simpa using ha (.id_vert u) (top_grade T i))
    refine ⟨r,hr,?_⟩
    have v := (a.base (.id_vert u)).exchange (qFlat j 0) (.id_vert j) (topClass T i)
    rw [Op.base_act, Op.base_eval, hr, l] at v
    exact v.trans ((map_smul (qFlat j 0).eval _ _).trans (congrArg _ l))
  obtain ⟨r,a,a'⟩ := e α ha
  obtain ⟨s,b,b'⟩ := e β hb
  have w : r = s := smul_left_injective ℚ hw.top_ne (a'.symm.trans (g.trans b'))
  rw [a,b,w]

end ChowBuild
end OAI.NumberTheory.Langlands.AG
