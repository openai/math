module
public import OAI.NumberTheory.BSD.RADCOM.C12.Stage
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeTheory
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.C12.Axes
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.N
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Promote

/-!
# Alignment, end to end

Calibration in the last limit, giving witnessed basis stage.
Promote diagrams so the base is a single system (V).
Through ovens, feed basis stage into quaternionic synthesis.
Feed synthesized vertical families into renewal.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C12
open Sheet Coh Diag Renew

section
variable {ι : Type 1} {U : Ultrafilter ι} {G : QGroup}

private lemma spans (U : Ultrafilter ι) (hG : G.Full) :
    Span (fun z : ZSeq G ι => (z.lim U).s) where
  one := by simp [Z.s]
  sum q := by
    obtain ⟨n,_,g,rfl⟩ := hG.sum q
    exact ⟨n,fun i => ZSeq.const ⟨0,g i⟩, by simp [Z.s], by simp [Z.s]⟩

variable [UPTheory] {V D : Coh} [V.Here] [D.Here]
variable {N : Joint U V D} {Ψ : CoreAction V G}
variable {T : Tower} {a : ℕ}


/-- Ground to alignment: keep same spectrum, supply renewal. -/
private lemma aligned [D.Linear KB] {S : Spectrum T D a} [S.Laws]
    {R : Rig (Strong.id V) N Ψ}
    (h : S.Ground (horizontal T N) (R.vertical T) (fun z => (z.lim U).s))
    {P : GoodSet} {i : V.Map D}
    {old : PhaseRF V P G → Prop} {new : PhaseRF D P G → Prop}
    (ex : Extension T N i Ψ old new) :
    S.Aligned i old new where
  axis j {x} hx := by
    obtain ⟨K,k⟩ := h.vert j hx
    have unary (z) : Unary x (K z) := ⟨k.family z,k.supp z⟩
    have inp : VerticalInput N Ψ x K :=
      ⟨⟨unary,k.rank,fun hu => k.semi ((unary 1).mem hu)⟩,R,k.kept⟩
    obtain ⟨o,ho,mix⟩ := ex inp
    refine ⟨o,ho,?_⟩
    intro H v y l hv hy eq ne
    have color := hv.axis y (by rw [hy]; exact Finset.mem_singleton_self y)
    apply mix
    exact {
      ne := ne
      color := hx.trans color.symm
      unary := ⟨hv.family,hy⟩
      rank := hv.rank hv.family.zero_mem
      deg := by simpa using hv.neutral.eq
      cont := (Z.continuous_s.add continuous_const).norm.pow _
      mixed := k.mixed hv hy ne eq
      bake := h.hor hv }


/-- Alignment given witnessed basis stage. -/
private lemma apply_synthesis [Pack.Theory.{1}] [BakeTheory] [Synthesis]
    [T.Laws] [V.Linear KB] [D.Linear KB]
    [FreeUl U] [Shifted N] [Ψ.Optimal]
    (ha : 0 < a) (hG : G.Full)
    {W : Coh} [W.Here] {F : W.Strong V} [F.Here] {Φ : CoreAction W G}
    (pres : F.PreserveCore Φ Ψ)
    {I : Type} [Fintype I] {M : Rig F N Φ}
    {c : BasisStage T D a I (ZSeq G ι)} (hc : c.Valid M)
    (i : N.Const) [i.Linear KB]
    {Y : Tests T V.N} (hY : Y.Good)
    {P : GoodSet} {old : PhaseRF V P G → Prop} {new : PhaseRF D P G → Prop}
    (ex : Extension T N i.toMap Ψ old new) :
    ∃ S : Spectrum T D a, S.Laws ∧
      S.Calibrated ((Y.push V.NIncl).push i.c) ∧
      S.Aligned i.toMap old new := by
  obtain ⟨M',hM⟩ := M.exists_promote pres
  have launch : Launch (horizontal T N) (M'.vertical T) (fun z => (z.lim U).s) c :=
    ⟨hc.good,fun j q => BakeH.promote (hc.bake_hor j q),
      fun j q => Bake.promote (hc.bake_vert j q) hM⟩
  have ovens := BakeTheory.ready T i M'
  have := ovens.hor
  have := ovens.vert
  have eq : (Y.push i.n).push D.NIncl = (Y.push V.NIncl).push i.c := rfl
  obtain ⟨S,hS,hcal,hground⟩ :=
    Synthesis.build ha (spans U hG) (hY.pushT i.n)
      (eq.symm ▸ ovens.heat_h Y) (eq.symm ▸ ovens.heat_v Y) ovens.stable launch
  exact ⟨S,hS,eq ▸ hcal,aligned hground ex⟩

end

public theorem stage [Calibration] [Pack.Theory.{1}] [BakeTheory]
    [Synthesis] [ExtensionTheory.{1}] : Stage := by
  constructor
  intro _ _ T _ _ _ a ha G hG W V D₀ D _ _ _ _ _ _ _ _ _ _ _ _ _
    F _ _ Φ _ P R _ pad pres ι U _ _ L _ _ r I _ c hc H _ M _ _ N _ _ ν i _ _ Y hY
  have : Shifted N := ⟨(N.place none).toLines⟩
  obtain ⟨_,_,hb⟩ := Calibration.run T ν hc
  have : FreeUl (fubiniOn H (fun _ => U) Prod.mk) := fubiniOn.free fubiniOn.inj_prod
  exact apply_synthesis ha hG pres hb i hY (ExtensionTheory.extension N i R pad T)

end OAI.NumberTheory.BSD.RADCOM.C12
