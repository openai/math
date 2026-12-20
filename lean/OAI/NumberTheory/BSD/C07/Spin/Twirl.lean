module

public import OAI.NumberTheory.BSD.C07.Spin.Spec
public import OAI.NumberTheory.BSD.C07.Spin.Dance
public import OAI.NumberTheory.BSD.Central.Arith.Trim
import OAI.NumberTheory.BSD.C07.Spin.Adapter

/-!
# Twirl from a dance

Adapt a dance to a visit, by factoring the extension through a trim.
For calibration, transport the charges statement to the client's
measurements of mixed coefficients.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage MeasureTheory
open scoped Quaternion
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {S T U : ArithSys}

section
variable {E : Geo} {P : Probes E S.A.G}
variable [VoiceBuildAPI] [Probes.API]

private theorem in_value (hP : P.Good S.k.G)
    {X : Mosaic S.A.G} (hX : X.Valid E S.k.G.toScalars)
    {A L} (h : X.Value P A L) : X.tone P A = L := by
  obtain ⟨_,_,hs,rfl⟩ := h
  exact mix_of_hear hP (hX.act A).duet (Hear.of_score hs)

namespace Visit

variable {V : Visit S T U} {K : U.A.N.Obj}

private theorem out_value (hP : P.Good S.k.G)
    {Q : Probes E T.A.G} (l : P.Link V.ext.F.G Q)
    (k : V.inc.F.N.obj V.J ≅ₒ K)
    {m} (hm : (V.load K).Standard E m)
    {X : Mosaic S.A.G} (hX : X.Valid E S.k.G.toScalars)
    {L} (h : V.OutValue (m.rebase (V.toLoad k).symm) X Q L) :
    (m.mosaic X).tone ((V.load K).push P) .full = L := by
  obtain ⟨M,_,lin,good,hs,rfl⟩ := h
  have hQ := hP.api.good_of_link l V.ext.linear.G (fun _ => AddFun.Vol.vol_obj _)
  have hR := (V.load K).good_push hP
  have hear : Hear E X.p X.r ((M.push V.inc.F.G).duet x z)
      (m.first X.p (X.act .full)).toDuet :=
    (Hear.of_score hs).trans (Hear.symm ⟨_, m.inter_first_rebase _ _,
      fun _ _ _ _ => ShaFiniteness.Stage.Obj.Iso.bijective _⟩)
  have hu := hm.valid.first (V.load K).linear (hX.act .full)
  refine (mix_of_hear hR hu.duet hear).trans ?_
  exact scored_push hQ hR ⟨lin,good⟩ V.inc.F.G.pairing V.inc.linear.G
    (fun _ => AddFun.Vol.vol_obj _) (fun t => ((l t).push V.inc.F.G).symm)

private theorem cal (hP : P.Good S.k.G)
    (k : V.inc.F.N.obj V.J ≅ₒ K)
    {m} (hm : (V.load K).Turns m P id) :
    V.Calibrated (m.rebase (V.toLoad k).symm) P := by
  intro Q l X Y hX hY Ω _ μ θ g hθ hg h L R hL hR
  have hin (A) : (X.tone P - Y.tone P) A = ∫ t in θ ⁻¹' A.val, g t ∂μ := by
    obtain ⟨_,_,h₁,h₂,e⟩ := h A
    rwa [Pi.sub_apply, in_value hP hX h₁, in_value hP hY h₂]
  rw [← out_value hP l k hm.standard hX hL, ← out_value hP l k hm.standard hY hR]
  simpa only [Pi.sub_apply, id_eq, Gate.full, Set.preimage_univ, setIntegral_univ] using
    hm.charges hX hY hθ hg hin .full

private theorem twirl [MarkAPI] [V.inc.F.N.Full] (hP : P.Good S.k.G)
    (k : V.inc.F.N.obj V.J ≅ₒ K)
    {m} (hm : (V.load K).Dance m P (fun _ => id)) :
    V.Twirl (fun i => (m i).rebase (V.toLoad k).symm) P where
  good i := V.good_of_load k (hm.turns i).standard
  concurrent {i j} h := Motion.Concurrent.rebase (hm.concurrent h)
    (hm.turns i).standard.valid (hm.turns j).standard.valid _
  calibrated i := cal hP k (hm.turns i)

end Visit
end

variable [ArithSys.Pull]

private theorem factor [S.A.Dense] [S.A.Trimmed] (W : Load S U) (rank : W.J.vol = 1) :
    ∃ (T : ArithSys) (V : Visit S T U) (K : U.A.N.Obj), T.A.Dense ∧ T.A.Trimmed ∧
      V.inc.F.N.Full ∧ Nonempty (V.inc.F.N.obj V.J ≅ₒ K) ∧ V.load K = W := by
  obtain ⟨J,⟨k⟩⟩ := U.trimExt.F.N.essSurj W.J
  have hJ : J.vol = 1 :=
    (AddFun.Vol.vol_obj _).symm.trans (k.vol_eq.trans rank)
  let V : Visit S U.trim U := ⟨W.ext.narrow,J,hJ,U.trimExt⟩
  exact ⟨_,V,W.J,inferInstance,inferInstance,inferInstanceAs U.trimExt.F.N.Full,⟨k⟩,
    congrArg (fun e => Load.mk e W.J) W.ext.comp_narrow⟩

theorem CanDance.twirl [MarkAPI] [VoiceBuildAPI] [Probes.API]
    (h : CanDance (fun _ => id)) : TwirlAPI where
  exists_twirl hP := by
    obtain ⟨U,W,m,hm⟩ := h hP
    obtain ⟨T,V,K,dense,trimmed,full,⟨k⟩,rfl⟩ := factor W hm.rank
    exact ⟨T,U,V,_,dense,trimmed,Visit.twirl hP.gen k hm⟩

end OAI.NumberTheory.BSD.Spin
