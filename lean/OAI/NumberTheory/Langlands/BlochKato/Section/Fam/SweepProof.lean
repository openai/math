module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PaintAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.BlochKato.Warp.Gesture
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.RankedSamples
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-!
# Free axis product estimates on regular scores (§S8)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open ArithmeticGeometry.Langlands Combinatorics.Langlands Langlands

open Langlands.ArithmeticIntersections.Packet Langlands.Mark _root_.Filter _root_.Topology

variable {D : DivSys} {F : Fam D} [Scene F]

private theorem level_fix {x : Score2 F.Generic} {g : Sym} (hx : g • x = x)
    {y} (hy : y ∈ x.levelSet) : g • y = y := by
  rcases hy with rfl|rfl|⟨t,rfl⟩|⟨t,rfl⟩
  · exact RankAction.bot ..
  · exact RankAction.top ..
  · exact congrArg (fun z : Score2 F.Generic => z.ge t) hx
  · rw [Score.gt]
    change RankAction.iso _ g _ = _
    simp only [OrderIso.map_iSup]
    exact iSup_congr fun u => iSup_congr fun _ => congrArg (fun z : Score2 F.Generic => z.ge u) hx

variable [F.Sound] [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

private theorem shaped {x z : Score2 F.Generic} (hx : ∀ i, (F.free.pot i).Regular x)
    {S} (h : Supports S x) (hz : z.FiniteStep) (l : z.levelSet ⊆ x.levelSet) :
    ∃ n, ∃ (A : FlagChain F.Generic n), ∃ p, StrictAnti p ∧ z = A.point p ∧
      (∀ j, F.Good (A.cut j)) ∧ Supports S A.cut := by
  obtain ⟨n,A,p,_,hp,k,eq⟩ := hz.exists_point
  have m j : A.cut j ∈ x.levelSet :=
    l (Or.inr (Or.inr (Or.inl (eq ▸ Set.mem_range_self j))))
  refine ⟨_,A,p,hp,Score2.toScore_injective k.symm,
    fun j => F.rr.regular_good fun i => (F.free.slopeFacts i).regular_level (hx i) (m j),?_⟩
  intro g hg
  funext j
  exact level_fix (h g hg) (m j)

variable [BasicAPI] [AxisAPI] [OrdinaryAPI] [PaintAPI] [Scope.SunAPI]

private theorem extend_estimate (h : F.Swept) (P : BareProduct F.Generic)
    {x y : Score2 F.Generic} (ha : Apart x y)
    (hx : ∀ i, (F.free.pot i).Regular x)
    (hy : ∀ i, (F.free.pot i).Regular y)
    {i s t} (hs : (F.free.pot i).SlopeLe x s) (ht : (F.free.pot i).SlopeLe y t) :
    F.free.pot i (x+y) = F.free.pot i x + F.free.pot i y ∧
    (F.free.pot i).SlopeLe (x+y) (Real.sqrt (s^2+t^2)) := by
  obtain ⟨u,hu,fu,lu⟩ := Score2.approx_levels x
  obtain ⟨v,hv,fv,lv⟩ := Score2.approx_levels y
  have su n := (F.free.slopeFacts i).sublevel (lu n) hs
  have sv n := (F.free.slopeFacts i).sublevel (lv n) ht
  obtain ⟨L,R,c,d,X,Y,j⟩ := ha
  have est n :
      F.free.pot i (u n + v n) = F.free.pot i (u n) + F.free.pot i (v n) ∧
      (F.free.pot i).SlopeLe (u n + v n) (Real.sqrt (s^2+t^2)) := by
    obtain ⟨_,A,p,hp,e,a,U⟩ := shaped hx X (fu n) (lu n)
    obtain ⟨_,B,q,hq,f,b,V⟩ := shaped hy Y (fv n) (lv n)
    obtain ⟨I,w⟩ := Warp.arrange h P a b ⟨_,_,c,d,U,V,j⟩
    rw [e,f]
    exact (w i).tensor hp hq (e ▸ su n) (f ▸ sv n)
  have e : Tendsto (fun n => u n + v n) atTop (𝓝 (x+y)) := by
    simpa [Score2.coneAdd_eq] using hu.coneAdd hv
  have slope : (F.free.pot i).SlopeLe (x+y) (Real.sqrt (s^2+t^2)) :=
    Concave.slopeLe_of_tendsto e tendsto_const_nhds (.of_forall fun n => (est n).2)
  have du := Concave.tendsto_of_slope_band hs hu su
  have dv := Concave.tendsto_of_slope_band ht hv sv
  have dc := Concave.tendsto_of_slope_band slope e fun n => (est n).2
  exact ⟨tendsto_nhds_unique (dc.congr fun n => (est n).1) (du.add dv), slope⟩

private theorem swept (hs : F.Swept) (hl : F.Localized) :
    F.SweepFacts where
  bare := Warp.bare hs hl
  tensor ha hx hy i := by
    have P := Warp.bare hs hl
    obtain ⟨_,a⟩ := hx i
    obtain ⟨_,b⟩ := hy i
    exact ⟨(extend_estimate hs P ha hx hy a b).1,fun _ _ a b =>
      (extend_estimate hs P ha hx hy a b).2⟩

public theorem sweepAPI : SweepAPI where
  sweep _ _ _ hs hl := swept hs hl

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
