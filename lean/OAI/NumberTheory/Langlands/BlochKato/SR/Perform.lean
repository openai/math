module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Orchestra
public import OAI.NumberTheory.Langlands.BlochKato.SR.Reprise
import OAI.NumberTheory.Langlands.BlochKato.SR.Sky.SongSky
import OAI.NumberTheory.Langlands.BlochKato.SR.Festival

/-!
# Skies via pressure shows
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

lemma perform (ct : CrownTheory) (o : Orchestra) (s : Stitch)
    {b} (h : B.SR S b) (hr : T.Rented) :
    ∃ Y : Sky T, Y.Feature Device.Ripe ∧ Y.Thread := by
  obtain ⟨C,hC⟩ := Movie_venues h hr.leased hr.split
  obtain ⟨F,hF⟩ := o T
  have show_at (j : ℕ) : ∃ A : Arena T, A.Show F ∧
      A.s.C = C ∧ j ≤ A.s.K ∧ j ≤ A.s.P := by
    obtain ⟨V,hv,v⟩ := hC j
    obtain ⟨A,rfl,ha⟩ := hF V hv
    exact ⟨A,ha,v⟩
  choose A ha c j p using show_at
  have hst := fun j => (ha j).stable
  obtain ⟨Z,hz⟩ := ct.grows UFrame.omega (fun j => (A j).g) _ _
    (.of_forall fun j => ⟨(hst j).law,(hst j).capped,(hst j).slots⟩)
  obtain ⟨heat,warm,hot⟩ := ct.warms hz _ (fun j => (A j).heat)
    (.of_forall fun j => (hst j).hot)
  let Y : Sky T := ⟨_,A,Z,heat,C⟩
  have climb : Y.U.f ≤ atTop := UFrame.omega_le_atTop
  have st : Y.Stable :=
    ⟨inferInstanceAs UFrame.omega.CI,hst,hz,warm,hot,
      (tendsto_atTop_mono j tendsto_id).mono_left climb,
      (tendsto_atTop_mono p tendsto_natCast_atTop_atTop).mono_left climb,c⟩
  have ready : Y.Ready :=
    ⟨st,fun j => (ha j).capital,fun j => (ha j).listens,fun j => (ha j).prices⟩
  have th := Sky.thread st climb (fun j => (ha j).broadcast)
  exact ⟨Y,⟨ready, fun tight => Sky.wealth st tight (fun j => (ha j).funded),
    s Y hr.wet ready th⟩,th⟩


public theorem Orchestra.reprise (o : Orchestra) (ct : CrownTheory) (s : Stitch) (f : Finale) :
    Reprise := by
  intro K _ _ _ n m B S c b On h supply
  refine Festival.repertory ?_ f
  obtain ⟨C,hC,g⟩ := supply
  refine ⟨C,hC,fun ε he l => ?_⟩
  obtain ⟨T,t,a,b,d,e⟩ := g ε he l
  obtain ⟨Y,y,u⟩ := perform ct o s h t
  exact ⟨T,Y,a,b,d,y,e,t,u⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
