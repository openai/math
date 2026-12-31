module

public import OAI.NumberTheory.Langlands.CutWindow
public import OAI.NumberTheory.Langlands.RankUL.CutUL
public import OAI.NumberTheory.Langlands.RankUL.WindowUL

/-! Observations of cuts through ultraproducts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections.Packet

variable {ι : Type} {S : ι → RankPP Mat ℝ} (W : ∀ i, (S i).Window)

namespace RankPP.Window

/-- Observe componentwise. -/
def piCut (X : Cut (PP.pi fun i => S i)) : Cut (PP.pi fun i => (W i).dst) :=
  (Cut.exists_ev (fun i => (W i).cut (X.ev i))
    (fun i => (W i).in_cut (X.in_keys.map _))).choose

-- Use expanded ev on LHS, for simp through '.map'.
@[simp] theorem ev_piCut (X : Cut (PP.pi fun i => S i)) (i : ι) :
    (piCut W X).map (evHom _ i) = (W i).cut (X.ev i) := by
  unfold piCut
  exact (Cut.exists_ev (fun i => (W i).cut (X.ev i))
    (fun i => (W i).in_cut (X.in_keys.map _))).choose_spec i

theorem piCut_mono : Monotone (piCut W) := by
  intro X Y h
  apply Cut.le_of_ev
  intro i
  simp only [ev_piCut]
  exact (W i).cut_mono (Cut.le_ev_iff.mp h i)

theorem piCut_place {a : Mat} (e : Frame a) (p : ∀ i, (S i).pred a) :
    piCut W (Cut.place e p) = Cut.place e (fun i => (W i).sp (p i)) := by
  apply Cut.ev_ext
  simp

def piInterval (I : Ivl (PP.pi fun i => S i)) : Ivl (PP.pi fun i => (W i).dst) :=
  ⟨piCut W I.lo, piCut W I.hi, piCut_mono W I.le⟩

@[simp] theorem ev_piInterval (I : Ivl (PP.pi fun i => S i)) (i : ι) :
    (piInterval W I).map (evHom _ i) = (W i).interval (I.ev i) :=
  Ivl.ext (ev_piCut W _ i) (ev_piCut W _ i)

end RankPP.Window

namespace RankUL.WindowUL
open RankPP.Window Filter Topology
variable {W} {U : UFrame ι} {T : RankPP Mat ℝ} {Q : RankPP.UL U S T}
  {V : T.Window} (h : Q.WindowUL W V)

theorem cut_piCut (X : Cut (PP.pi fun i => S i)) :
    h.cut (piCut W X) = V.cut (Q.cut X) := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  simp [piCut_place, h.cls_sp]

theorem ivl_piInterval (I : Ivl (PP.pi fun i => S i)) :
    h.ivl (piInterval W I) = V.interval (Q.ivl I) :=
  Ivl.ext (h.cut_piCut _) (h.cut_piCut _)

include h
theorem tendsto_cutGap (X Y : Cut (PP.pi fun i => S i)) :
    Tendsto (fun i => (W i).cutGap (X.ev i) (Y.ev i)) U.f
      (𝓝 (V.cutGap (Q.cut X) (Q.cut Y))) := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp [cutGap_place]
  exact h.tendsto_wgap _ _

theorem tendsto_cutBonus (X Y : Cut (PP.pi fun i => S i)) :
    Tendsto (fun i => (W i).cutBonus (X.ev i) (Y.ev i)) U.f
      (𝓝 (V.cutBonus (Q.cut X) (Q.cut Y))) := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp [cutBonus_place]
  exact h.tendsto_bonus _ _

end RankUL.WindowUL

end OAI.NumberTheory.Langlands
