module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer.Assemble
public import OAI.NumberTheory.Langlands.RankUL.WindowULExists

/-!
# Taking layers through ultralimits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata.Layer

open Filter Topology
open scoped Ac NNReal

variable {I : Type} {U : UFrame I} {S : I → RankPP Mat} {T : RankPP Mat}
  {Q : RankPP.UL U S T} {L : ∀ i, Layer (S i)} {M : Layer T}

/-- Layer ultraproduct. -/
structure UL (Q : RankPP.UL U S T) (L : ∀ i, Layer (S i)) (M : Layer T) where
  wnd (d : ℝ≥0) : Q.WindowUL (fun i => L i d) (M d)
  cls_lift {d e : ℝ≥0} (t : ℝ≥0) (h : t + d ≤ e) {a}
      (p : ∀ i, (L i d).dst.pred a) :
    (wnd e).cls (fun i => (L i).lift t h (p i)) = M.lift t h ((wnd d).cls p)

variable {W : ℝ≥0 → T.Window}

def assembleUL (H : ∀ d, Q.WindowUL (fun i => L i d) (W d)) :
    Assemble L W where
  cls d := (H d).cls
  surj d := (H d).surj
  cls_top d := (H d).cls_top
  cls_bot d := (H d).cls_bot
  cls_sup d := (H d).cls_sup
  cls_inf d := (H d).cls_inf
  cls_map d := (H d).cls_map
  sp_repr p := by
    obtain ⟨p, rfl⟩ := Q.surj p
    exact ⟨p, fun d => (H d).cls_sp p⟩
  gap t h _ p q :=
    tendsto_nhds_unique_of_eventuallyEq ((H _).tendsto_gap _ _) ((H _).tendsto_gap _ _)
      (.of_forall fun i => (L i).lift_gap t h _ _)

def ulOfWindows (H : ∀ d, Q.WindowUL (fun i => L i d) (W d)) :
    UL Q L (assembleUL H).layer where
  wnd := H
  cls_lift t h _ p := ((assembleUL H).lift_cls t h p).symm

theorem exists_ul [RankQuotients.{0}] (Q : RankPP.UL U S T)
    (L : ∀ i, Layer (S i))
    (h : ∀ d, ∃ c, Tendsto (fun i => (L i d).scale) U.f (𝓝 c)) :
    ∃ M, Nonempty (UL Q L M) := by
  let H := fun d => Q.windowUL (fun i => L i d) (h d).choose_spec
  exact ⟨_, ⟨ulOfWindows H⟩⟩

end Strata.Layer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
