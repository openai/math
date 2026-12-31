module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Backed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Restr
public import OAI.NumberTheory.Langlands.RankEmb
import OAI.NumberTheory.Langlands.ULExist
import OAI.NumberTheory.Langlands.RankUL.ULArr
import OAI.NumberTheory.Langlands.RankUL.ULHom
import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Taking corroboration to the limit over dense subsystems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open Filter Topology
open scoped NNReal

theorem Backed.of_dense [RankQuotients.{0}] {I : Type} {S : RankPP Mat}
    {P : I → RankPP Mat} {W : ℝ≥0 → S.Window}
    (U : UFrame I) (f : ∀ i, (P i).Emb S)
    (dense : ∀ {a} (x : S.pred a), ∃ p : ∀ i, (P i).pred a,
      Tendsto (fun i => S.len.dist (f i (p i)) x) U.f (𝓝 0))
    (h : ∀ i, Backed (fun d => (W d).restr (f i).toHom (f i).len_app)) :
    Backed W := by
  have bd : RankPP.Bdd U P := by
    intro a
    refine ⟨S.len (X := a) ⊤, .of_forall fun i => ?_⟩
    rw [← (f i).len_app, RawPP.Hom.app_top]
  obtain ⟨T, ⟨Q⟩⟩ := (RankPP.Bdd.const U S).exists_ul
  obtain ⟨V, ⟨R⟩⟩ := bd.exists_ul
  let F := R.mapEmb Q f
  have ran : Q.diag.range ≤ F.toHom.range := by
    rintro a _ ⟨x, rfl⟩
    obtain ⟨p,hp⟩ := dense x
    exact ⟨R.cls p, (R.mapEmb_cls Q f p).trans (Q.eq_iff.mpr hp)⟩
  let g := Q.diag.liftThrough F.toHom (fun _ => F.injective) ran
  have eg {a} (x : S.pred a) : F (g x) = Q.diag x := Q.diag.app_liftThrough _ _ ran x
  have lg {a} (x : S.pred a) : V.len (g x) = S.len x := by
    rw [← F.len_app, eg, Q.len_diag]
  choose L hL using h
  have t d : Tendsto (fun i => (L i d).scale) U.f (𝓝 (W d).scale) :=
    tendsto_const_nhds.congr' (.of_forall fun i => (hL i d).scale.symm)
  obtain ⟨M, ⟨m⟩⟩ := Layer.exists_ul R L fun d => ⟨_, t d⟩
  refine ⟨M.restr g lg, fun d => ⟨tendsto_nhds_unique (m.wnd d).tendsto_scale (t d), ?_⟩⟩
  intro a x y
  change (M d).gap (g x) (g y) = _
  obtain ⟨w, ⟨A⟩⟩ := Q.exists_window (fun _ => W d) tendsto_const_nhds
  have law (p q : V.pred a) : (M d).gap p q = w.gap (F p) (F q) := by
    obtain ⟨p, rfl⟩ := R.surj p
    obtain ⟨q, rfl⟩ := R.surj q
    dsimp only [F]
    rw [R.mapEmb_cls, R.mapEmb_cls]
    exact tendsto_nhds_unique_of_eventuallyEq ((m.wnd d).tendsto_wgap p q)
      (A.tendsto_wgap _ _) (.of_forall fun i => (hL i d).gap _ _)
  rw [law, eg, eg]
  exact tendsto_nhds_unique (A.tendsto_wgap (fun _ => x) (fun _ => y)) tendsto_const_nhds

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
