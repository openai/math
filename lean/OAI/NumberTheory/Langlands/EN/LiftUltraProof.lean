module

public import OAI.NumberTheory.Langlands.EN.LiftUltraAPI
public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler
public import OAI.NumberTheory.Langlands.LMS.Stage.StageUltra
public import OAI.NumberTheory.Langlands.Rack.LimitAPI
public import OAI.NumberTheory.Langlands.EN.UltraAPI
public import OAI.NumberTheory.Langlands.Row.LimitTheory.RowLimitAPI
public import OAI.NumberTheory.Langlands.LMS.Stage.StageCost
import OAI.NumberTheory.Langlands.EN.HeightOfMin
import OAI.NumberTheory.Langlands.EN.LiftGeo.Compat.GeoMix
import OAI.NumberTheory.Langlands.LMS.Stage.Ultra.Minimizer
import OAI.NumberTheory.Langlands.LMS.Stage.Ruler.RulerCost
import OAI.NumberTheory.Langlands.BT.Limit

/-!
# Lifts through ultralimits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN
open LMS Filter Topology

variable [JTheory.{0}] [HaveHeight.{0,0}] [Rack.LimitAPI]

private theorem assemble
    {V I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I}
    {n : V → ℝ} {Ws : (i : I) → World (F.K i) V} {W : World K V}
    (U : WorldUL E s Ws W) [WorldULResults E s Ws W] [∀ i, WorldLaw (Ws i)] [WorldLaw W]
    (ps : ∀ i, LiftPack (Ws i) n) {Ss : ∀ i, Stage (ps i).C n}
    (r : ∀ i, (ps i).S.Ruler (s.distFactor i) (Ss i))
    {D : Ac.{0}} [Tensor D] [Rows D] {T : Stage D n} {P}
    {R : Row.Limit F.U.ultra (fun i => (ps i).C) D}
    (h : R.RegLimit E.sgMirror (fun i => (ps i).reg) P)
    (L : Stage.Ultra R Ss T) :
    ∃ p : LiftPack W n, LiftPack.JointUL U ps p := by
  have wt : W.wt = n := funext fun v => tendsto_nhds_unique (U.wt v)
    (tendsto_const_nhds.congr fun i => by rw [(ps i).L.wt])
  choose m hm using fun t => LiftGeo.ultra (U.geo t) h (L.site t)
    (fun i => (ps i).L.geo t) (fun i => (r i).site t)
  have mix := (hm .gen).mixes (fun i => (ps i).L.mixes_iff.mp (ps i).mixes)
  have min (q : RefSpec V) (hq : q.Valid W.wt) {A} (z : W.Refs q A) :
      (m .gen).map (W.minimizer q z) =
        T.minimizer q (fun j => (m _).map (z j)) := by
    have hn : q.Valid n := wt ▸ hq
    have hi (i) : q.Valid (Ws i).wt := (ps i).L.wt.symm ▸ hn
    choose a ha using fun j => (U.geo _).exists_rep (z j)
    apply L.minimizer_of_strong (fun j => hm _ (ha j)) hn
    apply ((hm .gen).strong
      (U.minimizer q hq (.of_forall hi) (zs := fun i j => a j i) (z := z) ha)
      (mix.tight _)).congr
    refine .of_forall fun i => ?_
    rw [(ps i).L.map_minimizer q (hi i)]
    exact (r i).gen_minimizer hn _
  have hv : ∀ v, 0 ≤ W.wt v := wt.symm ▸ (fun v => (T.pos v).le)
  let m' : Lift W T P :=
    { geo := m
      wt := wt
      gen_isometric := mix.isometric
      map_sunAt := by
        intro t A x
        obtain ⟨xs, hx⟩ := U.gen.exists_rep x
        apply (hm _ (U.sunAt t hx)).unique
        refine (L.sun_rep t (hm .gen hx)).congr (.of_forall fun i => ?_)
        rw [(ps i).L.map_sunAt, (r i).site_sun]
      height := fun x => W.height_of_map_min T _
        (Isometry.of_dist_eq mix.isometric) ((m .gen).map_zero _)
        (fun y => min _ (RefSpec.valid_oneGen hv) (fun _ => y)) x
      map_minimizer := min
      gaussian := mix.gaussian }
  have rect := L.rect (.of_forall fun i => (r i).rect (ps i).rect)
  refine ⟨⟨D, T, rect, P, m', m'.mixes_iff.mpr mix⟩, ⟨?_⟩⟩
  intro t Ω _ J gs hg
  obtain ⟨g, hj, he⟩ := Rack.LimitAPI.joint_vlimit_finite (L.site t)
    (hg.mono fun i => Rack.LimitAPI.joint_resize ((r i).site t))
  refine ⟨g, hj, ?_⟩
  intro A x xs hx _ hxg
  exact he (h.rep (E.base A).sg) _ _ (hxg.mono fun i hi => ⟨_, hi, rfl⟩)
    (fun a => hm t (hx a))

theorem liftUltraProof [Stage.HaveRuler.{0,0}] [Stage.HaveUltra.{0,0}]
    [Row.LimitTheory.{0}] [UltraResults] : LiftUltraAPI where
  lift {V I F K E s _ _ _} U _ _ _ ps := by
    choose Ss h using fun i => Stage.HaveRuler.exists_ruler (ps i).S (s.distFactor i)
      (inv_pos.mpr (s.D_pos i))
    obtain ⟨D, _, _, R, hR, -⟩ := Row.LimitTheory.exists_full F.U.ultra (fun i => (ps i).C)
    obtain ⟨P, hP⟩ := hR.regLimit E.sgMirror (fun i => (ps i).reg)
    obtain ⟨T, ⟨L⟩⟩ := Stage.HaveUltra.exists_ultra F.U.ultra R Ss
    exact assemble U ps (fun i => (h i).some) hP L

end OAI.NumberTheory.Langlands.EN
