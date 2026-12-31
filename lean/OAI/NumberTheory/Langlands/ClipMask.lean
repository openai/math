module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.Mask
public import OAI.NumberTheory.Langlands.AG.ECy.Clip
import OAI.NumberTheory.Langlands.AG.ECy.Push
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.Smooth

/-! Clipping cycles to the mask. -/

public section
namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory Set

variable {k : Type} [Field k] [ChartDimAPI k] {X Y : Space k}

lemma ECy.clip_eq [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k]
    (hx : Charted X) (hy : Charted Y) {f : Y ⟶ X} (hc : ClosedImm f) (ho : Etale f)
    {n} (hd : DimLE X n) (z : ECy X n) :
    clip (range (ptMap f)) z = push f (pull f z) := by
  have hp := PQPProper.of_closedImm hy hx hc
  have dy := hy.dimLE_etale hx ho hd
  have := ChartDimAPI.mono (ChartDimAPI.closed_immersion hc)
  refine ext_coeff hx hd fun x h => ?_
  rw [coeff_clip hx hd _ _ _ h]
  split
  · rename_i he
    obtain ⟨y,rfl⟩ := he
    obtain ⟨r,hr,q⟩ := coeff_pull hx hy ho hd y ((hy.hasDim_etale hx ho y).mp h)
    have s : IsPullback (𝟙 _) (𝟙 _) f f :=
      isPullback_of_app rfl (fun _ _ _ e _ => e)
        (fun _ y _ e => ⟨y,rfl,(Space.mono_iff_injective _).mp inferInstance _ e⟩)
    apply mul_left_cancel₀ hr.ne'
    rw [← q, ← q,pull_push hp ho s,pull_id,push_id]
  · exact (coeff_push_of_notMem hx hy hp hd dy h ‹_› _).symm

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open Langlands

open Langlands.AG Space _root_.CategoryTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [ECyAPI R.k] [Cup.API R.k] [CycleAPI R.k] [FlatAPI R.k]
  [EulerAPI R.k] [CarrierAPI R.k] [RiseAPI R] [Steam R.k]
  {S : Shape R} [S.Canvas] [S.CanopyAPI] [S.BedAPI]

lemma Rated.clip {D : Setting R} {O : Layer S} [NeZero O.level]
    {r : Reading D O} {ν μ} (d : r.Rated ν μ) (ho : O.Valid)
    {X Y : Space R.k} {H : GD X} {I : GD Y}
    {f : X ⟶ S.atlas O.level} {g : Y ⟶ O.sp}
    (hy : Cup.Stage O.spAct.gd I g)
    (u : Y ⟶ X) (s : IsPullback g u O.spBase f) (U : I.Map H u)
    {v : Set Y.Pt} (hv : IsClopen v) (hst : I.Stable v) {c : ℝ}
    (hw : ∀ (b : Badge S (baseAlg R.k)) x, b.low O.level = f.app x →
      ν.amount {a | ∃ y, bpt ((ptIso _).hom ≫ ofPoint y) ∈ v ∧
        u.app y = x ∧ g.app y = r.lands b a} = c)
    {n ls} (t : Cup.Ticket (S.gd O.level) (S.overhead O.level) n H f ls)
    (z : ECy X n) :
    μ.cup.app I g (ls.map (GD.linePull U)) (ECy.clip v (ECy.pull u z)) =
      c * (S.rawDegree O.level).cup.app H f ls z := by
  let j := (Y.red v).ι
  have hc : ClosedImm j := hy.charted.red_closed hv.isClosed
  have rj : Set.range (ptMap j) = v := range_red v
  have he := (hy.charted.open_of_closedImm hc (by rw [rj]; exact hv.isOpen)).etale
  have hj := Cup.stage_red hy.charted (hy.fresh d.valid.fresh).toAiry hv.isClosed hst
  have hu := Steam.base (S.bed _).charted ho.bed.charted ho.stem t.charted s
  have hu' := (MiniEtale.of_etale he).comp hu
  have m : r.Mask ν c f (j ≫ u) (j ≫ g) := by
    refine ⟨by rw [Category.assoc,s.w,Category.assoc], ?_,?_⟩
    · have := ChartDimAPI.mono (ChartDimAPI.closed_immersion hc)
      exact fun _ _ a b => (Space.mono_iff_injective _).mp this _ (s.app_ext b a)
    intro b x h
    convert hw b x h using 2
    ext a
    simp only [Set.mem_ofPred_eq,beneath]
    constructor
    · rintro ⟨w,p,q⟩
      exact ⟨j.app w, by rw [← ptMap_ratPt]; exact rj.le (Set.mem_range_self _),p,q⟩
    rintro ⟨y,hv,p,q⟩
    obtain ⟨w,rfl⟩ := hj.charted.exists_ratPt_lift hy.charted (rj.symm ▸ hv)
    exact ⟨w,p,q⟩
  have hd := Steam.dim t.charted hy.charted hu t.dim
  obtain ⟨J,hJ⟩ := hj.cart
  have pull := (d.mask ho t.toStage (hj.comp hy) hu' m).cup
    (S.weight _).valid d.valid t (hj.comp hy) (J.trans U)
    (show n - n = _ by simp) z
  rw [Cup.Tether.cap, Cup.Tether.app_etale] at pull
  rw [← rj,ECy.clip_eq hy.charted hj.charted hc he hd,
    d.valid.laws.push hy hd hj.charted (Steam.dim t.charted hj.charted hu' t.dim)
      hj.proper J hJ,Steam.pull_comp (MiniEtale.of_etale he) hu]
  · simpa only [List.map_map,Function.comp_def, ← GD.linePull_trans] using pull
  · intro _ h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact Cup.port_pull (t.port _ hx) U

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
