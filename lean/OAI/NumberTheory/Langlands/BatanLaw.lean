module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shutter.Payload
public import OAI.NumberTheory.Langlands.AG.CycleAPI
import OAI.NumberTheory.Langlands.AG.ChowDegree

/-! # Proof of the Batan law -/

public noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

lemma Op.Token.area {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
    [CycleAPI k] [Good (pt k)] {Y : Space k}
    {θ : Op (toPt Y)} {x} (t : θ.Token x) :
    RA.area θ (RA.of x) = 1 := by
  have : Good Y := t.proper.rep (.id_horiz _)
  have p : BProper (toPt (pt k)) := BProper.id _
  rw [RA.area, ← RA.measure_integral _ t.proper p,
      RA.integral_of,t.integral,map_one,RA.measure,RA.read_one]
  change (ptDeg k (push (𝟙 _) (ptClass k)) : ℝ) = 1
  rw [push_id,ptDeg_ptClass,Rat.cast_one]

variable {k : Type} [CommRing k] {X Y : Space k}
    {G : GD X} {H : GD Y} {f : X ⟶ Y}

lemma EQC.pull_homObj (E : EQC.Bund H) (N : EQC H) (F : G.Map H f) :
    (pull F).obj (homObj E N) = homObj (E.pull F) ((pull F).obj N) := rfl

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space Stile

variable {R : Roster} {S : Shape R}

lemma Stile.Covers.hom {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (U : Bund (S.uTrim 1)) {V : QC (S.uTrim 1)}
    {c : (S.gd 1).Coin ι} {d : (S.gd 1).Coin κ}
    (h : Covers U.obj c.eqc) (l : Covers V d.eqc) :
    Covers (QC.homObj U V) (c.homCoin d).eqc := by
  obtain ⟨M,⟨e⟩,p⟩ := h
  obtain ⟨N,⟨f⟩,q⟩ := l
  let M' : EQC.Bund (S.traffic 1) :=
    ⟨M, fun _ x => (U.property x).equiv (QC.appEquiv e.symm x)⟩
  refine ⟨EQC.homObj M' N, ⟨QC.homObjIso M'.val U e f⟩, fun t => ?_⟩
  let F := S.forgetMap t.le
  refine ⟨(EQC.pull F).mapIso (c.homCoinIso d).symm ≪≫ ?_⟩
  rw [EQC.pull_homObj,EQC.pull_homObj]
  exact EQC.homObjIso _ _ (p t).some (q t).some

lemma bridge_seat {l : ℕ∞} (h : S.Fits 1 l) :
    (S.bridgeMap h).trans (S.seatMap 1) = S.runMap h := rfl

namespace Shutter

def Tracks (E : QC S.arena) (F : EQC (S.gd 1)) : Prop :=
  ∃ M : EQC (S.street 1),
    Nonempty (M.val ≅ (QC.pull (S.leave 1)).obj E) ∧
    ∀ {l} (h : S.Fits 1 l), Nonempty
      ((EQC.pull (S.bridgeMap h)).obj M ≅ (EQC.pull (S.forgetMap h.le)).obj F)

lemma tracks {E : QC S.uArena} {F} (w : Covers ((QC.pull (S.retreat 1)).obj E) F) :
    Tracks ((QC.pull (restriction S)).obj E) F := by
  obtain ⟨T,⟨e⟩,h⟩ := w
  refine ⟨(EQC.pull (S.seatMap 1)).obj T, ⟨(QC.pull (S.seat 1)).mapIso e⟩, fun t => ?_⟩
  rw [collapse]
  exact ⟨(h t).some.symm⟩

variable (S) (a : S.Panel)

lemma tracks_cotangent : Tracks (((H S a).homObj (L S a)).obj) (S.cotangent a).eqc := by
  change Tracks (QC.homObj ((Bund.pull (restriction S)).obj (high S a))
    ((QC.pull (restriction S)).obj (low S a).obj)) _
  rw [← QC.pull_homObj]
  apply tracks
  rw [QC.pull_homObj, cotangent]
  exact Stile.Covers.hom _ (high_covers S a) (low_covers S a)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]

def ink := RA.of (chern (H S a).obj 1)

variable [ProjChowAPI R.k]

lemma matches_price :
    ∃ v : EPicR (S.street 1),
      (S.street 1).stain v = RA.pull (S.leave 1) (ink S a) ∧
      ∀ {l} (h : S.Fits 1 l),
        GD.linePull (S.bridgeMap h) v =
          GD.linePull (S.forgetMap h.le) (EPicR.cls (S.panelLine a)) := by
  obtain ⟨L,e,t⟩ := (high_covers S a).line ((high_card S a).pull _)
  refine ⟨GD.linePull (S.seatMap 1) (RealCoeff.of L.cls), ?_, fun h => ?_⟩
  · rw [GD.stain_pull, GD.stain_cls,e,ink,RA.pull_of,RA.pull_of]
    rw [chern_pull (high S a).property,←A.pull_comp]
    change _ = RA.of (A.pull (S.leave 1) (chern
      ((QC.pull (restriction S)).obj (high S a).obj) 1))
    rw [chern_pull (high S a).property, ←A.pull_comp]
    rfl
  · rw [← GD.linePull_trans, bridge_seat]
    change EPicR.pull (S.runMap h) (EPicR.cls L) =
      EPicR.pull (S.forgetMap h.le) (EPicR.cls (S.panelLine a))
    rw [EPicR.pull_cls, EPicR.pull_cls]
    exact congrArg RealCoeff.of (t h)

end Shutter
open Shutter

variable (S)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [CycleAPI R.k] [Good (pt R.k)] [ChernAPI R.k] [ProjChowAPI R.k]
    [ChowModelAPI R.k]
    [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
    [chain.BrickMass R.p R.k R.n R.E]

theorem exists_ink (r : S.RankOne) :
    ∃ B : S.Batan, B.X = fun a => RA.of (chern (H S a).obj 1) := by
    choose M e t using tracks_cotangent S
    choose v f g using fun a => matches_price S a
    refine ⟨{
      E := fun a => ((H S a).homObj (L S a)).obj
      X := fun a => ink S a
      rank := fun a => (euler S r a).hom_rank
      nil := fun a => by
        change _ ^ ((grade S a).dim + 1) = _
        rw [ink, ← map_pow, (euler S r a).nil,map_zero]
      segre := fun a => ?_
      top := ?_
      trimE := M
      trimPrice := fun w => ∑ a, S.signed w a • v a
      leaveE := fun a => (e a).some
      bridgeE := fun h a => (t a h).some
      leavePrice := fun w => by simp only [map_sum,map_smul,f]
      bridgePrice := fun h w => by
        rw [widthPrice_signed_formula]
        simp only [map_sum,map_smul,g]
    }, rfl⟩
    · have h := congrArg (PowerSeries.map RA.of.toRingHom) (euler S r a).segre
      simp only [map_mul,map_pow,map_add,map_one, PowerSeries.map_C,PowerSeries.map_X] at h
      exact h
    · simp only [ink,←map_pow, ←map_prod]
      exact (mass S r).area

theorem batanLaw : S.BatanLaw where
  exists_batan r := ⟨(exists_ink S r).choose⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
