module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hymn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Plant
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced

import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryBackground
import OAI.NumberTheory.Langlands.FundamentalCurve.StagePencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Package
import OAI.NumberTheory.Langlands.FundamentalCurve.Saturation

import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.UnaryRestrict

/-! Stamp. Backdrop for Zones: charts as desks (first properties). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Shadow Forms
variable {k : Type} [Field k] {G : Ground} {A : Arena G}

namespace Scores

theorem HasDebit.restrict {W : Type} {P : Pool W} {d : Model k P} {s : Scores A d.R}
    [A.Top] (R : G.Region) (h : s.HasDebit d) : (s.restrict R).HasDebit d := by
  obtain ⟨δ,e⟩ := h
  exact ⟨fun p => δ (A.inc p.val), {
    nonneg := fun _ => e.nonneg _
    continuous := fun hx => (e.continuous hx).comp (A.continuous_inc.comp continuous_subtype_val)
    strict := fun hx => (s.restrict_strictAt R).trans (e.strict hx)
    move := fun _ _ => e.move _ _
    bound := fun _ _ _ _ hx hg => e.bound _ _ _ _ hx (fun i j => (hg i j).of_restrict)
  }⟩

end Scores

namespace Standard.StageData.Good

open Filter _root_.Topology
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P} {E : Nat.Primes → Type}
  {D : StageData E A d} (h : D.Good) {R : G.Region} (c : D.circles.Total R)
  {F : W.Frame d} {S : Retained}

include h c

lemma backdrop_closed [W.Laws] (good : F.Good D.sc)
    {I} {x} (y : ℕ → (D.stage S).Chart) (hx : x ∈ d.onWord I) (hr : D.sc.rat x)
    (hy : ∀ n, y n ∈ (D.stage S).word I ∧ (D.sc.restrict R).Strict (D.read S (y n)))
    (hl : Tendsto (fun n => D.sc.rank (D.read S (y n) - x)) atTop (𝓝 0)) :
    ∃ z, D.read S z = x ∧ (D.sc.restrict R).Strict (D.read S z) := by
  have st : (D.sc.restrict R).Strict x :=
    ⟨hr, fun p => (good.word_point hx hr _ (fun n => ⟨(D.tracks S (hy n).1).mem,
      ((hy n).2.strictAt p).of_restrict⟩) hl).ok⟩
  obtain ⟨f,t⟩ := h.tracks (S := S) (okOfStrict c st) hx
  have a : (D.stage S).Obs I f := by
    refine ⟨t.bg, fun p j u hu =>
      (t.reads p Classical.ofNonempty).commute_of_approx h.closed ?_⟩
    intro r pos
    obtain ⟨n,b⟩ := (hl.eventually (gt_mem_nhds pos)).exists
    refine ⟨_,_,D.read_at S (y n) p _,Stage.Obs.accept (hy n).1 p j u hu, fun v => ?_⟩
    have g := (D.ok S (y n)).rat
    rw [h.rank, profile, profile, ← D.sc.tr_sub _ hr g,
      D.sc.rank_tr _ (D.sc.rat_sub hr g), ← neg_sub, D.sc.rank_neg]
    exact b.le
  exact ⟨a.chart, t.origin, (show D.read S a.chart = x from t.origin).symm ▸ st⟩


lemma backdrop_clear [(D.sc.restrict R).Gates d] (fin : (Set.univ \ S).Finite) :
    ∃ g : ℕ → (D.stage S).Chart,
      (∀ n, IsUnit (g n) ∧ (D.sc.restrict R).Strict (D.read S (g n))) ∧
      ∀ x, ∃ n, (D.sc.restrict R).Strict (D.read S (g n * x)) := by
  obtain ⟨a,e⟩ := h.door c fin
  obtain ⟨u,b,k⟩ := e.inv
  have i := Set.subset_univ S
  refine ⟨fun n => D.del i a ^ n, fun n =>
    ⟨(h.isUnit ((D.del_read i _).trans b) k).pow n, ?_⟩, fun x => ?_⟩
  · beta_reduce
    erw [← map_pow (D.del i) a n, D.del_read]
    exact strict c _
  · obtain ⟨n,y,f⟩ := h.clear i fin a e.pos x
    exact ⟨n,by rw [← f, D.del_read]; exact strict c _⟩

lemma backdrop [W.Laws] (good : F.Good D.sc) [(D.sc.restrict R).Gates d]
    (fin : (Set.univ \ S).Finite) (e : Deco (CommAlgCat.of k (D.stage S).Chart)) :
    (Desk.onWires (W := W.restrict R) (D.stage S) (.gen 0) (D.sc.restrict R) e).Background where
  inj hx hy r :=
    have tx := (D.bg S ..).mp hx
    have ty := (D.bg S ..).mp hy
    tx.ext ((show D.origin S _ = D.origin S _ from r).symm ▸ ty)
  rat hx := ((D.bg S ..).mp hx).ok.rat
  fromStrict hx st := by
    obtain ⟨f,t⟩ := h.tracks (S := S) (okOfStrict c st) hx
    exact ⟨_,t.bg,t.origin⟩
  clear := backdrop_clear h c fin
  closed _ hx hr hy hl := backdrop_closed h c good _ hx hr hy hl
  lsc _ _ hx _ hy hl := (good.word_lsc hx _ hy hl).2

end Standard.StageData.Good

namespace Tower

open Standard
variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]

theorem inner_strict (S : Cof) (x) :
    (T.high.score.restrict (T.high.innerRegion S)).Strict x ↔ T.mid.OK S.val x := by
  constructor
  · intro h
    refine ⟨h.rat, ?_, False.elim⟩
    rintro p _ hp ⟨q,hq,rfl⟩
    exact h.ok ⟨q,p,hp,hq⟩
  · intro h
    refine ⟨h.rat, ?_⟩
    rintro ⟨q,p,hp,hq⟩
    exact h.retained hp ⟨q,hq,rfl⟩

theorem inner_unary (S : Cof) :
    (T.mid.stage S.val).Unary (T.high.score.restrict (T.high.innerRegion S)) id where
  pose_bijective := Function.bijective_id
  bg_iff := by
    intro f I
    erw [T.mid.bg, T.inner_strict]
    exact ⟨fun h => ⟨h.ok,h.mem,h.eq⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩


variable [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
  [T.high.ExtraScores] [T.low.score.Gates B.model]

theorem zone_background (U : Deco.Family T.canvas.span.total) (i) :
    (T.zones.desk U i).Background := by
  have play := Level.CoreScores.play (L := T.high)
  cases i with
  | left =>
    have : Scores.Play T.high.game.model T.high.score := play
    exact T.high.operators.single_stage.background (W := T.high.wires) T.high.frame_good
      (T.canvas.paint U .left)
  | mid S =>
    have r : Scores.Play B.model (T.high.score.restrict (T.high.innerRegion S)) := inferInstance
    exact @Stage.Unary.background _ _ _ _ (T.high.wires.restrict (T.high.innerRegion S))
      _ _ _ _ _ _ (T.inner_unary S) _ r _
      (T.high.frame_good.restrict _) (T.canvas.paint U (.mid S))
  | right S =>
    have : (T.right.sc.restrict T.low.finitePlaces).Gates B.model :=
      inferInstanceAs ((T.low.score.restrict _).Gates B.model)
    exact (Fabric.good (T := T)).backdrop (W := T.low.wires)
      T.low.finite_total T.low.frame_good
      (show (Set.univ \ S.val).Finite from S.property.subset (fun _ h => h.2)) (T.canvas.paint U (.right S))

end Tower

namespace Forms.Desk

structure Studio (X : Desk k) : Prop where
  play : X.s.Play X.D
  background : X.Background
  audit : X.Audit
  pencils : X.D.Pencils
  diffuse : X.B.HasDiffuse X.a X.s
  sylvester : X.s.Sylvester
  longView : X.s.LongView
  merges : X.B.Merges (fun f => X.s.Pres X.s 1 (f.atModel X.a))
  close : X.B.CanClose

variable {X : Desk k}

theorem Studio.valid (h : X.Studio) (mk : X.Marked) (p : X.meter.Priced) :
    X.Valid where
  play := h.play
  regular := p.regular
  carries := p.carries
  rat x := by
    obtain ⟨_,hx⟩ := Stage.Chart.cover x
    exact h.background.rat (Stage.Obs.bg hx)
  row_ok r := by
    have d := X.d.hom_push (X.row r)
    rw [mk.backward] at d
    exact d

theorem Studio.equip (h : X.Studio) (mk : X.Marked) (pl : X.Planted) :
    X.Equipped :=
  { h with marked := mk, diffuse := fun _ => h.diffuse, planted := pl }


end Forms.Desk

variable {W : Type} {P : Pool W}

private structure Tuning (d : Model k P) (s : Scores A d.R) : Prop where
  play : s.Play d
  debit : s.HasDebit d
  pencils : d.Pencils
  diffuse : d.HasDiffuse s
  sylvester : s.Sylvester
  longView : s.LongView

private theorem Tuning.restrict [A.Top] {d : Model k P} {s : Scores A d.R} [s.Regular]
    (h : Tuning d s) (R : G.Region) : Tuning d (s.restrict R) := by
  have := h.play
  have := h.sylvester
  have := h.longView
  obtain ⟨i,x,m,c⟩ := h.diffuse
  exact ⟨inferInstance, h.debit.restrict R, h.pencils, ⟨i,x,m,c.restrict R⟩, inferInstance, inferInstance⟩

private theorem widen_studio (X : Desk k) (bg : X.Background) (tune : Tuning X.D X.s)
    (sep : X.d.unitBills → TopologicalSpace.SeparableSpace X.A.Pt)
    (room : X.B.MatrixRoom) {j} (merge : X.B.Merges j)
    (grow : ∀ f, j f → X.s.Pres X.s 1 (f.atModel X.a)) :
    X.Studio := by
  have := tune.play
  refine ⟨tune.play, bg, X.audit tune.debit sep, tune.pencils,
    X.B.hasDiffuse_of_clear X.a tune.diffuse (fun _ _ hx h => bg.fromStrict hx h.strict),
    tune.sylvester, tune.longView, ?_, (Stage.closedTheorem _ room).canClose⟩

  exact {
    pack I J a b c := by
      obtain ⟨f,l,g,v⟩ := merge.pack I J a b c
      exact ⟨f,l,grow _ g,v⟩
    return_ A I J a b c := by
      obtain ⟨f,l,g,v⟩ := merge.return_ A I J a b c
      exact ⟨f,l,grow _ g,v⟩ }

namespace Tower
open Standard

variable {B : Base} [B.R.NeutralTensor] [B.model.Pencils]
  {T : Tower B} [SecondCountableTopology T.K]

private theorem tuning (L : T.Level) [L.CoreScores] [L.ExtraScores] [L.Supply] :
    Tuning B.model L.score :=
  ⟨Level.CoreScores.play, L.hasDebit, inferInstance, L.diffuse, inferInstance, inferInstance⟩

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
  [T.high.ExtraScores] [T.low.ExtraScores] [T.high.Supply] [T.low.Supply]
  [T.low.score.Gates B.model]

theorem zone_studio (U : Deco.Family T.canvas.span.total)
    (left : ¬(T.canvas.paint U .left).unitBills) (i) :
    (T.zones.desk U i).Studio := by
  have bg := T.zone_background U
  cases i with
  | left =>
    let c := Context.free T.high.ground.Z 1
    have pack := T.high.merges _ (T.high.amplifies c)
    have hc := T.high.hasClear (c := c) Nat.one_pos
    exact widen_studio _ (bg _) (tuning T.high) (fun h => (left h).elim)
      (hc.matrixRoom T.high.frame_good.toSound pack) pack
      (fun _ h => (h.clean _).pres T.high.frame_good)

  | mid S =>
    let R := T.high.innerRegion S
    exact widen_studio _ (bg _) ((tuning T.high).restrict R)
      (fun _ => inferInstanceAs (TopologicalSpace.SeparableSpace R.ground.Pt))
      (T.mid_matrix S.val) (T.mid_merges S.val) (fun _ h => (h.pres T.high.frame_good).restrict R)
  | right S =>
    let R := T.low.finitePlaces
    exact widen_studio _ (bg _) ((tuning T.low).restrict R)
      (fun _ => inferInstanceAs (TopologicalSpace.SeparableSpace R.ground.Pt))
      (T.right_matrix S.val) (T.right_merges S.val) (fun _ h => (h.pres T.low.frame_good).restrict R)

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
