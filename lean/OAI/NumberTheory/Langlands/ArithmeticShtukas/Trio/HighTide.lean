module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Beach

/-!
# A primitive is seen in full through varying tight slots
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

variable {c} {x : c.S.pred (bip X Y)} {u : c.Loop (c.G X) (c.G Y)}

lemma track_fret {x : c.J.sys.pred (bip X Y)} (h : c.f.Table x u) :
    c.Tracks (c.J.incl x) u :=
  c.tracks_table (c.J.incl_mem x) (by rw [c.lift_incl]; exact h)

lemma Tracks.turn (h : c.Tracks x u) {g} (hg : g ∈ c.d.good) :
    c.Tracks (c.T.D.action.act (1,g⁻¹) x) (fun z => u (c.D.rot (c.d.chi g) z)) := by
  have l := h.table
  rw [← c.incl h.cover, ← c.T.incl_atLevelAct]
  refine track_fret (fun z t => ?_)
  rw [l, ← c.v.spin hg]

variable [HavePrior]

omit [HavePrior] in
lemma Tracks.twirl (h : c.Tracks x u) {g} (hg : g ∈ c.d.good) :
    ∃ v, c.Tracks (c.T.D.action.act (1,g) x) v := by
  simpa using Exists.intro _ (h.turn (c.d.good.inv_mem hg))

omit [HavePrior] in
lemma root_rate (c : Trio) : c.rate c.root = 1 := by
  rw [rate,c.val_root,div_self c.d.P_pos.ne']

lemma Tracks.hasSound (h : c.Tracks x u) {t} (ht : 0 < t) :
    rk ((c.read t).sp x) = t * c.A.W.rank (c.G X) ∧
    rk ((c.read t).map bip.fst ((c.read t).sp x)) = t * c.A.W.rank (c.G X) := by
  have l : len _ (c.ev t X) = t * c.A.W.rank (c.G X) :=
    (Wires.len_eval ..).trans (by rw [max_eq_left ht.le])
  have e := c.echo c.root ht h.cover
  rw [h.sp] at e
  constructor
  · have a := e.rank
    unfold refRead at a
    rw [c.root_rate,div_one,one_mul] at a
    exact a.symm.trans ((AF.len_graphSb ..).trans l)
  · have a := (e.map bip.fst).rank
    unfold refRead at a
    rw [c.root_rate,div_one,one_mul,← AF.graphOver_top,AF.fst_push_graphOver] at a
    exact a.symm.trans ((Length.sb_top ..).trans l)

variable {I : Type} {U : UFrame I} {r : I → c.Ribbon}

lemma Tracks.surf (h : c.Tracks x u) (hf : Focus U r) {a} (ha : 0 < a) :
    Tendsto (fun i => rk ((r i).rim a x) / (r i).b.mass)
      U.f (𝓝 (a * c.A.W.rank (c.G X))) := by
  have e := swell hf ha (aid _) x (a * c.A.W.rank (c.G X)) (fun g hg => by
    rw [PP.map_aid, ((h.twirl hg).choose_spec.hasSound (mul_pos c.d.P_pos ha)).1]; ring)
  simpa only [tMap_aid, PP.map_aid] using e

lemma Tracks.surge (h : c.Tracks x u) (hf : Focus U r) {a} (ha : 0 < a) :
    Tendsto (fun i =>
        rk (c.S.map (bip.fst ▷ₐ c.wire ((r i).panel a).size) ((r i).rim a x)) / (r i).b.mass)
      U.f (𝓝 (a * c.A.W.rank (c.G X))) :=
  swell hf ha bip.fst x _ (fun g hg => by
    rw [((h.twirl hg).choose_spec.hasSound (mul_pos c.d.P_pos ha)).2]; ring)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
