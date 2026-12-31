module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Feed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Reed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationAPI
import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree

/-!
# Taking quotients along the two readings

A station is a descended tape (or still the top tape)
in synchrony with its first-machine reading; a path relays a
mixed projection to the corresponding quotient, faithfully on
all paired cuts. No density request at child stations: the only
use of density in descent is at the root.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac


open Mixed

variable {g : ℕ} {τ : PlaceTower} {B : Base} [B.R.Full]
variable {M : Press g τ} {k : ℕ} {W V Z : Width g} {a b d : Vec g}

structure Station (B : Base) [B.R.Full] (M : Press g τ) (k : ℕ) (W : Width g) (a : Vec g)
    extends Hub B.R where
  D : ScorePair (Cut M W a (τ.K k)) X.Cut

namespace Station

open ArithmeticGeometry.Langlands

variable {S : Station B M k W a} {T : Station B M k V b} {U : Station B M k Z d}

structure Valid (S : Station B M k W a) : Prop where
  pos : Pos a
  neutral : S.X.Neutral
  covers : S.toHub.Covers (τ.K k)
  ratio : S.D.ratio = 1 / (τ.K k).d
  resonate : S.D.Resonant (M.ar k) _ (B.pal (τ.K k)) S.X
  cones : HasCones S.D
  sync : 0 < W.w →
    (S.toHub.reed (τ.K k)).Full (S.D.ratio * (axes a).r (τ.K k)) W.w ∧
    (M.reed (τ.K k) (axes a) W).Sync (S.toHub.reed (τ.K k)) S.D

abbrev Dense (S : Station B M k W a) := S.D.Dense (M.d _)

abbrev gen (S : Station B M k W a) (T : Station B M k V b)
    (f : Mor S.X.obj T.X.obj) := S.X.map T.X f

structure Path (S : Station B M k W a) (T : Station B M k V b)
    (J : Crop a b) (i : Ix) (f : Mor S.X.obj T.X.obj) : Prop where
  hop : Hop W.w V.w i
  epic : f.Epic
  pre (x y) : T.D.cut x y ↔
    S.D.cut ((J.sent M (τ.K k) W V i).pull x) ((S.gen T f).pull y)
  projects (F p) : (S.gen T f).push (S.slot F p) = T.slot F p
  index (j) : (S.gen T f).push (S.L (i + j)) = T.L j

variable {J : Crop a b} {i j : Ix} {f : Mor S.X.obj T.X.obj}

lemma Path.ker (p : S.Path T J i f) :
    S.D.cut (J.sent M (τ.K k) W V i).ker (S.gen T f).ker := by
  simpa only [Mor.pull_bot] using (p.pre ..).mp T.D.bot

lemma Path.push (p : S.Path T J i f) {x y} (h : S.D.cut x y) :
    T.D.cut ((J.sent M (τ.K k) W V i).push x) ((S.gen T f).push y) := by
  rw [p.pre,Mor.pull_push,Mor.pull_push]
  exact h.sup p.ker

def factor {C : Ac} {X Y Z : C} (f : Mor X Y) (g : Mor X Z) : Mor Y Z :=
  open Classical in
  if h : ∃ z, f ≫ₐ z = g then h.choose else 0

lemma Path.factors (p : S.Path T J i f) {L : Crop a d} {u : Mor S.X.obj U.X.obj}
    (K : Crop b d) (pos : L.l = J.l + K.l) (hop : Hop V.w Z.w j)
    (q : S.Path U L (i+j) u) :
    f ≫ₐ factor f u = u ∧ T.Path U K j (factor f u) := by
  have step :
      J.sent M (τ.K k) W V i ≫ₐ K.sent M (τ.K k) V Z j =
      L.sent M (τ.K k) W Z (i+j) := by
    simp only [Crop.sent,← M.gen.map_seq,J.feed_comp K L pos p.hop hop]
  have kg := (p.ker.le q.ker).mp (by rw [← step]; exact Mor.ker_le_seq ..)
  have ko : f.ker ≤ u.ker := by
    rw [← Mor.pull_bot u, ← Mor.push_le_iff, le_bot_iff, ← U.X.fiber_eq_bot,
      S.X.fiber_push, S.X.fiber_ker, ← le_bot_iff, Mor.push_le_iff, Mor.pull_bot]
    exact kg
  have eq : f ≫ₐ factor f u = u := by
    have h := p.epic.exists_desc u ko
    rw [factor,dite_eq_left h]
    exact h.choose_spec
  have rel : S.gen T f ≫ₐ T.gen U (factor f u) = S.gen U u := by
    rw [gen,gen,gen,S.X.map_seq_map,eq]
  refine ⟨eq,hop,Mor.Epic.of_seq (f := f) (by rw [eq]; exact q.epic),
    fun x y => ?_, fun F t => ?_, fun l => ?_⟩
  · rw [q.pre,p.pre, ← Mor.seq_pull, ← Mor.seq_pull, rel, step]
  · rw [← p.projects, ← Mor.seq_push, rel, q.projects]
  · rw [← p.index, ← Mor.seq_push, rel, ← add_assoc, q.index]

lemma Path.separate (p : S.Path T J i f) {K : Crop a d} {u : Mor S.X.obj U.X.obj}
    (q : S.Path U K j u)
    (split : (J.sent M (τ.K k) W V i).ker ⊔ (K.sent M (τ.K k) W Z j).ker = ⊤) :
    (S.gen T f).ker ⊔ (S.gen U u).ker = ⊤ :=
  ((p.ker.sup q.ker).eq S.D.top).mp split


lemma top_rank {R : Arith} [R.Full] (X : R.Bundle) :
    rk (⊤ : X.Cut) = X.rank := by simp; rfl

private lemma nullity {R : Arith} [R.Full] {X Y : R.Bundle} {f : Mor X.gen Y.gen}
    (h : f.Epic) : Y.rank + rk f.ker = X.rank := by
  simpa only [Mor.push_top,h.range,top_inf_eq,top_rank] using rk_push_add f ⊤

lemma split_iso {R : Arith} [R.Full] {X Y Z : R.Bundle}
    (hx : X.Neutral) (hy : Y.Neutral) (hz : Z.Neutral)
    {f : Mor X.obj Y.obj} {u : Mor X.obj Z.obj}
    (hf : f.Epic) (hu : u.Epic)
    (sep : (X.map Y f).ker ⊔ (X.map Z u).ker = ⊤)
    (add : X.rank = Y.rank + Z.rank) :
    (bip.lift f u).IsIso := by
  have n1 := nullity (X.epic_map Y hf)
  have n2 := nullity (X.epic_map Z hu)
  apply R.isIso_of_deg
  · rw [← X.monic_map_iff (Y.bip Z), X.map_lift, Mor.monic_iff_ker, bip.ker_lift]
    refine Eq.symm (eq_rank bot_le ?_)
    have r := rk_sup_add_rk_inf (X.map Y f).ker (X.map Z u).ker
    rw [sep,top_rank] at r
    rw [rk_bot]
    linarith
  · change _ = R.rk (Y.bip Z).obj
    rw [← X.rank_eq_rk,← (Y.bip Z).rank_eq_rk, add]
    exact (R.rank_bip ..).symm
  · exact (hy.bip hz).obj.deg.le.trans hx.obj.deg.ge

lemma Valid.rate (h : S.Valid) : S.D.ratio * (axes a).r (τ.K k) = area a := by
  rw [h.ratio]
  change 1 / _ * (area a * (τ.K k).d) = _
  have := d_pos (τ.K k)
  field_simp

lemma Valid.rank (h : S.Valid) : S.X.rank = area a * W.w := by
  rw [← top_rank,S.D.top.rk,total_rank, ← mul_assoc]
  exact congrArg (· * W.w) h.rate

lemma Valid.single (h : S.Valid) (z : W.w = 0) (x y : S.X.Cut) : x = y := by
  have r : rk (⊤ : S.X.Cut) = 0 := by rw [top_rank,h.rank,z,mul_zero]
  exact (eq_rank le_top (r.le.trans (rk_nonneg x))).trans
    (eq_rank le_top (r.le.trans (rk_nonneg y))).symm

variable [Issued M]

lemma reed_valid (ha : Pos a) (hw : 0 < W.w) :
    (M.reed (τ.K k) (axes a) W).Valid ((axes a).r (τ.K k)) W.w :=
  (power M).valid (area_pos ha) hw

lemma Valid.slot (h : S.Valid) {x : Profile (τ.K k).G} (hx : x.Step) :
    S.D.cut (M.slot (τ.K k) (axes a) W x) (S.slot (τ.K k) x) := by
  rcases W.nonneg.eq_or_lt with z | hw
  · exact (congrArg₂ S.D.cut (width_zero z.symm _ _) (h.single z.symm _ _)).mpr S.D.top
  exact (h.sync hw).2.slot (reed_valid h.pos hw) (h.sync hw).1.toValid hx

lemma Valid.index (h : S.Valid) (hi : 0 ≤ i) :
    S.D.cut (M.index (τ.K k) (axes a) W i) (S.L i) := by
  rcases W.nonneg.eq_or_lt with z | hw
  · exact (congrArg₂ S.D.cut (width_zero z.symm _ _) (h.single z.symm _ _)).mpr S.D.top
  exact (h.sync hw).2.index (reed_valid h.pos hw) (h.sync hw).1.toValid hi

lemma Path.link {T : Station B M k V a} {J : Crop a a} {f : Mor S.X.obj T.X.obj}
    (p : S.Path T J i f) (h : S.Valid) :
    S.toHub.toNode.Link T.toHub.toNode i f := by
  refine ⟨p.epic, (p.ker.eq (h.index p.hop.nn)).mp ?_, fun {j} _ => p.index j⟩
  rw [Crop.sent,J.feed_level,M.rad_ker p.hop]

lemma start [BidAPI] (offer : M.Offer B) (ha : Pos a) (hw : 0 < W.w) :
    ∃ S : Station B M k W a, S.Valid ∧ S.Dense := by
  obtain ⟨X,D,r,c⟩ := BidAPI.bid offer (power _) (invoice _) k ha hw
    (one_div_pos.mpr (d_pos (τ.K k)))
  obtain ⟨E,g,h⟩ := r.admits.exists_sync (reed_valid ha hw)
  refine ⟨⟨Hub.ofReed X E,D⟩,
    ⟨ha,r.neutral, Hub.covers_ofReed X E, r.ratio,r.resonant k,c, fun _ => ?_⟩, r.dense⟩
  simpa only [Hub.reed_ofReed] using And.intro g h

private def child (S : Station B M k W a) (z : S.X.Cut) (i : Ix) : Hub B.R where
  X := S.X.drop z
  L j := (S.X.dropGen z).push (S.L (i+j))
  slot F x := (S.X.dropGen z).push (S.slot F x)

open RankProjection

lemma descend [BoxBranchAPI] [ResonanceTheory] [Arith.HaveCanSpec]
    (h : S.Valid) (hw : 0 < W.w) (dense : S.Dense)
    (J : Crop a b) (hop : Hop W.w V.w i) :
    ∃ (T : Station B M k V b) (f : Mor S.X.obj T.X.obj), T.Valid ∧ S.Path T J i f := by
  have epi := J.sent_epi (M := M) (F := τ.K k) hop
  obtain ⟨z,mate⟩ := h.cones.kernel_cut dense hw J hop (h.index hop.nn)
  have clear : S.X.Clear z := h.resonate.clear (M.flat k) epi ⟨_,rfl⟩ mate
  have rat : S.X.Rational z :=
    Arith.Bundle.d_ne_bot.mp (fun e => EReal.zero_ne_bot (clear.symm.trans e))
  have neutral := h.neutral.drop clear
  have drop := S.X.dropGen_epic z
  have epic := S.X.dropProj_epic z
  rw [← rat.ker_dropGen] at mate -- changes z only
  have ker := mate.ofEpic epi drop
  let D := S.D.project (ofEpic epi) (ofEpic drop) ker
  let T : Station B M k V b := ⟨S.child z i,D⟩
  have ratio : T.D.ratio = S.D.ratio := S.D.project_ratio _ _ ker
  refine ⟨T, S.X.dropProj z, ?_, ?_⟩
  · refine ⟨J.pos, neutral, ?_, ratio.trans h.ratio, ?_, h.cones.project J hop _ ker, ?_⟩
    · intro F le x
      exact congrArg (S.X.dropGen z).push (h.covers le x)
    · apply h.resonate.project (M.flat k) _ h.neutral neutral epi drop
        ⟨_,rfl⟩ ⟨_,epic,rfl⟩ mate
      exact fun _ => Arith.HaveCanSpec.good _
    · intro hv
      rw [ratio]
      exact (h.sync hw).2.project_full (reed_valid h.pos hw) (h.sync hw).1
        (reed_valid J.pos hv) hop.nn (ofEpic epi) (ofEpic drop) (J.steps hop) ker
  · exact ⟨hop,epic,fun _ _ => ScorePair.project_cut_iff (h := ker),fun _ _ => rfl, fun _ => rfl⟩

end Station

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
