module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Track
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomOps

/-!
# Passing PP formulas to the generic audience
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio

open CategoryTheory.Langlands
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

abbrev GS := c.genEv.wireSys

abbrev embassy (z : c.Pt) : c.J.sys.Emb c.GS := c.f.view z.val

def Match (z : c.Pt) (x : c.S.pred X) (y : Sb (c.genEv X)) : Prop :=
  ∃ w : c.J.sys.pred X, c.J.incl w = x ∧ c.embassy z w = y

lemma matched {x : c.S.pred X} (hx : c.J.mem x) (z) :
    c.Match z x (c.generic z x) :=
  ⟨_,c.incl hx,rfl⟩

lemma match_graph (z) (f : Mor X Y) :
    c.Match z (c.S.graph f) (c.GS.graph f) :=
  ⟨c.J.sys.graph f, c.J.incl.app_graph _, (c.embassy z).app_graph _⟩

lemma match_top (z) : c.Match z (⊤ : c.S.pred X) ⊤ :=
  ⟨⊤, c.J.incl.app_top, (c.embassy z).app_top⟩

variable {c}

namespace Match
variable {z : c.Pt} {x : c.S.pred X} {a : Sb (c.genEv X)}

lemma cover (h : c.Match z x a) : c.J.mem x := by
  obtain ⟨w,rfl,_⟩ := h
  exact c.J.incl_mem _

lemma generic (h : c.Match z x a) : c.generic z x = a := by
  obtain ⟨w,rfl,rfl⟩ := h
  rw [Trio.generic,c.lift_incl]
  rfl

lemma le (h : c.Match z x a) {y b} (k : c.Match z y b) (e : x ≤ y) : a ≤ b := by
  obtain ⟨_,rfl,rfl⟩ := h
  obtain ⟨_,rfl,rfl⟩ := k
  exact (c.embassy z).mono (c.J.incl.app_le_app.mp e)

lemma map (h : c.Match z x a) (f : Mor X Y) :
    c.Match z (c.S.map f x) (c.GS.map f a) := by
  obtain ⟨w,rfl,rfl⟩ := h
  exact ⟨_, c.J.incl.app_map f _, (c.embassy z).app_map f _⟩

lemma cyl (h : c.Match z x a) (Y) :
    c.Match z (c.S.ten.cyl Y x) (c.GS.ten.cyl Y a) := by
  obtain ⟨w,rfl,rfl⟩ := h
  exact ⟨_, c.J.incl.app_cyl Y _, (c.embassy z).app_cyl Y _⟩

lemma lcyl (h : c.Match z x a) (Y) :
    c.Match z (c.S.ten.lcyl Y x) (c.GS.ten.lcyl Y a) := by
  obtain ⟨w,rfl,rfl⟩ := h
  exact ⟨_, c.J.incl.app_lcyl Y _, (c.embassy z).app_lcyl Y _⟩

lemma seq {x : c.S.pred (bip X Y)} {y : c.S.pred (bip Y Z)} {a b}
    (h : c.Match z x a) (k : c.Match z y b) :
    c.Match z (c.S.seq x y) (c.GS.seq a b) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨_, c.J.incl.app_seq u v, (c.embassy z).app_seq u v⟩

lemma image {x : c.S.pred (bip X Y)} {y : c.S.pred X} {a b}
    (h : c.Match z x a) (k : c.Match z y b) :
    c.Match z (c.S.image x y) (c.GS.image a b) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨_, c.J.incl.app_image u v, (c.embassy z).app_image u v⟩

end Match

variable {x : c.S.pred (bip X Y)} {u : c.Loop (c.G X) (c.G Y)}

lemma Tracks.matched (h : c.Tracks x u) (z) :
    c.Match z x (c.genEv.graphSb (c.GG.map (u z))) :=
  h.graph z ▸ c.matched h.cover z

lemma tracks_of_match (h : ∀ z, c.Match z x (c.genEv.graphSb (c.GG.map (u z)))) :
    c.Tracks x u :=
  ⟨(h c.root).cover,fun z => (h z).generic⟩

lemma tracks_graph (c : Trio) {X Y : c.B.R.N} (f : Mor X Y) :
    c.Tracks (c.S.graph f) (fun _ => c.G.map f) := by
  apply tracks_of_match
  intro z
  exact (morph_graph c.genEv.toAF f) ▸ c.match_graph z f

lemma Tracks.seq (h : c.Tracks x u) {y : c.S.pred (bip Y Z)} {v} (k : c.Tracks y v) :
    c.Tracks (c.S.seq x y) (fun z => u z ≫ₐ v z) := by
  apply tracks_of_match
  intro z
  rw [c.GG.map_seq, ← seq_graph]
  exact (h.matched z).seq (k.matched z)

lemma Tracks.eq (h : c.Tracks x u) {y v} (k : c.Tracks y v)
    (e : x = y) (z) : u z = v z :=
  h.unique (e.symm ▸ k) z

lemma Tracks.inc (h : c.Tracks x u) {p : c.S.pred X} {q : c.S.pred Y}
    (hp : c.J.mem p) (hq : c.J.mem q)
    (i : c.S.image x p ≤ q)
    (z) {t} (ht : 0 < t) :
    ((c.EV t).map (u z)).push (c.sp z ht p) ≤ c.sp z ht q := by
  refine (c.L.cut_push ht (u z) (c.view z t p)).symm.le.trans ((c.L.link ht).e.mono ?_)
  refine (push_genRed_le t (c.generic z p) (c.F.map (u z))).trans (genRed_mono _ ?_)
  change (c.GG.map (u z)).push _ ≤ c.generic z q
  rw [← image_graph c.genEv.toAF]
  exact ((h.matched z).image (c.matched hp z)).le (c.matched hq z) i

lemma Tracks.ker (h : c.Tracks x u) (z) {t} (ht : 0 < t) :
    (c.rankPP t).ker (c.sp z ht x) = ((c.EV t).map (u z)).ker := by
  rw [h.sp z ht]; exact ker_graph ..

lemma Tracks.ran (h : c.Tracks x u) (z) {t} (ht : 0 < t) :
    (c.rankPP t).ran (c.sp z ht x) = ((c.EV t).map (u z)).range := by
  rw [h.sp z ht]; exact ran_graph ..

lemma Tracks.first [HaveTight] (h : c.Tracks x u) (z) {t} (ht : 0 < t) :
    t * rk (c.S.ran (c.residue x)) ≤ rk (((c.EV t).map (u z)).range) := by
  rw [← h.ran z ht]
  exact c.first z ht _ h.cover

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
