module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.First
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Graph
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.TightLink

/-!
# Tracking passive arrow families
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio

open CategoryTheory.Langlands
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

abbrev Loop (V W : c.A.N) := c.Pt → Mor V W
abbrev GG := c.F.seq (genT c.C)

/-- A family of arrows on the disk, traced by a horizontal cut. -/
structure Tracks (x : c.S.pred (bip X Y)) (f : c.Loop (c.G X) (c.G Y)) : Prop where
  cover : c.J.mem x
  graph (z) : c.generic z x = c.genEv.graphSb (c.GG.map (f z))

lemma red_graph (t) (u : Mor (c.G X) (c.G Y)) :
    genRed t (c.genEv.graphSb (c.GG.map u)) =
      (c.winEv t).graphSb ((win t).map (c.F.map u)) := by
  let H := (c.G.seq c.F).toAF
  let p := (H.map (bip.fst (Y := Y)) ≫ₐ c.F.map u) - H.map bip.snd
  have h : (-(H.map bip.inr)) ≫ₐ p = aid _ := by
    simp [p, Mor.neg_seq, Mor.seq_sub, ← Mor.seq_assoc, ← H.map_seq]
  have hp : p.StrictEpi := Mor.StrictEpi.of_seq
    (show ((-(H.map bip.inr)) ≫ₐ p).StrictEpi from h.symm ▸ (IsoA.refl _).hom_isIso.strictEpi)
  have r := genRed_ker hp t
  dsimp only [p] at r
  rw [AF.map_sub, AF.map_sub, AF.map_seq, AF.map_seq] at r
  rw [AF.graphSb_as_ker, AF.graphSb_as_ker]
  exact r

variable {x : c.S.pred (bip X Y)} {u v : c.Loop (c.G X) (c.G Y)}

section
variable {c}

lemma Tracks.table (h : c.Tracks x u) : c.f.Table (c.lift x) u := by
  intro z t
  change (c.winEv t).graphSb _ = genRed _ (c.generic z x)
  rw [h.graph, red_graph]

lemma Tracks.unique (h : c.Tracks x u) (h' : c.Tracks x v) (z) : u z = v z := by
  apply c.L.faithful
  apply FB.ext
  intro t
  exact (c.winEv t).graphSb_inj.mp ((h.table z t).trans (h'.table z t).symm)

lemma Tracks.sp (h : c.Tracks x u) (z) {t} (ht : 0 < t) :
    c.sp z ht x = (c.ev t).graphSb ((c.EV t).map (u z)) := by
  refine (congrArg (c.L.cut ht) (h.table z t).symm).trans ?_
  refine ((c.L.link ht).e.hom.wireSb_graph_seq c.G.toAF _).trans ?_
  exact congrArg _ ((c.L.link ht).e.map_map (u z))

end

lemma tracks_table (hx : c.J.mem x) (h : c.f.Table (c.lift x) u) :
    c.Tracks x u := by
  refine ⟨hx,fun z => ?_⟩
  apply dist_eq_zero.mp
  refine tendsto_nhds_unique (tendsto_rdist_genRed ..) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards with t
  rw [red_graph, show (c.winEv t).graphSb ((win t).map _) = genRed t (c.generic z x) from h z t,
    rdist_self, zero_div]

lemma tracks_exists [HaveTight] (hx : c.J.mem x)
    (h : IsArrow c.S.toRawPP (c.residue x)) :
    ∃ u, c.Tracks x u := by
  have hv (t) (ht : 0 < t) :
      ∃ f, (c.winEv t).graphSb f = c.view c.root t x := by
    apply graph_of_len
    · suffices r : rk (c.sp c.root ht x) = rk (⊤ : Sb (c.ev t X)) by
        rw [← Length.sb_top]
        exact le_of_eq ((c.L.len_cut ht (c.view c.root t x)).symm.trans (r.trans
          ((congrArg (fun p : Sb (c.ev t X) => rk p) (c.L.link ht).e.app_top.symm).trans (c.L.len_cut ht ⊤))))
      rw [c.rk_sp _ ht hx, ← c.sp_top c.root ht, c.rk_sp _ ht c.J.top, ← residue_rank]
      exact congrArg _ (Slot.arrow_len h)
    · apply c.L.cut_injective ht
      refine ((c.L.link ht).e.app_map (c.G.map bip.fst) _).trans
        (Eq.trans ?_ (c.L.link ht).e.app_top.symm)
      change ((c.ev t).map bip.fst).push (c.sp c.root ht x) = ⊤
      apply eq_of_le_of_rk_ge le_top
      refine le_trans ?_ (c.first c.root ht bip.fst hx)
      change rk (⊤ : Sb (c.ev t X)) ≤ _ * rk (c.S.dom _)
      rw [h.1, ← c.sp_top c.root ht, c.rk_sp _ ht c.J.top]
  obtain ⟨u,hu⟩ := c.v.tables (c.lift x) c.root hv
  exact ⟨u,c.tracks_table hx hu⟩

open Classical in
/-- Pick a passive family. Dummy zero if none. -/
def loop (x : c.S.pred (bip X Y)) : c.Loop (c.G X) (c.G Y) :=
  if e : ∃ u, c.Tracks x u then e.choose else fun _ => 0

lemma tracks_loop [HaveTight] (hx : c.J.mem x)
    (h : IsArrow c.S.toRawPP (c.residue x)) :
    c.Tracks x (c.loop x) := by
  rw [loop,dite_eq_left (c.tracks_exists hx h)]
  exact (c.tracks_exists hx h).choose_spec

variable {V W U : c.A.N}

def Polynomial (f : c.Loop V W) : Prop :=
  c.guitar.pod.Poly fun z => c.A.W.wire.map (f z)

lemma poly_const (f : Mor V W) : c.Polynomial (fun _ => f) :=
  c.guitar.pod.poly_const _

variable {c}

lemma Tracks.poly (h : c.Tracks x u) {n} (hx : (c.rung n).mem x) :
    c.Polynomial u :=
  ⟨n,Pod.Gens.at_prim (G := c.guitar)
    (Cantata.Fret.mk (c.lift x) (by rw [c.incl h.cover]; exact hx) u h.table)⟩

lemma Polynomial.seq {f : c.Loop V W} {g : c.Loop W U}
    (hf : c.Polynomial f) (hg : c.Polynomial g) :
    c.Polynomial fun z => f z ≫ₐ g z := by
  simp only [Polynomial, AF.map_seq]
  exact Pod.Poly.seq hf hg

lemma Polynomial.wr {f : c.Loop V W} (hf : c.Polynomial f) (U) :
    c.Polynomial fun z => f z ▷ₐ U := by
  have h := Pod.Poly.wr hf U
  simp only [Active.wr_passive] at h
  exact h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
