module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Match
public import OAI.NumberTheory.Langlands.FundamentalCurve.Prior
import OAI.CategoryTheory.Langlands.ReductionTensor

/-!
# Compatibility with tensor
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio

open CategoryTheory.Langlands
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

section
variable {B C D : Ac.{0}} [Abel D] (G : AF B C) (H : AF C D) {X Y : B} {Z : C}

/-- Graph after a change of co-ordinates. -/
lemma beGraph (f : Mor (G X) (G Y)) (s : Mor Z (G (bip X Y)))
    (i : IsoA Z (G X)) (a : s ≫ₐ G.map bip.fst = i.hom)
    (b : s ≫ₐ G.map bip.snd = i.hom ≫ₐ f) :
    (H.map s).range = (G.seq H).graphSb (H.map f) := by
  replace a : H.map s ≫ₐ (G.seq H).map bip.fst = (H.iso i).hom := by
    rw [show (H.iso i).hom = H.map i.hom from rfl, ← a, H.map_seq]; rfl
  replace b : H.map s ≫ₐ (G.seq H).map bip.snd = (H.iso i).hom ≫ₐ H.map f := by
    rw [show (H.iso i).hom = H.map i.hom from rfl, ← H.map_seq, ← b, H.map_seq]; rfl
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [AF.mem_graphSb, ← Mor.seq_apply (H.map s), ← Mor.seq_apply (H.map s), a, b]
    rw [Mor.seq_apply]
  · intro y hy
    obtain ⟨x,hx⟩ := (H.iso i).hom_epic ((G.seq H).map bip.fst y)
    refine ⟨x, ?_⟩
    apply (G.seq H).pair_ext
    · rw [← Mor.seq_apply,a,hx]
    · rw [← Mor.seq_apply,b,Mor.seq_apply,hx]
      exact hy

lemma graphRep (f : Mor (G X) (G Y)) :
    ∃ s : Mor (G X) (G (bip X Y)),
      (G.seq H).graphSb (H.map f) = (H.map s).range ∧
      s ≫ₐ G.map bip.fst = aid _ ∧ s ≫ₐ G.map bip.snd = f := by
  let s := bip.lift (aid (G X)) f ≫ₐ (G.bipIso X Y).inv
  have a : s ≫ₐ G.map bip.fst = aid _ := by simp [s]
  have b : s ≫ₐ G.map bip.snd = f := by simp [s]
  refine ⟨_,(beGraph G H f s (.refl _) a ?_).symm,a,b⟩
  rw [b]; exact (Mor.aid_seq _).symm

end

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

abbrev GGS := c.GG.wireSys

lemma ggs_cyl {V : c.A.N} (W : c.A.N) (x : Sb (gen c.C (c.F V))) :
    (c.GGS.ten.cyl W x : Sb _) =
      ((gen c.C).map (c.F.mul V W).hom).push (x.tensor (⊤ : Sb (gen c.C (c.F W)))) := by
  erw [Sb.tensor_top, ← Mor.aid_seq ((gen c.C).map _)]
  rfl

lemma gs_cyl (Y) (x : Sb (c.genEv X)) :
    (c.GS.ten.cyl Y x : Sb _) =
      (c.GG.map (c.G.mul X Y).hom).push (c.GGS.ten.cyl (c.G Y) x) := by
  erw [ggs_cyl, Sb.tensor_top, ← Mor.seq_push]
  change _ = (((gen c.C).map _ ≫ₐ (gen c.C).map _)).push _
  erw [← AF.map_seq, ← Mor.aid_seq ((gen c.C).map _)]
  rfl

lemma gs_lcyl (Y) (x : Sb (c.genEv X)) :
    (c.GS.ten.lcyl Y x : Sb _) =
      (c.GG.map (c.G.mul Y X).hom).push (c.GGS.ten.lcyl (c.G Y) x) := by
  change (c.GG.map (c.G.map (tBraid _ _).hom)).push _ = _
  rw [gs_cyl, ← Mor.seq_push, ← c.GG.map_seq, c.G.braid, c.GG.map_seq, Mor.seq_push]
  rfl

/-- Transport a graph through a spectator, on either side. -/
lemma whisk_match (z) (R : AF c.B.R.N c.B.R.N) (S : AF c.A.N c.A.N)
    (i : ∀ X, IsoA (S (c.G X)) (c.G (R X)))
    (hn : ∀ {X Y} (f : Mor X Y),
      S.map (c.G.map f) ≫ₐ (i Y).hom = (i X).hom ≫ₐ c.G.map (R.map f))
    (u : Mor (c.G X) (c.G Y))
    (y : c.S.pred (R (bip X Y)))
    (h : ∀ s : Mor (c.G X) (c.G (bip X Y)),
      c.genEv.graphSb (c.GG.map u) = (c.GG.map s).range →
      c.Match z y (c.GG.map (S.map s ≫ₐ (i _).hom)).range) :
    c.Match z (c.S.map (R.bipIso X Y).hom y)
      (c.genEv.graphSb (c.GG.map ((i X).inv ≫ₐ S.map u ≫ₐ (i Y).hom))) := by
  obtain ⟨s,es,a,b⟩ := graphRep c.G.toAF c.GG.toAF u
  have m := (h s es).map (R.bipIso X Y).hom
  change c.Match z _ ((c.GG.map _).push _ ) at m
  rw [← Mor.range_seq, ← c.GG.map_seq] at m
  erw [beGraph c.G.toAF c.GG.toAF ((i X).inv ≫ₐ S.map u ≫ₐ (i Y).hom) _ (i X)] at m
  · exact m
  all_goals
    rw [Mor.seq_assoc, ← c.G.map_seq]
  · rw [R.bipIso_hom_fst, Mor.seq_assoc, ← hn, ← Mor.seq_assoc, ← S.map_seq, a]; simp
  · rw [R.bipIso_hom_snd, Mor.seq_assoc, ← hn, ← Mor.seq_assoc, ← S.map_seq, b]; simp

def wr (u : Mor (c.G X) (c.G Y)) (Z) : Mor (c.G (X ⊗ₒ Z)) (c.G (Y ⊗ₒ Z)) :=
  (c.G.mul X Z).inv ≫ₐ (u ▷ₐ c.G Z) ≫ₐ (c.G.mul Y Z).hom

def wl (Z) (u : Mor (c.G X) (c.G Y)) : Mor (c.G (Z ⊗ₒ X)) (c.G (Z ⊗ₒ Y)) :=
  (c.G.mul Z X).inv ≫ₐ (c.G Z ◁ₐ u) ≫ₐ (c.G.mul Z Y).hom

namespace Tracks
variable {c} {x : c.S.pred (bip X Y)} {f : c.Loop (c.G X) (c.G Y)}

lemma right (h : c.Tracks x f) (Z) :
    c.Tracks (relR c.S x Z) (fun z => c.wr (f z) Z) := by
  refine tracks_of_match fun z =>
    c.whisk_match z (tRight Z) (tRight (c.G Z)) (fun X => c.G.mul X Z)
      (fun f => c.G.mul_nat_right f Z) _ (c.S.ten.cyl Z x) ?_
  intro s es
  have m := (h.matched z).cyl Z
  rw [gs_cyl, es, ← Mor.push_top] at m
  have ec : (c.GGS.ten.cyl (c.G Z) ((c.GG.map s).push ⊤) : Sb _) =
      (c.GG.map (s ▷ₐ c.G Z)).range := by
    change (c.GGS.ten.cylHom _).app (c.GGS.map s ⊤) = _
    rw [RawPP.Hom.app_map, RawPP.Hom.app_top]
    exact Mor.push_top _
  rw [ec, ← Mor.range_seq, ← c.GG.map_seq] at m
  exact m

lemma left (h : c.Tracks x f) (Z) :
    c.Tracks (relL c.S Z x) (fun z => c.wl Z (f z)) := by
  refine tracks_of_match fun z =>
    c.whisk_match z (tLeft Z) (tLeft (c.G Z)) (fun X => c.G.mul Z X)
      (fun f => c.G.mul_nat_left Z f) _ (c.S.ten.lcyl Z x) ?_
  intro s es
  have m := (h.matched z).lcyl Z
  rw [gs_lcyl, es, ← Mor.push_top] at m
  have ec : (c.GGS.ten.lcyl (c.G Z) ((c.GG.map s).push ⊤) : Sb _) =
      (c.GG.map (c.G Z ◁ₐ s)).range := by
    change (c.GGS.ten.lcylHom _).app (c.GGS.map s ⊤) = _
    rw [RawPP.Hom.app_map, RawPP.Hom.app_top]
    exact Mor.push_top _
  rw [ec, ← Mor.range_seq, ← c.GG.map_seq] at m
  exact m

end Tracks

variable {t : ℝ} (ht : 0 < t) {V W : c.A.N}

include ht in
def see (x : Sb (c.GG V)) : Sb (c.EV t V) := c.L.cut ht (genRed t x)

lemma see_iso (x : Sb (c.GG V)) (i : IsoA V W) :
    c.see ht ((c.GG.map i.hom).push x) =
      ((c.EV t).map i.hom).push (c.see ht x) := by
  refine Eq.trans ?_ (c.L.cut_push ht i.hom (genRed t x))
  exact congrArg (c.L.cut ht) (genRed_push (c.F.iso i).hom_isIso.strictMono t x)

set_option backward.isDefEq.respectTransparency.types false in
lemma see_cyl (x : Sb (c.GG V)) (W) :
    c.see ht (c.GGS.ten.cyl W x) = c.A.R.cyl W (c.see ht x) := by
  refine Eq.trans ?_ (c.L.cut_wr ht (genRed t x) W)
  rw [see, ggs_cyl, genRed_push (c.F.mul _ _).hom_isIso.strictMono, genRed_tensor, genRed_top]
  rfl

lemma sp_see (z) (x : c.S.pred X) :
    c.sp z ht x = c.see ht (c.generic z x) := rfl

lemma sp_iso (z) (i : IsoA X Y) {x : c.S.pred X} (hx : c.J.mem x) :
    c.sp z ht (c.S.map i.hom x) = ((c.ev t).map i.hom).push (c.sp z ht x) := by
  rw [sp_see, ((c.matched hx z).map _).generic]
  exact c.see_iso _ _ (c.G.iso i)

lemma sp_cyl (z) (Y) {x : c.S.pred X} (hx : c.J.mem x) :
    c.sp z ht (c.S.ten.cyl Y x) =
      ((c.EV t).map (c.G.mul X Y).hom).push (c.A.R.cyl (c.G Y) (c.sp z ht x)) := by
  rw [sp_see, ((c.matched hx z).cyl _).generic, gs_cyl, see_iso, see_cyl]
  rfl

lemma sp_lcyl (z) (Y) {x : c.S.pred X} (hx : c.J.mem x) :
    c.sp z ht (c.S.ten.lcyl Y x) =
      ((c.EV t).map (c.G.mul Y X).hom).push
        (((c.EV t).map (tBraid _ _).hom).push (c.A.R.cyl (c.G Y) (c.sp z ht x))) := by
  change c.sp z ht (c.S.map (tBraid _ _).hom (c.S.ten.cyl Y x)) = _
  rw [c.sp_iso ht z _ (c.J.cyl _ hx), c.sp_cyl ht z _ hx]
  change ((c.EV t).map (c.G.map _)).push _ = _
  rw [← Mor.seq_push, ← (c.EV t).map_seq, c.G.braid, AF.map_seq, Mor.seq_push]

lemma sp_down (z) {s} (hs : 0 < s) (h : s ≤ t) (x : c.S.pred X) :
    (c.A.W.down h (c.G X)).push (c.sp z ht x) = c.sp z hs x :=
  (c.L.down_push hs h _).symm.trans (congrArg (c.L.cut hs) (genRed_down _ h))

lemma sp_free (z) (x : c.S.pred X) :
    c.A.R.SupportsSb ⊥ (c.sp z ht x) := (c.L.link ht).free _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
