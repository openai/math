module

public import OAI.NumberTheory.Langlands.AG.Branch.Thicken.QThicken
import OAI.NumberTheory.Langlands.AG.BranchFiniteMono
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.QCProd
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.QC.Total
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.Kernel
import OAI.NumberTheory.Langlands.AG.ExtensionClosure
import OAI.NumberTheory.Langlands.AG.TotalAffine
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Using ample extension to approximate ideals and embed branches

* With an ample line, all ideals are approximable from below: by extension
  of sections every element on an ample affine patch comes from a line bundle
  into the corresponding ideal sheaf.
* A branch over the same base embeds into a vector bundle. Its off-diagonal
  is compact and it suffices to find an arrow separating geometric pairs
  there. These are found point-by-point, using affine patches on the base and
  again extension, this time on the branch itself with pulled-back lines.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Branch.Thicken

open Langlands

open _root_.CategoryTheory Space

open QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}


open scoped TensorProduct

lemma viaLine (L : Line X) (M : QC X)
    (s : (M.tensor L.sheaf).Sec) (x : X A) (e : L.Frame x)
    (m : M.obj x) (h : s.eval x = m ⊗ₜ e.vec) :
    ∃ g : L.dual.sheaf ⟶ M, ∃ w, g.app x w = m := by
  refine ⟨(tensorLid _).inv ≫ tensorHom s.hom (𝟙 _) ≫ (tensorAssoc _ _ _).hom ≫
    tensorHom (𝟙 M) ((tensorComm _ _).hom ≫ L.eval) ≫ (tensorRid _).hom,
    e.dual.vec, ?_⟩
  change (tensorRid _).hom.app x
    ((tensorHom (𝟙 M) ((tensorComm _ _).hom ≫ L.eval)).app x
      ((tensorAssoc _ _ _).hom.app x (((1 : A) • s.eval x) ⊗ₜ e.dual.vec))) = _
  rw [one_smul, h]
  change happ (E := L.bund) e.dual.vec e.vec • m = m
  rw [Line.Frame.happ_vec_dual, Line.Frame.coeff_vec]
  exact one_smul A _


attribute [local instance] extensionAPI
open Filter

lemma spans [QcqsScheme X] {L : Line X} {M : QC X}
    {j : Spec A ⟶ X} (hj : OpenImm j) (s : L.sheaf.Sec)
    (hr : Set.range (ptMap j) = s.nonvanishing)
    (m : M.obj (j.app (𝟙 A))) :
    ∃ (L : Line X) (g : L.sheaf ⟶ M), ∃ w, g.app _ w = m := by
  let u := QC.specSec (M := (pull j).obj M) m
  obtain ⟨n, ⟨v, hv⟩, hn⟩ := ((ExtensionAPI.extend s hj hr u).and (eventually_gt_atTop 0)).exists
  let t := L.powSec s n
  obtain ⟨e, he⟩ := (t.away_mem_line (j.app (𝟙 A))).mp (fun p => by
    rw [L.nonvanishing_powSec s hn, ← hr]
    exact ⟨point (X := Spec A) (𝟙 A) p, rfl⟩)
  refine ⟨_, viaLine (L.pow n) M v _ e _ ?_⟩
  rw [he]
  have hv' : v.eval (j.app (𝟙 A)) = _ :=
    congrArg (fun s => s.eval (𝟙 A)) hv
  rw [hv']
  change ((specMap ((pull j).obj M) (𝟙 A)) m) ⊗ₜ _ = _
  erw [specMap_id]
  rfl

public lemma approx [AmpleAPI] {L : Line X} (h : Ample L) : Approximable X := by
  have := AmpleAPI.qcSepScheme h
  intro I
  obtain ⟨M, i, hi⟩ := I.exists_sheaf_scheme
  apply le_antisymm (iSup_le fun j => j.2.1)
  refine check (fun x => ?_)
  obtain ⟨n, s, _, hs, _, A, ⟨e⟩⟩ := AmpleAPI.basis h isOpen_univ (Set.mem_univ x)
  let j := e.hom ≫ s.away.ι
  have hj : OpenImm j := (OpenImm.of_isIso _).comp
    (openImm_onSet (s.isOpen_nonvanishing (L.pow n).isLine.isBundle))
  have hr : Set.range (ptMap j) = s.nonvanishing := by
    have sur : Function.Surjective (ptMap e.hom) := (ptHomeo e).surjective
    rw [ptMap_comp', sur.range_comp]
    exact range_ptMap_onSet _
  refine ⟨A, j.app (𝟙 A), by change OpenImm _; rwa [ofPoint_app_id],
    (by rwa [← range_ptMap_ofPoint, ofPoint_app_id, hr]), ?_⟩
  intro z hz
  obtain ⟨m, rfl⟩ := show z ∈ (imageIdeal i).val _ from hi.image.symm ▸ hz
  obtain ⟨N, g, w, rfl⟩ := spans hj s hr m
  let J : Slice I := ⟨imageIdeal (g ≫ i),
    (imageIdeal_comp_le g i).trans hi.image.le, imageIdeal_fg _
      (fun _ x => (N.isLine x).finite)⟩
  exact QIdeal.le_def.mp (le_iSup (fun j : Slice I => j.val) J) _ ⟨w, rfl⟩

structure Lens (f : Y ⟶ X) where
  M : QC X
  r : ℕ
  rank : M.HasRank r
  s : ((pull f).obj M).Sec

variable {f : Y ⟶ X}

abbrev Lens.arrow (l : Lens f) := totalLift f l.s

lemma faithful {L : Line X} (s : L.sheaf.Sec) (a b : A) (x y : X A)
    (hn : s.away.mem x) (e :
      (⟨x, a • s.eval x⟩ : L.sheaf.total A) = ⟨y, b • s.eval y⟩) : a = b := by
  obtain rfl : x = y := congrArg Sigma.fst e
  have he := sigma_mk_injective e
  obtain ⟨d, hd⟩ := (s.away_mem_line x).mp hn
  rw [← hd] at he
  simpa using congrArg d.coeff he


lemma focus [QcqsScheme Y] {L : Line X} (s : L.sheaf.Sec)
    {B : CommAlgCat.{0} k} {j : Spec B ⟶ Y} (hj : OpenImm j)
    (hr : Set.range (ptMap j) = ptMap f ⁻¹' s.nonvanishing)
    (a b : B ⟶ A)
    (H : ∀ l : Lens f, l.arrow.app (j.app a) = l.arrow.app (j.app b)) :
    a = b := by
  apply ConcreteCategory.hom_ext
  intro c
  let u : ((pull j).obj (unit Y)).Sec :=
    ⟨fun φ => ConcreteCategory.hom (show B ⟶ _ from φ) c, by
      rintro _ _ x y φ rfl
      rfl⟩
  obtain ⟨n, ⟨v, hv⟩, hn⟩ := ((ExtensionAPI.extend (L := L.pull f) (s.pull f) hj
    (hr.trans (s.nonvanishing_pull L.isLine.isBundle f).symm) u).and (eventually_gt_atTop 0)).exists
  rw [← L.pull_powSec] at hv
  let P := L.pow n
  let t := L.powSec s n
  let l : Lens f := ⟨P.sheaf, 1, P.isLine, v.map (tensorLid _).hom⟩
  have he (φ : B ⟶ A) : l.s.eval (j.app φ) = φ c • t.eval (f.app (j.app φ)) := by
    have ht : v.eval (j.app φ) = _ := congrArg (fun z => z.eval φ) hv
    change (tensorLid _).hom.app (j.app φ) (v.eval (j.app φ)) = _
    rw [ht]
    rfl
  refine faithful t _ _ (f.app (j.app a)) (f.app (j.app b)) (fun p => ?_) ?_
  · rw [L.nonvanishing_powSec s hn]
    exact hr.subset ⟨point (X := Spec B) a p, rfl⟩
  · rw [← he a, ← he b]
    exact H l

variable [AmpleAPI] {L : Line X}

lemma separates [QcqsScheme Y] (hf : Affine f) (h : Ample L)
    {K : Type} [Field K] [Algebra k K] {x y : Y (CommAlgCat.of k K)}
    (e : f.app x = f.app y)
    (H : ∀ l : Lens f, l.arrow.app x = l.arrow.app y) :
    x = y := by
  obtain ⟨n, s, _, hs, _, ha⟩ := AmpleAPI.basis h isOpen_univ (Set.mem_univ (point (f.app x) ⊥))
  have sq := pb.isPullback f s.away.ι
  obtain ⟨B, ⟨i⟩⟩ := (hf.base sq).isAffine ha
  let j := i.hom ≫ pb.fst f s.away.ι
  have oj : OpenImm j := (OpenImm.of_isIso _).comp
    ((openImm_onSet (s.isOpen_nonvanishing (L.pow n).isLine.isBundle)).base sq.flip)
  have hr : Set.range (ptMap j) = ptMap f ⁻¹' s.nonvanishing := by
    have sur : Function.Surjective (ptMap i.hom) := (ptHomeo i).surjective
    rw [ptMap_comp', sur.range_comp, sq.range_ptMap]
    exact congrArg _ (range_ptMap_onSet _)
  obtain ⟨a, rfl⟩ := oj.exists_lift_point x fun p =>
    hr.symm.subset (by rw [Subsingleton.elim (α := PrimeSpectrum K) p ⊥]; exact hs)
  rw [e] at hs
  obtain ⟨b, rfl⟩ := oj.exists_lift_point y fun p =>
    hr.symm.subset (by rw [Subsingleton.elim (α := PrimeSpectrum K) p ⊥]; exact hs)
  exact congrArg _ (focus s oj hr a b H)

namespace Lens
omit [AmpleAPI]

abbrev gate (l : Lens f) : pb l.arrow l.arrow ⟶ pb f f :=
  pb.compareBase _ _ l.M.totalProj

lemma shut (l : Lens f) : ClosedImm l.gate :=
  Diag.compareBase ClosedImm l.rank.isBundle.affine.separated.diagonal

def detects (l : Lens f) := (Set.range (ptMap l.gate))ᶜ

lemma test {K : Type} [Field K] [Algebra k K]
    (l : Lens f) (x y : Y (CommAlgCat.of k K)) (e : f.app x = f.app y) :
    point (X := pb f f) ⟨(x, y), e⟩ ⊥ ∈ l.detects ↔ l.arrow.app x ≠ l.arrow.app y := by
  apply not_congr
  constructor
  · obtain ⟨I, hi⟩ := l.shut.exists_ideal
    erw [hi.pt_range, I.mem_vanishing]
    intro h
    obtain ⟨⟨⟨a, b⟩, hab⟩, he⟩ := (hi.mem _).mpr (le_bot_iff.mp h)
    obtain rfl : a = x := congrArg (fun p => p.1.1) he
    obtain rfl : b = y := congrArg (fun p => p.1.2) he
    exact hab
  · exact fun h => ⟨point (X := pb _ _) ⟨(x, y), h⟩ ⊥, rfl⟩

def join (l r : Lens f) : Lens f :=
  ⟨l.M.prod r.M, l.r+r.r, fun _ x => (l.rank x).prod (r.rank x),
    ⟨fun x => (l.s.eval x, r.s.eval x), fun φ h => Prod.ext (l.s.naturality φ h) (r.s.naturality φ h)⟩⟩

lemma smaller {l r : Lens f} (π : r.M ⟶ l.M) (e : r.arrow ≫ totalMap π = l.arrow) :
    l.detects ⊆ r.detects := by
  intro p
  induction p using Pt.inductionField with | point K z =>
  obtain ⟨⟨x, y⟩, w⟩ := z
  rw [l.test, r.test, ← e]
  exact fun h eq => h (congrArg (totalMap π).app eq)

lemma direction (f : Y ⟶ X) : Directed (· ⊆ ·) (fun l : Lens f => l.detects) :=
  fun l r => ⟨join l r, smaller (fst _ _) rfl, smaller (snd _ _) rfl⟩

lemma mono (l : Lens f) (hb : Branch f)
    (cov : (Set.range (ptMap (Space.diagonal f)))ᶜ ⊆ l.detects) :
    Mono l.arrow := by
  refine (Space.mono_iff_injective _).mpr (fun A x y eq => ?_)
  let p := l.gate.app ⟨(x, y), eq⟩
  obtain ⟨z, hz⟩ := hb.diagonal.exists_lift_point p fun t => by
    by_contra h
    exact cov h ⟨point (X := pb _ _) ⟨(x, y), eq⟩ t, rfl⟩
  exact (congrArg (fun p => p.1.1) hz).symm.trans (congrArg (fun p => p.1.2) hz)

end Lens

public lemma embed (hb : Branch f) (h : Ample L) :
    ∃ (V : QC X) (r : ℕ) (j : Y ⟶ V.total),
      V.HasRank r ∧ j ≫ V.totalProj = f ∧ ClosedImm j := by
  have := AmpleAPI.qcSepScheme h
  have := hb.finiteMap.affine.qcSepScheme
  have := (hb.finiteMap.pb_fst f).affine.qcSepScheme
  have : Nonempty (Lens f) := ⟨L.sheaf, 1, L.isLine, 0⟩
  obtain ⟨l, hl⟩ := hb.diagonal.isOpen.isClosed_compl.isCompact.elim_directed_cover
    (fun l : Lens f => l.detects)
    (fun l => l.shut.pt.isClosed_range.isOpen_compl)
    (by
      intro p
      induction p using Pt.inductionField with | point K z =>
      obtain ⟨⟨x, y⟩, w⟩ := z
      intro hn
      rw [Set.mem_iUnion]
      by_contra! bad
      obtain rfl : x = y := separates hb.finiteMap.affine h w (fun l => by
        by_contra ne; exact bad l ((l.test x y w).mpr ne))
      exact hn ⟨point x ⊥, rfl⟩)
    (Lens.direction _)
  have fm : FiniteMap l.arrow :=
    Diag.cancel FiniteMap hb.finiteMap
      l.rank.isBundle.affine.separated.diagonal.finiteMap
  exact ⟨_, _, l.arrow, l.rank, rfl, finiteMonoClosed fm (l.mono hb hl)⟩

end OAI.NumberTheory.Langlands.AG.Branch.Thicken
