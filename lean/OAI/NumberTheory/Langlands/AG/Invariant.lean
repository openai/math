module

public import OAI.NumberTheory.Langlands.AG.Classifier
public import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.Space.PointValues
import OAI.NumberTheory.Langlands.AG.MorphismsFiniteMono
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.RedCore

/-! Classifier invariance for perfect equivalences of branches. -/

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p]
variable {U V X T J A B E : Space k}

private lemma diag_ext (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    {q : V ⟶ X} (hq : OpenImm (Space.diagonal q))
    {a b : U ⟶ V} (e : a ≫ q = b ≫ q)
    (h : ∀ (R : CommAlgCat.{0} k) [PerfectRing R p] (u : U R), a.app u = b.app u) :
    a = b := by
  obtain ⟨f, hf⟩ := hq.exists_lift (pb.lift a b e) (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨K, _, _, _, _, u, rfl⟩ := Space.pointPerfect p x
    have eq : (Space.diagonal q).app (a.app u) = (pb.lift a b e).app u :=
      Subtype.ext (Prod.ext rfl (h _ u))
    exact ⟨Space.point (a.app u) ⊥, by rw [ptMap_point, eq]; rfl⟩)
  exact (show f = a from congrArg (· ≫ pb.fst ..) hf).symm.trans
    (show f = b from congrArg (· ≫ pb.snd ..) hf)

private lemma closed_of_inj (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    {f : U ⟶ V} (hf : Branch f)
    (h : ∀ (R : CommAlgCat.{0} k) [PerfectRing R p], Function.Injective (f.app : U R → _)) :
    ClosedImm f := by
  have : Mono f :=
    ⟨fun _ _ e => diag_ext p hf.diagonal e fun R _ t => h R (congrArg (·.app t) e)⟩
  exact hf.finiteMap.closedImm_of_mono

-- A clopen piece mapping monomorphically to T extends across PE of branches.
private lemma extend_clopen {v : U ⟶ V} (h : PerfectEquiv p v)
    {g : V ⟶ T} (hg : Branch g)
    {j : J ⟶ U} (ho : OpenImm j) (hc : ClosedImm j) (hm : Mono (j ≫ v ≫ g)) :
    ∃ (K : Space k) (r : J ⟶ K) (s : K ⟶ V), IsPullback j r v s ∧
      OpenImm s ∧ ClosedImm (s ≫ g) := by
  let D := Set.range (ptMap (j ≫ v))
  have ed : D = ptMap v '' Set.range (ptMap j) := by
    rw [← Set.range_comp, ← ptMap_comp']
  let s := (V.onSet D).ι
  have rs : Set.range (ptMap s) = D := range_ptMap_onSet D
  have os : OpenImm s :=
    openImm_onSet (ed ▸ h.isHomeomorph.isOpenMap _ ho.isOpen)
  have cs : ClosedImm s :=
    os.immersion.closedImm (rs.trans ed ▸ h.isHomeomorph.isClosedMap _
      hc.universallyClosed.isClosed_range)
  obtain ⟨r, er⟩ := os.exists_lift (j ≫ v) rs.symm.subset
  have := ho.mono
  have := os.mono
  have sq : IsPullback j r v s := by
    refine .mk' er.symm (fun _ _ _ t _ => (cancel_mono j).mp t) ?_
    intro _ x y e
    obtain ⟨z, rfl⟩ := ho.exists_lift x (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨_, hu, eq⟩ := (rs.trans ed).subset (show ptMap v (ptMap x t) ∈ _ from
        ⟨ptMap y t, by rw [← ptMap_comp, ← e, ptMap_comp]⟩)
      exact h.isHomeomorph.injective eq ▸ hu)
    exact ⟨z, rfl, (cancel_mono s).mp (by rw [Category.assoc, er, ← Category.assoc, e])⟩
  refine ⟨_, r, s, sq, os, closed_of_inj p (cs.branch.comp hg) ?_⟩
  have : Mono (r ≫ s ≫ g) := by rw [← Category.assoc, er, Category.assoc]; exact hm
  intro R _ x y e
  obtain ⟨a, rfl⟩ := ((h.base sq) R).surjective x
  obtain ⟨b, rfl⟩ := ((h.base sq) R).surjective y
  exact congrArg r.app (app_injective (r ≫ s ≫ g) e)

variable {i : B ⟶ E} {q : E ⟶ X} {f : B ⟶ X} {n : A ⟶ B}

-- When the picked sheet agrees on A, it also agrees on B.
private lemma also_commutes (hq : OpenImm (Space.diagonal q)) (h : PerfectEquiv p n)
    {a : J ⟶ A} {j : J ⟶ T} {c d : T ⟶ E} (e : c ≫ q = d ≫ q)
    (s : IsPullback a j (n ≫ i) c) (t : IsPullback a j (n ≫ i) d)
    {b : U ⟶ B} {u : U ⟶ T} (w : b ≫ i = u ≫ c) :
    b ≫ i = u ≫ d := by
  apply diag_ext p hq (by rw [w, Category.assoc, e, Category.assoc])
  intro R _ x
  obtain ⟨z, ez⟩ := (h R).surjective (b.app x)
  have wp : (n ≫ i).app z = c.app (u.app x) := by
    rw [Space.comp_app, ez, ← Space.comp_app, w, Space.comp_app]
  obtain ⟨y, rfl, ey⟩ := s.exists_app z _ wp
  rw [Space.comp_app, ← ez, Space.comp_app, ← ey]
  exact t.w_app y

public lemma IsClassifier.perfectEquiv (H : IsClassifier f i q) (h : PerfectEquiv p n)
    (Hn : Branch (n ≫ f)) : IsClassifier (n ≫ f) (n ≫ i) q where
  branch := Hn
  w := by rw [Category.assoc, H.w]
  closedImm :=
    (closed_of_inj p
      (Hn.of_comp H.branch.finiteMap.affine.separated) (fun R _ => (h R).injective)).comp
      H.closedImm
  diagonal := H.diagonal
  lift := by
    intro J T a j b e hj ho
    let v := pb.lift (pb.fst (n ≫ f) b ≫ n) (pb.snd (n ≫ f) b) (by
      rw [Category.assoc]; exact (pb.isPullback ..).w)
    have t : IsPullback (pb.fst ..) v n (pb.fst f b) :=
      .of_bot (pb.isPullback ..) rfl (pb.isPullback ..)
    obtain ⟨K, r, s, l, os, cs⟩ := extend_clopen (h.base t) (H.branch.pb_snd b) ho
      (ClosedImm.of_comp (g := pb.snd ..) hj (Hn.pb_snd b).finiteMap.affine.separated) hj.mono
    obtain ⟨c, ec, m⟩ := H.lift_open (pb.isPullback ..) s cs os
    refine ⟨c, ec, ?_⟩
    have P := (l.paste_horiz t).paste_vert m
    rw [← Category.assoc, ← l.w] at P
    exact P
  unique := by
    intro J T a j c d e s t
    have L := pb.isPullback i c
    refine H.unique e L (.mk' (also_commutes H.diagonal h e s t L.w)
      (fun _ _ _ => L.hom_ext) ?_)
    intro _ b u w
    exact L.exists_lift _ _ (also_commutes H.diagonal h e.symm t s w)

public lemma ClosedImm.pe_of_surj (p : ℕ) [Fact p.Prime] (h : ClosedImm n)
    (hs : Function.Surjective (ptMap n)) : PerfectEquiv p n := by
  have := h.mono
  intro R _
  refine ⟨app_injective n, fun y => ?_⟩
  have := isReduced_of_pfrob_bij p R
  obtain ⟨g, eg⟩ := h.exists_lift (reduced_red Set.univ) (B.red Set.univ).ι (fun t _ => hs t)
  let y' : (B.red Set.univ).space R := ⟨y, (mem_red_iff _).mpr (fun _ => trivial)⟩
  exact ⟨g.app y', congrArg (·.app y') eg⟩

public lemma IsClassifier.of_perfectEquiv [ClassifierExists k]
    {j : A ⟶ E} (H : IsClassifier (n ≫ f) j q)
    (h : PerfectEquiv p n) (hf : Branch f) :
    ∃ i : B ⟶ E, IsClassifier f i q ∧ n ≫ i = j := by
  obtain ⟨E', i', q', H'⟩ := ClassifierExists.out hf
  obtain ⟨e, he, t⟩ := H.iso (H'.perfectEquiv h H.branch)
  refine ⟨i' ≫ e.inv, H'.base (a := 𝟙 _) (v := e.hom) (g := 𝟙 _)
    (.of_horiz_isIso ⟨?_⟩) ?_ ?_, ?_⟩
  · simp
  · exact .of_horiz_isIso ⟨by rwa [Category.comp_id]⟩
  · rw [← he, Category.assoc, Iso.inv_hom_id_assoc, H'.w]
  · have w := t.w
    rw [Category.id_comp] at w
    rw [← Category.assoc, w]
    simp

public lemma IsClassifier.of_range_eq [ClassifierExists k]
    (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    (H : IsClassifier f i q)
    {j : A ⟶ E} (hj : ClosedImm j) (hb : Branch (j ≫ q))
    (er : Set.range (ptMap j) = Set.range (ptMap i)) :
    IsClassifier (j ≫ q) j q := by
  have s := pb.isPullback i j
  have c := hj.base s.flip
  have t := (H.closedImm.base s).pe_of_surj p (by
    rw [← Set.range_eq_univ, s.flip.range_ptMap]
    exact Set.preimage_eq_univ_iff.mpr er.subset)
  have H' := H.perfectEquiv (c.pe_of_surj p (by
    rw [← Set.range_eq_univ, s.range_ptMap]
    exact Set.preimage_eq_univ_iff.mpr er.symm.subset)) (c.branch.comp H.branch)
  rw [← H.w, ← Category.assoc, s.w, Category.assoc] at H'
  obtain ⟨z, hz, ez⟩ := H'.of_perfectEquiv t hb
  obtain rfl : z = j := diag_ext p H.diagonal hz.w (by
    intro R _ x
    obtain ⟨y, rfl⟩ := (t R).surjective x
    exact congrArg (·.app y) ez)
  exact hz

end OAI.NumberTheory.Langlands.AG
