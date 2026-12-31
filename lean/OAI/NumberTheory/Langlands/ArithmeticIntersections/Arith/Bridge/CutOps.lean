module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
public import OAI.NumberTheory.Langlands.STFun.SubFrame
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.SeqRank
import OAI.NumberTheory.Langlands.MorMetric
import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-!
# Algebra with generic cuts and arrows in arithmetic limits

Basic operations. Exactness properties on the generic side, and then also
left exact and short exact sequences pass on the integral side. (For the
latter we pass degree inequalities using relaxation on subobjects.)
-/

noncomputable section

/-!
## Operations with passing cuts
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}

namespace Bridge

variable {C E G : ∀ i, (R i).Bundle} {D F H : S.Bundle}
  {b : Bridge p A B} {d : Bridge p C D} {e : Bridge p E F} {j : Bridge p G H}
  {f : ∀ i, Mor (A i).gen (C i).gen} {g : Mor B.gen D.gen}

variable {X : ∀ i, (A i).Cut} {Y : B.Cut} {X' : ∀ i, (C i).Cut} {Y' : D.Cut}

theorem GenMor.push (h : b.GenMor d f g) (hx : b.Cut X Y) :
    d.Cut (fun i => (f i).push (X i)) (g.push Y) := by
  obtain ⟨u,a⟩ := (b.loc.GenMor_iff d.loc ..).mp h
  obtain ⟨Z,hz,rfl⟩ := (b.loc.Cut_iff ..).mp hx
  refine (d.loc.Cut_iff ..).mpr ⟨u.push Z,?_,?_⟩
  · rw [U.seqCut_push b.ui.gen d.ui.gen f X, p.s.exactG.atSub_push b.loc.left,
      p.core.exact.atSub_push b.loc.base, hz, a.left]
  · rw [p.outMap.exactG.atSub_push b.loc.right, a.right]

theorem GenMor.pull (h : b.GenMor d f g) (hx : d.Cut X' Y') :
    b.Cut (fun i => (f i).pull (X' i)) (g.pull Y') := by
  obtain ⟨u,a⟩ := (b.loc.GenMor_iff d.loc ..).mp h
  obtain ⟨Z,hz,rfl⟩ := (d.loc.Cut_iff ..).mp hx
  refine (b.loc.Cut_iff ..).mpr ⟨u.pull Z,?_,?_⟩
  · rw [U.seqCut_pull b.ui.gen d.ui.gen f X', p.s.exactG.atSub_pull _ d.loc.left,
      p.core.exact.atSub_pull _ d.loc.base, hz, a.left]
  · rw [p.outMap.exactG.atSub_pull _ d.loc.right, a.right]

theorem GenMor.range (h : b.GenMor d f g) :
    d.Cut (fun i => (f i).range) g.range := by
  simpa only [Mor.push_top] using h.push b.Cut_top

theorem GenMor.ker (h : b.GenMor d f g) :
    b.Cut (fun i => (f i).ker) g.ker := by
  simpa only [Mor.pull_bot] using h.pull d.Cut_bot

theorem Cut.prod (hx : b.Cut X Y) (hx' : d.Cut X' Y') :
    (b.bip d).Cut (fun i => (X i).prod (X' i)) (Y.prod Y') := by
  obtain ⟨Z,hz,rfl⟩ := (b.loc.Cut_iff ..).mp hx
  obtain ⟨Z',hz',rfl⟩ := (d.loc.Cut_iff ..).mp hx'
  refine ((b.loc.bip d.loc).Cut_iff ..).mpr ⟨Z.prod Z',?_,
    p.outMap.exactG.atSub_prod b.loc.right d.loc.right _ _⟩
  refine (p.s.exactG.atSub_prod b.loc.left d.loc.left _ _).trans ?_
  rw [hz,hz']
  exact ((p.core.exact.atSub_prod b.loc.base d.loc.base _ _).symm.trans
    (congrArg _ (U.seqCut_prod b.ui.gen d.ui.gen X X').symm))

theorem Cut.tensor (hx : b.Cut X Y) (hx' : d.Cut X' Y') :
    (b.tensor d).Cut (fun i => (X i).tensor (X' i)) (Y.tensor Y') := by
  obtain ⟨Z,hz,rfl⟩ := (b.loc.Cut_iff ..).mp hx
  obtain ⟨Z',hz',rfl⟩ := (d.loc.Cut_iff ..).mp hx'
  refine ((b.loc.tensor d.loc).Cut_iff ..).mpr ⟨Z.tensor Z',?_,
    p.outMap.gT.atSub_tensor p.outMap.exactG.rightExact b.loc.right d.loc.right _ _⟩
  refine (p.s.gT.atSub_tensor p.s.exactG.rightExact b.loc.left d.loc.left _ _).trans ?_
  refine (congrArg₂ Sb.tensor hz hz').trans ?_
  exact ((p.core.g.atSub_tensor p.core.exact.rightExact b.loc.base d.loc.base _ _).symm.trans
    (congrArg _ (U.seqCut_tensor b.ui.gen d.ui.gen X X').symm))

theorem GenMor_comp (b : Bridge p A B) (d : Bridge p A D) :
    b.GenMor d (fun i => aid (A i).gen) (B.map D (b.comp d).hom) := by
  rw [comp_hom]
  simpa only [Bundle.map_aid] using b.GenMor_mor d (fun _ => aid _)

theorem GenMor_via (b : Bridge p A B) (i : IsoA B.obj D.obj) :
    b.GenMor (b.via i) (fun _ => aid _) (B.map D i.hom) := by
  simpa only [comp_via] using b.GenMor_comp (b.via i)

theorem Cut.via (hx : b.Cut X Y) (i : IsoA B.obj D.obj) :
    (b.via i).Cut X ((B.map D i.hom).push Y) := by
  simpa only [Mor.aid_push] using (b.GenMor_via i).push hx

theorem via_Cut_iff (b : Bridge p A B) (i : IsoA B.obj D.obj) :
    (b.via i).Cut X Y' ↔ b.Cut X ((B.map D i.hom).pull Y') := by
  constructor
  · intro h
    simpa only [Mor.aid_pull] using (b.GenMor_via i).pull h
  · intro h
    have e := (B.mapIso D i).hom_epic.push_pull Y'
    rw [← e]
    exact h.via i

end Bridge

/-!
## Operations on generic arrows
-/

namespace Bridge

variable {C E G : ∀ i, (R i).Bundle} {D F H : S.Bundle}
  {b : Bridge p A B} {d : Bridge p C D} {e : Bridge p E F} {j : Bridge p G H}
  {f : ∀ i, Mor (A i).gen (C i).gen} {g : Mor B.gen D.gen}

theorem GenMor.unique {g'} (h : b.GenMor d f g) (h' : b.GenMor d f g') : g = g' :=
  Mor.graph_injective (Cut.unique h h')

theorem GenMor.congr (h : b.GenMor d f g) {f' : ∀ i, Mor (A i).gen (C i).gen}
    (he : ∀ᶠ i in U.f, f i = f' i) : b.GenMor d f' g :=
  Cut.congr h (he.mono fun _ => congrArg Mor.graph)

theorem GenMor_aid (b : Bridge p A B) :
    b.GenMor b (fun _ => aid _) (aid _) := by
  simpa only [Bundle.map_aid, mor_aid] using b.GenMor_mor b (fun _ => aid _)

theorem GenMor_zero (b : Bridge p A B) (d : Bridge p C D) :
    b.GenMor d (fun _ => 0) 0 := by
  simpa only [mor_zero, Bundle.map_zero] using b.GenMor_mor d (fun _ => 0)

theorem GenMor.add {f' g'} (h : b.GenMor d f g) (h' : b.GenMor d f' g') :
    b.GenMor d (fun i => f i + f' i) (g + g') := by
  rw [b.loc.GenMor_iff d.loc] at *
  obtain ⟨u,a⟩ := h
  obtain ⟨v,c⟩ := h'
  refine ⟨u+v,?_,?_⟩
  · rw [AF.atMor_add,a.left,c.left,← AF.atMor_add]
    rfl
  · rw [AF.atMor_add,a.right,c.right]

theorem GenMor.neg (h : b.GenMor d f g) : b.GenMor d (fun i => -f i) (-g) := by
  rw [b.loc.GenMor_iff d.loc] at h ⊢
  obtain ⟨u,a⟩ := h
  refine ⟨-u,?_,?_⟩
  · rw [AF.atMor_neg,a.left,← AF.atMor_neg]
    rfl
  · rw [AF.atMor_neg,a.right]

theorem GenMor.seq {f' g'} (h : b.GenMor d f g) (h' : d.GenMor e f' g') :
    b.GenMor e (fun i => f i ≫ₐ f' i) (g ≫ₐ g') := by
  obtain ⟨u,a⟩ := (b.loc.GenMor_iff d.loc ..).mp h
  obtain ⟨v,c⟩ := (d.loc.GenMor_iff e.loc ..).mp h'
  refine (b.loc.GenMor_iff e.loc ..).mpr ⟨u ≫ₐ v,?_,?_⟩
  · rw [AF.atMor_seq _ _ d.loc.left,a.left,c.left,← AF.atMor_seq]
    rfl
  · rw [AF.atMor_seq _ _ d.loc.right,a.right,c.right]

theorem GenMor.tMap {f' g'} (h : b.GenMor d f g) (h' : e.GenMor j f' g') :
    (b.tensor e).GenMor (d.tensor j) (fun i => f i ⊗ₐ f' i) (g ⊗ₐ g') := by
  obtain ⟨u,a⟩ := (b.loc.GenMor_iff d.loc ..).mp h
  obtain ⟨v,c⟩ := (e.loc.GenMor_iff j.loc ..).mp h'
  refine ((b.loc.tensor e.loc).GenMor_iff (d.loc.tensor j.loc) ..).mpr ⟨u ⊗ₐ v,?_,?_⟩
  · exact (p.s.gT.atMor_tMap b.loc.left e.loc.left d.loc.left j.loc.left u v).trans
      ((congrArg₂ _ a.left c.left).trans
        (p.core.g.atMor_tMap b.loc.base e.loc.base d.loc.base j.loc.base _ _).symm)
  · exact (p.outMap.gT.atMor_tMap b.loc.right e.loc.right d.loc.right j.loc.right u v).trans
      (congrArg₂ _ a.right c.right)

section
variable (b d e)

theorem GenMor_fst :
    (b.bip d).GenMor b
      (fun _ => bip.fst) bip.fst := by
  simpa only [mor_fst, Bundle.map_fst] using
    (b.bip d).GenMor_mor b (fun _ => bip.fst)

theorem GenMor_snd :
    (b.bip d).GenMor d
      (fun _ => bip.snd) bip.snd := by
  simpa only [mor_snd, Bundle.map_snd] using
    (b.bip d).GenMor_mor d (fun _ => bip.snd)

theorem GenMor_inl :
    b.GenMor (b.bip d)
      (fun _ => bip.inl) bip.inl := by
  simpa only [mor_inl, Bundle.map_inl] using
    b.GenMor_mor (b.bip d) (fun _ => bip.inl)

theorem GenMor_inr :
    d.GenMor (b.bip d)
      (fun _ => bip.inr) bip.inr := by
  simpa only [mor_inr, Bundle.map_inr] using
    d.GenMor_mor (b.bip d) (fun _ => bip.inr)

theorem GenMor_tLUnit :
    (p.unit.tensor b).GenMor b
      (fun _ => (tLUnit _).hom) (tLUnit _).hom := by
  simpa only [mor_tLUnit, Bundle.map_tLUnit_hom] using
    (p.unit.tensor b).GenMor_mor b (fun _ => (tLUnit _).hom)

theorem GenMor_tRUnit :
    (b.tensor p.unit).GenMor b
      (fun _ => (tRUnit _).hom) (tRUnit _).hom := by
  simpa only [mor_tRUnit, Bundle.map_tRUnit_hom] using
    (b.tensor p.unit).GenMor_mor b (fun _ => (tRUnit _).hom)

theorem GenMor_tBraid :
    (b.tensor d).GenMor (d.tensor b)
      (fun _ => (tBraid _ _).hom) (tBraid _ _).hom := by
  simpa only [mor_tBraid, Bundle.map_tBraid_hom] using
    (b.tensor d).GenMor_mor (d.tensor b) (fun _ => (tBraid _ _).hom)

theorem GenMor_tAssoc :
    ((b.tensor d).tensor e).GenMor (b.tensor (d.tensor e))
      (fun _ => (tAssoc _ _ _).hom) (tAssoc _ _ _).hom := by
  simpa only [mor_tAssoc, Bundle.map_tAssoc_hom] using
    ((b.tensor d).tensor e).GenMor_mor (b.tensor (d.tensor e)) (fun _ => (tAssoc _ _ _).hom)

end

theorem GenMor.lift {f' g'} (h : b.GenMor d f g) (h' : b.GenMor e f' g') :
    b.GenMor (d.bip e) (fun i => bip.lift (f i) (f' i)) (bip.lift g g') :=
  (h.seq (d.GenMor_inl e)).add (h'.seq (d.GenMor_inr e))

theorem GenMor.desc {f' g'} (h : b.GenMor d f g) (h' : e.GenMor d f' g') :
    (b.bip e).GenMor d (fun i => bip.desc (f i) (f' i)) (bip.desc g g') :=
  ((b.GenMor_fst e).seq h).add ((b.GenMor_snd e).seq h')

theorem GenMor.bip_map {f' g'} (h : b.GenMor d f g) (h' : e.GenMor j f' g') :
    (b.bip e).GenMor (d.bip j) (fun i => bip.map (f i) (f' i)) (bip.map g g') :=
  ((b.GenMor_fst e).seq h).lift ((b.GenMor_snd e).seq h')

theorem mor_congr (b : Bridge p A B) (d : Bridge p C D)
    {f g : ∀ i, Mor (A i).obj (C i).obj} (h : ∀ᶠ i in U.f, f i = g i) :
    b.mor d f = b.mor d g :=
  B.map_injective D <|
    ((b.GenMor_mor d f).congr (h.mono fun i => congrArg ((A i).map (C i)))).unique
      (b.GenMor_mor d g)

end Bridge

/-!
## Generic exactness and recognizing graphs
-/

namespace Bridge

variable {C E G : ∀ i, (R i).Bundle} {D F H : S.Bundle}
  {b : Bridge p A B} {d : Bridge p C D} {e : Bridge p E F} {j : Bridge p G H}
  {f : ∀ i, Mor (A i).gen (C i).gen} {g : Mor B.gen D.gen}

theorem GenMor.monic (h : b.GenMor d f g) (hf : ∀ᶠ i in U.f, (f i).Monic) :
    g.Monic :=
  Mor.monic_iff_ker.mpr ((h.ker.congr (hf.mono fun _ hi => hi.ker)).unique b.Cut_bot)

theorem GenMor.epic (h : b.GenMor d f g) (hf : ∀ᶠ i in U.f, (f i).Epic) :
    g.Epic :=
  Mor.epic_iff_range.mpr ((h.range.congr (hf.mono fun _ hi => hi.range)).unique d.Cut_top)

theorem GenMor.isIso (h : b.GenMor d f g) (hf : ∀ᶠ i in U.f, (f i).IsIso) :
    g.IsIso :=
  Mor.isIso_iff.mpr ⟨h.monic (hf.mono fun _ hi => hi.monic), h.epic (hf.mono fun _ hi => hi.epic)⟩

theorem GenMor.exact {f' g'} (h : b.GenMor d f g) (h' : d.GenMor e f' g')
    (he : ∀ᶠ i in U.f, ExactA (f i) (f' i)) :
    ExactA g g' :=
  ExactA.iff_range.mpr ((h.range.congr (he.mono fun _ hi => hi.range)).unique h'.ker)

theorem GenMor.short {f' g'} (h : b.GenMor d f g) (h' : d.GenMor e f' g')
    (he : ∀ᶠ i in U.f, ShortExactA (f i) (f' i)) :
    ShortExactA g g' :=
  ⟨h.monic (he.mono fun _ hi => hi.monic), h.exact h' (he.mono fun _ hi => hi.exact),
    h'.epic (he.mono fun _ hi => hi.epic)⟩

private theorem inverse_graph {M : Ac} [Abel M] {X Y : M} {f : Mor X Y} {g : Mor Y X}
    (h : f ≫ₐ g = aid _) (h' : g ≫ₐ f = aid _) :
    (bip.lift f (aid _)).range = g.graph := by
  let i : IsoA X Y := ⟨f,g,h,h'⟩
  rw [← bip.range_graph, ← (show f.Epic from i.hom_epic).range_seq, bip.seq_lift, h,
    Mor.seq_aid]

theorem GenMor.inverse (h : b.GenMor d f g)
    {f' : ∀ i, Mor (C i).gen (A i).gen} {g' : Mor D.gen B.gen}
    (hf : ∀ᶠ i in U.f, f i ≫ₐ f' i = aid _ ∧ f' i ≫ₐ f i = aid _)
    (hg : g ≫ₐ g' = aid _) (hg' : g' ≫ₐ g = aid _) :
    d.GenMor b f' g' := by
  rw [GenMor, ← inverse_graph hg hg']
  exact (h.lift b.GenMor_aid).range.congr (hf.mono fun _ hi => inverse_graph hi.1 hi.2)

theorem GenMor.iso_inv {e : ∀ i, IsoA (A i).gen (C i).gen} {e' : IsoA B.gen D.gen}
    (h : b.GenMor d (fun i => (e i).hom) e'.hom) :
    d.GenMor b (fun i => (e i).inv) e'.inv :=
  h.inverse (.of_forall fun i => ⟨(e i).hom_inv,(e i).inv_hom⟩) e'.hom_inv e'.inv_hom

theorem Cut.isGraph {X : ∀ i, ((A i).bip (C i)).Cut} {Y : (B.bip D).Cut}
    (h : (b.bip d).Cut X Y) (hx : ∀ᶠ i in U.f, (X i).IsGraph) :
    Y.IsGraph := by
  have fst := b.GenMor_fst d
  simp_rw [Sb.isGraph_iff] at hx
  rw [Sb.isGraph_iff]
  constructor
  · exact ((fst.push h).congr (hx.mono fun _ hi => hi.1)).unique b.Cut_top
  · exact ((h.inf fst.ker).congr (hx.mono fun _ hi => hi.2)).unique (b.bip d).Cut_bot

theorem exists_GenMor_iff (b : Bridge p A B) (d : Bridge p C D)
    (f : ∀ i, Mor (A i).gen (C i).gen) :
    (∃ g, b.GenMor d f g) ↔ ∃ Y, (b.bip d).Cut (fun i => (f i).graph) Y := by
  refine ⟨by rintro ⟨_,h⟩; exact ⟨_,h⟩,?_⟩
  rintro ⟨_,h⟩
  obtain ⟨g,rfl⟩ := (h.isGraph (.of_forall fun _ => Sb.isGraph_graph _)).exists_graph
  exact ⟨_,h⟩

section
variable {l : ALim U R (Map.id S)}

theorem gen_exists (b : Bridge l.pass A B) (d : Bridge l.pass C D)
    (f : ∀ i, Mor (A i).gen (C i).gen) : ∃ g, b.GenMor d f g :=
  (b.exists_GenMor_iff d f).mpr ⟨_,(b.bip d).Cut_cut _⟩

/-- Total operation for an unrestricted limit. -/
def gen (b : Bridge l.pass A B) (d : Bridge l.pass C D)
    (f : ∀ i, Mor (A i).gen (C i).gen) : Mor B.gen D.gen :=
  (b.gen_exists d f).choose

theorem GenMor_gen (b : Bridge l.pass A B) (d : Bridge l.pass C D)
    (f : ∀ i, Mor (A i).gen (C i).gen) : b.GenMor d f (b.gen d f) :=
  (b.gen_exists d f).choose_spec
end

end Bridge

/-!
## Left exact sequence passage
-/

namespace Bridge

theorem Cut.add_upper {C : ∀ i, (R i).Bundle} {D : S.Bundle}
    {b : Bridge p A B} {d : Bridge p C D} {X Y X' Y'}
    (h : b.Cut X Y) (h' : d.Cut X' Y')
    {z : I → EReal} {r} (ht : Tendsto z U.f (𝓝 r))
    (he : ∀ᶠ i in U.f, z i ≤ (A i).d (X i) + (C i).d (X' i)) :
    r ≤ B.d Y + D.d Y' := by
  let a i := (A i).d (X i)
  let c i := (C i).d (X' i)
  have ha : Tendsto a U.f (𝓝 (Filter.limUnder U.f a)) := (U.ultra.map a).le_nhds_lim
  have hc : Tendsto c U.f (𝓝 (Filter.limUnder U.f c)) := (U.ultra.map c).le_nhds_lim
  have u := h.upper ha
  have v := h'.upper hc
  refine le_trans (le_of_tendsto_of_tendsto ht ?_ he) (add_le_add u v)
  exact Filter.Tendsto.comp (EReal.continuousAt_add (p := (_, _))
    (.inl (u.trans_lt (lt_top_iff_ne_top.mpr (B.d_ne_top _))).ne)
    (.inr (v.trans_lt (lt_top_iff_ne_top.mpr (D.d_ne_top _))).ne))
    (ha.prodMk_nhds hc)

variable {C E : ∀ i, (R i).Bundle} {D F : S.Bundle}
  (b : Bridge p A B) (d : Bridge p C D) (e : Bridge p E F)
  {f : ∀ i, Mor (A i).obj (C i).obj}
  {g : ∀ i, Mor (C i).obj (E i).obj}

theorem mor_monic (hf : ∀ᶠ i in U.f, (f i).Monic) :
    (b.mor d f).Monic := by
  rw [← B.monic_map_iff D]
  exact (b.GenMor_mor d f).monic (hf.mono fun _ hi => (Bundle.monic_map_iff ..).mpr hi)

theorem mor_exact (hf : ∀ᶠ i in U.f, (f i).Monic) (he : ∀ᶠ i in U.f, ExactA (f i) (g i)) :
    ExactA (b.mor d f) (d.mor e g) := by
  have pf := b.GenMor_mor d f
  have pg := d.GenMor_mor e g
  have hex := pf.exact pg (he.mono fun _ hi => Bundle.generic_exact _ _ _ hi)
  apply B.exact_of_d_le D F (b.mor_monic d hf) hex
  obtain ⟨X,hX,t⟩ := pf.range.lower
  have k := (pf.pull hX).add_upper (pg.push hX) t ((hf.and he).mono fun _ hi =>
    Bundle.d_le_of_exact _ _ _ hi.1 hi.2 _)
  have h₁ (a : Mor B.gen D.gen) : a.pull a.range = ⊤ :=
    top_unique ((a.gc _ _).mp (by simp))
  have h₂ (a : Mor D.gen F.gen) : a.push a.ker = ⊥ :=
    bot_unique ((a.gc _ _).mpr (by simp))
  rw [h₁, hex.range, h₂, ← hex.range, F.d_bot, add_zero, B.d_top] at k
  exact k

theorem mor_short (h : ∀ᶠ i in U.f, ShortExactA (f i) (g i)) :
    ShortExactA (b.mor d f) (d.mor e g) := by
  have hf := h.mono fun _ hi => hi.monic
  have he := b.mor_exact d e hf (h.mono fun _ hi => hi.exact)
  have mi := b.mor_monic d hf
  refine ⟨mi,he,B.epic_of_exact D F mi he ?_ ?_⟩
  · exact (d.GenMor_mor e g).epic (h.mono fun _ hi => Bundle.epic_map _ _ hi.epic)
  · exact le_of_tendsto_of_tendsto (b.tendsto_deg.add e.tendsto_deg) d.tendsto_deg
      (h.mono fun i hi => ((R i).deg_exact hi).ge)

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
