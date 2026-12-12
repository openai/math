module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieProduct
public import OAI.AlgebraicGeometry.ZilberPink.Pink.AdjointQuotient
public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupLimits

/-!
# Pairs: adjoint and reductive quotients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable {G H K L : QGrp}

lemma Hom.real_iff (f : G.Hom H) (hf : Function.Injective f) (x) :
    f x ∈ H.pts ℝ ↔ x ∈ G.pts ℝ := by
  rw [H.real_iff,G.real_iff,← f.gal,hf.eq_iff]

lemma CompactType.of_inj (hc : H.CompactType)
    (f : G.Hom H) (hf : Function.Injective f) : G.CompactType := by
  have e : f ⁻¹' (H.pts ℝ : Set H) = G.pts ℝ :=
    Set.ext (f.real_iff hf)
  unfold CompactType
  rw [← e]
  exact (f.closedEmbedding hf).isCompact_preimage hc

lemma pair_compact (X : Set G) (Y : Set H) (hx : IsCompact X) (hy : IsCompact Y) :
    IsCompact {x : G.pair H | fst x ∈ X ∧ snd x ∈ Y} := by
  have e : duo G H '' (X ×ˢ Y) = {x | fst x ∈ X ∧ snd x ∈ Y} := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,h,rfl⟩
      change fst (both a b) ∈ X ∧ snd (both a b) ∈ Y
      rw [fst_both,snd_both]; exact h
    · exact fun h => ⟨(fst x,snd x),h,both_unpair x⟩
  rw [← e]
  exact (hx.prod hy).image (continuous_duo ..)

lemma CompactType.pair (hg : G.CompactType) (hh : H.CompactType) :
    (G.pair H).CompactType := by
  unfold CompactType
  exact (congrArg IsCompact (Set.ext pair_pts)).mpr (pair_compact _ _ hg hh)

lemma AdjointReductive.noCompact_trivial (cg : G.AdjointReductive) (hg : G.NoCompactFactor)
    (f : G.Hom H) (hc : H.CompactType) (x) : f x = 1 :=
  haveI := cg.noCompact_iff.mp hg _ f.toIm f.surj_toIm (hc.of_inj f.im.inc f.im.injective)
  by rw [← f.inc_toIm,Subsingleton.elim (f.toIm x) 1,map_one]

lemma pair_eq {x y : G.pair H} : x = y ↔ fst x = fst y ∧ snd x = snd y :=
  ⟨by rintro rfl; exact ⟨rfl,rfl⟩,fun h => pair_ext h.1 h.2⟩

lemma pair_center (x : G.pair H) :
    x ∈ Subgroup.center (G.pair H) ↔
      fst x ∈ Subgroup.center G ∧ snd x ∈ Subgroup.center H := by
  refine ⟨fun h => ⟨fst.mem_center surj_fst h,snd.mem_center surj_snd h⟩,?_⟩
  simp only [Subgroup.mem_center_iff]
  rintro ⟨h,k⟩ y
  rw [pair_eq]; simp only [map_mul]; exact ⟨h _,k _⟩

lemma core_pair : (G.pair H).core = G.core.cross H.core := by
  apply QSub.ext_mem
  intro x
  rw [QSub.mem_cross,core_inside,core_inside,core_inside,pair_center]

lemma AdjointReductive.pair (cg : G.AdjointReductive) (ch : H.AdjointReductive) : (G.pair H).AdjointReductive := by
  refine ⟨conn_pair _ _ cg.conn ch.conn, red_pair cg.red ch.red,bot_unique (fun x h => ?_)⟩
  rw [pair_center,cg.centerless,ch.centerless] at h
  rwa [Subgroup.mem_bot,pair_eq,map_one,map_one,← Subgroup.mem_bot,← Subgroup.mem_bot]

lemma noCompact_pair (cg : G.AdjointReductive) (ch : H.AdjointReductive)
    (hg : G.NoCompactFactor) (hh : H.NoCompactFactor) :
    (G.pair H).NoCompactFactor := by
  rw [(cg.pair ch).noCompact_iff]
  intro J f hf hc
  have e (x) : f x = 1 := by
    rw [← both_unpair x,both_split,map_mul,← Hom.comp_apply,← Hom.comp_apply (inr G),
      cg.noCompact_trivial hg _ hc,ch.noCompact_trivial hh _ hc,mul_one]
  exact ⟨hf.forall.mpr fun x => hf.forall.mpr fun y => (e x).trans (e y).symm⟩

lemma Cartan.both {s : G} {t : H} (hs : G.Cartan s) (ht : H.Cartan t) :
    (G.pair H).Cartan (both s t) := by
  constructor
  · rw [pair_center,← both_mul,fst_both,snd_both]
    exact ⟨hs.1,ht.1⟩
  · refine (congrArg IsCompact ?_).mp (pair_compact _ _ hs.2 ht.2)
    ext x
    simp only [mem_ofPred_eq,pair_eq,map_mul,map_inv,Hom.gal,fst_both,snd_both]

namespace Hom
variable {f : G.Hom K} {g : H.Hom L}

lemma QuotientBy.cross {S : G.QSub} {T : H.QSub}
    (hf : f.QuotientBy S.sub) (hg : g.QuotientBy T.sub) :
    (f.cross g).QuotientBy (S.cross T).sub := by
  refine ⟨f.surj_cross g hf.1 hg.1,fun x => ?_⟩
  rw [pair_eq,map_one,map_one,cross_apply,fst_both,snd_both,hf.2,hg.2]
  exact (S.mem_cross T _).symm

lemma RQ.cross (hf : f.RQ) (hg : g.RQ) : (f.cross g).RQ := by
  rw [RQ,rind_pair]
  exact QuotientBy.cross hf hg

lemma Adjoint.cross (hf : f.Adjoint) (hg : g.Adjoint) : (f.cross g).Adjoint := by
  rw [adjoint_iff] at *
  rw [core_pair]
  exact QuotientBy.cross hf hg
