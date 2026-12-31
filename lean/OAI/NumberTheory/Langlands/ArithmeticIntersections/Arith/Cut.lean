module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.SeqRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import Mathlib.Topology.Algebra.Ring.Real
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-!
# Passing generic cuts: basic properties

Unrestricted limits pass all cuts; more generally the passage relation is
single-valued and defined for all tight families. Lattice operations,
rank and distance pass; degree satisfies a relaxation property.
-/

noncomputable section

/-!
## Limits on generic cuts. Rank and lattice rules.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}

namespace ALim

variable (l : ALim U R s)

set_option backward.isDefEq.respectTransparency.types false in
/-- `gCut` bundled as a rank limit. -/
def rankLimit (P : GSeq U R) : RankLimit U (fun i => Sb (P.1 i)) 1 (Sb (l.g P)) :=
  UFrame.seqRankLimit l.g.toAF l.exact l.rank P

@[simp]
theorem rankLimit_apply (P : GSeq U R) (X) :
    l.rankLimit P X = l.gCut P X := rfl

/-- `wideCut` bundled as a rank limit. -/
def wideRankLimit (u : UI U A) :
    RankLimit U (fun i => (A i).Cut) 1 (s.bundle (l.bundle u)).Cut :=
  (l.rankLimit u.gen).isoPull (l.iso u)

@[simp] theorem wideRankLimit_apply (u : UI U A) (X) :
    l.wideRankLimit u X = l.wideCut u X := rfl

theorem wide_surjective (u : UI U A) : Function.Surjective (l.wideCut u) := by
  intro Y
  obtain ⟨X,hX,_⟩ := l.lower u Y
  exact ⟨X,hX⟩

theorem tendsto_rk_wide (u : UI U A) (X : ∀ i, (A i).Cut) :
    Tendsto (fun i => Ranked.rk (X i)) U.f (𝓝 (Ranked.rk (l.wideCut u X))) := by
  simpa using (l.wideRankLimit u).tendsto_rk X

theorem tendsto_dist_wide (u : UI U A) (X X' : ∀ i, (A i).Cut) :
    Tendsto (fun i => dist (X i) (X' i)) U.f
      (𝓝 (dist (l.wideCut u X) (l.wideCut u X'))) := by
  simpa using! (l.wideRankLimit u).tendsto_rdist X X'

end ALim

namespace Bridge

variable (b : Bridge p A B)

theorem Cut_bot : b.Cut (fun _ => ⊥) ⊥ :=
  ⟨⊥,(p.s.g.sub_bot.trans (map_bot (p.core.wideRankLimit _)).symm),by simp⟩

theorem Cut_top : b.Cut (fun _ => ⊤) ⊤ :=
  ⟨⊤,p.s.g.sub_top.trans (map_top (p.core.wideRankLimit _)).symm,by
    rw [p.outMap.g.sub_top]
    exact map_top b.right.sub⟩

variable {b} {X X' : ∀ i, (A i).Cut} {Y Y' : B.Cut}

theorem Cut.sup (h : b.Cut X Y) (h' : b.Cut X' Y') :
    b.Cut (fun i => X i ⊔ X' i) (Y ⊔ Y') := by
  obtain ⟨Z,hZ,rfl⟩ := h
  obtain ⟨Z',hZ',rfl⟩ := h'
  refine ⟨Z ⊔ Z',?_,?_⟩
  · rw [p.s.exactG.sub_sup, hZ, hZ']
    exact (map_sup (p.core.wideRankLimit _) X X').symm
  · rw [p.outMap.exactG.sub_sup]
    exact map_sup b.right.sub _ _

theorem Cut.inf (h : b.Cut X Y) (h' : b.Cut X' Y') :
    b.Cut (fun i => X i ⊓ X' i) (Y ⊓ Y') := by
  obtain ⟨Z,hZ,rfl⟩ := h
  obtain ⟨Z',hZ',rfl⟩ := h'
  refine ⟨Z ⊓ Z',?_,?_⟩
  · rw [p.s.exactG.sub_inf, hZ, hZ']
    exact (map_inf (p.core.wideRankLimit _) X X').symm
  · rw [p.outMap.exactG.sub_inf]
    exact map_inf b.right.sub _ _

theorem Cut.tendsto_rk (h : b.Cut X Y) :
    Tendsto (fun i => Ranked.rk (X i)) U.f (𝓝 (Ranked.rk Y)) := by
  obtain ⟨Z,hZ,rfl⟩ := h
  have e : Ranked.rk (b.right.hom.push (p.outMap.g.sub Z)) = Ranked.rk (p.outMap.g.sub Z) :=
    (len _).sb_push_monic b.right.hom_monic _
  rw [e, p.outMap.rk_g_sub, ← p.s.rk_g_sub, hZ]
  exact p.core.tendsto_rk_wide ..

theorem Cut.tendsto_gap (h : b.Cut X Y) (h' : b.Cut X' Y') :
    Tendsto (fun i => gap (X i) (X' i)) U.f (𝓝 (gap Y Y')) :=
  h.tendsto_rk.sub (h.inf h').tendsto_rk

theorem Cut.tendsto_dist (h : b.Cut X Y) (h' : b.Cut X' Y') :
    Tendsto (fun i => dist (X i) (X' i)) U.f (𝓝 (dist Y Y')) :=
  (h.tendsto_gap h').add (h'.tendsto_gap h)

theorem Cut.le_iff (h : b.Cut X Y) (h' : b.Cut X' Y') :
    Y ≤ Y' ↔ Tendsto (fun i => gap (X i) (X' i)) U.f (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun e => e ▸ h.tendsto_gap h', tendsto_nhds_unique (h.tendsto_gap h')⟩

theorem Cut.mono (h : b.Cut X Y) (h' : b.Cut X' Y')
    (he : ∀ᶠ i in U.f, X i ≤ X' i) : Y ≤ Y' :=
  (h.le_iff h').mpr (tendsto_const_nhds.congr' (he.mono fun _ hi => (gap_eq_zero.mpr hi).symm))

theorem Cut.unique (h : b.Cut X Y) (h' : b.Cut X Y') : Y = Y' :=
  le_antisymm (h.mono h' (.of_forall fun _ => le_rfl))
    (h'.mono h (.of_forall fun _ => le_rfl))

theorem Cut.congr_dist (h : b.Cut X Y)
    (he : Tendsto (fun i => dist (X i) (X' i)) U.f (𝓝 0)) : b.Cut X' Y := by
  obtain ⟨Z,hZ,rfl⟩ := h
  exact ⟨Z, hZ.trans (dist_eq_zero.mp
    (tendsto_nhds_unique (p.core.tendsto_dist_wide b.ui X X') he)), rfl⟩

theorem Cut.congr (h : b.Cut X Y) (he : ∀ᶠ i in U.f, X i = X' i) : b.Cut X' Y :=
  h.congr_dist (tendsto_const_nhds.congr' (he.mono fun _ hi => (dist_eq_zero.mpr hi).symm))

theorem Cut.dist_iff (h : b.Cut X Y) (X' : ∀ i, (A i).Cut) :
    b.Cut X' Y ↔ Tendsto (fun i => dist (X i) (X' i)) U.f (𝓝 0) :=
  ⟨fun h' => by simpa only [dist_self] using h.tendsto_dist h', h.congr_dist⟩

theorem tendsto_rank (b : Bridge p A B) :
    Tendsto (fun i => (A i).rank) U.f (𝓝 B.rank) := by
  simpa only [Sb.rk_top] using! b.Cut_top.tendsto_rk

end Bridge

namespace Bridge

section

variable {l : ALim U R s} {C : T.Bundle} (b : Bridge l.pass A C)

theorem Cut_iff (X) (Y) :
    b.Cut X Y ↔ l.wideCut b.ui X = s.g.sub (b.right.hom.pull Y) := by
  have e (Z : b.mid.Cut) : l.pass.outMap.g.sub Z = (Z : b.mid.Cut) := AF.id_sub Z
  constructor
  · rintro ⟨Z,hZ,rfl⟩
    rw [b.right.hom_monic.pull_push, e]
    exact hZ.symm
  · intro h
    let Z : b.mid.Cut := b.right.hom.pull Y
    refine ⟨Z,h.symm,?_⟩
    exact (congrArg _ (e Z)).trans (b.right.hom_epic.push_pull _)

theorem exists_Cut (Y) : ∃ X, b.Cut X Y := by
  obtain ⟨X,hX⟩ := l.wide_surjective b.ui (s.g.sub (b.right.hom.pull Y))
  exact ⟨X,(b.Cut_iff ..).mpr hX⟩

end

variable {l : ALim U R (Map.id S)} (b : Bridge l.pass A B)

def rankLimit : RankLimit U (fun i => (A i).Cut) 1 B.Cut :=
  (l.wideRankLimit b.ui).isoPush b.right

@[simp] theorem rankLimit_apply (X) : b.rankLimit X = b.cut X := rfl

theorem Cut_cut (X) : b.Cut X (b.cut X) :=
  let Z : b.mid.Cut := l.wideCut b.ui X
  ⟨Z, AF.id_sub Z, congrArg b.right.hom.push (AF.id_sub Z)⟩

theorem cut_eq_iff (X) (Y) : b.cut X = Y ↔ b.Cut X Y :=
  ⟨by rintro rfl; exact b.Cut_cut _, (b.Cut_cut X).unique⟩

theorem cut_surjective : Function.Surjective b.cut := by
  intro Y
  obtain ⟨X,hX⟩ := b.exists_Cut Y
  exact ⟨X,(b.cut_eq_iff ..).mpr hX⟩

end Bridge

/-!
## Cut degree relaxation
-/

namespace Bridge

variable (b : Bridge p A B)

include b in
theorem tendsto_deg :
    Tendsto (fun i => (A i).deg) U.f (𝓝 B.deg) := by
  have e : B.deg = b.mid.deg :=
    (S.deg_iso b.iso.symm).trans (p.outMap.deg_eq _)
  rw [e]
  exact p.core.deg _

theorem d_right (Z : b.mid.Cut) :
    B.d (b.right.hom.push (p.outMap.g.sub Z)) = b.mid.d Z :=
  letI := p.core.coherent
  letI := p.coherent
  ((p.outMap.bundle _).d_iso B b.iso _).trans (p.strong.d b.mid Z)

variable {b} {X : ∀ i, (A i).Cut} {Y : B.Cut}

theorem Cut.d_eq (h : b.Cut X Y) :
    B.d Y = (p.s.bundle b.mid).d (p.core.wideCut b.ui X) := by
  let := p.core.coherent
  let := p.core.coherent_wide
  obtain ⟨Z,hZ,rfl⟩ := h
  rw [← hZ]
  exact (b.d_right Z).trans (p.core.strong.d b.mid Z).symm

theorem Cut.upper (h : b.Cut X Y) {r : EReal}
    (ht : Tendsto (fun i => (A i).d (X i)) U.f (𝓝 r)) : r ≤ B.d Y := by
  rw [h.d_eq]
  exact p.core.upper _ _ _ ht

theorem Cut.eventually_lt (h : b.Cut X Y) {r : EReal} (hr : B.d Y < r) :
    ∀ᶠ i in U.f, (A i).d (X i) < r := by
  let d := fun i => (A i).d (X i)
  have ht : Tendsto d U.f (𝓝 (Filter.limUnder U.f d)) := (U.ultra.map d).le_nhds_lim
  exact ht.eventually (gt_mem_nhds ((h.upper ht).trans_lt hr))

theorem Cut.le_d (h : b.Cut X Y) {r : EReal} (hr : ∀ᶠ i in U.f, r ≤ (A i).d (X i)) : r ≤ B.d Y := by
  by_contra! hn
  obtain ⟨_,ha,hb⟩ := (hr.and (h.eventually_lt hn)).exists
  exact hb.not_ge ha

theorem Cut.lower (h : b.Cut X Y) :
    ∃ X', b.Cut X' Y ∧ Tendsto (fun i => (A i).d (X' i)) U.f (𝓝 (B.d Y)) := by
  rw [h.d_eq]
  obtain ⟨Z,hZ,k⟩ := h
  obtain ⟨X',e,t⟩ := p.core.lower b.ui (p.core.wideCut b.ui X)
  exact ⟨X',⟨Z,hZ.trans e.symm,k⟩,t⟩

end Bridge

/-!
## Tight cut sequences are exactly those with visible limit
-/

theorem tight_iff (X : ∀ i, (A i).Cut) :
    Tight U A X ↔ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∃ Y : ∀ i, (A i).Cut,
      ∀ᶠ i in U.f, c ≤ (A i).d (Y i) ∧ dist (X i) (Y i) < ε := by
  have hd (i) (Y) : dist (X i) Y =
      (R i).rank (X i ⊔ Y).obj - (R i).rank (X i ⊓ Y).obj := rdist_eq _ _
  simp_rw [hd]
  unfold Tight
  exact forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => U.eventually_exists

theorem tight_of_bdd (X : ∀ i, (A i).Cut) (c : ℝ)
    (h : ∀ᶠ i in U.f, c ≤ (A i).d (X i)) : Tight U A X :=
  (tight_iff X).mpr fun _ he => ⟨c,X,h.mono fun _ hi => ⟨hi,by simpa⟩⟩

theorem ALim.visible_wideCut_iff (l : ALim U R s) (u : UI U A) (X) :
    (s.bundle (l.bundle u)).Visible (l.wideCut u X) ↔ Tight U A X := by
  rw [Bundle.Visible, Bundle.visible, Metric.mem_closure_iff, tight_iff]
  constructor
  · intro h ε he
    obtain ⟨Z,hz,hd⟩ := h ε he
    obtain ⟨Y,rfl,ht⟩ := l.lower u Z
    obtain ⟨c,_,hc⟩ := EReal.exists_between_coe_real
      (bot_lt_iff_ne_bot.mpr (Bundle.d_ne_bot.mpr hz))
    refine ⟨c,Y,?_⟩
    filter_upwards [ht.eventually (lt_mem_nhds hc),
      (l.tendsto_dist_wide u X Y).eventually (gt_mem_nhds hd)] with _ h k
    exact ⟨h.le,k⟩
  · intro h ε he
    obtain ⟨c,Y,h⟩ := h (ε/2) (half_pos he)
    let d := fun i => (A i).d (Y i)
    have ht : Tendsto d U.f (𝓝 (Filter.limUnder U.f d)) :=
      (U.ultra.map d).le_nhds_lim
    have hd := (ge_of_tendsto ht (h.mono fun _ hi => hi.1)).trans (l.upper u Y _ ht)
    refine ⟨_,Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le hd).ne',?_⟩
    exact lt_of_le_of_lt (le_of_tendsto (l.tendsto_dist_wide u X Y)
      (h.mono fun _ hi => hi.2.le)) (half_lt_self he)

namespace Bridge

variable {b : Bridge p A B} {X : ∀ i, (A i).Cut} {Y : B.Cut}

theorem Cut.visible_iff (h : b.Cut X Y) : B.Visible Y ↔ Tight U A X := by
  let := p.core.coherent
  let := p.core.coherent_wide
  let := p.coherent
  obtain ⟨Z,hZ,rfl⟩ := h
  rw [← p.core.visible_wideCut_iff b.ui X, ← hZ]
  exact ((p.outMap.bundle _).visible_iso B b.iso _).trans
    ((p.strong.visible_iff b.mid Z).trans (p.core.strong.visible_iff b.mid Z).symm)

/-- Existence, retaining only tightness of the source cut. -/
theorem exists_Cut_of_tight (b : Bridge p A B) (h : Tight U A X) : ∃ Y, b.Cut X Y := by
  let := p.core.coherent
  obtain ⟨Z,hZ⟩ := p.s.lift_visible p.core.same b.mid _
    ((p.core.visible_wideCut_iff b.ui X).mpr h)
  exact ⟨_, Z,hZ,rfl⟩

/-- Necessity of tightness, when the limit in the passage has been trimmed. -/
theorem Cut.tight (h : b.Cut X Y) [IsDense p.T] : Tight U A X := by
  let := p.core.coherent
  let := p.core.coherent_wide
  obtain ⟨Z,hZ,-⟩ := h
  rw [← p.core.visible_wideCut_iff b.ui X, ← hZ]
  exact (p.core.strong.visible_iff b.mid Z).mpr (b.mid.visible_of_dense Z)

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
