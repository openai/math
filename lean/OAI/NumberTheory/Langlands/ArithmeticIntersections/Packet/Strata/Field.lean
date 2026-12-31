module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer.LayerLim
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Sample
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Assembling coherent panes at the limit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space} {I : Type}
open Filter Topology

variable (G I) in
structure Run where
  U : UFrame I
  ci : U.CI
  s : I → Sample G
  mass (b : Bin G) : Tendsto (fun i => (s i).mass b) U.f (𝓝 b.area)
  sym (g : Sym) (hg : {w : Wire | g • w ≠ w}.Finite) : ∀ᶠ i in U.f, g ∈ (s i).sym

attribute [instance] Run.ci

/-- At a fixed horizon. -/
structure Sheet (R : Run G I) (L : Cell G → Layer S) where
  layer : Bin G → Layer S
  scale (b d) : (layer b d).scale = b.area * d
  lim (b) : Layer.Lim R.U (fun i => (R.s i).mix L b) (layer b)

theorem Sheet.exists [RankQuotients.{0}] (R : Run G I) (L : Cell G → Layer S)
    (h : ∀ c d, (L c d).scale = c.area * d) : Nonempty (Sheet R L) := by
  have t (b) (d) : Tendsto (fun i => ((R.s i).mix L b d).scale) R.U.f (𝓝 (b.area * d)) :=
    ((R.mass b).mul_const (d : ℝ)).congr' (.of_forall fun i =>
      ((R.s i).scale L b d (fun c => h c d)).symm)
  choose M hM using fun b => Layer.exists_lim R.U (fun i => (R.s i).mix L b)
    (fun d => ⟨_, t b d⟩)
  let q b := Classical.choice (hM b)
  exact ⟨⟨M, fun b d => tendsto_nhds_unique ((q b).tendsto_scale d) (t b d), q⟩⟩

namespace Sheet
variable {R : Run G I} {L : Cell G → Layer S} (A : Sheet R L)

abbrev rank (b : Bin G) (d) := (A.lim b).rank d

theorem exists_res {b c : Bin G} (h : c ≤ b) :
    ∃ F : (A.layer b).Hom (A.layer c), ∀ d {a} (p : ∀ i, ((R.s i).mix L b d).dst.pred a),
      F d ((A.rank b d).cls p) = (A.rank c d).cls (fun i => (R.s i).res L h d (p i)) :=
  (A.lim b).exists_map (A.lim c) _ (fun i => (R.s i).res_gap L h)

def res {b c : Bin G} (h : c ≤ b) := (A.exists_res h).choose

theorem res_cls {b c : Bin G} (h : c ≤ b)
    (d) {a} (p : ∀ i, ((R.s i).mix L b d).dst.pred a) :
    A.res h d ((A.rank b d).cls p) = (A.rank c d).cls (fun i => (R.s i).res L h d (p i)) :=
  (A.exists_res h).choose_spec d p

section
variable {K : Type} [Fintype K] (b : Bin G) (c : K → Bin G) (h : ∀ k, c k ≤ b)
    (hd : Pairwise fun k l => Disjoint (c k).set (c l).set)
    (hs : ∑ k, (c k).area = b.area) (d : ℝ≥0) {a : Mat}

include hd in
theorem res_gap_sum (p q : (A.layer b d).dst.pred a) :
    ∑ k, (A.layer (c k) d).dst.len.gap (A.res (h k) d p) (A.res (h k) d q) ≤
      (A.layer b d).dst.len.gap p q := by
  obtain ⟨p, rfl⟩ := (A.rank b d).surj p
  obtain ⟨q, rfl⟩ := (A.rank b d).surj q
  simp only [A.res_cls]
  refine le_of_tendsto_of_tendsto ?_ ((A.rank b d).tendsto_gap p q)
    (.of_forall fun i => (R.s i).res_gap_sum L b c h hd d (p i) (q i))
  exact tendsto_finsetSum _ (fun k _ => (A.rank (c k) d).tendsto_gap _ _)

include hs in
theorem top_sum (a) :
    ∑ k, (A.layer (c k) d).dst.len (X := a) ⊤ =
      (A.layer b d).dst.len (X := a) ⊤ := by
  have e (z : Bin G) := (A.layer z d).len (X := a) ⊤
  simp only [SpMap.sp_top, A.scale] at e
  simp only [e, ← Finset.sum_mul, hs]

include hd hs in
theorem len_sum (p : (A.layer b d).dst.pred a) :
    ∑ k, (A.layer (c k) d).dst.len (A.res (h k) d p) = (A.layer b d).dst.len p := by
  apply le_antisymm
  · simpa [RawPP.Length.gap] using A.res_gap_sum b c h hd d p ⊥
  · simpa only [RawPP.Length.gap, RawPP.Hom.app_top, top_inf_eq, sub_le_sub_iff_left,
        Finset.sum_sub_distrib, A.top_sum b c hs d a]
      using A.res_gap_sum b c h hd d ⊤ p

end

@[instance_reducible]
def pane : Pane G S where
  atBin := A.layer
  scale := A.scale
  complete b := (A.lim b).complete
  res := A.res
  res_sp {b c} h d _ p := by
    rw [(A.lim b).sp, (A.lim c).sp, A.res_cls]
    exact congrArg _ (funext fun i => (R.s i).res_sp L h d p)
  res_refl b d _ p := by
    obtain ⟨p, rfl⟩ := (A.rank b d).surj p
    rw [A.res_cls]
    exact congrArg _ (funext fun i => (R.s i).res_refl L b d (p i))
  res_trans {b c r} h k d _ p := by
    obtain ⟨p, rfl⟩ := (A.rank b d).surj p
    rw [A.res_cls, A.res_cls, A.res_cls]
    exact congrArg _ (funext fun i => (R.s i).res_trans L h k d (p i))
  len_sum := A.len_sum

private theorem compat_of (g : Sym) (f : ∀ i, (R.s i).sym)
    (hf : ∀ᶠ i in R.U.f, (f i : Sym) = g) :
    A.pane.Compat A.pane (S.rename g) := by
  choose F hF using fun b => (A.lim b).exists_map (A.lim b)
    (fun i => (R.s i).shift L (f i) b)
    (fun i d _ p q => ((R.s i).shift_gap L (f i) b d p q).le)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro b d a p
    change F b d ((A.layer b d).sp p) = (A.layer b d).sp (g • p)
    rw [(A.lim b).sp, (A.lim b).sp, hF]
    exact (A.rank b d).cls_congr (hf.mono fun i hi => by rw [Sample.shift_sp, hi])
  · intro b d a
    suffices ∀ p q : (A.layer b d).dst.pred a,
        (A.layer b d).dst.len.gap (F b d p) (F b d q) = (A.layer b d).dst.len.gap p q by
      intro p
      simpa [RawPP.Length.gap] using! this p ⊥
    intro p q
    obtain ⟨p, rfl⟩ := (A.rank b d).surj p
    obtain ⟨q, rfl⟩ := (A.rank b d).surj q
    rw [hF, hF]
    exact tendsto_nhds_unique_of_eventuallyEq ((A.rank b d).tendsto_gap _ _)
      ((A.rank b d).tendsto_gap p q)
      (.of_forall fun i => (R.s i).shift_gap L (f i) b d _ _)
  · intro b c h d a p
    change F c d (A.res h d p) = A.res h d (F b d p)
    obtain ⟨p, rfl⟩ := (A.rank b d).surj p
    rw [A.res_cls, hF, hF, A.res_cls]
    exact congrArg _ (funext fun i => (R.s i).shift_res L (f i) h d _)

theorem compat (g : Sym) (hg : {w : Wire | g • w ≠ w}.Finite) :
    A.pane.Compat A.pane (S.rename g) := by
  classical
  exact A.compat_of g (fun i => if h : g ∈ (R.s i).sym then ⟨g, h⟩ else 1)
    ((R.sym g hg).mono fun i hi => by simp [hi])

end Sheet
end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
