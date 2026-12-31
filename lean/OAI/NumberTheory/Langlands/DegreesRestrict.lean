module

public import OAI.NumberTheory.Langlands.Concave.MoreauMap
public import OAI.NumberTheory.Langlands.Surplus
public import OAI.NumberTheory.Langlands.UltraRealization.Recovery
public import OAI.NumberTheory.Langlands.ConvexSet
import OAI.NumberTheory.Langlands.CAT0Projection

/-!
# Restriction preserving proximal comparisons

The core restriction of Paper 9. Under sharp reserve, *pure* prox
preserves the core too, by the gain inequality. More generally, if
an isometric subspace is prox-invariant for each axis, it is prox-invariant
for the mix, via projection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

open Set

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {e : X → Y} {t : ℝ}

namespace Concave

/-- Pullback along an isometry. -/
def comap [CAT0 X] [CAT0 Y] (g : Concave Y) (he : Isometry e)
    (h : (e ⁻¹' g.dom).Nonempty) : Concave X where
  dom := e ⁻¹' g.dom
  val x := g (e x)
  nonempty := h
  concave := by
    refine ⟨g.concave.1.preimage (fun _ _ _ _ _ => he.interp ..), ?_⟩
    intro x hx y hy t ht ht'
    dsimp only
    rw [he.interp]
    exact g.concave.2 hx hy ht ht'
  isClosed a := (g.isClosed a).preimage he.continuous

/-- Exact restriction to an isometric subspace. -/
structure ExactOn (f : Concave X) (g : Concave Y) (e : X → Y) : Prop where
  iso : Isometry e
  M {t : ℝ} (ht : 0 < t) (x : X) : f.M t x = g.M t (e x)

variable {f : Concave X} {g : Concave Y}
variable [CAT0 X] [CAT0 Y] [CompleteSpace X] [CompleteSpace Y]

lemma ExactOn.level (h : f.ExactOn g e) (x) (a : ℝ) :
    x ∈ f.dom ∧ a ≤ f x ↔ e x ∈ g.dom ∧ a ≤ g (e x) := by
  rw [recover_iff, recover_iff]
  exact forall₂_congr fun t ht => by rw [h.M ht]

lemma ExactOn.mem (h : f.ExactOn g e) {x} : x ∈ f.dom ↔ e x ∈ g.dom :=
  ⟨fun hx => ((h.level _ _).mp ⟨hx, le_rfl⟩).1, fun hx => ((h.level _ _).mpr ⟨hx, le_rfl⟩).1⟩

lemma ExactOn.eq (h : f.ExactOn g e) {x} (hx : x ∈ f.dom) : f x = g (e x) :=
  le_antisymm ((h.level _ _).mp ⟨hx, le_rfl⟩).2 ((h.level _ _).mpr ⟨h.mem.mp hx, le_rfl⟩).2

lemma ExactOn.carries (h : f.ExactOn g e) : Carries f g e where
  dist_le _ _ := (h.iso.dist_eq ..).le
  mem _ := h.mem.mp
  le _ hx := (h.eq hx).le

lemma ExactOn.prox (h : f.ExactOn g e) (ht : 0 < t) (x : X) :
    e (f.prox t x) = g.prox t (e x) :=
  (h.carries.prox_of_ge ht (h.M ht x).ge).symm

lemma ExactOn.slopeLe (h : f.ExactOn g e) {x s} :
    f.SlopeLe x s ↔ g.SlopeLe (e x) s := by
  rw [slopeLe_iff, slopeLe_iff]
  exact forall₂_congr fun t ht => by rw [← h.prox ht, h.iso.dist_eq]

lemma ExactOn.proj (h : f.ExactOn g e) : Carries g g (geoProj (range e)) := by
  let : Nonempty X := ⟨f.nonempty.choose⟩
  refine (carries_geoProj_iff h.iso.geoConvex_range
    h.iso.isClosedEmbedding.isClosed_range.isComplete
    (range_nonempty _)).mpr ?_
  rintro t ht _ ⟨x, rfl⟩
  exact ⟨_, h.prox ht x⟩

omit [CompleteSpace X] in
lemma exactOn_of_mem (he : Isometry e) (hm : ∀ x, x ∈ f.dom ↔ e x ∈ g.dom)
    (hv : ∀ x ∈ f.dom, f x = g (e x))
    (hp : ∀ t, 0 < t → ∀ x, g.prox t (e x) ∈ range e) :
    f.ExactOn g e := by
  refine ⟨he, ?_⟩
  intro t ht x
  have hc : Carries f g e :=
    ⟨fun _ _ => (he.dist_eq ..).le, fun x => (hm x).mp, fun x hx => (hv x hx).le⟩
  refine (hc.M_le ht x).antisymm ?_
  obtain ⟨y, hy⟩ := hp t ht x
  have hm' : y ∈ f.dom := (hm y).mpr (hy.symm ▸ g.prox_mem ht (e x))
  rw [g.M_eq ht, ← hy, ← hv y hm', he.dist_eq]
  exact f.le_M ht _ hm'

end Concave

namespace DegreePair

/-- Both axes restricted exactly. -/
structure ExactOn (D : DegreePair X) (E : DegreePair Y) (e : X → Y) : Prop where
  h : D.h.ExactOn E.h e
  v : D.v.ExactOn E.v e

variable {D : DegreePair X} {E : DegreePair Y}
variable [CAT0 X] [CAT0 Y]

def comap (E : DegreePair Y) (he : Isometry e) (h : (e ⁻¹' E.dom).Nonempty) :
    DegreePair X where
  h := E.h.comap he ⟨_, h.choose_spec.1⟩
  v := E.v.comap he ⟨_, h.choose_spec.2⟩
  nonempty := h

variable [CompleteSpace X] [CompleteSpace Y]

lemma ExactOn.mem (h : D.ExactOn E e) {x} : x ∈ D.dom ↔ e x ∈ E.dom :=
  and_congr h.h.mem h.v.mem

lemma ExactOn.mix (h : D.ExactOn E e) (a b : ℝ) :
    (D.mix a b).ExactOn (E.mix a b) e := by
  refine Concave.exactOn_of_mem h.h.iso (fun _ => h.mem) ?_ ?_
  · intro x hx
    rw [mix_apply_pos, mix_apply_pos, h.h.eq hx.1, h.v.eq hx.2]
  let : Nonempty X := ⟨D.nonempty.choose⟩
  have hp : Concave.Carries (E.mix a b) (E.mix a b) (geoProj (range e)) := by
    refine ⟨h.h.proj.dist_le, fun x hx => ⟨h.h.proj.mem hx.1, h.v.proj.mem hx.2⟩, ?_⟩
    intro x hx
    rw [mix_apply_pos, mix_apply_pos]

    exact add_le_add (mul_le_mul_of_nonneg_left (h.h.proj.le hx.1) (pos_pos _).le)
      (mul_le_mul_of_nonneg_left (h.v.proj.le hx.2) (pos_pos _).le)
  intro t ht x
  exact (Concave.carries_geoProj_iff h.h.iso.geoConvex_range
    h.h.iso.isClosedEmbedding.isClosed_range.isComplete
    (range_nonempty _)).mp hp t ht _ (mem_range_self _)

lemma ExactOn.surplus (h : D.ExactOn E e) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : X) :
    D.surplus a b x = E.surplus a b (e x) := by
  unfold DegreePair.surplus
  rw [(h.mix a b).M zero_lt_one, h.h.M ha, h.v.M hb]

lemma ExactOn.hasReserve (h : D.ExactOn E e) {χ : ℝ} (hχ : E.HasReserve χ) :
    D.HasReserve χ :=
  fun _ _ ha hb x => (hχ ha hb (e x)).trans_eq (h.surplus ha hb x).symm

end DegreePair

namespace DegreePair

variable (D : DegreePair X)

/-- Joint-domain core. -/
def core : Set X := closure D.dom

lemma subset_core : D.dom ⊆ D.core := subset_closure

instance : Nonempty D.core := ⟨⟨_, D.subset_core D.nonempty.choose_spec⟩⟩

lemma isClosed_core : IsClosed D.core := isClosed_closure

instance [CompleteSpace X] : CompleteSpace D.core := D.isClosed_core.completeSpace_coe

variable [CAT0 X]

lemma geoConvex_core : GeoConvex D.core := (D.h.concave.1.inter D.v.concave.1).closure

instance : CAT0 D.core where
  comparison x y _ ht ht' := ⟨⟨interp (x : X) y _, D.geoConvex_core x.2 y.2 ht ht'⟩,
    fun z => comparison_interp (x : X) y ht ht' z⟩

/-- Restricted to core. -/
def onCore : DegreePair D.core :=
  D.comap isometry_subtype_coe ⟨⟨_, D.subset_core D.nonempty.choose_spec⟩, D.nonempty.choose_spec⟩

lemma dense_onCore : Dense D.onCore.dom := by
  intro x
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.mp x.2 ε hε
  exact ⟨⟨y, D.subset_core hy⟩, hy, h⟩

variable [CompleteSpace X]

lemma exactOn_core_mix (a b : ℝ) :
    (D.onCore.mix a b).ExactOn (D.mix a b) Subtype.val :=
  Concave.exactOn_of_mem isometry_subtype_coe (fun _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ ht x => ⟨⟨_, D.subset_core ((D.mix a b).prox_mem ht x)⟩, rfl⟩)

lemma surplus_core {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : D.core) :
    D.surplus a b x ≤ D.onCore.surplus a b x := by
  have hh : Concave.Carries D.onCore.h D.h Subtype.val :=
    ⟨fun _ _ => le_rfl, fun _ h => h, fun _ _ => le_rfl⟩
  have hv : Concave.Carries D.onCore.v D.v Subtype.val :=
    ⟨fun _ _ => le_rfl, fun _ h => h, fun _ _ => le_rfl⟩
  unfold surplus
  rw [(D.exactOn_core_mix a b).M zero_lt_one]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left (hh.M_le ha x) ha.le) _)
    (mul_le_mul_of_nonneg_left (hv.M_le hb x) hb.le)

variable {D}

lemma HasError.onCore {A} (h : D.HasError A) : D.onCore.HasError A :=
  fun _ _ ha hb x => (h ha hb x).trans (D.surplus_core ha hb x)

lemma HasReserve.exactOn_core {χ} (h : D.HasReserve χ) :
    D.onCore.ExactOn D Subtype.val := by
  constructor
  · refine Concave.exactOn_of_mem isometry_subtype_coe (fun _ => Iff.rfl)
      (fun _ _ => rfl) (fun t ht x => ?_)
    have hm : MapsTo (D.h.prox t) D.dom D.dom :=
      fun _ hx => ⟨D.h.prox_mem ht _, (h.v_gain ht hx.2).1⟩
    exact ⟨⟨_, hm.closure (D.h.lipschitz_prox ht).continuous x.2⟩, rfl⟩

  · refine Concave.exactOn_of_mem isometry_subtype_coe (fun _ => Iff.rfl)
      (fun _ _ => rfl) (fun t ht x => ?_)
    have hm : MapsTo (D.v.prox t) D.dom D.dom :=
      fun _ hx => ⟨(h.h_gain ht hx.1).1, D.v.prox_mem ht _⟩
    exact ⟨⟨_, hm.closure (D.v.lipschitz_prox ht).continuous x.2⟩, rfl⟩

end DegreePair

namespace UltraRealization

variable {ι : Type*} {U : UFrame ι} {Z : ι → Type*} [∀ i, PseudoMetricSpace (Z i)]

/-- Restrict along an isometry. -/
def restrict (R : UltraRealization U Y Z) (he : Isometry e) : UltraRealization U X Z where
  scale := R.scale
  pos := R.pos
  rep x := R.rep (e x)
  tendsto_dist x y := he.dist_eq x y ▸ R.tendsto_dist (e x) (e y)

variable [CAT0 X] [CAT0 Y] [CompleteSpace X] [CompleteSpace Y] {R : UltraRealization U Y Z}

lemma Recovers.restrict {f : Concave X} {g : Concave Y} {k : ∀ i, Concave (Z i)} {c}
    (h : R.Recovers g k c) (he : f.ExactOn g e) :
    (R.restrict he.iso).Recovers f k c where
  M x _ ht := by rw [he.M ht]; exact h.M (e x) ht
  prox x t ht := by
    change R.Realizes _ (e (f.prox t x))
    rw [he.prox ht]
    exact h.prox (e x) ht

lemma RecoversPair.restrict {D : DegreePair X} {E : DegreePair Y} {F : ∀ i, DegreePair (Z i)}
    {ch cv} (h : R.RecoversPair E F ch cv) (he : D.ExactOn E e) :
    (R.restrict he.h.iso).RecoversPair D F ch cv where
  h := h.h.restrict he.h
  v := h.v.restrict he.v
  mix ha hb := (h.mix ha hb).restrict (he.mix ..)

end UltraRealization
end OAI.NumberTheory.Langlands
