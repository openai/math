import OAI.Geometry.Skein.WeightedTangle.Basic

/-!
Local bounds on pieces of a plot give uniform bounds over compact parameter sets and a coordinate
criterion for plots.
-/

/-! Compact assembly of piecewise germs. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily OAI.Topology.AffinePlot

variable {P : Topology.Prism}

lemma exists_uniform_piece_bound {X : Type*} {l : Filter X} {g : X → Piece P.s → Prop}
    (h : ∀ᶠ p in cover P.s, ∀ᶠ x in l, ∀ q, q.v ⊆ p.v → g x q) :
    ∃ s ∈ l, ∀ᶠ p in cover P.s, ∀ x ∈ s, g x p := by
  suffices ∀ u, Covered (fun p : Piece P.s => ∀ᶠ x in l, ∀ q, q.v ⊆ p.v → g x q) u →
      ∃ s ∈ l, Covered (fun p => ∀ x ∈ s, g x p) u by
    obtain ⟨s, a, b⟩ := this _ (cover_iff.mp h P.cell.piece)
    exact ⟨s, a, b.to_cover⟩
  intro u e
  induction e with
  | one p k =>
    exact ⟨_, k p Subset.rfl, .one p fun q i _ hx => hx q i⟩
  | union _ _ a b =>
    obtain ⟨s, c, d⟩ := a
    obtain ⟨t, e, f⟩ := b
    exact ⟨s ∩ t, inter_mem c e, .union
      (d.mono fun _ h _ x => h _ x.1) (f.mono fun _ h _ x => h _ x.2)⟩
  | empty => exact ⟨univ, univ_mem, .empty⟩

lemma uniform_on_compact {X : Type*} [TopologicalSpace X] {K : Set X} (cp : IsCompact K)
    {g : X → Piece P.s → Prop}
    (h : ∀ y ∈ K, ∀ᶠ p in cover P.s, ∀ᶠ x in 𝓝 y,
      ∀ q, q.v ⊆ p.v → g x q) :
    ∀ᶠ p in cover P.s, ∀ y ∈ K, g y p := by
  choose s n h using fun y hy => exists_uniform_piece_bound (h y hy)
  obtain ⟨a, c⟩ := cp.elim_nhds_subcover' s n
  have : ∀ᶠ p in cover P.s, ∀ y ∈ a, ∀ x ∈ s y y.prop, g x p :=
    (eventually_all_finset a).mpr fun _ _ => h _ _
  filter_upwards [this] with p hp y hy
  obtain ⟨x, hx, t⟩ := mem_iUnion₂.mp (c hy)
  exact hp x hx y t

namespace PlotAt

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n} {f : P → A.X → B.X}

def patch (f : P → A.X → B.X) (z : P × A.X) (s : Piece P.s) :=
  z.1.val ∈ s.v →
    ∃ g : P.E × A.X → B.X,
      SmoothAt ((vec P.E).prod A) B g (z.1.val, z.2) ∧
      ∀ᶠ y in 𝓝 z, y.1.val ∈ s.v → g (y.1.val, y.2) = f y.1 y.2

variable {z : P × A.X} {s : Piece P.s}

lemma patch.near (h : patch f z s) :
    ∀ᶠ y in 𝓝 z, ∀ t : Piece P.s, t.v ⊆ s.v → patch f y t := by
  by_cases e : z.1.val ∈ s.v
  · obtain ⟨g, a, b⟩ := h e
    filter_upwards [pv.eventually a.near, eventually_eventually_nhds.mpr b]
      with y c d t i _
    exact ⟨g, c, d.mono fun _ k j => k (i j)⟩
  · filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.eventually
      (s.cell.compact.isClosed.isOpen_compl.eventually_mem e)]
      with y k t i j
    exact (k (i j)).elim

lemma around {p x} (h : PlotAt A B f p x) :
    ∀ᶠ y in 𝓝 (p, x), PlotAt A B f y.1 y.2 := by
  apply cover_uniform P.cell
  filter_upwards [h] with _ k
  exact patch.near k

lemma assembled {K : Set (P × A.X)} (cp : IsCompact K)
    (h : ∀ z ∈ K, PlotAt A B f z.1 z.2) :
    ∀ᶠ s in cover P.s, ∀ z ∈ K, patch f z s := by
  apply uniform_on_compact cp
  intro z hz
  filter_upwards [h z hz] with _ k
  exact patch.near k

lemma patch.smoothGermOn (h : patch f z s) (hz : z.1.val ∈ s.v)
    (ρ : P.E → s.v) (r : PhasedTangle.Retracts ρ) :
    SmoothGermWithin ((vec P.E).prod A) B (fun y => f (s.i (ρ y.1)) y.2)
      (Prod.fst ⁻¹' s.v) (z.1.val, z.2) := by
  obtain ⟨g, a, b⟩ := h hz
  have E (x : P.E) (hx : x ∈ s.v) : (s.i (ρ x)).val = x :=
    congrArg Subtype.val (r ⟨x, hx⟩)
  have t : Tendsto (fun y => s.i (ρ y.1)) (𝓝[Prod.fst ⁻¹' s.v] (z.1.val, z.2)) (𝓝 z.1) := by
    apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    apply continuousWithinAt_fst.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with _ k
    exact (E _ k).symm
  refine ⟨g, a, ?_⟩
  filter_upwards [(t.prodMk_nhds continuousWithinAt_snd).eventually b, self_mem_nhdsWithin]
    with y k m
  specialize k (ρ _).prop
  erw [E y.1 m] at k
  exact k

variable {l : ℕ} {C : OpenManifold l} {p : P} {x : A.X}

lemma pair (h : PlotAt A B f p x) {g : P → A.X → C.X}
    (j : PlotAt A C g p x) :
    PlotAt A (B.prod C) (fun q y => (f q y, g q y)) p x := by
  filter_upwards [h, j] with s hs js e
  obtain ⟨a, b, c⟩ := hs e
  obtain ⟨d, u, v⟩ := js e
  exact ⟨_, b.pair u,
    (c.and v).mono fun _ t k => Prod.ext (t.1 k) (t.2 k)⟩

lemma then_smoothGerm (h : PlotAt A B f p x) {g : B.X → C.X}
    (j : SmoothAt B C g (f p x)) :
    PlotAt A C (fun q y => g (f q y)) p x :=
  (PlotAt.const j).comp h

lemma fst {g} (h : PlotAt A (B.prod C) g p x) :
    PlotAt A B (fun q y => (g q y).1) p x :=
  h.then_smoothGerm smoothAt_fst

lemma snd {g} (h : PlotAt A (B.prod C) g p x) :
    PlotAt A C (fun q y => (g q y).2) p x :=
  h.then_smoothGerm smoothAt_snd

lemma fixed (b : B.X) : PlotAt A B (fun _ _ => b) p x :=
  .const (smoothAt_const _)

lemma identityMap : PlotAt A A (fun _ y => y) p x :=
  .const smoothAt_id

lemma through (h : PlotAt A B f p x)
    {g : C.X → B.X} {k : P → A.X → C.X}
    (u : LocalDiffeoAt C B g (k p x)) (i : Injective g)
    (e : uncurry f =ᶠ[𝓝 (p, x)] fun y => g (k y.1 y.2)) :
    PlotAt A C k p x := by
  have j := h.congr (f' := fun q z => g (k q z)) e
  exact (j.then_smoothGerm u.localDiffeoAt_inv.smoothAt).congr
    ((j.tendsto.eventually u.right).mono fun _ t => i t)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {e : Module.finrank ℝ E = n} {r : Module.finrank ℝ F = l} {u : P → A.X → E}
open scoped ContDiff

lemma prodVec (h : PlotAt A (.self E e) u p x) {v : P → A.X → F}
    (k : PlotAt A (.self F r) v p x) :
    PlotAt A (vec (E × F)) (fun q y => (u q y, v q y)) p x :=
  (h.pair k).then_smoothGerm (smoothAt_fst.prodVec smoothAt_snd)

lemma apply_smooth (h : PlotAt A (.self E e) u p x)
    (g : E → F) (hg : ContDiff ℝ ∞ g) (r : Module.finrank ℝ F = l) :
    PlotAt A (.self F r) (fun q y => g (u q y)) p x :=
  h.then_smoothGerm (smoothAt_id.post g hg r)

lemma add (h : PlotAt A (.self E e) u p x) {v : P → A.X → E}
    (k : PlotAt A (.self E e) v p x) :
    PlotAt A (.self E e) (fun q y => u q y + v q y) p x :=
  (h.prodVec k).apply_smooth _ (contDiff_fst.add contDiff_snd) e

lemma sub (h : PlotAt A (.self E e) u p x) {v : P → A.X → E}
    (k : PlotAt A (.self E e) v p x) :
    PlotAt A (.self E e) (fun q y => u q y - v q y) p x :=
  (h.prodVec k).apply_smooth _ (contDiff_fst.sub contDiff_snd) e

lemma smul {a : P → A.X → ℝ} (j : PlotAt A R a p x)
    (h : PlotAt A (.self E e) u p x) :
    PlotAt A (.self E e) (fun q y => (a q y : ℝ) • u q y) p x :=
  (j.prodVec h).apply_smooth _ (contDiff_fst.smul contDiff_snd) e

lemma mul {a b : P → A.X → ℝ} (j : PlotAt A R a p x) (k : PlotAt A R b p x) :
    PlotAt A R (fun q y => (a q y : ℝ) * b q y) p x :=
  j.smul k

end PlotAt

variable {m n : ℕ}

def PlotValAt (A : OpenManifold m) (a : P → A.X) (p : P) :=
  PlotAt R A (fun q _ => a q) p (0 : ℝ)

def PlotVal (A : OpenManifold m) (a : P → A.X) :=
  ∀ p, PlotValAt A a p

abbrev PlotScalar (f : P → ℝ) := PlotVal R f

variable {A : OpenManifold m} {B : OpenManifold n} {a : P → A.X} {p : P}

lemma PlotVal.const (x : A.X) : PlotVal A (fun _ : P => x) :=
  fun _ => PlotAt.fixed _

lemma PlotValAt.use (h : PlotValAt A a p) {x : B.X} :
    PlotAt B A (fun q _ => a q) p x :=
  PlotAt.comp (A := B) (B := R) (C := A) (g := fun q _ => a q)
    (f := fun _ _ => (0 : ℝ)) h (PlotAt.fixed (A := B) (B := R) (0 : ℝ))

lemma PlotVal.use (h : PlotVal A a) {x : B.X} :
    PlotAt B A (fun q _ => a q) p x :=
  (h p).use

lemma PlotValAt.continuous (h : PlotValAt A a p) : ContinuousAt a p :=
  (PlotAt.tendsto h).comp (continuousAt_id.tendsto.prodMk_nhds continuousAt_const)

lemma PlotVal.continuous (h : PlotVal A a) : Continuous a :=
  continuous_iff_continuousAt.mpr fun x => (h x).continuous

lemma PlotAt.meets {f} (h : PlotAt A B f p (a p)) (k : PlotValAt A a p) :
    PlotValAt B (fun q => f q (a q)) p :=
  h.comp k

lemma PlotAt.at_fixed {f x} (h : PlotAt A B f p x) :
    PlotValAt B (fun q => f q x) p :=
  h.meets (PlotVal.const _ p)

open _root_.CategoryTheory

lemma PlotValAt.reindex {Q : Topology.Prism} (j : Q ⟶ P) {q}
    (h : PlotValAt A a (j q)) : PlotValAt A (fun z => a (j z)) q :=
  PlotAt.reindex j h

lemma PlotVal.reindex {Q : Topology.Prism} (j : Q ⟶ P)
    (h : PlotVal A a) : PlotVal A (fun z => a (j z)) :=
  fun _ => (h _).reindex j

lemma plotVal_coord : PlotVal (vec P.E) (fun z : P => z.val) :=
  fun _ => .of_forall fun _ _ => ⟨_, smoothAt_fst, .of_forall fun _ _ => rfl⟩

lemma PlotVal.of_coord (f : P.E → A.X) (h : ∀ p : P, SmoothAt (vec P.E) A f p.val) :
    PlotVal A (fun p : P => f p.val) :=
  fun p => (PlotAt.const (h p)).meets (plotVal_coord p)

end

end OAI.Geometry.Skein.WeightedTangle
