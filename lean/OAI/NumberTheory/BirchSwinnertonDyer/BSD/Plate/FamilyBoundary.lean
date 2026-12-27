module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary

/-!
# Analytic charts near a crossing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

open Common Filter _root_.Topology Topology AlgebraicGeometry
open scoped Common.Analytic

variable {R : Type} [CommRing R] {r : R →+* ℂ}
  {X Y : Sch R} {x : X.pt r}
  {I K : Type} {C : I → Cut X}

namespace Cut

variable [Smooth X.scheme.hom] [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom]

/-- Biholomorphic open box for a family of cuts; centered, arbitrary radius. -/
structure IsBox (C : I → Cut X) (x : X.pt r) [Fintype K]
    (k : active C x → K) (e : OpenPartialHomeomorph (X.pt r) (K → ℂ)) : Prop where
  inj : Function.Injective k
  mem : x ∈ e.source
  center : e x = 0
  map : (X.scene r).Map (Salon (K → ℂ)) e
  target : ∃ ε : ℝ, 0 < ε ∧ e.target = Metric.ball 0 ε
  zero {y} : y ∈ e.source → ∀ i, (C i).Zero y ↔ ∃ hi : (C i).Zero x, e y (k ⟨i,hi⟩) = 0

namespace IsBox
variable [Fintype K] {k : active C x → K} {e : OpenPartialHomeomorph (X.pt r) (K → ℂ)}
  (he : IsBox C x k e) {y : X.pt r}
include he

lemma zero_active (hy : y ∈ e.source) (i : active C x) :
    (C i).Zero y ↔ e y (k i) = 0 := by
  rw [he.zero hy]
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨i.property,h⟩⟩

lemma good_inactive (hy : y ∈ e.source) (i : I) (hi : ¬(C i).Zero x) :
    (C i).Good y :=
  ((C i).field y).mpr fun h => hi ((he.zero hy i).mp h).choose

lemma away_iff (hy : y ∈ e.source) :
    (∀ i, (C i).Good y) ↔ ∀ i, e y (k i) ≠ 0 := by
  simp only [field, he.zero hy, not_exists, Ne]
  exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i,hi⟩⟩

lemma target_pi :
    ∃ ε : ℝ, 0 < ε ∧ e.target = Set.univ.pi (fun _ => Metric.ball 0 ε) := by
  obtain ⟨ε,h,he⟩ := he.target
  exact ⟨ε,h,he.trans (ball_pi 0 h)⟩

lemma exists_good : ∃ y ∈ e.source, ∀ i, (C i).Good y := by
  obtain ⟨ε,h,hε⟩ := he.target_pi
  obtain ⟨z,hz,hne⟩ : ∃ z ∈ Metric.ball (0 : ℂ) ε, z ≠ 0 :=
    (show {z | z ∈ Metric.ball (0 : ℂ) ε ∧ z ≠ 0} ∈ 𝓝[≠] 0 from
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 h)) self_mem_nhdsWithin) |> Filter.nonempty_of_mem
  have hmem : (fun _ => z) ∈ e.target := hε ▸ fun _ _ => hz
  refine ⟨_,e.map_target hmem,(he.away_iff (e.map_target hmem)).mpr fun _ => ?_⟩
  rw [e.right_inv hmem]
  exact hne

end IsBox

lemma Chart.exists_box [Fintype (active C x)]
    (c : Chart C (through C x)) (hx : c.A.contains x)
    {s : Set (X.pt r)} (hs : s ∈ 𝓝 x) :
    ∃ e, IsBox C x (Sum.inl (β := Fin c.n)) e ∧
      e.source ⊆ s ∧ (∀ y ∈ e.source, c.A.contains y) ∧
      ∀ y, e y = c.A.coords c.t y - c.A.coords c.t x := by
  let t : active C x ⊕ Fin c.n → c.A.S := c.t
  let f := c.A.coords t (g := r)
  obtain ⟨g,hg⟩ := c.A.localIso_coords hx t (c.A.bijective_dcoords hx t c.etale)
  obtain ⟨e,hx',he,hf,-,hs',-⟩ :=
    (hg.trans (.translate (-f x) _)).exists_map_sub
      (inter_mem hs (c.A.eventually_contains hx)) univ_mem
  have eqn (y) : e y = f y - f x := by rw [← hf, sub_eq_add_neg]
  have hz : e x = 0 := (eqn x).trans (sub_self _)
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds
    (show 0 ∈ e.target from hz ▸ e.map_source hx'))
  let e' := (e.symm.restr (Metric.ball 0 ε)).symm
  have contains (y) (hy : y ∈ e'.source) : c.A.contains y := (hs' hy.1).2
  refine ⟨e', ⟨Sum.inl_injective, ?_, hz, (he.symm.restr _).symm, ⟨ε,hε,?_⟩, ?_⟩,
    fun _ hy => (hs' hy.1).1, contains, eqn⟩
  · exact ⟨hx', interior_maximal (by exact Set.Subset.rfl) Metric.isOpen_ball
      (show e x ∈ Metric.ball 0 ε by rw [hz]; exact Metric.mem_ball_self hε)⟩
  · exact (e.symm.restr_source' _ Metric.isOpen_ball).trans
      (Set.inter_eq_self_of_subset_right h)
  intro y hy i
  have hi (z : X.pt r) (hz : c.A.contains z) (hx' : (C i).Zero x) :
      (C i).Zero z ↔ f z (.inl ⟨i,hx'⟩) = 0 :=
    (C i).zero_coord (c.frame i) hz
  have hh (hi' : (C i).Zero x) : (C i).Zero y ↔ e' y (.inl ⟨i,hi'⟩) = 0 := by
    rw [show e' y = _ from eqn y, Pi.sub_apply, (hi x hx hi').mp hi', sub_zero]
    exact hi y (contains y hy) hi'
  exact ⟨fun h => ⟨_,(hh (c.mem (contains y hy) i h)).mp h⟩, fun ⟨hi,h⟩ => (hh hi).mpr h⟩

end Cut

open Cut

namespace CrossAt

variable [Smooth X.scheme.hom] [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom]
  [Finite I] (h : CrossAt C x)
include h

lemma exists_box_sum [Fintype (active C x)]
    {s : Set (X.pt r)} (hs : s ∈ 𝓝 x) :
    ∃ (n : ℕ), ∃ e, IsBox C x (Sum.inl (β := Fin n)) e ∧ e.source ⊆ s := by
  obtain ⟨c,hx⟩ := h.exists_etale_chart
  obtain ⟨e,he,hle,-⟩ := c.exists_box hx hs
  exact ⟨_,e,he,hle⟩

lemma exists_box {s : Set (X.pt r)} (hs : s ∈ 𝓝 x) :
    ∃ (K : Type) (_ : Fintype K) (k : active C x → K), ∃ e, IsBox C x k e ∧ e.source ⊆ s := by
  let := Fintype.ofFinite (active C x)
  obtain ⟨n,e,he⟩ := h.exists_box_sum hs
  exact ⟨_,inferInstance,_,e,he⟩

lemma closure_good : x ∈ closure {y : X.pt r | ∀ i, (C i).Good y} := by
  rw [mem_closure_iff]
  intro s hs hx
  obtain ⟨K,_,k,e,he,hle⟩ := h.exists_box (hs.mem_nhds hx)
  obtain ⟨y,hy,hg⟩ := he.exists_good
  exact ⟨y,hle hy,hg⟩

end CrossAt

namespace Boundary

variable {X Y : QP R} (D : Boundary X)

lemma exists_box (x : X.pt r) {s : Set (X.pt r)} (hs : s ∈ 𝓝 x) :
    ∃ (K : Type) (_ : Fintype K) (k : active D.cut x → K), ∃ e,
      IsBox D.cut x k e ∧ e.source ⊆ s :=
  (D.cross.atPt x).exists_box hs

lemma dense_good (r : R →+* ℂ) : Dense {x : X.pt r | D.Good x} :=
  fun x => (D.cross.atPt x).closure_good

namespace Complement

variable {D} {j : Y ⟶ X} (h : D.Complement j)
include h

lemma mem_range (x : X.pt r) : x ∈ Set.range (j.pt r) ↔ D.Good x :=
  h.range x

lemma denseRange (r : R →+* ℂ) : DenseRange (j.pt r) :=
  (D.dense_good r).mono fun x => (h.mem_range x).mpr

lemma box {x : X.pt r} [Fintype K] {k : active D.cut x → K}
    {e : OpenPartialHomeomorph (X.pt r) (K → ℂ)}
    (he : IsBox D.cut x k e) {y} (hy : y ∈ e.source) :
    y ∈ Set.range (j.pt r) ↔ ∀ i, e y (k i) ≠ 0 :=
  (h.mem_range y).trans (he.away_iff hy)

end Complement

lemma mem_range_stratum (s : Set D.I) (x : X.pt r) :
    x ∈ Set.range ((D.stratumι s).pt r) ↔ ∀ i ∈ s, (D.cut i).Zero x := by
  constructor
  · rintro ⟨y,rfl⟩ i hi; exact y.property ⟨i,hi⟩
  · intro h; exact ⟨⟨x,fun (i : s) => h i i.property⟩,rfl⟩

end Boundary

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
