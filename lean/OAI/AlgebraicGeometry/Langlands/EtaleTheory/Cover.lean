module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Carousel.Boarding
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KStep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Locus

/-!
# Geometric realization interface
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory Site NumberTheory.Langlands.AG

variable {X : Spc} {p : etale.Pt X} {I : Type 1}

/-- A finite étale cover realizing a carousel on a path base.
It represents valid choices of labels (`Tickets.Display`). -/
structure Carousel.Cover [Finite I] (C : Carousel p I) (h : etale.PathBase X)
    extends (C.tickets h).Display where
  finite : FiniteMap f
  etale' : Etale f

/-- Realization on schemes. -/
class CarouselTheory : Prop where
  cover {X : Spc} [IsScheme X] (h : etale.PathBase X) {p : etale.Pt X}
    {I : Type 1} [Finite I] (C : Carousel p I) : Nonempty (C.Cover h)

namespace Carousel.Cover

variable [Finite I] {C : Carousel p I} {h : etale.PathBase X} (D : C.Cover h)

lemma mark_ex (q : etale.Pt X) (i : I) :
    ∃ y : etale.space q.probe ⟶ D.Y, y ≫ D.f = q.x ∧ D.taut ⟨_,y⟩ = i := by
  obtain ⟨q,f⟩ := q
  obtain ⟨⟨r,y⟩,e,t⟩ := D.probe ⟨q,f⟩ i
  obtain ⟨rfl,g⟩ := Pt.mk.inj e
  exact ⟨y,eq_of_heq g,t⟩

/-- Lift a probe given a label. -/
def mark (q : etale.Pt X) (i : I) : etale.space q.probe ⟶ D.Y :=
  (D.mark_ex q i).choose

@[simp] lemma mark_f (q i) : D.mark q i ≫ D.f = q.x :=
  (D.mark_ex q i).choose_spec.1

@[simp] lemma taut_mark (q i) : D.taut ⟨_,D.mark q i⟩ = i :=
  (D.mark_ex q i).choose_spec.2

lemma eq_mark {q : etale.Pt X} {y : etale.space q.probe ⟶ D.Y} {i : I}
    (e : y ≫ D.f = q.x) (t : D.taut ⟨_,y⟩ = i) : y = D.mark q i :=
  eq_of_heq (Pt.mk.inj (D.probe_ext (p := ⟨_,y⟩) (q := ⟨_,D.mark q i⟩)
    (congrArg (Pt.mk _) (e.trans (D.mark_f q i).symm))
    (t.trans (D.taut_mark q i).symm))).2

lemma step_mark {q r : etale.Pt X} (a : Pt.Step q r) (i : I) :
    a.σ ≫ D.mark q i = D.mark r (C.ride h a.journey i) := by
  refine D.eq_mark (by rw [Category.assoc,mark_f,a.w]) ?_
  induction a using Pt.Step.induction with
  | h t =>
    have m := (C.tickets h).pull D.mem (D.mark q i)
    rw [mark_f] at m
    have e := C.ride_section h m (Pt.Step.into (Pt.origin _) t).journey
    rw [← Pt.Step.map_journey] at e
    exact e.symm.trans (congrArg _ (D.taut_mark q i))

variable {J : Type 1} [Finite J] {C' : Carousel p J}

lemma exists_map (D' : C'.Cover h) (f : I → J)
    (comm : ∀ a i, f (C.act a i) = C'.act a (f i)) :
    ∃ g : D.Y ⟶ D'.Y, g ≫ D'.f = D.f ∧
      (∀ q : etale.Pt D.Y, D'.taut (q.map g) = f (D.taut q)) ∧
      ∀ q i, D.mark q i ≫ g = D'.mark q (f i) := by
  obtain ⟨g,hg,t⟩ := D'.lift (C.mem_map h f comm D.mem)
  exact ⟨g,hg,t,fun q i => D'.eq_mark (by rw [Category.assoc,hg,mark_f])
    ((t ⟨_,D.mark q i⟩).trans (congrArg _ (D.taut_mark q i)))⟩

section

open Filter Topology

variable (M : Type 1) [AddCommGroup M] [Finite M]

lemma global_iff (s : etale.Pt X → I → M) :
    (C.packet h M).Global s ↔
      ∀ y : etale.Pt D.Y, ∀ᶠ z in 𝓝 y,
        s (z.map D.f) (D.taut z) = s (y.map D.f) (D.taut y) := by
  rw [Sh.Global, C.packet_mem_iff]
  refine ⟨fun k => k D.f _ D.mem, ?_⟩
  intro m U u t ht y
  obtain ⟨g,e,k⟩ := D.lift (show (C.tickets h).Mem u t from ht)
  subst u
  filter_upwards [(Pt.continuous g).continuousAt.eventually (m (y.map g))] with z l
  rw [← k, ← k]; exact l

lemma realize {b : etale.Pt D.Y → M} (loc : ∀ y, ∀ᶠ z in 𝓝 y, b z = b y) :
    ∃ s : etale.Pt X → I → M, (C.packet h M).Global s ∧
      ∀ y, s (y.map D.f) (D.taut y) = b y := by
  let s q i := b ⟨_,D.mark q i⟩
  have k (y) : s (y.map D.f) (D.taut y) = b y :=
    congrArg b (congrArg (Pt.mk _) (D.eq_mark rfl rfl).symm)
  exact ⟨s,(D.global_iff M s).mpr (fun y => (loc y).mono fun z e =>
    (k z).trans (e.trans (k y).symm)),k⟩

lemma constant (ht : C.Transitive)
    {b : etale.Pt D.Y → M} (loc : ∀ y, ∀ᶠ z in 𝓝 y, b z = b y)
    (y z) : b y = b z := by
  obtain ⟨s,hs,k⟩ := D.realize M loc
  obtain ⟨a,e⟩ := ht.2 (D.taut y) (D.taut z)
  let u := ((h.route p (y.map D.f)).symm.trans a).trans (h.route p (z.map D.f))
  have ride : C.ride h u = C.act a := by
    unfold Carousel.ride
    congr 1; ext; simp [u]
  rw [← k, ← k]
  have eq := (C.packet_transport h M u (s (y.map D.f)) (D.taut z))
  rw [u.section_eq (C.lisse h M) hs, ride, ← e, Equiv.symm_apply_apply] at eq
  rw [eq.symm,e]

end

open Filter Topology in
lemma probe_connected (ht : C.Transitive) : ConnectedSpace (etale.Pt D.Y) where
  toNonempty := ⟨⟨_,D.mark p ht.1.some⟩⟩
  toPreconnectedSpace := by
    classical
    refine preconnectedSpace_iff_clopen.mpr fun t v => ?_
    rcases Set.eq_empty_or_nonempty t with e|⟨x,hx⟩
    · exact .inl e
    right
    let b (y) : Signal := if y ∈ t then 1 else 0
    have l y : ∀ᶠ z in 𝓝 y, b z = b y := by
      by_cases hy : y ∈ t
      · filter_upwards [v.isOpen.mem_nhds hy] with z hz using by simp [b,hy,hz]
      · filter_upwards [v.compl.isOpen.mem_nhds hy] with z hz
        change z ∉ t at hz
        simp [b,hy,hz]
    refine Set.eq_univ_of_forall (fun y => ?_)
    by_contra hn
    simpa [b,hx,hn] using D.constant Signal ht l x y

theorem connected [Concrete] (ht : C.Transitive) : ConnectedSpace D.Y.Pt :=
  letI := D.probe_connected ht
  (etale.loc_surjective D.Y).connectedSpace (etale.loc_isInducing D.Y).continuous

end Carousel.Cover
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
