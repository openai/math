module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary

/-!
# The punctured germ

Differential forms will be represented by fields evaluated on the interior.
`D.punct v x` describes where the germ is read.
Here we also define `D.Clears`: a regular algebraic function that does not
vanish on the interior nearby. Pullback statements also work with a local
criterion on preservation of interiors (`Reaches`).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace Boundary

variable (D : Boundary X) {E : Boundary Y} {F : Boundary Z} (v : View R)

def Inner : Set X.space.All := {x | D.Good x.pt}

lemma mem_inner (x : X.space.All) : x ∈ D.Inner ↔ ∀ i, (D.cut i).Good x.pt := .rfl

lemma isOpen_inner : IsOpen D.Inner := by
  have e : D.Inner = Sch.All.support ⁻¹' D.openSub.opens :=
    Set.ext fun _ => D.openSub.contains_local _
  rw [e]
  exact D.openSub.opens.isOpen.preimage Sch.All.continuous_support

lemma mem_inner_none (x : X.space.All) : x ∈ (none X).Inner := good_none _

lemma inner_none : (none X).Inner = Set.univ := Set.eq_univ_of_forall mem_inner_none

lemma mem_inner_bc (a : R →+* S) (x : (X.bc a).space.All) :
    x ∈ (D.bc a).Inner ↔ X.space.allProj a x ∈ D.Inner := .rfl

lemma mem_inner_pull (u : Y ⟶ X) (h : D.PullOK u) (y : Y.space.All) :
    y ∈ (D.pull u h).Inner ↔ u.hom.allApp y ∈ D.Inner := .rfl

lemma MapsTo.inner {D : Boundary X} {u : X ⟶ Y} (h : D.MapsTo E u) :
    Set.MapsTo u.hom.allApp D.Inner E.Inner :=
  fun _ hx => h.good hx

lemma mapsTo_none (u : X ⟶ Y) : D.MapsTo (none Y) u :=
  MapsTo.iff.mpr fun _ _ => good_none _

lemma mapsTo_sub (s : Set D.I) : D.MapsTo (D.sub s) (𝟙 X) :=
  D.mapsTo_select _ _

namespace Complement
variable {D} {u : Y ⟶ X}

lemma mapsTo (h : D.Complement u) : (none Y).MapsTo D u :=
  MapsTo.iff.mpr fun _ _ => h.good _

lemma inner_eq (h : D.Complement u) : D.Inner = Set.range u.hom.allApp := by
  ext x
  rw [u.hom.mem_range_allApp, h.range]
  exact Iff.rfl

lemma mem_inner (h : D.Complement u) (y : Y.space.All) : u.hom.allApp y ∈ D.Inner :=
  h.good _

lemma mem_range_map (h : D.Complement u) (x : v.site X) :
    x ∈ Set.range (v.map u) ↔ v.atPt x ∈ D.Inner := by rw [v.mem_range_map, h.inner_eq]

lemma map_mem_inner (h : D.Complement u) (y : v.site Y) :
    v.atPt (v.map u y) ∈ D.Inner := by rw [v.atPt_map]; exact h.mem_inner _

end Complement

def punct (x : v.site X) : Filter X.space.All := v.nh x ⊓ 𝓟 D.Inner

lemma eventually_punct {x : v.site X} {P : X.space.All → Prop} :
    (∀ᶠ z in D.punct v x, P z) ↔ ∀ᶠ y in 𝓝 x, v.atPt y ∈ D.Inner → P (v.atPt y) := by
  rw [punct, eventually_inf_principal, v.eventually_nh]

lemma punct_inner (x : v.site X) : ∀ᶠ z in D.punct v x, z ∈ D.Inner :=
  eventually_punct .. |>.mpr (Eventually.of_forall fun _ => id)

lemma punct_persistent {x : v.site X} {P : X.space.All → Prop}
    (h : ∀ᶠ z in D.punct v x, P z) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in D.punct v y, P z := by
  simp only [eventually_punct] at *
  exact h.eventually_nhds

lemma punct_le_nh (x : v.site X) : D.punct v x ≤ v.nh x := inf_le_left

lemma punct_le (x : v.site X) : D.punct v x ≤ 𝓝 (v.atPt x) :=
  (D.punct_le_nh _ x).trans (v.nh_le x)

lemma punct_le_alg (x : v.site X) : D.punct v x ≤ D.punct .alg (v.atPt x) :=
  inf_le_inf_right _ (v.nh_le x)

lemma punct_eq {x : v.site X} (h : v.atPt x ∈ D.Inner) : D.punct v x = v.nh x :=
  inf_eq_left.mpr (le_principal_iff.mpr ((v.nh_le x) (D.isOpen_inner.mem_nhds h)))

lemma punct_none (x : v.site X) : (none X).punct v x = v.nh x :=
  punct_eq _ v (mem_inner_none _)

/-- Local interior-preservation, needed irrespective of view on an algebraic neighborhood. -/
def Reaches (E : Boundary Y) (u : X ⟶ Y) (x : X.space.All) :=
  ∀ᶠ z in D.punct .alg x, u.hom.allApp z ∈ E.Inner

namespace Reaches
variable {D} {u : X ⟶ Y} {x : X.space.All}

lemma eventually (h : D.Reaches E u x) : ∀ᶠ y in 𝓝 x, D.Reaches E u y :=
  D.punct_persistent .alg h

lemma tendsto {v : View R} {y : v.site X} (h : D.Reaches E u (v.atPt y)) :
    Tendsto u.hom.allApp (D.punct v y) (E.punct v (v.map u y)) :=
  tendsto_inf.2 ⟨(v.map_nh u y).mono_left (D.punct_le_nh v y),
    tendsto_principal.2 (D.punct_le_alg v y h)⟩

lemma alg (h : D.Reaches E u x) :
    Tendsto u.hom.allApp (D.punct .alg x) (E.punct .alg (u.hom.allApp x)) :=
  tendsto (v := .alg) h

lemma comp {v : Y ⟶ Z} (h : D.Reaches E u x) (k : E.Reaches F v (u.hom.allApp x)) :
    D.Reaches F (u ≫ v) x :=
  h.alg.eventually k

lemma of_inner (h : u.hom.allApp x ∈ E.Inner) : D.Reaches E u x :=
  D.punct_le .alg x ((u.hom.continuous_allApp.tendsto x)
    (E.isOpen_inner.mem_nhds h))

end Reaches

lemma Reaches.punct_le {D B : Boundary X} {v : View R} {x : v.site X}
    (h : D.Reaches B (𝟙 X) (v.atPt x)) :
    D.punct v x ≤ B.punct v x :=
  le_inf inf_le_left (le_principal_iff.mpr (D.punct_le_alg v x h))

lemma MapsTo.reaches {D : Boundary X} {u : X ⟶ Y} (h : D.MapsTo E u) (x : X.space.All) :
    D.Reaches E u x :=
  (D.punct_inner .alg x).mono fun _ hx => h.inner hx

lemma MapsTo.punct_le {D B : Boundary X} (h : D.MapsTo B (𝟙 X)) (x : v.site X) :
    D.punct v x ≤ B.punct v x :=
  (h.reaches _).punct_le

lemma punct_bc (a : R →+* S) (x : (X.bc a).space.All) :
    Tendsto (X.space.allProj a) ((D.bc a).punct .alg x)
      (D.punct .alg (X.space.allProj a x)) :=
  tendsto_inf.2
    ⟨((X.space.continuous_allProj a).tendsto x).mono_left inf_le_left,
      tendsto_principal.2 ((D.bc a).punct_inner .alg x)⟩

/-- An algebraic function nonzero on nearby interior. -/
structure Clears (f : X.space.All → ℂ) (x : X.space.All) : Prop where
  algAt : Sch.AlgAt f x
  nonzero : ∀ᶠ y in D.punct .alg x, f y ≠ 0

namespace Clears

variable {D} {f g : X.space.All → ℂ} {x : X.space.All}

lemma of_ne (h : Sch.AlgAt f x) (hx : f x ≠ 0) : D.Clears f x :=
  ⟨h, (h.eventually_ne hx).filter_mono (D.punct_le .alg x)⟩

lemma ne (h : D.Clears f x) (hx : x ∈ D.Inner) : f x ≠ 0 :=
  (D.eventually_punct _).mp h.nonzero |>.self_of_nhds hx

lemma nz {v : View R} {y : v.site X} (h : D.Clears f (v.atPt y)) :
    ∀ᶠ z in D.punct v y, f z ≠ 0 :=
  h.nonzero.filter_mono (D.punct_le_alg v y)

lemma eventually (h : D.Clears f x) : ∀ᶠ y in 𝓝 x, D.Clears f y := by
  filter_upwards [h.algAt.eventually, D.punct_persistent .alg h.nonzero] with y hy hy' using
    ⟨hy, hy'⟩

lemma congr (h : D.Clears f x) (e : g =ᶠ[𝓝 x] f) : D.Clears g x :=
  ⟨h.algAt.congr e, by
    filter_upwards [h.nonzero, e.filter_mono (D.punct_le .alg x)] with y hy he
    rwa [he]⟩

lemma one : D.Clears 1 x := .of_ne .one one_ne_zero

lemma mul (h : D.Clears f x) (k : D.Clears g x) : D.Clears (f * g) x :=
  ⟨h.algAt.mul k.algAt, (h.nonzero.and k.nonzero).mono fun _ a => mul_ne_zero a.1 a.2⟩

lemma pow (h : D.Clears f x) (n : ℕ) : D.Clears (f ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma pull {g : Y.space.All → ℂ} {u : X ⟶ Y}
    (h : E.Clears g (u.hom.allApp x)) (hu : D.Reaches E u x) :
    D.Clears (g ∘ u.hom.allApp) x :=
  ⟨h.algAt.comp _, hu.alg.eventually h.nonzero⟩

lemma mono {B : Boundary X} (h : B.Clears f x) (k : D.Reaches B (𝟙 X) x) :
    D.Clears f x := h.pull k

lemma bc (a : R →+* S) {x : (X.bc a).space.All} (h : D.Clears f (X.space.allProj a x)) :
    (D.bc a).Clears (f ∘ X.space.allProj a) x :=
  ⟨h.algAt.proj _, (D.punct_bc a x).eventually h.nonzero⟩

end Clears

/-- Local interior exactly the preimage. -/
def Mirrors (E : Boundary Y) (u : X ⟶ Y) (x : X.space.All) : Prop :=
  ∀ᶠ z in 𝓝 x, z ∈ D.Inner ↔ u.hom.allApp z ∈ E.Inner

lemma mirrors_pull (u : Y ⟶ X) (hu : D.PullOK u) (y : Y.space.All) :
    (D.pull u hu).Mirrors D u y :=
  Eventually.of_forall (D.mem_inner_pull u hu)

lemma Complement.mirrors {D : Boundary X} {u : Y ⟶ X}
    (h : D.Complement u) (y : Y.space.All) : (none Y).Mirrors D u y :=
  Eventually.of_forall fun _ => iff_of_true (mem_inner_none _) (h.mem_inner _)

lemma mirrors_none (u : X ⟶ Y) (x : X.space.All) :
    (none X).Mirrors (none Y) u x :=
  Eventually.of_forall fun _ => iff_of_true (mem_inner_none _) (mem_inner_none _)

namespace Mirrors
variable {D} {u : X ⟶ Y} {x : X.space.All}

lemma reaches (h : D.Mirrors E u x) : D.Reaches E u x :=
  (D.eventually_punct _).mpr (h.mono fun _ hz => hz.mp)

variable [IsOpenImmersion u.hom.scheme.left]

lemma punct {v : View R} {x : v.site X} (h : D.Mirrors E u (v.atPt x)) :
    Filter.map u.hom.allApp (D.punct v x) = E.punct v (v.map u x) := by
  refine le_antisymm h.reaches.tendsto ?_
  rw [Boundary.punct, ← v.map_nh_open u x, ← map_inf_principal_preimage]
  refine Filter.map_mono (le_inf inf_le_left (le_principal_iff.mpr ?_))
  rw [mem_inf_principal]
  exact (Eventually.filter_mono (v.nh_le x) h).mono fun _ hz => hz.mpr

lemma punct_alg (h : D.Mirrors E u x) :
    Filter.map u.hom.allApp (D.punct .alg x) = E.punct .alg (u.hom.allApp x) :=
  h.punct (v := .alg)

lemma clears (h : D.Mirrors E u x) (g : Y.space.All → ℂ) :
    D.Clears (g ∘ u.hom.allApp) x ↔ E.Clears g (u.hom.allApp x) :=
  ⟨fun k => ⟨(Sch.AlgAt.comp_open_iff u.hom).mp k.algAt, by
    rw [← h.punct_alg]; exact k.nonzero⟩,
    fun k => k.pull h.reaches⟩

end Mirrors

end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
