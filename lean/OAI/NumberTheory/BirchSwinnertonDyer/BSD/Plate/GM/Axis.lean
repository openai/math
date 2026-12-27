module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Transverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalTopology
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Axes and slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace GM

open BSD.Common CategoryTheory AlgebraicGeometry _root_.Topology Topology Filter
open scoped BSD.Common.Analytic

variable {X Y : QP ℂ}

abbrev emptyB (X : QP ℂ) := Boundary.none X

/-- Smooth map to affine line, presented locally by coordinates. -/
structure Axis (X : QP ℂ) where
  t : X.space.All → ℂ
  coord (x : X.space.All) : ∃ (p : (emptyB X).Plaque) (i : p.ι),
    x ∈ p.c.region ∧ t =ᶠ[𝓝 x] p.coordFn i

namespace Axis
variable (A : Axis X)

def shift (b : ℂ) (x : X.space.All) := A.t x - x.r b

/-- A fiber. -/
structure Slice (Y : QP ℂ) (b : ℂ) where
  inc : Y ⟶ X
  closed : IsClosedImmersion inc.hom.scheme.left
  mem (x : X.space.All) : x ∈ Set.range inc.hom.allApp ↔ A.shift b x = 0
  cut (x : X.space.All) : ∃ (p : (emptyB X).Plaque) (i : p.ι),
    x ∈ p.c.region ∧ A.shift b =ᶠ[𝓝 x] p.coordFn i ∧
    p.Window (fun _ : Unit => i) inc (emptyB Y)

attribute [instance] Slice.closed

end Axis


namespace Line

variable {U : Set ℂ} (L : Line U)

attribute [local instance] loc

lemma smooth : L.c.Smooth := by
  have h : (algebraMap ℂ (Polynomial ℂ)).Smooth :=
    RingHom.smooth_algebraMap.mpr ⟨inferInstance,inferInstance⟩
  have k : (algebraMap (Polynomial ℂ) L.R).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway L.p)
  exact h.comp ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp k).2

section
open MvPolynomial
variable {ι S : Type} [CommRing S]

attribute [local instance] algebraMvPolynomial in
lemma etale_map :
    (MvPolynomial.map (σ := ι) (algebraMap (Polynomial ℂ) L.R)).Etale := by
  have : IsLocalization.Away (C (σ:=ι) L.p) (MvPolynomial ι L.R) := by
    rw [IsLocalization.Away, ← Submonoid.map_powers]
    infer_instance
  exact RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (C L.p))

lemma etale_extend (f : L.R →+* S) (v : ι → S) (h : (eval₂Hom f v).Etale) :
    (eval₂Hom (f.comp L.c) (fun i => Option.elim i (f L.t) v)).Etale := by
  let e := optionEquivRight ℂ ι
  have k : e.toAlgHom.toRingHom.Etale := .of_bijective e.bijective
  convert RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _ k (L.etale_map)) h using 1
  ext x
  · simp [e,c]
  · cases x <;> simp [e,t]

end


lemma coord_sub {ι : Type} {c : X.space.AffChart} {u : ι → c.S}
    (h : c.IsCoord u) (z : ℂ) :
    c.IsCoord (fun i => u i - c.a z) := by
  intro S _ s x hx
  convert h hx using 1
  ext v i
  rw [c.dcoords_apply,c.dcoords_apply,sub_eq_add_neg,← map_neg,c.dsplit_add,c.dsplit_const,add_zero]

variable (F : QP L.R)

@[instance_reducible]
def ambient := F.restrict L.c L.smooth

abbrev fiber (z : U) := F.bc (L.σ z)

@[instance_reducible]
def incl (z : U) : L.fiber F z ⟶ L.ambient F :=
  F.fiberRestrict L.c L.smooth (s:=.id ℂ) ⟨L.σ z, RingHom.ext (L.σ_c z)⟩

lemma closed (z : U) : IsClosedImmersion (L.incl F z).hom.scheme.left := by
  have h : IsClosedImmersion (spMap (L.σ z)) :=
    .spec_of_surjective _ (fun x => ⟨_, L.σ_c z x⟩)
  rw [← MorphismProperty.cancel_right_of_respectsIso (@IsClosedImmersion) _
      (F.space.backRestrict L.c)]
  have e : (L.incl F z).hom.scheme.left ≫ F.space.backRestrict L.c =
      F.space.bcProj (L.σ z) := by
    apply Sch.probe_ext'
    intros
    erw [← Category.assoc, ← Sch.probe_app, Sch.probe_backAlong, Sch.probe_bc]
    rfl
  rw [e]
  exact MorphismProperty.of_isPullback (F.space.isPullback_bc _).flip h


variable {S : Type} [CommRing S] {s : ℂ →+* S}

def param (x : (L.ambient F).space.All) := x.pt.1.1 L.t

lemma range (z : U) (x : (L.ambient F).space.pt s) :
    x ∈ Set.range ((L.incl F z).hom.app s) ↔ x.1.1 L.t - s z = 0 := by
  have e : x.1.1 L.t - s z = 0 ↔ x.1.1 = s.comp (L.σ z) := by
    simpa only [map_sub, ← RingHom.comp_apply, x.1.2] using L.fiber_test x.1.1 z
  rw [e]
  constructor
  · rintro ⟨y,rfl⟩
    rfl
  · obtain ⟨⟨g,h⟩,y⟩ := x
    intro h
    change g = s.comp (L.σ z) at h
    subst g
    exact ⟨y,rfl⟩

lemma exists_mark (z : ℂ) (x : (L.ambient F).space.All) :
    ∃ (p : (emptyB (L.ambient F)).Plaque) (i : p.ι), x ∈ p.c.region ∧
    p.z i = p.c.pt.1.1 L.t - p.c.a z := by
  obtain ⟨c,n,v,hx,h⟩ := F.space.exists_etale_chart x.pt.2
  let d : (L.ambient F).space.AffChart := c.restrict L.c
  have g : d.IsCoord (fun i => Option.elim i (c.a L.t) v) :=
    Sch.AffChart.isCoord_of_etale ((d.etale_toAffine_iff _).mpr
      (L.etale_extend c.a v ((c.etale_toAffine_iff _).mp h)))
  let : LinearOrder (Option (Fin n)) := inferInstanceAs (LinearOrder (WithBot (Fin n)))
  exact ⟨.plain (coord_sub g z), none, (c.restrict_contains ..).mpr hx, rfl⟩

section
variable {L F} {p : (emptyB (L.ambient F)).Plaque} {i : p.ι} {z : ℂ}
    (h : p.z i = p.c.pt.1.1 L.t - p.c.a z)
include h

lemma mark_coord {y : (L.ambient F).space.pt s} (hy : p.c.contains y) :
    p.c.coord (p.z i) y = y.1.1 L.t - s z := by
  obtain ⟨g,e,rfl⟩ := p.c.exists_lift hy
  rw [p.c.coord_of_contains hy, p.c.lift_map_pt,h,map_sub,← RingHom.comp_apply g p.c.a,e]
  rfl

lemma mark_germ {x} (hx : x ∈ p.c.region) :
    (fun y => L.param F y - y.r z) =ᶠ[𝓝 x] p.coordFn i :=
  (p.c.isOpen_region.eventually_mem hx).mono fun _ hy => (mark_coord h hy).symm

end

def axis : Axis (L.ambient F) where
  t := L.param F
  coord x := by
    obtain ⟨p,i,hx,h⟩ := L.exists_mark F 0 x
    exact ⟨p,i,hx, by simpa using mark_germ h hx⟩

def slice (z : U) : (L.axis F).Slice (L.fiber F z) z where
  inc := L.incl F z
  closed := L.closed F z
  mem _ := (Sch.NatHom.mem_range_allApp ..).trans (L.range ..)
  cut x := by
    obtain ⟨p,i,hx,h⟩ := L.exists_mark F z x
    refine ⟨p,i,hx,mark_germ h hx, .mk (.none _) (L.closed F z) ?_
      (fun _ _ _ => rfl) (fun _ ⟨i,_⟩ => (i.val : Empty).elim)⟩
    intro R _ s g e
    simp only [L.range, Function.comp_apply, h, map_sub, ← RingHom.comp_apply g p.c.a,
      e, forall_const]
    rfl

/-- Continuous assembly of fiber inclusions. -/
def realize (x : F.space.total L.σ) : (L.ambient F).space.pt (.id ℂ) :=
  ((L.slice F x.1).inc.hom.app (.id ℂ)) x.2


lemma continuous_realize : Continuous (L.realize F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨c,hx⟩ := F.space.exists_affChart_contains x.2
  have h := ((c.tendsto_total_iff hx).mp (tendsto_id (x:=𝓝 x))).2
  apply ((c.restrict L.c).tendsto_iff
    ((c.restrict_contains L.c (L.realize F x)).mpr hx)).mpr
  simp only [Sch.AffChart.restrict_contains, Sch.AffChart.restrict_coord]
  exact h


end Line

abbrev hol := View.hol (.id ℂ)
abbrev Pt (X : QP ℂ) := X.space.pt (.id ℂ)

namespace Axis.Slice
variable {A : Axis X} {b : ℂ} (s : A.Slice Y b)

abbrev map (v : View ℂ) : CMap (v.site Y) (v.site X) := v.map s.inc

abbrev mapPt : CMap (Pt Y) (Pt X) := s.map hol

lemma closed_map (v : View ℂ) : IsClosedEmbedding (s.map v) :=
  v.isClosedEmbedding_map s.inc

lemma shift_zero (y : Y.space.All) : A.shift b (s.inc.hom.allApp y) = 0 :=
  (s.mem _).mp ⟨_,rfl⟩

end Axis.Slice

/-! ## Local flatness on fibers -/

open Sing
section
variable {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z] {Y : B → Type}
    [∀ b, TopologicalSpace (Y b)] {V : Type} [AddCommGroup V] [Module ℂ V]

def Lasts (j : ∀ b, CMap (Y b) Z) : Prop :=
  ∀ {b S}, IsOpen S → Set.range (j b) ⊆ S →
    ∀ᶠ z in 𝓝 b, Set.range (j z) ⊆ S

abbrev subPull (f : CMap B Z) {S} (h : Set.range f ⊆ S) :
    (Betti S ℂ).Hom (Betti B ℂ) :=
  bPull (f.continuous.subtype_mk (fun y => h ⟨y,rfl⟩)) _

def Still (j : ∀ b, CMap (Y b) Z) (L : ∀ b, Betti (Y b) ℂ →ₗ[ℂ] V) : Prop :=
  ∀ {b S}, IsOpen S → ∀ (h : Set.range (j b) ⊆ S) x,
    ∀ᶠ z in 𝓝 b, ∀ hz, L z (subPull (j z) hz x) = L b (subPull (j b) h x)

variable {R : Type} [CommRing R] {F : QP R} {σ : Param R B}
    {j : ∀ b, CMap (F.space.pt (σ b)) Z}
    (c : Continuous (fun x : F.space.total σ => j x.1 x.2))

include c

lemma lasts (h : F.Proj) : Lasts j := by
  have : IsProper F.space.scheme.hom := h
  intro b S o hb
  let E := {x : F.space.total σ | j x.1 x.2 ∉ S}
  have e (b) : Set.range (j b) ⊆ S ↔ b ∈ (F.space.projTotal σ '' E)ᶜ := by
    constructor
    · rintro g ⟨⟨_,x⟩,n,rfl⟩; exact n (g ⟨x,rfl⟩)
    rintro n _ ⟨x,rfl⟩
    exact not_not.mp (fun nx => n ⟨⟨_,x⟩,nx,rfl⟩)
  simp_rw [e]
  exact ((F.space.isProperMap_projTotal σ).isClosedMap E
    (o.isClosed_compl.preimage c)).isOpen_compl.mem_nhds ((e _).mp hb)

lemma still [LocallyPathConnectedSpace B] (h : Lasts j)
    (t : F.Threaded σ) {L : ∀ b, F.B (σ b) ℂ →ₗ[ℂ] V}
    (hl : ∀ (a b : B) (p : Path a b) (x), L b (F.motion σ ℂ p x) = L a x) :
    Still j L := by
  intro b S o hb x
  obtain ⟨D,⟨hd,p⟩,k⟩ := (path_connected_basis b).mem_iff.mp (h o hb)
  have : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp p
  have ci := continuous_subtype_val (p:=D)
  let g (y : F.space.total (σ.pull _ ci)) : S :=
    ⟨j y.1 y.2, k y.1.2 ⟨_,rfl⟩⟩
  have cg : Continuous g :=
    (c.comp (F.space.continuous_pullTotal σ _ ci)).subtype_mk _
  filter_upwards [hd] with z hz _
  let q := PathConnectedSpace.somePath (⟨b,mem_of_mem_nhds hd⟩ : D) ⟨z,hz⟩
  exact (congrArg (L z) ((t.pull _ ci).motionQ_project ℂ cg (.mk q) x).symm).trans
    (hl b z (q.map ci) (subPull (j b) hb x))

end

namespace Line
variable {U : Set ℂ} (L : Line U) (F : QP L.R) (h : F.Proj)
include h

lemma slices_last : Lasts (fun z => (L.slice F z).mapPt) :=
  lasts (F:=F) (σ:=L.σ) (j:=fun z => (L.slice F z).mapPt) (L.continuous_realize F) h

lemma slices_still (o : IsOpen U) (t : F.Threaded L.σ)
    {V : Type} [AddCommGroup V] [Module ℂ V] {P : ∀ z, F.B (L.σ z) ℂ →ₗ[ℂ] V}
    (hl : ∀ (a b : U) (p : Path a b) (x), P b (F.motion L.σ ℂ p x) = P a x) :
    Still (fun z => (L.slice F z).mapPt) P :=
  have : LocallyPathConnectedSpace U := o.locallyPathConnectedSpace
  still (L.continuous_realize F) (L.slices_last F h) t hl

end Line
end GM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
