module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TranslateFlat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

/-!
# Generic filter and rational functions

We use evaluations always on some nonempty open, and manipulations "eventually"
meaning outside a proper closed subset.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter
open scoped Topology

namespace BSD.Common.Chev

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {X Y : Sch k}
  {S T : Type} [CommRing S] [CommRing T] {a : k →+* S} {b : k →+* T}

set_option backward.isDefEq.respectTransparency false

/-- A regular function on an open subscheme, via pointwise evaluation. -/
structure Patch (X : Sch k) where
  dom : X.OpenSub
  atPt : ∀ {S} [CommRing S] {a : k →+* S} (x : X.pt a), dom.contains x → S
  nat : ∀ {S T} [CommRing S] [CommRing T] {a : k →+* S} {b : k →+* T}
    (i : S →+* T) (e : i.comp a = b) (x : X.pt a) (h : dom.contains x),
    atPt (X.map i e x) (dom.contains_map h _ _) = i (atPt x h)

namespace Patch

variable (P Q : Patch X)

def hom : P.dom.obj ⟶ (GS.Ga k).space where
  app _ x := P.atPt x.1 x.2
  naturality i e x := P.nat i e x.1 x.2

def ofHom {D : X.OpenSub} (u : D.obj ⟶ (GS.Ga k).space) : Patch X where
  dom := D
  atPt x h := u.app _ ⟨x,h⟩
  nat i e x h := u.naturality i e ⟨x,h⟩

/-- Regular evaluation as a relation. -/
def At (x : X.pt a) (s : S) : Prop := ∃ h, P.atPt x h = s

lemma atPt_at {x : X.pt a} (h : P.dom.contains x) : P.At x (P.atPt x h) := ⟨h,rfl⟩

lemma At.unique {P : Patch X} {x : X.pt a} {s t : S} : P.At x s → P.At x t → s = t := by
  rintro ⟨_,rfl⟩ ⟨_,rfl⟩; rfl

lemma At.map {P : Patch X} {x : X.pt a} {s : S} (h : P.At x s)
    (i : S →+* T) (e : i.comp a = b) : P.At (X.map i e x) (i s) := by
  obtain ⟨h,rfl⟩ := h
  exact ⟨_,P.nat i e x h⟩

def pull (u : Y ⟶ X) : Patch Y := ofHom (P.dom.restrict u ≫ P.hom)

lemma pull_at (u : Y ⟶ X) (y : Y.pt a) (s : S) :
    (P.pull u).At y s ↔ P.At (u.app _ y) s := Iff.rfl

def bc (L : Type) [Field L] [Algebra k L] : Patch (X.bc (algebraMap k L)) :=
  ofHom (D := P.dom.bc _) (P.hom.bc _)

def const (X : Sch k) (c : k) : Patch X where
  dom := ⊤
  atPt {_} _ {a} _ _ := a c
  nat _ e _ _ := DFunLike.congr_fun e.symm c

lemma const_at (c : k) (x : X.pt a) : (const X c).At x (a c) :=
  ⟨Sch.OpenSub.contains_top _,rfl⟩

def add : Patch X where
  dom := P.dom ⊓ Q.dom
  atPt x h := P.atPt x ((Sch.OpenSub.contains_inf ..).mp h).1 +
    Q.atPt x ((Sch.OpenSub.contains_inf ..).mp h).2
  nat i e x h := by
    obtain ⟨h₁,h₂⟩ := (Sch.OpenSub.contains_inf ..).mp h
    rw [map_add, P.nat i e x h₁, Q.nat i e x h₂]

lemma At.add {P Q : Patch X} {x : X.pt a} {s t : S} (h : P.At x s) (k : Q.At x t) :
    (P.add Q).At x (s + t) := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨k,rfl⟩ := k
  exact ⟨(Sch.OpenSub.contains_inf ..).mpr ⟨h,k⟩,rfl⟩

def sub : Patch X where
  dom := P.dom ⊓ Q.dom
  atPt x h := P.atPt x ((Sch.OpenSub.contains_inf ..).mp h).1 -
    Q.atPt x ((Sch.OpenSub.contains_inf ..).mp h).2
  nat i e x h := by
    obtain ⟨h₁,h₂⟩ := (Sch.OpenSub.contains_inf ..).mp h
    rw [map_sub, P.nat i e x h₁, Q.nat i e x h₂]

lemma At.sub {P Q : Patch X} {x : X.pt a} {s t : S} (h : P.At x s) (k : Q.At x t) :
    (P.sub Q).At x (s - t) := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨k,rfl⟩ := k
  exact ⟨(Sch.OpenSub.contains_inf ..).mpr ⟨h,k⟩,rfl⟩

def mul : Patch X where
  dom := P.dom ⊓ Q.dom
  atPt x h := P.atPt x ((Sch.OpenSub.contains_inf ..).mp h).1 *
    Q.atPt x ((Sch.OpenSub.contains_inf ..).mp h).2
  nat i e x h := by
    obtain ⟨h₁,h₂⟩ := (Sch.OpenSub.contains_inf ..).mp h
    rw [map_mul, P.nat i e x h₁, Q.nat i e x h₂]

lemma At.mul {P Q : Patch X} {x : X.pt a} {s t : S} (h : P.At x s) (k : Q.At x t) :
    (P.mul Q).At x (s * t) := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨k,rfl⟩ := k
  exact ⟨(Sch.OpenSub.contains_inf ..).mpr ⟨h,k⟩,rfl⟩

def basicOpen : P.dom.obj.OpenSub where
  contains x := IsUnit (P.atPt x.1 x.2)
  definesOpen := by
    refine Sch.DefinesOpen.of_affine _ ?_
    rintro S _ a ⟨x,hx⟩
    refine ⟨PrimeSpectrum.basicOpen (P.atPt x hx), ?_⟩
    intro T _ i
    change IsUnit (P.atPt (X.map i (g := i.comp a) rfl x) _) ↔ _
    rw [P.nat i _ x hx]
    constructor
    · rintro h _ ⟨q,rfl⟩
      change i (P.atPt x hx) ∉ q.asIdeal
      exact fun e ↦ q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem e h)
    · intro h
      by_contra e
      obtain ⟨m,hm,hm'⟩ := exists_max_ideal_of_mem_nonunits e
      have := h ⟨⟨m, hm.isPrime⟩, rfl⟩
      exact this hm'

def unitDom : X.OpenSub :=
  haveI : IsOpenImmersion (P.basicOpen.ι ≫ P.dom.ι).scheme.left := by
    rw [Sch.scheme_comp, Over.comp_left]
    infer_instance
  .ofHom (P.basicOpen.ι ≫ P.dom.ι)

lemma unitDom_contains (x : X.pt a) : P.unitDom.contains x ↔ ∃ s, P.At x s ∧ IsUnit s := by
  constructor
  · rintro ⟨⟨⟨x,hx⟩,h⟩,rfl⟩
    exact ⟨_, P.atPt_at hx, h⟩
  · rintro ⟨_,⟨hx,rfl⟩,h⟩
    exact ⟨⟨⟨_,hx⟩,h⟩, rfl⟩

def coord (c : X.AffChart) (s : c.S) : Patch X where
  dom := .ofHom c.hom
  atPt x _ := c.coord s x
  nat i e _ h := c.coord_map ((c.contains_iff_range _).mpr h) i e s

lemma coord_at (c : X.AffChart) (s : c.S) {x : X.pt a} (hx : c.contains x) :
    (coord c s).At x (c.coord s x) := ⟨(c.contains_iff_range _).mp hx, rfl⟩

end Patch

variable [AlgebraicGeometry.IsIntegral X.scheme.left] [AlgebraicGeometry.IsIntegral Y.scheme.left]

lemma exists_patch (r : X.ff) : ∃ P : Patch X, P.At X.eta r := by
  have : LocallyOfFiniteType (GS.Ga k).space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType (GS.Ga k).scheme.hom)
  obtain ⟨D,h,u,e⟩ := Sch.exists_extend_eta (X := X) (Y := (GS.Ga k).space) r
  exact ⟨.ofHom u,h,e⟩

/-- Total evaluation at points, arbitrary outside the regular locus. -/
def ev (r : X.ff) (x : X.pt a) : S :=
  Classical.epsilon fun s ↦ ∃ P : Patch X, P.At X.eta r ∧ P.At x s

variable {P : Patch X} {r : X.ff} {x : X.pt a} {s : S}

lemma Patch.At.mem {X : Sch k} {P : Patch X} {x : X.pt a} (h : P.At x s) :
    P.dom.contains x := h.choose

lemma ev_eq (h : P.At X.eta r) (hx : P.At x s) : ev r x = s := by
  obtain ⟨Q,h',hx'⟩ : ∃ Q : Patch X, Q.At X.eta r ∧ Q.At x (ev r x) :=
    Classical.epsilon_spec (p := fun s ↦ ∃ P : Patch X, P.At X.eta r ∧ P.At x s) ⟨s,P,h,hx⟩
  have : IsSeparated (GS.Ga k).space.scheme.hom :=
    inferInstanceAs (IsSeparated (GS.Ga k).scheme.hom)
  obtain ⟨e,rfl⟩ := h
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨e',he'⟩ := h'
  obtain ⟨u',hu'⟩ := hx'
  exact hu'.symm.trans (Q.dom.ext_app_eta (u := Q.hom) (v := P.hom) e' e he' x u' u)

lemma ev_at (h : P.At X.eta r) (hx : P.dom.contains x) : P.At x (ev r x) :=
  ⟨hx, (ev_eq h (P.atPt_at hx)).symm⟩

lemma Patch.At.eta_map (h : P.At X.eta r) [Algebra k S] (i : X.ff →ₐ[k] S) :
    P.At (X.mapPts i X.eta) (i r) := h.map _ i.comp_algebraMap

lemma ev_eta_map (r : X.ff) [Algebra k S] (i : X.ff →ₐ[k] S) :
    ev r (X.mapPts i X.eta) = i r := by
  obtain ⟨_,h⟩ := exists_patch r
  exact ev_eq h (h.eta_map i)

lemma ev_const (x : X.pt a) (c : k) : ev (algebraMap k X.ff c) x = a c :=
  ev_eq (Patch.const_at c _) (Patch.const_at c _)

@[simp] lemma ev_zero (x : X.pt a) : ev 0 x = 0 := by simpa using ev_const x 0
@[simp] lemma ev_one (x : X.pt a) : ev 1 x = 1 := by simpa using ev_const x 1

lemma ev_coord (c : X.AffChart) [Nontrivial c.S] (s : c.S) (hx : c.contains x) :
    ev (c.toFF s) x = c.coord s x := by
  have h := Patch.coord_at c s c.contains_eta
  rw [c.coord_eta] at h
  exact ev_eq h (Patch.coord_at _ _ hx)

lemma Patch.At.pull_eta (h : P.At X.eta r) (u : Y ⟶ X) [IsDominant u.scheme.left] :
    (P.pull u).At Y.eta (u.ffMap r) := by
  have e := h.eta_map u.ffMap
  rw [u.map_ffMap] at e
  exact e

/-! ## Generic families -/

variable {ι : Type*} {l : Filter ι}

/-- `Tests l z`: points `z i` are eventually in any dense open. -/
def Tests (l : Filter ι) (z : ι → X.pt a) : Prop :=
  ∀ U : X.OpenSub, U.contains X.eta → ∀ᶠ i in l, U.contains (z i)

namespace Tests

variable {z : ι → X.pt a} (hz : Tests l z)
include hz

lemma atPatch (h : P.At X.eta r) : ∀ᶠ i in l, P.At (z i) (ev r (z i)) :=
  (hz _ h.mem).mono fun _ ↦ ev_at h

lemma add (f g : X.ff) :
    ∀ᶠ i in l, ev (f + g) (z i) = ev f (z i) + ev g (z i) := by
  obtain ⟨_,hf⟩ := exists_patch f
  obtain ⟨_,hg⟩ := exists_patch g
  filter_upwards [hz.atPatch hf, hz.atPatch hg] with i a b using ev_eq (hf.add hg) (a.add b)

lemma sub (f g : X.ff) :
    ∀ᶠ i in l, ev (f - g) (z i) = ev f (z i) - ev g (z i) := by
  obtain ⟨_,hf⟩ := exists_patch f
  obtain ⟨_,hg⟩ := exists_patch g
  filter_upwards [hz.atPatch hf, hz.atPatch hg] with i a b using ev_eq (hf.sub hg) (a.sub b)

lemma mul (f g : X.ff) :
    ∀ᶠ i in l, ev (f * g) (z i) = ev f (z i) * ev g (z i) := by
  obtain ⟨_,hf⟩ := exists_patch f
  obtain ⟨_,hg⟩ := exists_patch g
  filter_upwards [hz.atPatch hf, hz.atPatch hg] with i a b using ev_eq (hf.mul hg) (a.mul b)

lemma unit (hr : r ≠ 0) : ∀ᶠ i in l, IsUnit (ev r (z i)) := by
  filter_upwards [hz.mul r r⁻¹] with i h
  exact isUnit_iff_exists_inv.mpr ⟨_,h.symm.trans (by rw [mul_inv_cancel₀ hr, ev_one])⟩

lemma nz [Nontrivial S] (hr : r ≠ 0) : ∀ᶠ i in l, ev r (z i) ≠ 0 :=
  (hz.unit hr).mono fun _ ↦ IsUnit.ne_zero

lemma sep [Nontrivial S] [l.NeBot] {f g : X.ff} (h : ∀ᶠ i in l, ev f (z i) = ev g (z i)) :
    f = g := by
  by_contra e
  obtain ⟨i,a,b,c⟩ := (h.and ((hz.sub f g).and (hz.nz (sub_ne_zero.mpr e)))).exists
  exact c (b.trans (sub_eq_zero.mpr a))

lemma app (u : X ⟶ Y) [IsDominant u.scheme.left] :
    Tests l (fun i ↦ u.app _ (z i)) := by
  intro U h
  apply hz (U.pull u)
  change U.contains (u.onPts X.ff X.eta)
  rw [← u.map_ffMap]
  exact U.contains_map h _ _

lemma ffMap (u : X ⟶ Y) [IsDominant u.scheme.left] (f : Y.ff) :
    ∀ᶠ i in l, ev (u.ffMap f) (z i) = ev f (u.app _ (z i)) := by
  obtain ⟨_,h⟩ := exists_patch f
  filter_upwards [(hz.app u).atPatch h] with i a using ev_eq (h.pull_eta u) a

lemma coord (c : X.AffChart) [Nontrivial c.S] : ∀ᶠ i in l, c.contains (z i) := by
  filter_upwards [hz (.ofHom c.hom) ((c.contains_iff_range _).mp c.contains_eta)]
    with i h using (c.contains_iff_range _).mpr h

end Tests

lemma Tests.inv {z : ι → X.pts L} (hz : Tests l z) (f : X.ff) :
    ∀ᶠ i in l, ev (f⁻¹) (z i) = (ev f (z i))⁻¹ := by
  obtain rfl | h := eq_or_ne f 0
  · simp
  filter_upwards [hz.mul f f⁻¹] with i hi
  rw [mul_inv_cancel₀ h, ev_one] at hi
  exact (inv_eq_of_mul_eq_one_right hi.symm).symm

lemma Tests.div {z : ι → X.pts L} (hz : Tests l z) (f g : X.ff) :
    ∀ᶠ i in l, ev (f / g) (z i) = ev f (z i) / ev g (z i) := by
  filter_upwards [hz.mul f g⁻¹, hz.inv g]
  simp +contextual [div_eq_mul_inv]

variable (X)

/-- Generic filter on rational points. -/
def gen : Filter (X.pts k) := comap (X.support ·) (𝓝 (X.support X.eta))

lemma tests : Tests (gen X) (fun x ↦ x) := by
  intro U h
  exact ⟨_, U.opens.isOpen.mem_nhds ((U.contains_local _).mp h),
    fun _ ↦ (U.contains_local _).mpr⟩

variable {X}

lemma gen_open {p : X.pts k → Prop} (h : ∀ᶠ x in gen X, p x) :
    ∃ U : X.OpenSub, U.contains X.eta ∧ ∀ x, U.contains x → p x := by
  obtain ⟨_,ht,le⟩ := h
  obtain ⟨V,hV,o,e⟩ := mem_nhds_iff.mp ht
  refine ⟨.ofOpens ⟨V,o⟩, ?_, ?_⟩
  · simpa [Sch.OpenSub.contains_local]
  · intro x hx
    apply le
    exact hV (by simpa [Sch.OpenSub.contains_local] using hx)

lemma Tests.tendsto {z : ι → X.pts k} (hz : Tests l z) : Tendsto z l (gen X) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro _ h
  obtain ⟨_,hU,h⟩ := gen_open h
  exact (hz _ hU).mono fun _ ↦ h _

instance [IsAlgClosed k] [LocallyOfFiniteType X.scheme.hom] : (gen X).NeBot := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨U,h,h'⟩ := gen_open (show ∀ᶠ _ in gen X, False by simp [e])
  obtain ⟨x,hx⟩ := DenseRange.exists_mem_open Sch.dense_support U.opens.isOpen
    ⟨_,(U.contains_local _).mp h⟩
  exact h' x ((U.contains_local _).mpr hx)

/-! ## Translations -/

variable (G : GS k) [AlgebraicGeometry.IsIntegral G.space.scheme.left]

abbrev F := G.space.ff
abbrev eta : G.pts (F G) := G.space.eta
def genG : Filter (G.pts k) := gen G.space

instance [IsAlgClosed k] [LocallyOfFiniteType G.space.scheme.hom] : (genG G).NeBot :=
  inferInstanceAs (gen G.space).NeBot

variable {G}

def τ (h : G.pts k) : F G →ₐ[k] F G := (G.translate h).ffMap

lemma eta_τ (h : G.pts k) :
    G.mapPts (τ h) (eta G) = eta G + G.extend k _ h := (G.translate h).map_ffMap

lemma eta_inj {i j : F G →ₐ[k] L} (e : G.mapPts i (eta G) = G.mapPts j (eta G)) : i = j := by
  have : i.toRingHom = j.toRingHom :=
    G.space.eta_inj (hi := i.comp_algebraMap) (hj := j.comp_algebraMap) e
  exact AlgHom.ext (fun x ↦ show i.toRingHom x = j.toRingHom x by rw [this])

lemma eta_comp_τ (i : F G →ₐ[k] L) (h : G.pts k) :
    G.mapPts (i.comp (τ h)) (eta G) = G.mapPts i (eta G) + G.extend k _ h := by
  rw [← G.mapPts_mapPts, eta_τ, map_add, G.mapPts_extend]

@[simp] lemma τ_zero (f : F G) : τ (G := G) 0 f = f := by
  have : τ (G := G) 0 = .id .. := eta_inj (by rw [eta_τ, map_zero, add_zero, G.mapPts_id])
  rw [this]; rfl

lemma τ_add (h t : G.pts k) (f : F G) : τ (h + t) f = τ h (τ t f) := by
  have : τ (h + t) = (τ h).comp (τ t) :=
    eta_inj (by rw [eta_τ, map_add, eta_comp_τ, eta_τ, add_assoc])
  rw [this]; rfl

lemma τ_injective : Function.Injective (τ (G := G)) := by
  intro h t e
  have : G.extend k (F G) h = G.extend k (F G) t := by
    rw [← add_right_inj (eta G), ← eta_τ, ← eta_τ, e]
  have ff : (algebraMap k (F G)).FaithfullyFlat := by
    rw [RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  exact G.map_injective_ff ff (show (algebraMap k (F G)).comp (algebraMap k k) = _ from rfl) this

omit [AlgebraicGeometry.IsIntegral G.space.scheme.left] in
lemma translate_app (h t : G.pts k) :
    (G.translate h).app _ t = t + h :=
  (G.translate_onPts h t).trans (by rw [G.extend_self])

lemma tendsto_add (h : G.pts k) : Tendsto (· + h) (genG G) (genG G) := by
  simpa only [translate_app] using! ((tests _).app (G.translate h)).tendsto

abbrev evG (f : F G) (x : G.pts L) := ev f x

lemma ev_τ (h : G.pts k) (f : F G) :
    ∀ᶠ x in genG G, evG (τ h f) x = evG f (x + h) := by
  simpa only [translate_app] using! (tests _).ffMap (G.translate h) f

end BSD.Common.Chev

end OAI.NumberTheory.BirchSwinnertonDyer
