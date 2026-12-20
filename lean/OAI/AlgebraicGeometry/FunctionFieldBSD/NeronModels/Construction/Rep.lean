module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Frac
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Primitive
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import OAI.NumberTheory.Transcendence.Geo.Point.Density

/-! Using primitive tuples to test regularity. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {X Y : SFT B.X}
variable {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable {s : B.X.pt R} {t : B.X.pt S}

section
variable {Z : Scheme.{0}} (p : Y.X ⟶ Z)
variable [IsClosedImmersion (prod.lift Y.π p)]

omit [IsLocalRing R] in
lemma HDense.lift (d : HDense s) (z : Z.pt R)
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (φ : R →+* T),
      Horiz (s.map φ) → ∃ y : Y.pt (s.map φ), p.pt y.val = z.map φ) :
    ∃ y : Y.pt s, p.pt y.val = z := by
  obtain ⟨A,_,ι,i,u⟩ := d
  obtain ⟨g,hg⟩ := Scheme.Hom.lifts_of_localPt_of_qc_or_lfp (prod.lift Y.π p)
    (.inl inferInstance) (Sp.map ι ≫ prod.lift s.hom z.hom) (by
      intro T _ _ a
      obtain ⟨f,rfl⟩ := Sp.ptEquiv.symm.surjective a
      have e := u.map f
      rw [Scheme.pt.map_map] at e
      obtain ⟨y,hy⟩ := h _ e
      refine ⟨y.val,Scheme.pt.ext ?_⟩
      change _ ≫ prod.lift Y.π p = Sp.map f ≫ Sp.map ι ≫ prod.lift _ _
      rw [← Category.assoc, ← Sp.map_comp, prod.comp_lift, prod.comp_lift]
      exact congrArg₂ _ (congrArg Scheme.pt.hom y.property) (congrArg Scheme.pt.hom hy))
  have : IsSchemeTheoreticallyDominant (Sp.map ι) := dense_specMap (CommRingCat.ofHom ι) i
  obtain ⟨l,hl⟩ := IsSchemeTheoreticallyDominant.exists_lift _ _ _ _ hg.symm
  have b : l ≫ Y.π = s.hom := by simpa only [Category.assoc, prod.lift_fst] using hl =≫ prod.fst
  have c : l ≫ p = z.hom := by simpa only [Category.assoc, prod.lift_snd] using hl =≫ prod.snd
  exact ⟨⟨⟨l⟩,Scheme.pt.ext b⟩, Scheme.pt.ext c⟩

end

def embPt {Z : Scheme.{0}} (p : Y.X ⟶ Z) (y : Y.pt s) : Z.pt R := p.pt y.val

omit [IsLocalRing R] [IsLocalRing S] in
@[simp]
lemma embPt_mv {Z : Scheme.{0}} (p : Y.X ⟶ Z) (φ : R →+* S)
    (h : s.map φ = t) (y : Y.pt s) :
    embPt p (mv φ h y) = (embPt p y).map φ := Scheme.pt.pt_map ..

omit [IsLocalRing R] in
lemma embPt_injective {Z : Scheme.{0}} (p : Y.X ⟶ Z)
    [Mono (prod.lift Y.π p)] :
    Function.Injective (embPt p : Y.pt s → _) := by
  intro a b e
  apply Subtype.ext
  apply Scheme.pt.ext
  rw [← cancel_mono (prod.lift Y.π p), prod.comp_lift,prod.comp_lift]
  exact congrArg₂ _ (congrArg Scheme.pt.hom (a.property.trans b.property.symm))
    (congrArg Scheme.pt.hom e)

namespace Hor

open PSpace
variable {ι : Type}

/-- Tuple representing horizontally. -/
def Vec (f : Hor X Y) (p : Y.X ⟶ PSpace ι)
    {R : Type} [CommRing R] [IsLocalRing R] {s : B.X.pt R}
    (x : X.pt s) (T : ι → R) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] ⦃t : B.X.pt A⦄
    (φ : R →+* A) (h : s.map φ = t) (u : Horiz t),
    Rep (embPt p (f.app u (mv φ h x))) (φ ∘ T)

variable {f : Hor X Y} {p : Y.X ⟶ PSpace ι} {x : X.pt s} {T : ι → R}

lemma Vec.map (r : f.Vec p x T) (φ : R →+* S) (h : s.map φ = t) :
    f.Vec p (mv φ h x) (φ ∘ T) := by
  intro _ _ _ _ ψ k w
  rw [mv_mv]
  exact r (ψ.comp φ) _ w

lemma Match.vec {y : Y.pt s} (m : f.Match x y) (r : Rep (embPt p y) T) :
    f.Vec p x T := by
  intro _ _ _ _ φ h u
  rw [m φ h u, embPt_mv]
  exact r.map φ

lemma Vec.lift [IsClosedImmersion (prod.lift Y.π p)]
    (r : f.Vec p x T) (d : HDense s) (m : Unimod T) :
    ∃ y, f.Match x y ∧ Rep (embPt p y) T := by
  obtain ⟨z,hz⟩ := m.exists_pt
  obtain ⟨y,hy⟩ := d.lift p z (by
    intro A _ _ φ u
    exact ⟨_,(r φ rfl u).unique (hz.map φ)⟩)
  change embPt p y = z at hy
  subst z
  refine ⟨y, ?_, hz⟩
  intro _ _ _ _ φ h u
  apply embPt_injective p
  rw [embPt_mv]
  exact (r φ h u).unique (hz.map φ)

section
variable [IsDomain R] [UniqueFactorizationMonoid R]

lemma vec_of_frac (u : Horiz (s.map (fr R)))
    (r : Rep (embPt p (f.value x _ u)) (fr R ∘ T))
    (ht : Primitive T) : f.Vec p x T := by
  rintro A _ _ _ φ rfl h
  obtain ⟨L,_,_,a,b,c,ha,fa,ic,rfl,e⟩ :=
    bridge φ h (fr R) (IsFractionRing.injective ..)
  have k : Rep (embPt p (f.value x a ha)) (a ∘ T) := by
    apply ht.rep_of_flat fa c ic
    have u' : Horiz (s.map (c.comp a)) := by rwa [e]
    rw [← embPt_mv p c (s.map_map a c), mv_value _ _ _ _ _ u']
    change Rep _ (c.comp a ∘ T)
    revert u'
    rw [e]
    exact fun _ => r
  change Rep (embPt p (f.value x _ h)) _
  rw [← mv_value _ _ _ ha, embPt_mv]
  exact k.map b

lemma exists_vec [Finite ι] (f : Hor X Y) (p : Y.X ⟶ PSpace ι)
    (d : HDense s) (x : X.pt s) : ∃ T, f.Vec p x T ∧ Primitive T := by
  obtain ⟨T,r,ht⟩ := exists_primitive (embPt p (f.value x _ d.frac))
  exact ⟨T,vec_of_frac _ r ht, ht⟩

omit [IsDomain R] in
/-- Flat test for unimodularity: a primitive vector must generate after
flat extension, if the map extends there. -/
lemma Vec.rep_of_flat [IsDomain S]
    (r : f.Vec p x T) (ht : Primitive T)
    (φ : R →+* S) (hf : φ.Flat) (h : s.map φ = t)
    (d : HDense t) {y : Y.pt t} (m : f.Match (mv φ h x) y) :
    Rep (embPt p y) (φ ∘ T) := by
  apply ht.rep_of_flat hf _ (IsFractionRing.injective S (FractionRing S))
  rw [← embPt_mv _ _ rfl, ← m _ rfl d.frac]
  exact r.map φ h _ rfl d.frac

omit [UniqueFactorizationMonoid R] in
/-- Primitive can be tested modulo π alone for a horizontal representative. -/
lemma Vec.primitive (r : f.Vec p x T)
    {v : B.V} (hs : Over v s) (hp : Prime hs.par)
    (e : ∃ i, ¬ hs.par ∣ T i) : Primitive T := by
  intro q hq
  by_cases a : q ∣ hs.par
  · obtain ⟨i,hi⟩ := e
    have b : hs.par ∣ q := hq.irreducible.dvd_symm hp.irreducible a
    exact ⟨i,mt (dvd_trans b) hi⟩
  let P := Ideal.span {q}
  have : P.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  let f := algebraMap R (Localization.AtPrime P)
  have u (z : R) : IsUnit (f z) ↔ ¬ q ∣ z :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ P z).trans
      (not_congr Ideal.mem_span_singleton)
  obtain ⟨i,hi⟩ := (r f rfl ((hs.horiz_map_iff f).mpr ((u _).mpr a))).unimod.exists_isUnit
  exact ⟨i,(u _).mp hi⟩

lemma Vec.rep (r : f.Vec p x T) (ht : Primitive T) (d : HDense s)
    {y : Y.pt s} (m : f.Match x y) :
    Rep (embPt p y) T := by
  exact r.rep_of_flat ht (RingHom.id R) (RingHom.Flat.id _) s.map_id d (by rwa [mv_id])

end

omit [IsLocalRing R] in
lemma unimod_of_map (φ : R →+* S) [IsLocalHom φ] (h : Unimod (φ ∘ T)) :
    Unimod T := by
  obtain ⟨i,hi⟩ := h.exists_isUnit
  exact unimod_of_isUnit ((isUnit_map_iff φ (T i)).mp hi)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Hor
