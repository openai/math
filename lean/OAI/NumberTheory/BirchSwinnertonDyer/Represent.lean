module

public import OAI.NumberTheory.BirchSwinnertonDyer.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.WebSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.Covers

/-!
# Representable webs

A finite étale algebra defines a web by path lifting and Galois.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function BSD Common Plate

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Web R} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
variable {b b' : R →+* ℂ}
variable {U : Type} [CommRing U]

namespace RingHom.IsEtCover
open _root_.RingHom

variable {f : R →+* S}

/-- Point extension along an embedding. -/
def pointsEquiv (hf : f.IsEtCover) (r : R →+* Ω) (σ : Ω →+* ℂ) :
    {x : S →+* Ω // x.comp f = r} ≃ {x : S →+* ℂ // x.comp f = σ.comp r} :=
  Equiv.ofBijective
    (fun x => ⟨σ.comp x.1, congrArg σ.comp x.2⟩) (by
      constructor
      · intro x y e
        exact Subtype.ext (RingHom.cancel_left σ.injective |>.mp (congrArg Subtype.val e))
      · intro x
        obtain ⟨y,hy,e⟩ := hf.point_lift r σ x.2
        exact ⟨⟨y,hy⟩,Subtype.ext e⟩)

@[instance_reducible] def web (hf : f.IsEtCover) : Web R :=
  { Web.ofSys hf.top.isCoveringMap.pathSys
      (fun r σ τ => (hf.pointsEquiv r σ).symm.trans (hf.pointsEquiv r τ)) with
    F := fun b => {x : S →+* ℂ // x.comp f = b} }

variable (hf : f.IsEtCover)

lemma web_finite (b : R →+* ℂ) : _root_.Finite (hf.web.F b) :=
  (hf.top.finite b).to_subtype

lemma web_cast (h : b = b') (x : hf.web.F b) :
    hf.web.cast h x = ⟨x.1,x.2.trans h⟩ := by subst_vars; rfl

lemma web_tr (p : Path b b') (x : hf.web.F b) :
    hf.web.tr p x = hf.top.isCoveringMap.monodromy (.mk p) x := rfl

lemma web_sys : hf.web.sys = hf.top.isCoveringMap.pathSys := by
  apply PathSys.ext
  intro _ _ p x
  induction p using Path.Homotopic.Quotient.ind; rfl

lemma gal_points (r : R →+* Ω) (σ τ : Ω →+* ℂ)
    (x : {x : S →+* Ω // x.comp f = r}) :
    hf.web.gal r σ τ (hf.pointsEquiv r σ x) = hf.pointsEquiv r τ x :=
  congrArg (hf.pointsEquiv r τ) ((hf.pointsEquiv r σ).symm_apply_apply x)

lemma web_gal (r : R →+* Ω) (σ τ : Ω →+* ℂ)
    (x : S →+* Ω) (hx : x.comp f = r) :
    hf.web.gal r σ τ ⟨σ.comp x,congrArg σ.comp hx⟩ =
      ⟨τ.comp x,congrArg τ.comp hx⟩ :=
  hf.gal_points r σ τ ⟨x,hx⟩

def taut : (hf.web.bc f).Section where
  app c := ⟨c,rfl⟩
  tr p := hf.top.isCoveringMap.taut_flat (.mk p)
  gal r σ τ := hf.web_gal _ σ τ r rfl

lemma taut_value (c : S →+* ℂ) (hc : c.comp f = b) :
    hf.taut.value c hc = ⟨c,hc⟩ := by subst b; rfl

def webSquare {g : T →+* U} (hg : g.IsEtCover)
    (i : R →+* T) (j : S →+* U) (h : j.comp f = g.comp i) :
    hg.web ⟶ hf.web.bc i where
  app b x := ⟨x.1.comp j, by rw [RingHom.comp_assoc,h,← RingHom.comp_assoc,x.2]⟩
  tr p x := hg.top.isCoveringMap.pathSys_maps hf.top.isCoveringMap
    (webMap i).continuous (webMap j).continuous
    (fun u => congrArg u.comp h) (.mk p) x
  gal r σ τ x := by
    obtain ⟨y,rfl⟩ := (hg.pointsEquiv r σ).surjective x
    rw [hg.gal_points]
    exact (hf.web_gal (r.comp i) σ τ (y.1.comp j)
      (by rw [RingHom.comp_assoc,h,← RingHom.comp_assoc,y.2])).symm

/-- Contravariance. -/
def webHom {g : R →+* T} (hg : g.IsEtCover)
    (i : S →+* T) (h : i.comp f = g) :
    hg.web ⟶ hf.web :=
  hf.webSquare hg (.id R) i h

lemma bijective_of_pushout {g : T →+* U} (hg : g.IsEtCover)
    {i : R →+* T} {j : S →+* U} (sq : RingPushout f i j g) (c : T →+* ℂ) :
    Bijective ((hf.webSquare hg i j sq.comm).app c) := by
  constructor
  · intro x y h
    exact Subtype.ext (sq.ext (congrArg Subtype.val h) (x.2.trans y.2.symm))
  · intro x
    exact ⟨⟨sq.desc x.1 c x.2,sq.desc_right⟩,Subtype.ext (sq.desc_left (w := x.2))⟩

def webPushout {g : T →+* U}
    {i : R →+* T} {j : S →+* U} (sq : RingPushout f i j g) :
    (sq.isEtCover hf).web ≅ hf.web.bc i :=
  (hf.webSquare _ i j sq.comm).iso (hf.bijective_of_pushout _ sq)

lemma extendsFinite (x : hf.web.F b) : hf.web.ExtendsFinite x :=
  ⟨_,_,_,hf,x.1,x.2,hf.taut,hf.taut_value _ _⟩

end RingHom.IsEtCover

namespace BSD.Plate.Web

/-- Representable by a finite étale algebra over R. -/
def Representable (X : Web R) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (hf : f.IsEtCover),
    Nonempty (X ≅ hf.web)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.RingHom.IsEtCover.representable {f : R →+* S} (hf : f.IsEtCover) :
    hf.web.Representable :=
  ⟨_,_,_,hf,⟨Iso.refl _⟩⟩

namespace Representable

lemma of_iso (h : X.Representable) (e : Y ≅ X) : Y.Representable :=
  let ⟨_,_,_,hf,⟨u⟩⟩ := h
  ⟨_,_,_,hf,⟨e ≪≫ u⟩⟩

lemma bc (h : X.Representable) (i : R →+* S) : (X.bc i).Representable := by
  obtain ⟨_,_,f,hf,⟨e⟩⟩ := h
  obtain ⟨_,_,_,_,sq⟩ := RingPushout.exists_ET f i
  exact ⟨_,_,_,sq.isEtCover hf,⟨bcIso e i ≪≫ (hf.webPushout sq).symm⟩⟩

lemma finite (h : X.Representable) (b : R →+* ℂ) : Finite (X.F b) :=
  let ⟨_,_,_,hf,⟨e⟩⟩ := h
  have := hf.web_finite b
  Finite.of_injective _ (iso_bijective e b).injective

lemma extendsFinite (h : X.Representable) (x : X.F b) : X.ExtendsFinite x := by
  obtain ⟨_,_,_,hf,⟨e⟩⟩ := h
  rw [← hom_inv_app e b x]
  exact (hf.extendsFinite _).map e.inv

lemma goodAt (h : X.Representable) (b : R →+* ℂ) : X.GoodAt b :=
  ⟨h.finite b, fun _ => (h.extendsFinite _).extends'⟩

lemma split (h : X.Representable) (hr : Ardy R) (b : R →+* ℂ) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (c : S →+* ℂ),
      f.IsEtCover ∧ c.comp f = b ∧ Nonempty (const S (X.F b) ≅ X.bc f) :=
  split_finite hr (h.finite b) h.extendsFinite

end Representable
end BSD.Plate.Web

namespace RingHom.IsEtCover
open _root_.RingHom

variable {f : R →+* S} (hf : f.IsEtCover)

/-- Section after base change from an algebra map. -/
def webSectionBC {i : R →+* T} (j : S →+* T) (h : j.comp f = i) :
    (hf.web.bc i).Section :=
  hf.taut.pull j h

lemma webSectionBC_app {i : R →+* T} (j : S →+* T) (h : j.comp f = i)
    (c : T →+* ℂ) : ((hf.webSectionBC j h).app c).1 = c.comp j := by subst i; rfl

def webSection (j : S →+* R) (h : j.comp f = .id R) : hf.web.Section :=
  hf.webSectionBC j h

lemma webSection_app (j : S →+* R) (h : j.comp f = .id R) (b : R →+* ℂ) :
    ((hf.webSection j h).app b).1 = b.comp j :=
  hf.webSectionBC_app j h b

end RingHom.IsEtCover

namespace BSD.Plate.Web

lemma representable_const (R : Type) [CommRing R] (I : Type) [Finite I] :
    (const R I).Representable := by
  let f := RingHom.pi (fun _ : I => RingHom.id R)
  have hf : f.IsEtCover := .pi (fun _ => .id _)
  let ev := Pi.evalRingHom (fun _ : I => R)
  let u := constDesc (fun i => hf.webSection (ev i) rfl)
  have hu (b : R →+* ℂ) (i) : (u.app b i).1 = b.comp (ev i) := hf.webSection_app (ev i) rfl b
  refine hf.representable.of_iso (u.iso (fun b => ⟨fun {i j} e => ?_,fun x => ?_⟩))
  · apply point_eval_unique (A := fun _ => R) b b
    exact (hu b i).symm.trans ((congrArg Subtype.val e).trans (hu b j))
  · obtain ⟨i,c,hx⟩ := exists_point_eval x.1
    obtain rfl : c = b := (congrArg (·.comp f) hx).trans x.2
    exact ⟨i,Subtype.ext ((hu _ i).trans hx)⟩

end BSD.Plate.Web

/-! ### Subobjects and full faithfulness -/

namespace RingHom.IsEtCover
open _root_.RingHom

variable {f : R →+* S} (hf : f.IsEtCover)

lemma webHom_app {g : R →+* T} (hg : g.IsEtCover)
    (i : S →+* T) (h : i.comp f = g) (b) (x) :
    ((hf.webHom hg i h).app b x).1 = x.1.comp i := rfl

/-- Algebraize any subobject by restricting the cover to a clopen. -/
lemma subobject (hr : Ardy R)
    (u : X ⟶ hf.web) (hu : ∀ b, Injective (u.app b)) :
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T) (hi : i.IsEtCover),
      Surjective i ∧ ∃ e : (hi.comp hf).web ≅ X, e.hom ≫ u = hf.webHom _ i rfl := by
  obtain ⟨T,_,i,hi,hs,h⟩ :=
    (hr.of_etale hf.etale).restrict (u.stable_range.invariant f hf.taut)
  let p := hf.webHom (hi.comp hf) i rfl
  have H (b) (y : hf.web.F b) :
      y ∈ Set.range (u.app b) ↔ y ∈ Set.range (p.app b) := by
    obtain ⟨c,rfl⟩ := y
    refine (h c).trans ⟨?_, ?_⟩
    · rintro ⟨d,rfl⟩; exact ⟨⟨d,rfl⟩,rfl⟩
    · rintro ⟨z,e⟩; exact ⟨z.1,congrArg Subtype.val e⟩
  obtain ⟨v,hv⟩ := Web.exists_lift u hu p (fun b z => (H _ _).mpr ⟨z,rfl⟩)
  refine ⟨_,_,i,hi,hs,v.iso (fun b => ⟨?_,?_⟩),hv⟩
  · intro x y e
    have : p.app b x = p.app b y := by rw [← hv]; exact congrArg (u.app b) e
    exact Subtype.ext ((RingHom.cancel_right hs).mp (congrArg Subtype.val this))
  · intro x
    obtain ⟨z,hz⟩ := (H b _).mp ⟨x,rfl⟩
    rw [← hv] at hz
    exact ⟨z,hu b hz⟩

lemma webMap_bijective_iff {g : R →+* T} (hg : g.IsEtCover)
    (i : S →+* T) (h : i.comp f = g) :
    Bijective (webMap i) ↔ IsIso (hf.webHom hg i h) := by
  subst g
  rw [Web.Hom.isIso_iff]
  constructor
  · rintro ⟨inj,surj⟩ b
    constructor
    · intro x y e
      exact Subtype.ext (inj (congrArg Subtype.val e))
    · intro y
      obtain ⟨x,hx⟩ := surj y.1
      exact ⟨⟨x,(congrArg (·.comp f) hx).trans y.2⟩,Subtype.ext hx⟩
  · intro h
    constructor
    · intro x y e
      exact congrArg Subtype.val ((h _).1
        (a₁ := ⟨x,congrArg (·.comp f) e⟩) (a₂ := ⟨y,rfl⟩) (Subtype.ext e))
    · intro y
      obtain ⟨x,hx⟩ := (h _).2 ⟨y,rfl⟩
      exact ⟨x.1,congrArg Subtype.val hx⟩

lemma bijective_of_isIso (hr : Ardy R) {g : R →+* T} (hg : g.IsEtCover)
    (i : S →+* T) (h : i.comp f = g) (e : IsIso (hf.webHom hg i h)) :
    Bijective i := by
  subst g
  exact (hr.of_etale hf.etale).etale_bijective (hg.of_comp hf).etale
    ((hf.webMap_bijective_iff hg i rfl).mpr e)

lemma bijective_of_unit (hr : Ardy R) (e : hf.web ≅ Web.const R Unit) : Bijective f := by
  apply hr.etale_bijective hf.etale
  constructor
  · intro x y h
    exact congrArg Subtype.val ((Web.iso_bijective e _).1
      (a₁ := ⟨x,h⟩) (a₂ := ⟨y,rfl⟩) rfl)
  · intro b
    exact ⟨_,(e.inv.app b ()).2⟩

lemma section_algebraic (hr : Ardy R) (s : hf.web.Section) :
    ∃ j : S →+* R, j.comp f = .id R ∧ ∀ b, (s.app b).1 = b.comp j := by
  obtain ⟨T,_,i,hi,-,e,he⟩ :=
    hf.subobject hr (Web.constDesc fun _ : Unit => s) (fun _ _ _ _ => rfl)
  let iso := RingEquiv.ofBijective _ ((hi.comp hf).bijective_of_unit hr e)
  let k := iso.symm.toRingHom
  have hk : k.comp (i.comp f) = .id R :=
    DFunLike.ext _ _ iso.symm_apply_apply
  refine ⟨k.comp i,hk,fun b => ?_⟩
  let x : (hi.comp hf).web.F b := ⟨b.comp k,congrArg b.comp hk⟩
  exact congrArg (fun u : (hi.comp hf).web ⟶ hf.web => (Web.Hom.app u b x).1) he

lemma bc_section_algebraic (ht : Ardy T) (i : R →+* T) (s : (hf.web.bc i).Section) :
    ∃ k : S →+* T, k.comp f = i ∧ ∀ c, (s.app c).1 = c.comp k := by
  obtain ⟨_,_,j,g,sq⟩ := RingPushout.exists_ET f i
  let e := hf.webPushout sq
  obtain ⟨l,hl,h⟩ := (sq.isEtCover hf).section_algebraic ht (s.map e.inv)
  refine ⟨l.comp j,by rw [RingHom.comp_assoc,sq.comm,← RingHom.comp_assoc,hl,RingHom.id_comp], fun c => ?_⟩
  have hc := congrArg Subtype.val (Web.hom_inv_app e.symm c (s.app c)).symm
  exact hc.trans (congrArg (·.comp j) (h c))

lemma webHom_full (hr : Ardy R) {g : R →+* T} (hg : g.IsEtCover)
    (u : hg.web ⟶ hf.web) :
    ∃ (i : S →+* T) (h : i.comp f = g), u = hf.webHom hg i h := by
  obtain ⟨i,hi,h⟩ := hf.bc_section_algebraic (hr.of_etale hg.etale) g
    (hg.taut.map (u.bc g))
  refine ⟨i,hi,Web.hom_ext ?_⟩
  rintro _ ⟨c,rfl⟩
  exact Subtype.ext (h c)

lemma webHom_faithful (hr : Ardy R) {g : R →+* T} (hg : g.IsEtCover)
    {i j : S →+* T} {hi : i.comp f = g} {hj : j.comp f = g}
    (e : hf.webHom hg i hi = hf.webHom hg j hj) : i = j :=
  (hr.of_etale hg.etale).hom_ext (fun x =>
    congrArg (fun u : hg.web ⟶ hf.web => (u.app _ ⟨x,rfl⟩).1) e)

end RingHom.IsEtCover

namespace BSD.Plate.Web

lemma Representable.of_injective (h : X.Representable) (hr : Ardy R)
    (u : Y ⟶ X) (hu : ∀ b, Injective (u.app b)) :
    Y.Representable := by
  obtain ⟨_,_,_,hf,⟨e⟩⟩ := h
  obtain ⟨_,_,_,hi,-,v,-⟩ := hf.subobject hr (u ≫ e.hom)
    (fun b => (iso_bijective e b).1.comp (hu b))
  exact ⟨_,_,_,hi.comp hf,⟨v.symm⟩⟩

lemma Representable.sub (h : X.Representable) (hr : Ardy R)
    {P} (hp : X.Stable P) : (Web.sub hp).Representable :=
  h.of_injective hr (subι hp) (fun _ => Subtype.val_injective)

end BSD.Plate.Web

end OAI.NumberTheory.BirchSwinnertonDyer
