module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Point

/-!
# Linear families

Modules functorial in points with arbitrary test ring. Basic examples
are vector bundles and relative spaces of sections.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]
variable {ι κ : Type}
variable {U : Type} [CommRing U]

namespace LinFam

-- Bundle the law propositions separately for defeq performance.
variable (obj : ∀ {R : Type} [CommRing R], FiberPt Y R → Type 1)
  [∀ {R} [CommRing R] (q : FiberPt Y R), AddCommGroup (obj q)]
  [∀ {R} [CommRing R] (q : FiberPt Y R), Module R (obj q)]
  (map : ∀ {R S} [CommRing R] [CommRing S] (q : FiberPt Y R) (f : R →+* S),
    obj q →ₛₗ[f] obj (q.map f))

abbrev IdLaw := ∀ {R} [CommRing R] (q : FiberPt Y R) (x : obj q), map q (.id R) x = x
abbrev CompLaw := ∀ {R S U} [CommRing R] [CommRing S] [CommRing U]
    (q : FiberPt Y R) (f : R →+* S) (g : S →+* U) (x : obj q),
    map q (g.comp f) x = map (q.map f) g (map q f x)

end LinFam

/-- Module-valued functor on ring-valued points of `Y`. -/
structure LinFam (Y : Space A) where
  obj : ∀ {R : Type} [CommRing R], FiberPt Y R → Type 1
  [add : ∀ {R} [CommRing R] (q : FiberPt Y R), AddCommGroup (obj q)]
  [module : ∀ {R} [CommRing R] (q : FiberPt Y R), Module R (obj q)]
  map : ∀ {R S} [CommRing R] [CommRing S] (q : FiberPt Y R) (f : R →+* S),
    obj q →ₛₗ[f] obj (q.map f)
  map_id : LinFam.IdLaw obj map
  map_comp : LinFam.CompLaw obj map

namespace LinFam

instance : CoeFun (LinFam Y) (fun _ => ∀ {R} [CommRing R], FiberPt Y R → Type 1) := ⟨obj⟩

attribute [instance] add module

variable (M N P : LinFam Y)
variable {q : FiberPt Y R} {p : FiberPt Y S} {r : FiberPt Y U}

/-- Transport into a preferred target. -/
def mapTo (f : R →+* S) (h : q.map f = p) : M q →ₛₗ[f] M p :=
  h ▸ M.map q f

lemma mapTo_comp (f : R →+* S) (g : S →+* U)
    (hf : q.map f = p) (hg : p.map g = r)
    (e : q.map (g.comp f) = r) (x : M q) :
    M.mapTo (g.comp f) e x = M.mapTo g hg (M.mapTo f hf x) := by
  subst p; subst r
  exact M.map_comp q f g x

lemma mapTo_congr (f g : R →+* S) (hf : q.map f = p) (hg : q.map g = p)
    (e : f = g) (x : M q) :
    M.mapTo f hf x = M.mapTo g hg x := by
  subst f; rfl

lemma mapTo_mapTo (f : R →+* S) (g : S →+* U)
    (hf : q.map f = p) (hg : p.map g = r) (x : M q) :
    M.mapTo g hg (M.mapTo f hf x) =
      M.mapTo (g.comp f) (show q.map _ = r by subst p; subst r; rfl) x :=
  (M.mapTo_comp f g hf hg _ x).symm

/-- Reindex. -/
def pull (a : X ⟶ Y) : LinFam X where
  obj q := M (q.post a)
  map q := M.map (q.post a)
  map_id q := M.map_id (q.post a)
  map_comp q := M.map_comp (q.post a)

/-- Fiberwise linear natural transformation. -/
structure Hom where
  app : ∀ {R} [CommRing R] (q : FiberPt Y R), M q →ₗ[R] N q
  natural : ∀ {R S} [CommRing R] [CommRing S]
    (q : FiberPt Y R) (f : R →+* S) (x : M q),
    N.map q f (app q x) = app (q.map f) (M.map q f x)

/-- Fiberwise linear natural equivalence. -/
structure Iso where
  app : ∀ {R} [CommRing R] (q : FiberPt Y R), M q ≃ₗ[R] N q
  natural : ∀ {R S} [CommRing R] [CommRing S]
    (q : FiberPt Y R) (f : R →+* S) (x : M q),
    N.map q f (app q x) = app (q.map f) (M.map q f x)

def Hom.id : Hom M M where
  app _ := .id
  natural _ _ _ := rfl

def Iso.refl : Iso M M where
  app _ := .refl _ _
  natural _ _ _ := rfl

variable {M N P}

lemma Hom.ext (u v : Hom M N)
    (h : ∀ {R} [CommRing R] (q : FiberPt Y R) (x : M q), u.app q x = v.app q x) :
    u = v := by
  cases u; cases v
  congr
  funext
  exact LinearMap.ext (h _)

lemma Hom.naturalTo (u : Hom M N) (f : R →+* S) (e : q.map f = p) (x : M q) :
    N.mapTo f e (u.app q x) = u.app p (M.mapTo f e x) := by
  subst p
  exact u.natural q f x

def Hom.comp (v : Hom N P) (u : Hom M N) : Hom M P where
  app q := v.app q ∘ₗ u.app q
  natural q f x := by rw [LinearMap.comp_apply, v.natural, u.natural]; rfl

def Iso.trans (u : Iso M N) (v : Iso N P) : Iso M P where
  app q := (u.app q).trans (v.app q)
  natural q f x := by rw [LinearEquiv.trans_apply, v.natural, u.natural]; rfl

def Hom.pull (u : Hom M N) (a : X ⟶ Y) : Hom (M.pull a) (N.pull a) where
  app q := u.app (q.post a)
  natural q := u.natural (q.post a)

def Iso.pull (u : Iso M N) (a : X ⟶ Y) : Iso (M.pull a) (N.pull a) where
  app q := u.app (q.post a)
  natural q := u.natural (q.post a)

def Iso.symm (u : Iso M N) : Iso N M where
  app q := (u.app q).symm
  natural q f x := by
    apply (u.app (q.map f)).injective
    rw [← u.natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def Iso.hom (u : Iso M N) : Hom M N where
  app q := (u.app q).toLinearMap
  natural := u.natural

def Iso.inv (u : Iso M N) : Hom N M := u.symm.hom

def Hom.toIso (u : Hom M N)
    (h : ∀ {R} [CommRing R] (q : FiberPt Y R), Function.Bijective (u.app q)) :
    Iso M N where
  app q := .ofBijective _ (h q)
  natural := u.natural

end LinFam

variable {n : Type} [Fintype n] [DecidableEq n]
variable {V : Bundle Y m} {W : Bundle Y n} {a : Matrix n m Y.Fn}

lemma FiberPt.ev_mem (q : FiberPt Y R) (ha : a ∈ V.hom W) :
    a.map q.ev ∈ (q.vb V).hom (q.vb W) :=
  (Bundle.comap_mem q.y (Bundle.extend_mem q.φ ha) : _)

namespace Bundle

/-- Family of fibers. -/
def fam (V : Bundle Y m) : LinFam Y where
  obj q := (q.vb V).sects
  map q f := (q.vb V).Γbase f
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl

lemma pull_fam (V : Bundle Y m) (a : X ⟶ Y) :
    (V.pull a).fam = V.fam.pull a := rfl

def famMap (ha : a ∈ V.hom W) : V.fam.Hom W.fam where
  app q := Γmap (q.ev_mem ha)
  natural q f s := Subtype.ext
    (Matrix.map_mul (f := (pt _).extend f) (L := a.map q.ev) (M := s.val) : _)

lemma famMap_val (ha : a ∈ V.hom W) (q : FiberPt Y R) (s : (q.vb V).sects) :
    ((famMap ha).app q s).val = a.map q.ev * s.val := rfl

end Bundle

variable {L : Line (T.prod Y)} {e : Matrix Unit m (T.prod Y).Fn}

namespace Line

def sectionMap (L : Line (T.prod Y)) (q : FiberPt Y R) (f : R →+* S) :
    (q.fiber L).sects →ₛₗ[f] ((q.map f).fiber L).sects where
  toFun s := ⟨(T.base q.φ).extend f s.val, (q.fiber L).extend_mem f s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Sections as the parameter varies. -/
def sectionFam (L : Line (T.prod Y)) : LinFam Y where
  obj q := (q.fiber L).sects
  map q f := L.sectionMap q f
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl

lemma pull_sectionFam (L : Line (T.prod Y)) (a : X ⟶ Y) :
    (L.pull (Hom.prod (𝟙 T) a)).sectionFam = L.sectionFam.pull a := rfl

/-- Natural map induced by a row. -/
def rowHom (he : e ∈ (V.pull (snd T Y)).hom L.bundle) :
    V.fam.Hom L.sectionFam where
  app q := q.pushEval he
  natural q f s := by
    have h := Matrix.map_mul (f := (T.base q.φ).extend f) (L := e.map (q.spec T))
      (M := s.val.map (toPt (T.base q.φ)).comap)
    exact Subtype.ext ((Matrix.ext_iff.mpr h) () ())

lemma rowHom_val (he : e ∈ (V.pull (snd T Y)).hom L.bundle)
    (q : FiberPt Y R) (s : (q.vb V).sects) :
    ((rowHom he).app q s).val =
      (e.map (q.spec T) * s.val.map (toPt (T.base q.φ)).comap) () () := rfl

def rowTarget (L : Line (T.prod Y)) (q : FiberPt (T.prod Y) R) :
    ((q.post (snd T Y)).fiber L).sects →ₗ[R] (q.vb L.bundle).sects where
  toFun s :=
    (((q.post (snd T Y)).fiber L).pull (q.post (fst T Y)).y).sectsEquiv
      ⟨_, ((q.post (snd T Y)).fiber L).comap_mem _ s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation at the variable point. -/
def evalHom (L : Line (T.prod Y)) :
    (L.sectionFam.pull (snd T Y)).Hom L.bundle.fam where
  app q := rowTarget L q
  natural _ _ _ := rfl

lemma evalHom_val (L : Line (T.prod Y)) (q : FiberPt (T.prod Y) R)
    (s : ((q.post (snd T Y)).fiber L).sects) :
    ((evalHom L).app q s).val () () = (q.post (fst T Y)).y.comap s.val := rfl

end Line

/-- A relative row realizes the section family. -/
def RelRow.iso (h : RelRow L V e) : V.fam.Iso L.sectionFam :=
  (Line.rowHom h.mem).toIso h.bijective

end OAI.NumberTheory.BSD.RADCOM.AG
