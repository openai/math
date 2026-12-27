module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Archive
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Decoding archive arrows and connecting morphisms

We give an explicit sign check. This works for any natural choice of
connecting morphisms `d` for short exact sequences of complexes, with
values in functors F,G inverting quasi-isomorphisms, F additive.
For instance:

* Degree i connecting for ordinary cohomology,
* Or the boundary morphism in the actual derived category.

For a valid roof on loop(Y) to X, decode by:

* **minus** d for loop(Y) → fiber(id) → Y;
* then through the roof, inverting the middle arrow.

`decode_boundary` verifies that this gives d on SESs in ordinary archives.
`agrees` says: archive matching gives recovery of all arrows and connectings
simultaneously, by decoding all roofs of the matched archive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay


attribute [local instance] Abelian.hasFiniteBiproducts
open Category Preadditive CochainComplex.mappingFiber

variable {D T E : Type*} [Category* D] [Abelian D] [Category* T] [Category* E] [Preadditive E]

private lemma glue {X Y Z U V : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ U} {k : U ⟶ V}
    (s : IsSES f g) (t : IsSES h k) (a : Y ⟶ U) (b : Z ⟶ V)
    (w : f ≫ a = h) (v : a ≫ k = g ≫ b) :
    IsSES (biprod.lift g a) (biprod.desc (-b) k) := by
  have := t.mono
  have := s.epi
  have := t.epi
  refine ⟨ExactPair.of_comp_eq_zero (by rw [biprod.lift_desc, v, comp_neg, neg_add_cancel]) ?_,
    mono_of_cancel_zero _ ?_, epi_of_epi_fac (biprod.inr_desc ..)⟩
  · intro A B x y hx hy
    have e : g ≫ biprod.inl ≫ y + a ≫ biprod.inr ≫ y = 0 := by
      rw [← id_comp y, ← biprod.total] at hy
      simpa [-biprod.total] using hy
    have z : h ≫ biprod.inr ≫ y = 0 := by
      simpa [s.zero_assoc, reassoc_of% w] using f ≫= e
    let d := t.desc _ z
    have hd : k ≫ d = biprod.inr ≫ y := t.g_desc ..
    have ey : biprod.desc (-b) k ≫ d = y := by
      ext
      · rw [biprod.inl_desc_assoc, neg_comp, ← cancel_epi g, comp_neg,
          ← assoc, ← v, assoc, hd]
        exact (eq_neg_of_add_eq_zero_left e).symm
      · rw [biprod.inr_desc_assoc, hd]
    rw [← ey, ← assoc, hx, zero_comp]
  · intro A x hx
    have z : x ≫ g = 0 := by simpa using hx =≫ biprod.fst
    have q : s.lift x z = 0 := by
      rw [← cancel_mono h, ← w, s.lift_f_assoc]
      simpa using hx =≫ biprod.snd
    simpa [q] using (s.lift_f x z).symm

variable {X Y Z U V : CochainComplex D ℤ} {x y : T}

/-- Any functor inverting quasi-isomorphisms. -/
structure Eye (D E : Type*) [Category* D] [Abelian D] [Category* E] where
  F : CochainComplex D ℤ ⥤ E
  inverts {X Y : CochainComplex D ℤ} {f : X ⟶ Y} (h : QuasiIso f) : IsIso (F.map f)

def Eye.then (P : Eye D E) (S : E ⥤ E) : Eye D E where
  F := P.F ⋙ S
  inverts {A B f} h := by
    have := P.inverts h
    exact (inferInstance : IsIso (S.map (P.F.map f)))

/-- Natural connecting morphisms. -/
structure Delta (P Q : Eye D E) where
  [add : P.F.Additive]
  δ {X Y Z : CochainComplex D ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g) :
    P.F.obj Z ⟶ Q.F.obj X
  nat {X Y Z X' Y' Z' : CochainComplex D ℤ}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (s : IsSES f g) (t : IsSES f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) :
    δ s ≫ Q.F.map a = P.F.map c ≫ δ t

namespace Delta

variable {P Q : Eye D E} (d : Delta P Q)

def atLoop (Z : CochainComplex D ℤ) : P.F.obj Z ⟶ Q.F.obj (loop Z) :=
  d.δ (ses (𝟙 Z))

@[reassoc] lemma atLoop_nat (f : X ⟶ Y) :
    d.atLoop X ≫ Q.F.map (loopMap f) = P.F.map f ≫ d.atLoop Y :=
  d.nat _ _ _ _ _ (loopMap_ι (𝟙 X) (𝟙 Y) f f (by simp)) (map_π ..)

lemma toLoop (g : Y ⟶ Z) :
    d.δ (ses g) = P.F.map g ≫ d.atLoop Z := by
  have := d.nat (ses g) (ses (𝟙 Z)) _ _ _
    (loopMap_ι g (𝟙 Z) g (𝟙 Z) rfl) (map_π ..)
  simpa only [atLoop, loopMap, mappingFiber.map_id, Q.F.map_id, comp_id] using this

/-- The rotated last arrow (mathlib triangle sign in the derived instance). -/
def last (g : Y ⟶ Z) : P.F.obj Z ⟶ Q.F.obj (mappingFiber g) :=
  -(d.atLoop Z ≫ Q.F.map (ι g))

lemma last_nat (g : Y ⟶ Z) (g' : U ⟶ V)
    (a : Y ⟶ U) (b : Z ⟶ V) (h : a ≫ g' = g ≫ b) :
    d.last g ≫ Q.F.map (map g g' a b h) =
      P.F.map b ≫ d.last g' := by
  simp only [last, neg_comp, comp_neg, assoc]
  rw [← Q.F.map_comp, ← loopMap_ι, Q.F.map_comp, atLoop_nat_assoc]

lemma sign {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g) :
    d.δ s ≫ Q.F.map (kernelMap _ _ s.zero) = d.last g := by
  let j := 𝟙 Z
  let t := map g j g j rfl
  have w : ι g ≫ t = ι j := by
    simp [ι, t, j, ← mappingFiber.map_comp]
  have m := glue (ses g) (ses j) t g w (map_π ..)
  have a := d.nat s m (kernelMap _ _ s.zero) biprod.inl (-j) (by
    apply biprod.hom_ext
    · simp
    · simpa using (ses_kernelMap f g s).zero) (by simp [j])
  have b := d.nat (ses j) m (ι g) biprod.inr j (by
    apply biprod.hom_ext
    · simpa using (ses g).zero
    · simpa using w) (by simp [j])
  have := d.add
  rw [a, P.F.map_neg, neg_comp, ← b]
  rfl


end Delta

namespace Eye

variable (P : Eye D E)

omit [Preadditive E]

/-- Invert a valid roof. -/
def val (r : Roof X Y) (h : r.Valid) : P.F.obj X ⟶ P.F.obj Y :=
  have := P.inverts h
  P.F.map r.f ≫ inv (P.F.map r.q) ≫ P.F.map r.g

lemma val_rel {r : Roof X Y} {r' : Roof U V} (h : r.Valid) (h' : r'.Valid)
    {a : X ⟶ U} {b : Y ⟶ V} (w : r.Rel r' a b) :
    P.val r h ≫ P.F.map b = P.F.map a ≫ P.val r' h' := by
  have := P.inverts h
  have := P.inverts h'
  obtain ⟨m,n,_,_,wf,wq,wg⟩ := w
  simp only [val, assoc]
  rw [← P.F.map_comp, wg, P.F.map_comp, ← P.F.map_comp_assoc a, ← wf]
  rw [P.F.map_comp_assoc]
  congr 1
  rw [IsIso.inv_comp_eq, ← P.F.map_comp_assoc r.q, wq]
  simp

lemma val_arrow (A : ChDiagram T D) (a : x ⟶ y) :
    P.val ((archive A).arrow a) (archive_arrow_valid A a) = P.F.map (A.map a) := by
  simp [val, archive, arrowRoof]

end Eye

namespace Delta

variable {P Q : Eye D E} (d : Delta P Q)

/-- Decode a valid boundary roof. -/
def decode (r : Roof (loop Y) X) (h : r.Valid) : P.F.obj Y ⟶ Q.F.obj X :=
  -(d.atLoop Y ≫ Q.val r h)

lemma decode_rel {r : Roof (loop Y) X} {r' : Roof (loop V) U}
    (h : r.Valid) (h' : r'.Valid)
    {a : Y ⟶ V} {b : X ⟶ U} (w : r.Rel r' (loopMap a) b) :
    d.decode r h ≫ Q.F.map b = P.F.map a ≫ d.decode r' h' := by
  rw [decode, decode, neg_comp, comp_neg, assoc, Q.val_rel h h' w, d.atLoop_nat_assoc]

set_option backward.isDefEq.respectTransparency false in
lemma decode_boundary (A : ChDiagram T D) (s : Panel T x y) (h : s.SES A) :
    d.decode ((archive A).boundary s) (archive_boundary_valid A s h) = d.δ h.2 := by
  let k := kernelMap _ _ h.2.zero
  let r := (archive A).boundary s
  obtain ⟨ef,_,eq⟩ := s.standard A h
  have := Q.inverts (archive_boundary_valid A s h)
  have := Q.inverts (quasiIso_kernelMap _ _ h.2)
  rw [← cancel_mono (Q.F.map k)]
  change (-(d.atLoop (A.obj y) ≫ Q.F.map r.f ≫
    inv (Q.F.map r.q) ≫ Q.F.map r.g)) ≫ Q.F.map k =
      d.δ h.2 ≫ Q.F.map (kernelMap _ _ h.2.zero)
  rw [sign, neg_comp, assoc, assoc, assoc,
    ← Q.F.map_comp, ← eq, IsIso.inv_hom_id, comp_id, ef]
  rfl

end Delta

namespace Archive

variable (E)

/-- A single system of isomorphisms on archive objects under each eye,
compatible with postcomposition (e.g. shift by +1), and intertwining
all decoded arrows and connecting maps between valid roofs. -/
structure Agreement (A B : Archive T D) where
  atObj (P : Eye D E) (x : T) : P.F.obj (A.obj x) ≅ P.F.obj (B.obj x)
  consistent (P : Eye D E) (S : E ⥤ E) (x : T) :
    atObj (P.then S) x = S.mapIso (atObj P x)
  arrow (P : Eye D E) {x y : T} (f : x ⟶ y) (h : (A.arrow f).Valid) (h' : (B.arrow f).Valid) :
    P.val (A.arrow f) h ≫ (atObj P y).hom =
      (atObj P x).hom ≫ P.val (B.arrow f) h'
  boundary {P Q : Eye D E} (d : Delta P Q)
    {x y : T} (s : Panel T x y) (h : (A.boundary s).Valid) (h' : (B.boundary s).Valid) :
    d.decode (A.boundary s) h ≫ (atObj Q x).hom =
      (atObj P y).hom ≫ d.decode (B.boundary s) h'

variable {A B : Archive T D}

theorem Same.agrees (s : Same A B) : Nonempty (Agreement E A B) := by
  induction s with
  | step f hf arr bd =>
    refine ⟨{
      atObj := fun P x ↦
        have := P.inverts (hf x)
        asIso (P.F.map (f x))
      consistent := fun _ _ _ ↦ Iso.ext rfl
      arrow := fun P {_ _} a _ _ ↦ P.val_rel _ _ (arr a)
      boundary := fun {_ _} d {_ _} q _ _ ↦ d.decode_rel _ _ (bd q)
    }⟩
  | symm _ ih =>
    obtain ⟨p⟩ := ih
    refine ⟨⟨fun P x ↦ (p.atObj P x).symm, ?_, ?_, ?_⟩⟩
    · intro P S x
      rw [p.consistent]
      rfl
    · intro P i j f h h'
      dsimp only [Iso.symm_hom]
      rw [Iso.comp_inv_eq, assoc, p.arrow P f h' h]
      simp
    · intro _ _ d i j q h h'
      dsimp only [Iso.symm_hom]
      rw [Iso.comp_inv_eq, assoc, p.boundary d q h' h]
      simp
  | trans r _ ih jh =>
    obtain ⟨p⟩ := ih
    obtain ⟨q⟩ := jh
    refine ⟨⟨fun P x ↦ p.atObj P x ≪≫ q.atObj P x, ?_, ?_, ?_⟩⟩
    · intro P S x
      rw [p.consistent, q.consistent]
      exact Iso.ext (S.map_comp _ _).symm
    · intro P i j f h h'
      simp only [Iso.trans_hom]
      rw [← assoc, p.arrow P f h ((r.arrow f).mp h), assoc, q.arrow P f _ h', assoc]
    · intro _ _ d i j t h h'
      simp only [Iso.trans_hom]
      rw [← assoc, p.boundary d t h ((r.boundary t).mp h), assoc,
        q.boundary d t _ h', assoc]

variable {E} {L : ChDiagram T D}
  (s : Same (archive L) B) (a : Agreement E (archive L) B)

include s

lemma Same.arrow_valid (f : x ⟶ y) : (B.arrow f).Valid :=
  (s.arrow f).mp (archive_arrow_valid L f)

lemma Same.boundary_valid (q : Panel T x y) (h : q.SES L) :
    (B.boundary q).Valid :=
  (s.boundary q).mp (archive_boundary_valid L q h)

set_option backward.isDefEq.respectTransparency false

lemma Agreement.matchesArrow (P : Eye D E) (f : x ⟶ y) :
    P.F.map (L.map f) ≫ (a.atObj P y).hom =
      (a.atObj P x).hom ≫ P.val (B.arrow f) (s.arrow_valid f) := by
  rw [← P.val_arrow]
  exact a.arrow ..

lemma Agreement.matchesDelta {P Q : Eye D E} (d : Delta P Q)
    (q : Panel T x y) (h : q.SES L) :
    d.δ h.2 ≫ (a.atObj Q x).hom =
      (a.atObj P y).hom ≫ d.decode (B.boundary q) (s.boundary_valid q h) := by
  rw [← d.decode_boundary L q h]
  exact a.boundary ..

end Archive


section

/-! The same sign identity works through a functor W on complexes;
in particular says how to carry boundary roofs through a wire.
A mapped roof starts at the *mapped* loop, so in decoding, use
the SES for `id` also in *mapped* form (via precomposition). -/

variable {D' : Type*} [Category* D'] [Abelian D']
    (W : CochainComplex D ℤ ⥤ CochainComplex D' ℤ)

/-- Transfer requirements: additive, exact, respects quasi-isomorphisms. -/
structure Transfer : Prop extends Functor.Additive W where
  short {X Y Z : CochainComplex D ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    IsSES (W.map f) (W.map g)
  quasi {X Y : CochainComplex D ℤ} {f : X ⟶ Y} (h : QuasiIso f) :
    QuasiIso (W.map f)

variable {W} (t : Transfer W)

def Eye.before (P : Eye D' E) : Eye D E where
  F := W ⋙ P.F
  inverts h := P.inverts (t.quasi h)

def Delta.before {P Q : Eye D' E} (d : Delta P Q) :
    Delta (P.before t) (Q.before t) where
  add := by
    have := d.add
    have := t.toAdditive
    exact (inferInstance : (W ⋙ P.F).Additive)
  δ s := d.δ (t.short s)
  nat s v a b c hf hg := d.nat _ _ (W.map a) (W.map b) (W.map c)
    (by rw [← W.map_comp, ← W.map_comp, hf]) (by rw [← W.map_comp, ← W.map_comp, hg])


lemma transfer_map (F : D ⥤ D') [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Transfer (F.mapHomologicalComplex (.up ℤ)) where
  toAdditive := inferInstance
  short h := IsSES.of_f fun i ↦ (h.f i).map F
  quasi _ := by infer_instance

end


def hEye (D : Type*) [Category* D] [Abelian D] (i : ℤ) : Eye D D where
  F := homologyFunctor D _ i
  inverts {X Y f} _ := by
    change IsIso (homologyMap f i)
    infer_instance

def hDelta (D : Type*) [Category* D] [Abelian D] (i : ℤ) :
    Delta (hEye D i) (hEye D (i+1)) where
  add := (inferInstance : (homologyFunctor D (.up ℤ) i).Additive)
  δ s := s.δ i
  nat s t a b c hf hg := (s.δ_natural t a b c hf hg i).symm

lemma hDelta_atLoop (i : ℤ) : (hDelta D i).atLoop X = loopH X i _ rfl := rfl

lemma hDelta_last (f : X ⟶ Y) (i : ℤ) :
    (hDelta D i).last f = -δ f i := rfl

/-- Recovery of all cohomology, arrows and connectings simultaneously. -/
theorem onCohomology {A : ChDiagram T D} {B : Archive T D} (s : (archive A).Same B) :
    ∃ e : ∀ i x, (A.obj x).homology i ≅ (B.obj x).homology i,
      (∀ i {x y} (f : x ⟶ y), homologyMap (A.map f) i ≫ (e i y).hom =
        (e i x).hom ≫ (hEye D i).val (B.arrow f) (s.arrow_valid f)) ∧
      ∀ i {x y} (q : Panel T x y) (h : q.SES A), h.2.δ i ≫ (e (i+1) x).hom =
        (e i y).hom ≫ (hDelta D i).decode (B.boundary q) (s.boundary_valid q h) := by
  obtain ⟨a⟩ := s.agrees D
  exact ⟨fun i ↦ a.atObj (hEye D i),
    fun i _ _ ↦ a.matchesArrow s (hEye D i),
    fun i _ _ ↦ a.matchesDelta s (hDelta D i)⟩


/-! ### Derived specialization -/

open DerivedCategory Pretriangulated

def derivedEye (D : Type*) [Category* D] [Abelian D] [HasDerivedCategory D] :
    Eye D (DerivedCategory D) where
  F := Q
  inverts _ := by infer_instance

def derivedDelta (D : Type*) [Category* D] [Abelian D] [HasDerivedCategory D] :
    Delta (derivedEye D) ((derivedEye D).then (shiftFunctor _ (1 : ℤ))) where
  add := (inferInstance : (Q (C := D)).Additive)
  δ s := triangleOfSESδ s.shortExact
  nat s t a b c hf hg := triangleOfSESδ_naturality s.shortExact t.shortExact ⟨a,b,c,hf,hg⟩

section
variable [HasDerivedCategory D]

set_option backward.isDefEq.respectTransparency false

/-- Recovery of the derived images and of the arrow and boundary
morphisms simultaneously, in any choice of derived category
(in particular `HasDerivedCategory.standard`). -/
theorem onDerived {A : ChDiagram T D} {B : Archive T D} (s : (archive A).Same B) :
    ∃ e : ∀ x, Q.obj (A.obj x) ≅ Q.obj (B.obj x),
      (∀ {x y} (f : x ⟶ y), Q.map (A.map f) ≫ (e y).hom =
        (e x).hom ≫ (derivedEye D).val (B.arrow f) (s.arrow_valid f)) ∧
      ∀ {x y} (q : Panel T x y) (h : q.SES A),
        triangleOfSESδ h.2.shortExact ≫
          (CategoryTheory.shiftFunctor _ (1 : ℤ)).map (e x).hom =
        (e y).hom ≫ (derivedDelta D).decode (B.boundary q) (s.boundary_valid q h) := by
  obtain ⟨a⟩ := s.agrees (DerivedCategory D)
  refine ⟨a.atObj (derivedEye D), fun f ↦ a.matchesArrow s (derivedEye D) f, fun q h ↦ ?_⟩
  have p := a.matchesDelta s (derivedDelta D) q h
  rw [a.consistent] at p
  exact p
end

lemma Eye.zero (P : Eye D E) [P.F.Additive] (h : X.Acyclic) :
    IsZero (P.F.obj X) := by
  have hn : QuasiIso (0 : X ⟶ X) :=
    ⟨fun i ↦ (quasiIsoAt_iff_exactAt _ i (h i)).mpr (h i)⟩
  have := P.inverts hn
  rw [P.F.map_zero] at this
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (0 : P.F.obj X ⟶ P.F.obj X)]
  simp

namespace Transfer

variable {D' : Type*} [Category* D'] [Abelian D'] [HasDerivedCategory D']
  {W : CochainComplex D ℤ ⥤ CochainComplex D' ℤ} (t : Transfer W)

abbrev eye := (derivedEye D').before t
abbrev delta := (derivedDelta D').before t

/-- The localization triangle of g after W, in mathlib's sign convention. -/
def triangle (g : Y ⟶ Z) : Triangle (DerivedCategory D') :=
  Triangle.mk (t.eye.F.map (π g)) (t.eye.F.map g) (t.delta.last g)

set_option backward.isDefEq.respectTransparency false

lemma isoAtLoop (Z : CochainComplex D ℤ) :
    IsIso (t.delta.atLoop Z) := by
  have := triangleOfSES_distinguished (t.short (ses (𝟙 Z))).shortExact
  apply (Triangle.isZero₂_iff_isIso₃ _ this).mp
  have add : t.eye.F.Additive := t.delta.add
  exact t.eye.zero (acyclic_id Z)

/-- The displayed triangle really is distinguished. -/
lemma distinguished (g : Y ⟶ Z) :
    t.triangle g ∈ distTriang (DerivedCategory D') := by
  have m := rot_of_distTriang _ (triangleOfSES_distinguished (t.short (ses g)).shortExact)
  have := t.isoAtLoop Z
  refine isomorphic_distinguished _ m _ (Triangle.isoMk _ _
    (Iso.refl _) (Iso.refl _) (asIso (t.delta.atLoop Z)) ?_ ?_ ?_)
  · simp only [Iso.refl_hom, id_comp, comp_id]
    rfl
  · rw [Iso.refl_hom, id_comp]
    exact (t.delta.toLoop g).symm
  · rw [Iso.refl_hom, CategoryTheory.Functor.map_id, comp_id]
    change -(t.delta.atLoop Z ≫ _) = _ ≫ (- _)
    rw [comp_neg]
    rfl

end Transfer

namespace Delta

variable {D' : Type*} [Category* D'] [Abelian D']
  {P L : Eye D' E} (d : Delta P L)
  (F : D ⥤ D') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A B : CochainComplex D' ℤ}

set_option backward.isDefEq.respectTransparency false

/-- The last arrow is respected also across an exact wire comparison of fibers.
(This applies to e.g. `TriangleMore`'s `switch` at the compact vertex.) -/
lemma last_nat_wire (g : Y ⟶ Z) (g' : A ⟶ B)
    (a : (F.mapHomologicalComplex _).obj Y ⟶ A)
    (b : (F.mapHomologicalComplex _).obj Z ⟶ B)
    (h : a ≫ g' = (F.mapHomologicalComplex _).map g ≫ b) :
    (d.before (transfer_map F)).last g ≫ L.F.map (mapOver F g g' a b h) =
      P.F.map b ≫ d.last g' := by
  let W := F.mapHomologicalComplex (.up ℤ)
  let m : W.obj (loop Z) ⟶ loop B := mapOver F _ _ 0 b (by simp)
  have e : (d.before (transfer_map F)).atLoop Z ≫ L.F.map m =
      P.F.map b ≫ d.atLoop B :=
    d.nat ((transfer_map F).short (ses (𝟙 Z))) (ses (𝟙 B))
      m (mapOver F _ _ b b (by simp)) b (by
        simp [m, ι, mapOver_map, map_mapOver])
      (mapOver_π ..)
  have w : W.map (ι g) ≫ mapOver F g g' a b h = m ≫ ι g' := by
    simp [m, W, ι, map_mapOver, mapOver_map]
  rw [last, last, neg_comp, comp_neg, assoc]
  erw [← L.F.map_comp (W.map (ι g)), w, L.F.map_comp, ← assoc, e, assoc]

end Delta
end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
