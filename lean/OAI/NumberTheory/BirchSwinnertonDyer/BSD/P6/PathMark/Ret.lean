module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Locus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Projectivization

/-! # Two-map loci in a projective bundle

Open where quotient remains surjective when precomposed with each of two maps.
Given suitable frames, identify product charts here by a coordinate calculation
in terms of quotients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory

universe v u

namespace BSD.P6.PathMark
namespace VB
variable {X Y Z T : QP ℚ} {E L F : VB X}

/-- Given a map, a quotient remains surjective on the map. -/
def Hits (a : L ⟶ E) (u : Y ⟶ X) {M : VB Y} (q : E.pull u ⟶ M) : Prop :=
  Surj (a.pull u ≫ q)

theorem Hits.pull {a : L ⟶ E} {u : Y ⟶ X} {M : VB Y} {q : E.pull u ⟶ M}
    (h : Hits a u q) (v : T ⟶ Y) :
    Hits a (v ≫ u) (q.pull v) :=
  Surj.pull h v

theorem Surj.iso_iff (f : L ⟶ E) (e : E ≅ F) :
    Surj (f ≫ e.hom) ↔ Surj f :=
  ⟨fun h => by simpa using h.comp (surj e.inv), fun h => h.comp (surj _)⟩

theorem Carries.hits_iff (a : L ⟶ E) {u v : Y ⟶ X} (w : u = v)
    {M N : VB Y} {q : E.pull u ⟶ M} {r : E.pull v ⟶ N}
    (h : Carries q (E.move w) r) :
    Hits a u q ↔ Hits a v r := by
  subst v
  obtain ⟨e,k⟩ := h
  unfold Hits
  rw [← Surj.iso_iff _ e,Category.assoc,k]
  rfl

namespace Ret

/-! ### Local coordinates -/

variable {I : Type} [Finite I]
open QP

def affineQ (v : X ⟶ affine ℚ I) : (free X I).prod (one X) ⟶ one X :=
  prodDesc ((affineTuple I).pull v) (𝟙 _)

theorem affineQ_ext {v w : X ⟶ affine ℚ I}
    (h : Carries (affineQ v) (𝟙 _) (affineQ w)) : v = w := by
  obtain ⟨e,k⟩ := h
  rw [Category.id_comp] at k
  unfold affineQ at k
  have hk := congrArg (inr _ _ ≫ ·) k

  rw [← Category.assoc,inr_prodDesc,inr_prodDesc,Category.id_comp] at hk
  rw [hk,Category.comp_id] at k
  apply affineTuple_ext
  have hv := congrArg (inl _ _ ≫ ·) k
  erw [inl_prodDesc,inl_prodDesc] at hv
  exact hv

theorem affineQ_lift {M : VB X} (q : (free X I).prod (one X) ⟶ M)
    (l : M.Rank 1) (h : Surj (inr _ _ ≫ q)) :
    ∃ v, Carries (affineQ v) (𝟙 _) q := by
  have := h.isIso (fun x => (rank_one x).trans (l x).symm)
  let e := asIso (inr _ _ ≫ q)
  obtain ⟨v,k⟩ := affineTuple_lift (inl _ _ ≫ q ≫ e.inv)
  refine ⟨v,e,?_⟩
  rw [Category.id_comp,← Iso.eq_comp_inv]
  unfold affineQ
  exact in_ext (by rw [inl_prodDesc,k])
    (by rw [inr_prodDesc,← Category.assoc]; exact e.hom_inv_id.symm)

/-- Frame adapted to a. -/
structure Frame (a : L ⟶ E) (u : Y ⟶ X) (I : Type) [Finite I] where
  e : E.pull u ≅ (free Y I).prod (one Y)
  d : L.pull u ≅ one Y
  adapted : a.pull u ≫ e.hom = d.hom ≫ inr _ _

namespace Frame
variable {a : L ⟶ E} {u : Y ⟶ X}
variable (B : Frame a u I)

def eAt (s : T ⟶ Y) : E.pull (s ≫ u) ≅ (free T I).prod (one T) :=
  pullIso B.e s

def dAt (s : T ⟶ Y) : L.pull (s ≫ u) ≅ one T :=
  pullIso B.d s

def tuple (s : T ⟶ Y) (v : T ⟶ affine ℚ I) : E.pull (s ≫ u) ⟶ one T :=
  (B.eAt s).hom ≫ affineQ v

theorem hits (s : T ⟶ Y) (v : T ⟶ affine ℚ I) :
    Hits a (s ≫ u) (B.tuple s v) := by
  have h : a.pull (s ≫ u) ≫ (B.eAt s).hom = (B.dAt s).hom ≫ inr _ _ :=
    congrArg (Hom.pull · s) B.adapted
  rw [Hits,tuple,← Category.assoc,h,Category.assoc,affineQ,inr_prodDesc,Category.comp_id]
  exact surj _

theorem tuple_ext {s : T ⟶ Y} {v w : T ⟶ affine ℚ I}
    (h : Carries (B.tuple s v) (𝟙 _) (B.tuple s w)) :
    v = w := by
  obtain ⟨e,k⟩ := h
  rw [Category.id_comp,tuple,tuple,Category.assoc] at k
  exact affineQ_ext ⟨e,(cancel_epi ((pullIso B.e s).hom)).mp k⟩


theorem tuple_lift {s : T ⟶ Y} {r : T ⟶ X} (w : s ≫ u = r)
    {M : VB T} (q : E.pull r ⟶ M)
    (l : M.Rank 1) (h : Hits a r q) :
    ∃ v, Carries (B.tuple s v) (E.move w) q := by
  subst r
  have k : a.pull (s ≫ u) ≫ (B.eAt s).hom = (B.dAt s).hom ≫ inr _ _ :=
    congrArg (Hom.pull · s) B.adapted
  obtain ⟨v,d,hd⟩ := affineQ_lift ((B.eAt s).inv ≫ q) l (by
    apply Surj.of_comp (B.dAt s).hom
    rw [← Category.assoc, ← k, Category.assoc, Iso.hom_inv_id_assoc]
    exact h)
  exact ⟨v,d, by rw [tuple,Category.assoc,hd,Category.id_comp,Iso.hom_inv_id_assoc]; rfl⟩
end Frame

/-! ### Product patch -/

variable {ρ : Z ⟶ X} {M : VB Z} {p : E.pull ρ ⟶ M}

@[instance_reducible]
def openPair (a : L ⟶ E) (b : F ⟶ E) (ρ : Z ⟶ X) {M : VB Z}
    (p : E.pull ρ ⟶ M) : Aperture Z :=
  aperture (a.pull ρ ≫ p) (b.pull ρ ≫ p)

variable (P : Classifies E ρ p)
include P

theorem factors (a : L ⟶ E) (b : F ⟶ E) (t : T ⟶ Z) :
    (∃ v, v ≫ (openPair a b ρ p).ι = t) ↔
      Hits a (t ≫ ρ) (p.pull t) ∧ Hits b (t ≫ ρ) (p.pull t) := by
  rw [Aperture.factors]
  exact through_aperture P.line _ _ _

theorem lift (a : L ⟶ E) (b : F ⟶ E) (s : T ⟶ X) {N : VB T}
    (q : E.pull s ⟶ N) (l : N.Rank 1) (ha : Hits a s q) (hb : Hits b s q) :
    ∃ v, Shows E ρ p s q (v ≫ (openPair a b ρ p).ι) := by
  obtain ⟨t,h⟩ := P.lift s q l (Surj.of_comp _ ha)
  obtain ⟨v,rfl⟩ := (factors P a b t).mpr
    ⟨(h.carries.hits_iff _ _).mp ha,(h.carries.hits_iff _ _).mp hb⟩
  exact ⟨v,h⟩

open AlgebraicGeometry

variable {a : L ⟶ E}

theorem patch {x : X.space.All} (b : F ⟶ E) (u : Y ⟶ X)
    [IsOpenImmersion u.hom.scheme.left] (hx : x ∈ Set.range u.hom.allApp)
    (B : Frame a u I)
    {W : QP ℚ} (i : W ⟶ affine ℚ I) [Mono i]
    (k : ∀ {T} (s : T ⟶ Y) (v),
      Hits b _ (B.tuple s v) ↔ ∃ r, r ≫ i = v) :
    Patch ((openPair a b ρ p).ι ≫ ρ) x W := by
  let U := openPair a b ρ p
  obtain ⟨g,hg⟩ := lift P a b _ (B.tuple (prodFst Y W) (prodSnd _ _ ≫ i))
    (one_rank _) (B.hits _ _) ((k _ _).mpr ⟨_,rfl⟩)
  refine ⟨Y,u,g,inferInstance,hx,pb_of_pullback (fiberSmooth' _ _ inferInstance) ?_⟩
  have h {T} (s : T ⟶ Y) (v : T ⟶ W) :
      Shows E ρ p (s ≫ u) (B.tuple s (v ≫ i)) ((QP.prodLift s v ≫ g) ≫ U.ι) :=
    hg.pull (QP.prodLift s v)
  have e {T} (s : T ⟶ Y) (v w : T ⟶ W)
      (z : QP.prodLift s v ≫ g = QP.prodLift s w ≫ g) : v = w := by
    apply (cancel_mono i).mp ∘ B.tuple_ext (s := s)
    have hv := h s v
    rw [z] at hv
    exact Carries.cancel_right hv.carries (h s w).carries
  refine .mk' hg.base ?_ ?_
  · intro T m n r t
    refine QP.prod_ext t (e (m ≫ prodFst _ _) _ _ (r.trans ?_))
    rw [t]
    rfl
  · intro T t s w
    obtain ⟨ha,hb⟩ := (factors P a b (t ≫ U.ι)).mp ⟨t,rfl⟩
    obtain ⟨v,hv⟩ := B.tuple_lift w.symm (p.pull (t ≫ U.ι)) (P.line.pull _) ha
    obtain ⟨r,rfl⟩ := (k s v).mp ((hv.hits_iff _ _).mpr hb)
    exact ⟨QP.prodLift s r,(cancel_mono U.ι).mp ((h s r).unique P ⟨w.symm,hv⟩),rfl⟩

theorem patch_single {x : X.space.All} (u : Y ⟶ X)
    [IsOpenImmersion u.hom.scheme.left] (hx : x ∈ Set.range u.hom.allApp)
    (B : Frame a u I) :
    Patch ((openPair a a ρ p).ι ≫ ρ) x (affine ℚ I) :=
  patch P a u hx B (𝟙 _) fun _ _ => iff_of_true (B.hits _ _) ⟨_,rfl⟩

omit P in
theorem gen_locallyProd (l : L.Rank 1)
    {p : ((free X I).prod L).pull ρ ⟶ M} (P : Classifies _ ρ p) :
    LocallyProd ((openPair (inr _ _) (inl _ _) ρ p).ι ≫ ρ) (punctured I) := by
  refine locallyProd_test fun x => ?_
  obtain ⟨c,hc,⟨e⟩⟩ := l.trivialize x
  let u := X.chartι c
  let B : Frame (inr (free X I) L) u I :=
    ⟨prodIso (.refl (free _ I)) e,e,inr_prod (𝟙 (free _ I)) e.hom⟩
  refine patch P _ u (chart_hit hc) B (puncturedι I) ?_
  intro T s v
  have g : (inl (free X I) L).pull (s ≫ u) ≫ (B.eAt s).hom = inl _ _ :=
    congrArg (Hom.pull · s) (inl_prod (𝟙 (free _ I)) e.hom)
  rw [punctured_factor, Hits,Frame.tuple,← Category.assoc,g, affineQ,inl_prodDesc]
end Ret
end VB

namespace VRep

variable {C : Type u} [Category.{v} C] {X Y : C ⥤ QP ℚ} {E F L : VRep X}

theorem Surj.isIso {q : E ⟶ F} (s : Surj q) {r}
    (a : E.Rank r) (b : F.Rank r) : IsIso q := by
  have h i : IsIso (q.app i) := (s i).isIso (fun x => (a i x).trans (b i x).symm)
  exact VRep.isIso q h

namespace Ret
variable (a : L ⟶ E) (b : F ⟶ E)

/-- The open subfamily in `E.P`. -/
def A : QP.Apertures E.P :=
  aperture (a.pull E.π ≫ E.quot) (b.pull E.π ≫ E.quot)

abbrev space : C ⥤ QP ℚ := (A a b).space
abbrev ι : space a b ⟶ E.P := (A a b).ι

def π : space a b ⟶ X := ι a b ≫ E.π

def first : L.pull (π a b) ⟶ E.hyper.pull (ι a b) :=
  a.pull _ ≫ E.quot.pull _

def second : F.pull (π a b) ⟶ E.hyper.pull (ι a b) :=
  b.pull _ ≫ E.quot.pull _

theorem surj (i) :
    VB.Surj ((first a b).app i) ∧ VB.Surj ((second a b).app i) :=
  (VB.Ret.factors (E.classifies i) (a.app i) (b.app i) ((ι a b).app i)).mp
    ⟨𝟙 _,rfl⟩

theorem iso_first (l : L.Rank 1) : IsIso (first a b) :=
  Surj.isIso (fun i => (surj a b i).1) (l.pull _) (E.hyper_rank.pull _)

theorem lift (u : Y ⟶ X) {M : VRep Y} (q : E.pull u ⟶ M) (m : M.Rank 1)
    (ha : Surj (a.pull u ≫ q)) (hb : Surj (b.pull u ≫ q)) :
    ∃ v, Shows E E.π E.quot u q (v ≫ ι a b) := by
  obtain ⟨t,h⟩ := E.classifies.lift u q m (fun i => VB.Surj.of_comp _ (ha i))
  obtain ⟨v,rfl⟩ := (A a b).factors t fun i =>
    (VB.through_aperture (E.hyper_rank i) _ _ _).mpr
      ⟨((h i).carries.hits_iff _ _).mp (ha i),
       ((h i).carries.hits_iff _ _).mp (hb i)⟩
  exact ⟨v,h⟩

end Ret

open CategoryTheory.Preadditive

def prodDesc (f : E ⟶ L) (g : F ⟶ L) : E.prod F ⟶ L :=
  (fst _ _ ≫ f) + (snd _ _ ≫ g)

theorem inl_prodDesc (f : E ⟶ L) (g : F ⟶ L) :
    inl _ _ ≫ prodDesc f g = f := by
  rw [prodDesc,comp_add,← Category.assoc,inl_fst,← Category.assoc,inl_snd]; simp

theorem inr_prodDesc (f : E ⟶ L) (g : F ⟶ L) :
    inr _ _ ≫ prodDesc f g = g := by
  rw [prodDesc,comp_add,← Category.assoc,inr_fst,← Category.assoc,inr_snd]; simp

theorem prodDesc_app (f : E ⟶ L) (g : F ⟶ L) (i) :
    (prodDesc f g).app i = VB.prodDesc (f.app i) (g.app i) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep
