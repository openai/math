module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Tray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.MapIso


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section
namespace BSD.P4.Annulus.Tray

universe v u

open _root_.CategoryTheory CategoryTheory Category Preadditive Weft P5.Delta

variable {D : Type*} [Category* D] [Preadditive D]
variable {p : ℕ} {X Y Z : Tray D p}
variable {E : Type u} [Category.{v} E] [Abelian E]

/-- A test inverts p powers. -/
public def Free (p : ℕ) (T : D ⥤ E) : Prop :=
  ∀ A k, IsIso (p ^ (k : ℕ) • 𝟙 (T.obj A))

section

variable {T : D ⥤ E} (t : Free p T)

omit [Preadditive D] in
include t in
private lemma cancel (k : ℕ) {L M : D} {u v : T.obj L ⟶ T.obj M}
    (h : p^k • u = p^k • v) : u = v := by
  have := t L k
  rw [← cancel_epi (p^k • 𝟙 (T.obj L)), nsmul_comp, nsmul_comp,
    id_comp, id_comp, h]

variable [T.Additive]

include t in
private lemma after (f : X ⟶ Y) :
    ∃ u : T.obj X.lat ⟶ T.obj Y.lat,
      ∀ k a, Lifts (view.map f) k a → T.map a = p^k • u := by
  obtain ⟨l,b,hb⟩ := carry f
  have := t X.lat l
  refine ⟨inv (p^l • 𝟙 _) ≫ T.map b, fun k a ha => ?_⟩
  have w := hb.higher k
  rw [add_comm] at w
  apply cancel t l
  rw [← Functor.map_nsmul, (ha.higher l).unique w, Functor.map_nsmul,
    smul_comm (p^l) (p^k)]
  congr 1
  rw [← id_comp (inv _ ≫ _), ← nsmul_comp, IsIso.hom_inv_id_assoc]

private def pass (f : X ⟶ Y) := (after t f).choose

private lemma pass_lift {f : X ⟶ Y} {k a} (ha : Lifts (view.map f) k a) :
    T.map a = p^k • pass t f := (after t f).choose_spec k a ha

@[instance_reducible] private def sieve : Tray D p ⥤ E where
  obj X := T.obj X.lat
  map := pass t
  map_id X := by
    have := pass_lift t (f := 𝟙 X) (Lifts.ident X 0)
    simpa using this.symm
  map_comp f g := by
    obtain ⟨k,a,h⟩ := carry f
    obtain ⟨l,b,s⟩ := carry g
    refine cancel t (l+k) ?_
    rw [← pass_lift t (f := f ≫ g) (h.comp s), T.map_comp,
      pass_lift t h, pass_lift t s, comp_nsmul, nsmul_comp, pow_add, mul_smul]

private lemma rule {f : X ⟶ Y} {k a} (ha : Lifts (view.map f) k a) :
    T.map a = p^k • (sieve t).map f := pass_lift t ha

private instance : (sieve t).Additive where
  map_add {X Y} f g := by
    obtain ⟨k,a,b,h,s⟩ := (carry f).both (carry g)
    refine cancel t k ?_
    rw [← rule t (f := f+g) (h.add s), T.map_add, rule t h, rule t s, smul_add]

@[instance_reducible] private def warp (z : T ⟶ T) : sieve t ⟶ sieve t where
  app X := z.app X.lat
  naturality X Y f := by
    obtain ⟨k,a,h⟩ := carry f
    refine cancel t k ?_
    rw [← nsmul_comp, ← comp_nsmul (z.app _), ← rule t h, z.naturality]

end

open _root_.HomologicalComplex HomologicalComplex

private lemma model_map {A B A' B' : E} {d : A ⟶ B} {d' : A' ⟶ B'}
    {x : A ⟶ A'} {y : B ⟶ B'} [IsIso x] [IsIso y] (h : x ≫ d' = d ≫ y) :
    IsIso (Model.map d d' x y h) := by
  have h' (i) : IsIso ((Model.map d d' x y h).f i) := by
    induction i using modelInd with
    | one => exact inferInstanceAs (IsIso x)
    | two => exact inferInstanceAs (IsIso y)
    | other i r s => exact (Model.term_zero d i r s).isIso (Model.term_zero d' i r s) _
  exact Hom.isIso_of_components _

variable {V : ℤ → Tray D p}

/-- Realization under a test, landing in the tests of lattices. -/
private def vertical {T : D ⥤ E} [T.Additive] (t : Free p T) (z : T ⟶ T)
    {R : Ink V} {K : Ink (fun i => (V i).lat)} (m : Meets R K) :
    K.complex T z ≅ R.complex (sieve t) (warp t z) :=
  Hom.isoOfComponents (fun _ => .refl _) (by
    rintro i _ rfl
    rw [Iso.refl_hom, Iso.refl_hom, id_comp, comp_id, Ink.complex_d, Ink.complex_d,
      Ink.step, Ink.step, rule t (m.d₀ i), rule t (m.d₁ i), pow_zero, one_smul, one_smul]
    rfl)

/-- Restricted flow, under tests. -/
public def Floats (p : ℕ) {L M : D} {W : ℤ → D} {a b : L ⟶ M} (K : Glide W a b) : Prop :=
  ∀ {S : Type u} [Category.{v} S] [Abelian S] (T : D ⥤ S) [T.Additive],
    Free p T → ∀ z, QuasiIso (K.arrow T z)

private lemma transfer {r s : X ⟶ Y} {a b : X.lat ⟶ Y.lat} {k l : ℕ}
    (R : Glide V r s) (K : Glide (fun i => (V i).lat) a b)
    (m : Meets R.toInk K.toInk)
    (ha : Lifts (view.map r) k a) (hb : Lifts (view.map s) k b)
    (hf : Lifts (view.map R.f) (l+k) K.f) (hg : Lifts (view.map R.g) l K.g)
    (h : Glide.Flows.{v,u} R) : Floats.{v,u} p K := by
  intro S _ _ T _ t z
  have fac : (p^(l+k) • 𝟙 _) ≫ Glide.factor r s (sieve t) (warp t z) =
      Glide.factor a b T z ≫ (p^l • 𝟙 _) := by
    rw [nsmul_comp, comp_nsmul, id_comp, comp_id, pow_add, mul_smul,
      Glide.factor, Glide.factor, rule t ha, rule t hb, nsmul_comp, ← smul_add]
    rfl
  let a₁ := Model.map _ _ _ _ fac
  have : IsIso a₁ := by
    have := t X.lat (l+k)
    have := t Y.lat l
    exact model_map _
  let e := vertical t z m

  have w : a₁ ≫ R.arrow _ _ = K.arrow T z ≫ e.hom := by
    refine Model.ext ?_ ?_
    · change (p^(l+k) • 𝟙 _) ≫ (sieve t).map R.f = T.map K.f ≫ 𝟙 _
      rw [nsmul_comp, id_comp, comp_id, rule t hf]
    · change (p^l • 𝟙 _) ≫ (sieve t).map R.g = T.map K.g ≫ 𝟙 _
      rw [nsmul_comp, id_comp, comp_id, rule t hg]
  have := h (sieve t) (warp t z)
  have : QuasiIso (K.arrow T z ≫ e.hom) := by
    rw [← w]
    infer_instance
  exact quasiIso_of_comp_right _ e.hom

private lemma lift {r s : X ⟶ Y} {a b : X.lat ⟶ Y.lat} {k l : ℕ}
    (R : Glide V r s) (J : Ink (fun i => (V i).lat)) (m : Meets R.toInk J)
    (ha : Lifts (view.map r) k a) (hb : Lifts (view.map s) k b)
    {f g} (hf : Lifts (view.map R.f) (l+k) f) (hg : Lifts (view.map R.g) l g)
    (h : Glide.Flows.{v,u} R) :
    ∃ K : Glide (fun i => (V i).lat) a b, K.toInk = J ∧ Floats.{v,u} p K := by
  let K : Glide (fun i => (V i).lat) a b := {
    toInk := J
    f := f
    g := g
    comm₀ := by
      apply (hf.comp (m.d₀ 1)).unique
      rw [← view.map_comp, R.comm₀, zero_add]
      exact ha.comp hg
    comm₁ := by
      apply (hf.comp (m.d₁ 1)).unique
      rw [← view.map_comp, R.comm₁, zero_add]
      exact hb.comp hg
    cycle₀ := by
      apply (hg.comp (m.d₀ 2)).unique
      rw [← view.map_comp, R.cycle₀, view.map_zero]
      exact Lifts.zero ..
    cycle₁ := by
      apply (hg.comp (m.d₁ 2)).unique
      rw [← view.map_comp, R.cycle₁, view.map_zero]
      exact Lifts.zero ..
  }
  exact ⟨K,rfl,transfer R K m ha hb hf hg h⟩

/-- Clear a flowing model through the tray. -/
public theorem glide {s : X ⟶ X} (R : Glide V (𝟙 X) s)
    (J : Ink (fun i => (V i).lat)) (m : Meets R.toInk J) (h : Glide.Flows.{v,u} R) :
    ∃ (k : ℕ) (b : X.lat ⟶ X.lat) (K : Glide (fun i => (V i).lat) (p^k • 𝟙 _) b),
      Lifts (view.map s) k b ∧ K.toInk = J ∧ Floats.{v,u} p K := by
  obtain ⟨k,b,hb⟩ := carry s
  obtain ⟨l,f,hf⟩ := carry R.f
  obtain ⟨r,g,hg⟩ := carry R.g
  have w := hf.higher (r+k)
  rw [show r+k+l = l+r+k by omega] at w
  obtain ⟨K,hK⟩ := lift R J m (Lifts.ident X k) hb w (hg.higher l) h
  exact ⟨_,_,_,hb,hK⟩

end BSD.P4.Annulus.Tray
end

/-!
## Inverting p with bounded error

Serre quotient by objects killed by a p-power. A floating model (cleared
as in `glide`) works here; hence after evaluation the cone has p-power
bounded cohomologies.
-/

noncomputable section
namespace BSD.P4.Annulus.Tray

universe v u

open _root_.CategoryTheory CategoryTheory Limits Weft _root_.HomologicalComplex HomologicalComplex

variable (D : Type u) [Category.{v} D] [Abelian D] (p : ℕ)

/-- Bounded p-power torsion. -/
private def killed : ObjectProperty D := fun M => ∃ n : ℕ, p ^ n • 𝟙 M = 0

variable {D}

private lemma centered (k : ℕ) {A B : D} (f : A ⟶ B) :
    (p ^ k • 𝟙 A) ≫ f = f ≫ (p ^ k • 𝟙 B) := by simp

open ZeroObject in
local instance : (killed D p).IsSerreClass where
  exists_zero := ⟨0,isZero_zero _,0,(isZero_zero D).eq_of_src _ _⟩
  prop_of_mono f _ := by
    rintro ⟨k,h⟩
    exact ⟨k,by rw [← cancel_mono f, centered, h, comp_zero, zero_comp]⟩
  prop_of_epi f _ := by
    rintro ⟨k,h⟩
    exact ⟨k,by rw [← cancel_epi f, ← centered, h, zero_comp, comp_zero]⟩
  prop_X₂_of_shortExact {S} e := by
    rintro ⟨k,h⟩ ⟨l,h'⟩
    have := e.mono_f
    have w := e.exact.pair.lift_f (p^l • 𝟙 S.X₂) (by rw [centered, h', comp_zero])
    refine ⟨k+l,?_⟩
    have z : p^k • S.f = 0 := by
      rw [← Category.id_comp S.f, ← Preadditive.nsmul_comp, h, zero_comp]
    rw [pow_add, mul_smul, ← w, ← Preadditive.comp_nsmul, z, comp_zero]

private abbrev fraction (D : Type u) [Category.{v} D] [Abelian D] (p : ℕ) :=
  (killed D p).isoModSerre.Q

private lemma fraction_free : Free p (fraction D p) := by
  intro A k
  rw [← (fraction D p).map_id, ← (fraction D p).map_nsmul]
  apply Localization.inverts (fraction D p) (killed D p).isoModSerre
  rw [ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
    ObjectProperty.epiModSerre_iff]
  let f := p^k • 𝟙 A
  refine ⟨⟨k, ?_⟩, ⟨k, ?_⟩⟩
  · rw [← cancel_mono (kernel.ι f), centered, zero_comp]
    exact kernel.condition f
  · rw [← cancel_epi (cokernel.π f), ← centered, comp_zero]
    exact cokernel.condition f

variable {W : ℤ → D}

private def compare {S : Type*} [Category* S] [Abelian S] (J : Ink W)
    (U : D ⥤ D) [U.Additive] (z : U ⟶ U) (Q : D ⥤ S) [Q.Additive] :
    (Q.mapHomologicalComplex _).obj (J.complex U z) ≅
      J.complex (U ⋙ Q) (Functor.whiskerRight z Q) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i _ rfl
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change _ = Q.map ((J.complex U z).d i (i+1))
    rw [Ink.complex_d, Ink.complex_d, Ink.step, Ink.step, Q.map_add, Q.map_comp]
    rfl)

open ObjectProperty.SerreClassLocalization

/-- Test lattice cohomology for vanishing up to bounded denominators. -/
private lemma killed_of_test (A : CochainComplex D ℤ) (i : ℤ)
    (h : ∀ {E : Type u} [Category.{max u v} E] [Abelian E]
      (T : D ⥤ E) [T.Additive], Free p T →
        ((T.mapHomologicalComplex _).obj A).ExactAt i) :
    ∃ n : ℕ, p ^ n • 𝟙 (A.homology i) = 0 := by
  let Q := fraction D p
  have hc := h Q (fraction_free p)
  exact (isZero_obj_iff Q (killed D p) _).mp
    (hc.isZero_homology.of_iso (A.mapHomologyIso Q i).symm)

public theorem cone_killed {A B : D} {a b : A ⟶ B} (K : Glide W a b)
    (h : Floats.{max u v,u} p K)
    (U : D ⥤ D) [U.Additive] (z : U ⟶ U) (i : ℤ) :
    ∃ k : ℕ, p ^ k • 𝟙 ((K.cone.complex U z).homology i) = 0 := by
  apply killed_of_test
  intro E _ _ Q _ t
  have hh := h (U ⋙ Q) (fun X => t (U.obj X)) (Functor.whiskerRight z Q)
  exact ((K.acyclic_cone _ _).mpr hh i).of_iso (compare K.cone U z Q).symm

public theorem sat1_killed {V : ℤ → Tray D p} {X : Tray D p} {s : X ⟶ X}
    (R : Glide V (𝟙 X) s)
    (J : Ink (fun i => (V i).lat)) (m : Meets R.toInk J)
    (h : Glide.Flows.{max u v,u} R) (e : IsIso (𝟙 X + s)) (i : ℤ) :
    ∃ k : ℕ, p ^ k • 𝟙 (J.sat1.homology i) = 0 := by
  apply killed_of_test
  intro E _ _ T _ t
  let v : J.complex T (𝟙 _) ≅ R.complex (sieve t) (𝟙 _) := vertical t (𝟙 T) m
  have w := compare J (𝟭 D) (𝟙 _) T
  rw [show Functor.whiskerRight (𝟙 (𝟭 D)) T = 𝟙 _ from Functor.whiskerRight_id T] at w
  refine ExactAt.of_iso ?_ (w ≪≫ v).symm
  have := h (sieve t) (𝟙 _)
  have a : (P5.Delta.Model (Glide.factor (𝟙 X) s (sieve t) (𝟙 _))).Acyclic := by
    rw [P5.Delta.Model.acyclic, Glide.factor, NatTrans.id_app,
      Category.comp_id, ← Functor.map_add]
    infer_instance
  rw [exactAt_iff_isZero_homology]
  exact (a i).isZero_homology.of_iso
    (asIso (homologyMap (R.arrow (sieve t) (𝟙 _)) i)).symm

end BSD.P4.Annulus.Tray

end
end OAI.NumberTheory.BirchSwinnertonDyer
