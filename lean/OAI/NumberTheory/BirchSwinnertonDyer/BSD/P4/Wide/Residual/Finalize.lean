module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Residual.Images

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Wide.Residual
open Category Limits Preadditive

universe w u
variable {C : Type u} [Category.{w} C] [Preadditive C]
variable {V I : Type} [Nontrivial V]

/-!
# Finalizing the endpoint

The section and band image data now give a wide system.
We put in the wide morphisms: projection and two
meromorphic inclusions, and check the endpoint and certificates.
-/

namespace Kit

variable {P : Pack C} {X : Wide V C} {r : Residual X}
  (k : Kit P r) {a b : Pole V}

def out : SectionMap X k.wide 1 where
  app ha _ h := X.inc ha (by simpa using h) ≫ k.π _
  natural _ hb _ bb _ _ := by
    change _ = _ ≫ k.inc hb bb
    rw [assoc, π_inc, Data.inc_inc_assoc, Data.inc_inc_assoc]

lemma out_E (ha : X.High a) :
    k.out.hom.onE ha ha (k.out.fits.refl _) = k.π a := by
  rw [k.out.onE _ _ (by simp)]
  change X.inc ha le_rfl ≫ _ = _
  rw [Data.inc_refl, id_comp]

lemma out_B (v l m) : here (k.out.fits v) l m = k.p v l m := by
  obtain ⟨a, ha, rfl, e⟩ := X.exists_epi_read v l m
  rw [← cancel_epi (X.read v m ha le_rfl), here,
    Hom.read_app' k.out.hom _ ha (k.out.fits.refl _) _ _ le_rfl, out_E]
  exact k.π_read ..

def epic : Epic k.out.hom where
  fits := k.out.fits
  ceil := X.ceil
  x := le_rfl
  y := le_rfl
  split ha := ⟨(k.aug ha).s, by rw [out_E, Roll.Aug.sp]⟩

def inward (j) : SectionMap k.wide X (r.fee j) where
  app ha _ h := k.lift (j := j) ha (by simpa [Pays, fee] using h)
  natural {a _ _ _} ha _ aa _ _ _ := by
    change k.inc ha aa ≫ _ = _
    rw [← cancel_epi (k.π a), π_inc_assoc, π_lift, π_lift_assoc]
    simp [act]

lemma in_E {j} (ha : X.High a) (w : r.Pays j a b) :
    (k.inward j).hom.onE ha (w.high ha) ((k.inward j).fits.allows w.fee) =
      k.lift ha w :=
  (k.inward j).onE _ _ w.fee

def endpoint : Endpoint r where
  obj := k.wide
  frame := k.basis
  proj := k.out.hom
  epic := k.epic
  incl j := (k.inward j).hom
  incl_fits j := (k.inward j).fits
  proj_incl j := by
    refine Hom.ext_E _ _ fun c => ?_
    obtain ⟨a, ha, ca⟩ := X.exists_high_ge c
    have w := r.pays j a
    have u := k.out.fits.refl a
    have v := (k.inward j).fits.allows w.fee
    refine ⟨_, _, ca, ha, w.high ha, u.comp v, w.allows, ?_⟩
    rw [← Hom.onE_onE _ (show k.wide.High a from ha) _ u v,
      out_E, k.in_E ha w, π_lift]
    rfl
  incl_proj j := by
    refine Hom.ext_E _ _ fun c => ?_
    obtain ⟨a, ha, ca⟩ := X.exists_high_ge c
    have w := r.pays j a
    have u := (k.inward j).fits.allows w.fee
    refine ⟨_, _, ca, ha, w.high ha, u.comp (k.out.fits.refl _),
      (Hom.Fits.id _).le w.le, ?_⟩
    rw [← Hom.onE_onE _ (w.high ha) _ u (k.out.fits.refl _),
      Hom.onE_id _ _ w.le, out_E, k.in_E ha w]
    exact k.lift_π ha w

def transport {U V W : C} {D : Roll U V} {p q : U ⟶ W}
    (A : D.Aug q) (e : p = q) : D.Aug p where
  s := A.s
  h := A.h
  sp := by rw [e]; exact A.sp
  resolve := by rw [e]; exact A.resolve

def gybe : Gybe k.R where
  toEndpoint := k.endpoint
  ceil := rfl
  floor := rfl
  epic_ceil := rfl
  aug ha := transport (k.aug ha) (k.out_E ha)
  band v l m := transport (k.band v l m) (k.out_B v l m)

namespace Tame

variable {T : TameSys C} [T.Law] [T.Packs P] {h : V → ℝ} {u : I → ℝ}
  {X : I → Wide V C} {r : ∀ i, Residual (X i)}
  {k : ∀ i, Kit P (r i)} (t : Tame T h u k)

omit [T.Law] in
lemma transport {U V W : I → C} {D : ∀ i, Roll (U i) (V i)}
    {p q : ∀ i, U i ⟶ W i} {A : ∀ i, (D i).Aug (q i)}
    (m : Roll.Aug.Tame T u A) (e : ∀ i, p i = q i) :
    Roll.Aug.Tame T u (fun i => transport (A i) (e i)) :=
  ⟨m.roll, m.proj.congr (fun i => (e i).symm), m.s, m.h⟩

include t

lemma out : MapTest T h u (fun i => (k i).out.hom) :=
  .of_strict t.frame t.wideFrame (fun i => (k i).out.fits)
    t.wide.ceil fun ma ha _ _ =>
      (t.aug ma ha).proj.congr fun i => ((k i).out_E (ha i)).symm

lemma epic : Epic.Test T h u (fun i => (k i).epic) :=
  ⟨t.wide.ceil, fun ma ha => (t.aug ma ha).s⟩

lemma inward (j) : MapTest T h u (fun i => ((k i).inward j).hom) :=
  .of_tests t.wideFrame t.frame fun {a} ma ha =>
    let mb := ma.add (t.row.residual.pole j)
    let w i := (r i).pays j (a i)
    ⟨_, mb, fun i => (w i).high (ha i),
      fun i => ((k i).inward j).fits.allows (w i).fee,
      (t.lift ma mb ha w).congr fun i => ((k i).in_E (ha i) (w i)).symm⟩

lemma endpoint : Endpoint.Tame T h u (fun i => (k i).endpoint) :=
  ⟨t.row.residual, t.wideFrame,
    fun _ _ e m => (t.reindex e m).out,
    fun _ _ e m => (t.reindex e m).epic,
    fun j _ _ e m => (t.reindex e m).inward j⟩

lemma test : Gybe.Test T h u (fun i => (k i).gybe) where
  endpoint := t.endpoint
  aug ma ha := transport (t.aug ma ha) (fun i => (k i).out_E _)
  band mv ml mm := transport (t.band mv ml mm) (fun i => (k i).out_B ..)

end Tame
end Kit

theorem Builder.exists_builder (P : Pack C) : Nonempty (Builder V P) :=
  ⟨{ build := fun R F => Kit.gybe (P := P) ⟨R, F⟩
     test := fun t m => Kit.Tame.test ⟨t, m⟩ }⟩

end BSD.P4.Wide.Residual

end OAI.NumberTheory.BirchSwinnertonDyer
