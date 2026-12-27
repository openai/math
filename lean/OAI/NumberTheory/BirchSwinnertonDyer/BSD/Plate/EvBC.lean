module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.BCExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Route

/-!
# Scalar extension and finiteness through totalization

* `Theory.Hom.eval_bc`, `eval_qbc`, `Respects.eval_qbc`.
* `DG.Hom.QBC.span_hIm` and related: transfer adaptedness along
  (faithfully) flat base change.
* `Dia.ev_finite` over a noetherian coefficient ring.
* `Theory.Route.ev_bijective`, `Semilinear.ev_bc`: the iso tests
  extend to routes, not just maps of theories. Indeed they commute even
  with the connecting morphisms of LESs arising from diagram SESs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

section Core

open Dia Function

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]
  [∀ X, Module R (T.obj X)] [∀ X, Module S (U.obj X)] {σ : R →+* S}

namespace Dia

omit [∀ X, Module R (T.obj X)] in
lemma pack_bijective (D : Dia C) (T : Theory C) : Bijective (D.pack T) :=
  ⟨LeftInverse.injective (D.get_pack T), RightInverse.surjective (D.pack_get T)⟩

lemma pack_sl (D : Dia C) (T : Theory C) (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] :
    IsSL (.id R) (D.pack T) :=
  ⟨map_add _, D.pack_smul T⟩

end Dia

namespace Theory.Hom

lemma eval_bc (α : T.Hom U k) (D : Dia C) (h : ∀ i, (α.app (D.X i)).BC σ) :
    (α.eval D).BC σ := by
  refine (IsBC.pi fun i => (h i).tw (k * D.deg i)).transport (D.pack_sl T R) (D.pack_sl U S)
    (D.pack_bijective T) (D.pack_bijective U) ?_
  intro x
  exact eval_ext fun i => by simp

variable [T.Linear R] [U.Linear S]

lemma eval_qbc_raise (α : T.Hom U k) (D : Dia C) (h : (α.eval D).QBC σ) (n : ℤ)
    (sl : (α.eval (D.raise n)).Semilinear σ) :
    (α.eval (D.raise n)).QBC σ := by
  refine (h.tw (k*n)).transport sl ((D.up n).eval_linear T R) ((D.up n).eval_linear U S)
    (DG.Hom.qi_of_bijective _ (D.eval_up_bijective n T))
    (DG.Hom.qi_of_bijective _ (D.eval_up_bijective n U)) ?_
  intro x
  rw [DG.Hom.tw_apply, map_tw, eval_natural_tw]

theorem eval_qbc (α : T.Hom U k) (D : Dia C) (hσ : σ.Flat)
    (h : ∀ i, (α.app (D.X i)).QBC σ) :
    (α.eval D).QBC σ := by
  refine D.cellular' (fun E => (α.eval E).QBC σ) (fun X _ => (α.app X).QBC σ) h ?_ ?_ ?_
  · intro E _
    have := E.ev_subsingleton T
    have := E.ev_subsingleton U
    exact ⟨α.eval_semilinear_of E (fun i => isEmptyElim i), IsBC.of_subsingleton ..⟩
  · intro X n h
    exact α.eval_qbc_raise (of X) h n (α.eval_semilinear_of _ fun _ => h.semilinear)
  · intro A B E i p s _ h _ hA hE
    refine (s.eval T).triangle.qbc_middle (s.eval U).triangle hσ
      (p.eval_linear T R) (i.eval_linear T R) (p.eval_linear U S) (i.eval_linear U S)
      _ _ _ ?_ ?_ hE (α.eval_semilinear_of B fun j => (h j).semilinear) hA
    · exact fun x => (α.eval_natural₀ p x).symm
    · exact fun x => (α.eval_natural₀ i x).symm

theorem Respects.eval_qbc {α : T.Hom U k} {s : T.Sub} {t : U.Sub}
    [s.Linear R] [t.Linear S] (h : α.Respects s t) (D : Dia C) (hσ : σ.Flat)
    (q : ∀ i, ((α.restrict s t h).app (D.X i)).QBC σ) :
    ((α.eval D).restrict _ _ (h.eval D)).QBC σ := by
  have ha := (α.restrict s t h).eval_qbc D hσ q
  refine ha.transport ?_ (s.evalCmp_linear D R) (t.evalCmp_linear D S)
    (s.evalCmp_qi D) (t.evalCmp_qi D) (α.evalCmp_restrict h D)
  intro r x
  obtain ⟨x,rfl⟩ := (s.evalCmp_bijective D).2 x
  rw [← (s.evalCmp_linear D R).map_smul, ← α.evalCmp_restrict h, ← α.evalCmp_restrict h,
    ha.semilinear.map_smul, (t.evalCmp_linear D S).map_smul]

end Theory.Hom

namespace DG.Hom.QBC

/-! ## Base change and strictness for the image filtration -/

variable {A B : DG} [Module R A] [Module S B] [A.Linear R] [B.Linear S]
  {f : A.Hom B k} {s : A.Sub} {t : B.Sub} [s.Linear R] [t.Linear S]
  {h : ∀ x ∈ s, f x ∈ t}

lemma span_hIm (hs : (f.restrict s t h).QBC σ) :
    Submodule.span S (f.H '' (s.hIm : Set A.H)) = t.hIm.toSubmodule S :=
  hs.bc.span_range (s.ι_linear R).H.map (t.ι_linear S).H.map
    (fun x => (f.H_restrict s t h x).symm)

lemma mem_hIm (hf : f.QBC σ) (hs : (f.restrict s t h).QBC σ) (hσ : σ.FaithfullyFlat) (x) :
    f.H x ∈ t.hIm ↔ x ∈ s.hIm := by
  change f.H x ∈ t.hIm.toSubmodule S ↔ _
  rw [← hs.span_hIm]
  exact hf.bc.mem_span_iff hσ (s.hIm.toSubmodule R) x

lemma transfer_adapted (hf : f.QBC σ) (hs : (f.restrict s t h).QBC σ) (hσ : σ.Flat) :
    s.Adapted → t.Adapted :=
  hs.bc.transfer_injective hf.bc (s.ι_linear R).H.map (t.ι_linear S).H.map
    (fun x => (f.H_restrict s t h x).symm) hσ

lemma adapted_iff (hf : f.QBC σ) (hs : (f.restrict s t h).QBC σ) (hσ : σ.FaithfullyFlat) :
    t.Adapted ↔ s.Adapted :=
  hs.bc.injective_iff hf.bc (s.ι_linear R).H.map (t.ι_linear S).H.map
    (fun x => (f.H_restrict s t h x).symm) hσ

end DG.Hom.QBC

namespace DG

/-- Finiteness through an exact sequence. -/
lemma finite_of_exact [IsNoetherianRing R] {A B C : DG} [Module R A] [Module R B] [Module R C]
    {f : A.Hom B k} {g : B.Hom C l} (e : Exact f g) (hf : f.Linear R) (hg : g.Linear R)
    (ha : Module.Finite R A) (hc : Module.Finite R C) : Module.Finite R B :=
  Module.Finite.of_exact (f := hf.map) (fun x => Subtype.ext_iff.trans (e x))
    hg.map.surjective_rangeRestrict

end DG

namespace Dia

lemma eval_finite (D : Dia C) (T : Theory C) (R : Type) [CommRing R]
    [∀ X, Module R (T.obj X)] (h : ∀ i, Module.Finite R (T.obj (D.X i))) :
    Module.Finite R (D.eval T) := by
  let := Fintype.ofFinite D.I
  exact Module.Finite.of_surjective (D.pack_sl T R).map (D.pack_bijective T).2

lemma ev_finite (D : Dia C) (T : Theory C) (R : Type) [CommRing R] [IsNoetherianRing R]
    [∀ X, Module R (T.obj X)] [T.Linear R] (h : ∀ i, Module.Finite R (T.obj (D.X i)).H) :
    Module.Finite R (D.ev T) := by
  refine D.cell_induction ?_ ?_ ?_
  · intro E _
    have := E.ev_subsingleton T
    infer_instance
  · intro i
    let E := of (D.X i)
    have : Module.Finite R (E.ev T) := h i
    exact Module.Finite.of_surjective ((E.up _).ev_linear T R).map (E.ev_up_bijective _ T).2
  · intro _ _ _ i p s a b
    exact DG.finite_of_exact (s.exact T) (p.ev_linear T R) (i.ev_linear T R) b a

end Dia
end Core

namespace Theory.Route

open Dia

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]
  {a : T.Route U} {b : U.Route V}

lemma ev_bijective_raise (a : T.Route U) (D : Dia C)
    (h : Function.Bijective (a.ev D)) (n : ℤ) : Function.Bijective (a.ev (D.raise n)) := by
  apply ((D.ev_up_bijective n T).of_comp_iff _).mp
  have e : a.ev (D.raise n) ∘ (D.up n).ev T = (D.up n).ev U ∘ a.ev D :=
    funext (a.natural (D.up n))
  rw [e]
  exact (D.ev_up_bijective n U).comp h

lemma ev_bijective (a : T.Route U) (D : Dia C)
    (h : ∀ i, Function.Bijective (a.vertex (D.X i))) :
    Function.Bijective (a.ev D) := by
  refine D.cell_induction ?_ ?_ ?_
  · intro E _
    have := E.ev_subsingleton T
    have := E.ev_subsingleton U
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  · intro i
    exact a.ev_bijective_raise _ (h i) _
  · intro A B E i p s hA hE
    exact (s.les T).bijective_middle (s.les U) (a.ev E) (a.ev B) (a.ev A)
      (fun x => (a.natural p x).symm) (fun x => (a.natural i x).symm)
      (fun x => (a.natural s.connecting x).symm) hE hA

lemma bijective_iff : a.Bijective ↔ ∀ X, Function.Bijective (a.vertex X) :=
  ⟨fun h X => h (of X), fun h D => a.ev_bijective D (fun _ => h _)⟩

def BC (a : T.Route U) (σ : R →+* S)
    [∀ X, Module R (T.obj X)] [T.Linear R]
    [∀ X, Module S (U.obj X)] [U.Linear S] : Prop :=
  ∀ D, (a.ev D).BC σ

variable {S' : Type} [CommRing S']
  [∀ X, Module R (T.obj X)] [T.Linear R]
  [∀ X, Module S (U.obj X)] [U.Linear S]
  [∀ X, Module S' (V.obj X)] [V.Linear S']
  {σ : R →+* S} {τ : S →+* S'}

lemma BC.pre (h : a.BC σ) (F : C' ⥤ C) : (a.pre F).BC σ :=
  fun D => h (D.map F)

lemma BC.comp (hb : b.BC τ) (ha : a.BC σ) : (b.comp a).BC (τ.comp σ) :=
  fun D => without_expected_type IsBC.comp (hb D) (ha D)

lemma BC.semilinear (h : a.BC σ) : a.Semilinear σ :=
  fun D => (h D).sl.map_smul

lemma Semilinear.bc_of_bijective (h : a.Semilinear σ) (hσ : Function.Surjective σ)
    (ha : a.Bijective) : a.BC σ :=
  fun D => IsBC.of_bijective hσ (h D).sl (ha D)

lemma ev_bc_raise (a : T.Route U) (D : Dia C)
    (h : (a.ev D).BC σ) (n : ℤ) : (a.ev (D.raise n)).BC σ :=
  h.transport ((D.up n).ev_linear T R).sl ((D.up n).ev_linear U S).sl
    (D.ev_up_bijective n T) (D.ev_up_bijective n U) (fun x => (a.natural (D.up n) x).symm)

lemma Semilinear.ev_bc (sl : a.Semilinear σ) (D : Dia C) (hσ : σ.Flat)
    (h : ∀ i, (a.vertex (D.X i)).BC σ) :
    (a.ev D).BC σ := by
  refine D.cell_induction ?_ ?_ ?_
  · intro E _
    have := E.ev_subsingleton T
    have := E.ev_subsingleton U
    exact IsBC.of_subsingleton ..
  · intro i
    exact a.ev_bc_raise _ (h i) _
  · intro A B E i p s hA hE
    exact (s.les T).bc_middle (s.les U) hσ
      (p.ev_linear T R) (i.ev_linear T R) (s.connecting.ev_linear T R)
      (p.ev_linear U S) (i.ev_linear U S) (s.connecting.ev_linear U S)
      (a.ev E) (a.ev B) (a.ev A)
      (fun x => (a.natural p x).symm) (fun x => (a.natural i x).symm)
      (fun x => (a.natural s.connecting x).symm) hE (sl B) hA

lemma bc_iff (hσ : σ.Flat) :
    a.BC σ ↔ a.Semilinear σ ∧ ∀ X, (a.vertex X).BC σ :=
  ⟨fun h => ⟨h.semilinear, fun X => h (of X)⟩,
    fun ⟨sl,h⟩ D => sl.ev_bc D hσ (fun _ => h _)⟩

lemma bc_of_qbc (α : T.Hom U) (hσ : σ.Flat) (h : ∀ X, (α.app X).QBC σ) :
    α.route.BC σ :=
  fun D => (α.eval_qbc D hσ (fun _ => h _)).bc

end Theory.Route
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
