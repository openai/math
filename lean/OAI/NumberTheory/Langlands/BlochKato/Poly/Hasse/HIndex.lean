module

public import OAI.NumberTheory.Langlands.CFT.BrauerAPI
public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HField
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.LocalFieldReal
import OAI.NumberTheory.Langlands.RingHom.Continuous

/-! # Hasse: a period-index argument -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open Langlands

open Langlands.CFT

section

variable {A B C D E F : Type} [Field A] [Field B] [Field C] [Field D] [Field E] [Field F]
  {f : A →+* B} (hf : f.IsGalois)
  {g : C →+* D} (hg : g.IsGalois) {i : A →+* C} {j : B →+* D}
  {h : E →+* F} {k : C →+* E} {l : D →+* F}

lemma outer_sq (u : j.comp f = g.comp i) (v : l.comp g = h.comp k) :
    (l.comp j).comp f = h.comp (k.comp i) := by
  rw [RingHom.comp_assoc,u,← RingHom.comp_assoc,v,RingHom.comp_assoc]


lemma res_outer (u : j.comp f = g.comp i) (v : l.comp g = h.comp k)
    {s : A →+* E} {t : B →+* F} (w : t.comp f = h.comp s)
    (e : l.comp j = t) (x : Br f) :
    brRes hg _ _ _ v (brRes hf _ _ _ u x) = brRes hf _ _ _ w x := by
  subst t
  obtain ⟨z,rfl⟩ := H2.mk_surjective _ x
  rw [brRes_mk,brRes_mk,brRes_mk]
  have r (a) : hf.restrict _ _ _ u (hg.restrict _ _ _ v a) = hf.restrict _ _ _ w a := by
    ext b
    apply (l.comp j).injective
    rw [hf.map_restrict _ _ _ w,RingHom.comp_apply,hf.map_restrict,hg.map_restrict]; rfl
  refine congrArg _ (Subtype.ext (funext fun a => funext fun b => Units.ext ?_))
  exact congrArg (fun z' : Bˣ => l (j z'))
    (congrArg₂ z.val (r a) (r b))

lemma res_chain (u : j.comp f = g.comp i) (v : l.comp g = h.comp k) (x : Br f) :
    brRes hg _ _ _ v (brRes hf _ _ _ u x) = brRes hf _ _ _ (outer_sq u v) x :=
  res_outer hf hg u v _ rfl x

end

open _root_.NumberField

variable {B D : Type} [Field B] [NumberField B] [Field D] [NumberField D]
  {f : B →+* D} (hf : f.IsGalois)

abbrev loc (w : Place D) := brLoc hf (w := w) rfl

section

variable [BrauerInjection]

lemma zero_of_loc (x : Br f) (h : ∀ w, loc hf w x = 1) : x = 1 := by
  choose w hw using Place.restrict_surjective f
  refine BrauerInjection.eq_one hf w hw x ?_
  have aux (v : Place B) (w : Place D) (e : w.restrict f = v) : brLoc hf e x = 1 := by
    subst v; exact h _
  exact fun _ => aux _ _ _

lemma bad_places (x : Br f) :
    ∃ S : Set (FinPlace B), S.Finite ∧ ∀ w : FinPlace D,
      loc hf w.toPlace x ≠ 1 → w.restrict f ∈ S := by
  have pick (v : Place B) :
      ∃ w : Place D, w.restrict f = v ∧
        (∀ w', w'.restrict f = v → loc hf w' x ≠ 1 → loc hf w x ≠ 1) := by
    by_cases h : ∃ w : Place D, w.restrict f = v ∧ loc hf w x ≠ 1
    · obtain ⟨w,e,n⟩ := h
      exact ⟨w,e,fun _ _ _ => n⟩
    · obtain ⟨w,e⟩ := Place.restrict_surjective f v
      exact ⟨w,e,fun _ e n => (h ⟨_,e,n⟩).elim⟩
  choose w e hw using pick
  have fin := BrauerInjection.finite hf w e x
  have hi : Injective (Place.finite (K := B)) := fun _ _ h => by cases h; rfl
  refine ⟨_,fin.preimage hi.injOn,fun w' h => ?_⟩
  have aux {v} (w : Place D) (e : w.restrict f = v) :
      loc hf w x ≠ 1 → brLoc hf e x ≠ 1 := by subst v; exact id
  exact aux _ (e _) (hw _ w'.toPlace rfl h)

end

lemma degree_one {K L : Type} [Field K] [Field L] (i : K →+* L) (h : Surjective i) :
    i.degree = 1 :=
  letI := i.toAlgebra
  Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨i.injective,h⟩

/-- Seam with the local Galois theorem. -/
def LocalGal : Prop :=
  ∀ {B D : Type} [Field B] [NumberField B] [Field D] [NumberField D]
    {f : B →+* D}, f.IsGalois → ∀ {v} {w : Place D} (e : w.restrict f = v),
      (Place.map f e).IsGalois

def ClearReal (x : Br f) : Prop :=
  ∀ (i : B →+* ℝ) (j : D →+* ℂ)
    (sq : j.comp f = (algebraMap ℝ ℂ).comp i), brRes hf _ _ _ sq x = 1

variable [LocalFormation]

lemma loc_infinite (lg : LocalGal) {x : Br f} (hx : ClearReal hf x)
    {w : InfinitePlace D} {v : InfinitePlace B} (e : w.toPlace.restrict f = v.toPlace) :
    brLoc hf e x = 1 := by
  let g := Place.map f e
  have hg : g.IsGalois := lg hf e
  have cg : Continuous g := Place.continuous_map ..
  have law := LocalFormation.laws.isInvariant hg cg
  let j : w.Comp →+* ℂ := w.compEmbedding
  have cj : Continuous j := w.isometry_compEmbedding.continuous
  rcases v.isReal_or_isComplex with hr|hc
  · let k := v.realCompEquiv hr
    let i : v.Comp →+* ℝ := k
    have ci : Continuous i := k.continuous
    let r := algebraMap ℝ ℂ
    have cr : Continuous r := continuous_algebraMap _ _
    have : Normal ℝ ℂ := ⟨fun _ => IsAlgClosed.splits _⟩
    have gal : r.IsGalois := (RingHom.isGalois_algebraMap ..).mpr ⟨⟩
    have sq : j.comp g = r.comp i := by
      ext a
      obtain ⟨a,rfl⟩ := k.symm.surjective a
      refine Rat.denseRange_cast.induction_on a
        (p := fun a => j (g (k.symm a)) = r (i (k.symm a)))
        (isClosed_eq ((cj.comp cg).comp k.symm.continuous)
          ((cr.comp ci).comp k.symm.continuous)) (fun q => ?_)
      rw [map_ratCast,map_ratCast,map_ratCast,map_ratCast,map_ratCast]
    have z : brRes hg _ _ _ sq (brLoc hf e x) = 1 :=
      (res_chain hf hg (placeSquare e) sq x).trans (hx _ _ _)
    have h := LocalFormation.laws.res hg cg gal cr ci cj sq (brLoc hf e x)
    rw [z,map_one, degree_one i k.surjective,pow_one] at h
    exact law.injective (h.symm.trans (map_one _).symm)
  · let k := (v.complexCompEquiv hc).symm
    let k' : ℂ →+* v.Comp := k
    have c : Continuous ((j.comp g).comp k') := (cj.comp cg).comp k.continuous
    have sur : Surjective ((j.comp g).comp k') := by
      rcases Complex.ringHom_eq_id_or_conj_of_continuous c with h|h
      · rw [h]; exact surjective_id
      · rw [h]; exact fun x => ⟨_, Complex.conj_conj x⟩
    have deg : g.degree = 1 := degree_one g (fun y =>
      let ⟨t,ht⟩ := sur (j y)
      ⟨k t,j.injective ht⟩)
    have h := law.pow_eq_one (brLoc hf e x)
    rw [deg,pow_one] at h
    exact h

variable {P L : Type} [Field P] [NumberField P] [Field L] [NumberField L]
  {g : P →+* L} (hg : g.IsGalois) {i : B →+* P} {j : D →+* L}
  (sq : j.comp f = g.comp i)

lemma through_square (lg : LocalGal) (x : Br f)
    {u : Place L} {v : Place P} {w : Place D} {b : Place B}
    (hu : u.restrict g = v) (hw : u.restrict j = w)
    (hb : w.restrict f = b) (hv : v.restrict i = b)
    (h : brLoc hf hb x ^ (Place.map i hv).degree = 1) :
    brLoc hg hu (brRes hf _ _ _ sq x) = 1 := by
  let k := Place.map i hv
  let l := Place.map j hw
  let f' := Place.map f hb
  let g' := Place.map g hu
  have sq' : l.comp f' = g'.comp k := by
    unfold l f' g' k
    rw [← Place.map_comp, ← Place.map_comp]
    congr 1
  have e : (algebraMap L u.Comp).comp j = l.comp (algebraMap D w.Comp) :=
    placeSquare hw
  have hf' := lg hf hb
  have hg' := lg hg hu
  have comm : brLoc hg hu (brRes hf _ _ _ sq x) =
      brRes hf' _ _ _ sq' (brLoc hf hb x) :=
    (res_outer hf hg sq (placeSquare hu) (outer_sq (placeSquare hb) sq') e x).trans
      (res_chain hf hf' (placeSquare hb) sq' x).symm
  have cg : Continuous g' := Place.continuous_map ..
  rw [comm]
  apply (LocalFormation.laws.isInvariant hg' cg).injective
  rw [LocalFormation.laws.res hf' (Place.continuous_map ..) hg' cg
    (Place.continuous_map ..) (Place.continuous_map ..), ← map_pow,h]
  simp

open Polynomial in
omit [LocalFormation] in
include hf in
lemma upper (i : B →+* P) :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N)
      (g : P →+* N) (j : D →+* N), g.IsGalois ∧ j.comp f = g.comp i := by
  let := f.toAlgebra
  have : IsGalois B D := hf
  obtain ⟨p,hp⟩ := Normal.exists_isSplittingField B D
  let N := SplittingField (p.map i)
  have : NumberField N := NumberField.of_module_finite P _
  let g := algebraMap P N
  let := (g.comp i).toAlgebra
  have s : (p.map (algebraMap B N)).Splits := by
    change (p.map (g.comp i)).Splits
    rw [← Polynomial.map_map]
    exact IsSplittingField.splits N (p.map i)
  let j := IsSplittingField.lift D p s
  refine ⟨N,inferInstance,inferInstance,g,j.toRingHom,
    (RingHom.isGalois_algebraMap ..).mpr ⟨⟩, RingHom.ext j.commutes⟩

lemma splitting [BrauerInjection] (lg : LocalGal)
    (x : Br f) {m : ℕ} (hm : 0 < m)
    (fin : ∀ w : FinPlace D, loc hf w.toPlace x ^ m = 1)
    (real : ¬Even m → ClearReal hf x) :
    ∃ (P L : Type) (_ : Field P) (_ : NumberField P)
      (_ : Field L) (_ : NumberField L)
      (i : B →+* P) (g : P →+* L) (j : D →+* L) (e : j.comp f = g.comp i),
        i.degree = m ∧ g.IsGalois ∧ brRes hf _ _ _ e x = 1 := by
  obtain ⟨S,hS,bad⟩ := bad_places hf x
  obtain ⟨P,_,_,i,deg,locdeg,no⟩ := test_field hS hm
  obtain ⟨L,_,_,g,j,hg,e⟩ := upper hf i
  refine ⟨P,L,inferInstance,inferInstance,inferInstance,inferInstance,i,g,j,e,deg,hg,
    zero_of_loc hg _ ?_⟩
  rintro (u|u)
  · let v := u.restrict g
    let w := u.restrict j
    have c : v.restrict i = w.restrict f :=
      (FinPlace.restrict_comp ..).symm.trans (by rw [← e]; exact FinPlace.restrict_comp ..)
    have cv : v.toPlace.restrict i = (w.restrict f).toPlace :=
      congrArg Place.finite c
    refine through_square hf hg e lg x (u := u.toPlace) rfl rfl rfl cv ?_
    suffices loc hf w.toPlace x ^ (Place.map i cv).degree = 1 from this
    by_cases z : loc hf w.toPlace x = 1
    · rw [z,one_pow]
    have mem : v.restrict i ∈ S := by rw [c]; exact bad _ z
    have dv (b) (d : v.toPlace.restrict i = b) : m ∣ (Place.map i d).degree := by
      subst b; exact locdeg _ mem
    obtain ⟨n,en⟩ := dv _ cv
    rw [en,pow_mul,fin,one_pow]
  · refine loc_infinite hg lg ?_ (w := u) (v := u.comap g) rfl
    intro a b sq
    exact (res_chain hf hg e sq x).trans (real (no a) _ _ _)

end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
