module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Semilinear
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.PlaceIndex
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions

/-!
# Selmer groups: identification and maps
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel

open CategoryTheory BSD BSD.Common
open Function (Injective Surjective)

variable {K : Type} [Field K] [NumberField K]

section Quotient

variable {A : Points K} {C : Completions K} {D : AddSubgroup A.geom}

@[elab_as_elim]
lemma inductionOn {motive : Sel A C D → Prop} (x : Sel A C D)
    (cl : ∀ z hz hm, motive (cl D z hz hm)) : motive x := by
  obtain ⟨⟨z,hz,hm⟩⟩ := x
  exact cl z hz hm

lemma cl_eq_iff (z z' : Galois K → A.geom) (hz : LocallySplit A C z)
    (hz' : LocallySplit A C z') (hm hm') :
    cl D z hz hm = cl D z' hz' hm' ↔
      ∃ x ∈ D, ∀ σ, z σ - z' σ = A.act σ x - x :=
  QuotientAddGroup.eq_iff_sub_mem

lemma cl_add_of_eq (v w z : Galois K → A.geom) (h : ∀ σ, v σ + w σ = z σ)
    (hv hm₁ hw hm₂ hz hm₃) :
    cl (C := C) D v hv hm₁ + cl D w hw hm₂ = cl D z hz hm₃ := by
  have : v + w = z := funext h
  subst z; rfl


lemma shaCl_eq_iff (z z' : Galois K → A.geom) (hz : LocallySplit A C z)
    (hz' : LocallySplit A C z') :
    shaCl z hz = shaCl z' hz' ↔
      ∃ x, ∀ σ, z σ - z' σ = A.act σ x - x := by
  simp [shaCl, cl_eq_iff]

/-- Forgetting the group structure. -/
def equivRawSha (A : Points K) (C : Completions K) :
    Sel A C ⊤ ≃ Sha A C :=
  Equiv.symm <| Equiv.ofBijective
    (Quot.lift (fun x => shaCl x.val x.property)
      (fun _ _ => (shaCl_eq_iff _ _ _ _).mpr))
    ⟨by rintro ⟨x⟩ ⟨y⟩ h; exact Quot.sound ((shaCl_eq_iff _ _ _ _).mp h),
     fun x => inductionOn x (fun z hz _ => ⟨Quot.mk _ ⟨z,hz⟩, rfl⟩)⟩

lemma equivRawSha_shaCl (z : Galois K → A.geom) (hz : LocallySplit A C z) :
    equivRawSha A C (shaCl z hz) = Quot.mk _ ⟨z,hz⟩ :=
  (equivRawSha A C).apply_symm_apply (Quot.mk _ ⟨z,hz⟩)

variable {L : Type} [Field L] [NumberField L]
    {B : Points L} {C' : Completions L} {D' : AddSubgroup B.geom}

lemma maps_iff (i : K →+* L) (f : A.bc i ⟶ B)
    (u : Sel A C D → Sel B C' D') :
    Maps i f u ↔ ∀ z hz hm (j : GalLift i),
      ∃ hz' hm', u (cl D z hz hm) =
        cl D' (fun τ =>
          f.app _ (A.map j.hom j.comm (z (j.restrict τ)))) hz' hm' := by
  constructor
  · intro h z hz hm j
    obtain ⟨z',hz',hm',hu,h'⟩ := h z hz hm j.hom j.comm
    have := funext fun τ => h' _ _ (j.restrict_apply τ)
    change _ = z' at this
    subst z'
    exact ⟨hz',hm',hu⟩
  · intro h z hz hm k hk
    let j := GalLift.ofHom k hk
    obtain ⟨hz',hm',hu⟩ := h z hz hm j
    refine ⟨_,hz',hm',hu,fun σ τ h' => ?_⟩
    have : σ = j.restrict τ := AlgEquiv.ext fun x =>
      k.injective ((h' x).trans (j.restrict_apply τ x).symm)
    subst σ
    rfl

lemma Maps.unique {i : K →+* L} {f : A.bc i ⟶ B}
    {u u' : Sel A C D → Sel B C' D'}
    (h : Maps i f u) (h' : Maps i f u') : u = u' := by
  rw [maps_iff] at h h'
  funext x
  cases x using inductionOn with
  | cl z hz hm =>
    let j := GalLift.lift i
    obtain ⟨_,_,e⟩ := h z hz hm j
    obtain ⟨_,_,e'⟩ := h' z hz hm j
    exact e.trans e'.symm

end Quotient

private lemma equiv_of_surjections {P A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : P → A) (g : P → B) (hf : Surjective f) (hg : Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y)
    (add : ∀ x y, ∃ z, f z = f x + f y ∧ g z = g x + g y) :
    ∃ e : A ≃+ B, ∀ x, e (f x) = g x := by
  choose t ht using hf
  let e := g ∘ t
  have he (x) : e (f x) = g x := (h _ _).mp (ht _)
  have hb : Function.Bijective e := by
    constructor
    · intro a b hab
      exact (ht a).symm.trans (((h _ _).mpr hab).trans (ht b))
    · intro b
      obtain ⟨y,rfl⟩ := hg b
      exact ⟨_, he y⟩
  refine ⟨⟨Equiv.ofBijective e hb, ?_⟩, he⟩
  intro a b
  obtain ⟨z,hz,hz'⟩ := add (t a) (t b)
  rw [ht, ht] at hz
  rw [← hz]
  exact (he z).trans hz'

local notation "classOf" => CRep.H1.mk

lemma locallySplit_iff (G : GS K) [G.LocallyFiniteType] [Places K]
    (C : Completions K) (z : G.galPts.Z1) :
    LocallySplit G.spec C (fun σ => G.galPtsEquiv (z σ)) ↔
      classOf z ∈ G.sha := by
  have H :
      (∀ v, Split G.spec (fun σ => G.galPtsEquiv (z σ)) (C.atPlace v).F) ↔
        classOf z ∈ G.sha := by
    rw [← placeEquivIndex.forall_congr_right, G.mem_sha_iff_galBcH1]
    refine forall_congr' fun v => ?_
    let i := GalAbs.lift K (C.atPlace (placeEquivIndex v)).F
    rw [← G.galBcH1_eq_zero_iff (C.localEquiv v), G.galBcH1_algebraMap i]
    exact split_iff G z i
  exact ⟨fun h => H.mp h.split, fun h =>
    ⟨(IsLocallyConstant.iff_continuous z).mpr z.continuous, z.mul, H.mpr h⟩⟩

variable {G : GS K} [G.LocallyFiniteType] {M : CRep ℤ (GalAbs K)}

/-- D is modeled by the embedding p of representations. -/
structure Match (D : AddSubgroup G.spec.geom) (p : M ⟶ G.galPts) : Prop where
  injective : Injective p
  mem_iff (x) : x ∈ D ↔ ∃ y, G.galPtsEquiv (p y) = x

namespace Match

variable {D : AddSubgroup G.spec.geom} {p : M ⟶ G.galPts}
  (h : Match D p)

omit [NumberField K] in
include h in
lemma mem (x : M) : G.galPtsEquiv (p x) ∈ D :=
  (h.mem_iff _).mpr ⟨x,rfl⟩

include h in
lemma lift {C : Completions K} (w : Galois K → G.spec.geom)
    (hw : LocallySplit G.spec C w) (hm : ∀ σ, w σ ∈ D) :
    ∃ z : M.Z1, w = fun σ => G.galPtsEquiv (p (z σ)) := by
  choose z hz using fun σ => (h.mem_iff _).mp (hm σ)
  have e : w = fun σ => G.galPtsEquiv (p (z σ)) := funext fun σ => (hz σ).symm
  subst w
  refine ⟨.mk z ?_ ?_, rfl⟩
  · refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).mpr fun σ => ?_)
    obtain ⟨U,o,s,c⟩ := (IsLocallyConstant.iff_exists_open _).mp hw.continuous σ
    exact ⟨U,o,s,fun τ t => h.injective (c τ t)⟩
  · intro σ τ
    apply h.injective
    rw [map_add, p.comm]
    exact hw.cocycle σ τ

include h in
lemma cl_eq_iff (C : Completions K) (z z' : M.Z1) (hz hm hz' hm') :
    cl (C := C) D (fun σ => G.galPtsEquiv (p (z σ))) hz hm =
      cl D (fun σ => G.galPtsEquiv (p (z' σ))) hz' hm' ↔
    classOf z = classOf z' := by
  rw [Sel.cl_eq_iff, CRep.H1.mk_eq_mk_iff]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨y,rfl⟩ := (h.mem_iff _).mp hx
    refine ⟨y,CRep.Z1.ext fun σ => h.injective ?_⟩
    rw [CRep.coboundary_apply, CRep.Z1.sub_apply, map_sub, map_sub, p.comm]
    exact (he σ).symm
  · rintro ⟨y,hz⟩
    refine ⟨_,h.mem y,fun σ => ?_⟩
    change p (z σ) - p (z' σ) = G.galPts.ρ σ (p y) - p y
    rw [← p.comm, ← map_sub, ← map_sub, ← CRep.coboundary_apply, hz]
    rfl

variable [Places K] (C : Completions K)

lemma locallySplit_sub (p : M ⟶ G.galPts) (z : M.Z1) :
    LocallySplit G.spec C (fun σ => G.galPtsEquiv (p (z σ))) ↔
      classOf z ∈ G.sha.comap p.H1.toAddMonoidHom :=
  locallySplit_iff G C (p.Z1 z)

include h in
private lemma exists_equiv :
    ∃ e : Sel G.spec C D ≃+ G.sha.comap p.H1.toAddMonoidHom,
      ∀ (z : M.Z1) hz hm,
        (e (cl D (fun σ => G.galPtsEquiv (p (z σ))) hz hm)).val = classOf z := by
  let S := G.sha.comap p.H1.toAddMonoidHom
  let P := {z : M.Z1 // classOf z ∈ S}
  let f : P → Sel G.spec C D := fun ⟨z,hz⟩ =>
    cl D _ ((locallySplit_sub C p _).mpr hz) (fun σ => h.mem (z σ))
  let g : P → S := fun ⟨z,hz⟩ => ⟨_,hz⟩
  refine (equiv_of_surjections f g ?_ ?_ ?_ ?_).imp fun e he z hz _ =>
    congrArg Subtype.val (he ⟨z,(locallySplit_sub C p _).mp hz⟩)
  · intro x
    cases x using inductionOn with
    | cl w hw hm =>
      obtain ⟨z,rfl⟩ := h.lift w hw hm
      exact ⟨⟨z,(locallySplit_sub C p z).mp hw⟩, rfl⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := CRep.H1.mk_surjective y
    exact ⟨⟨z,hy⟩, rfl⟩
  · rintro ⟨z,hz⟩ ⟨w,hw⟩
    rw [Subtype.ext_iff]
    exact h.cl_eq_iff C z w _ _ _ _
  · rintro ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨⟨z+w,S.add_mem hz hw⟩,
      (cl_add_of_eq _ _ _ (by intro; simp) _ _ _ _ _ _).symm, rfl⟩

/-- Comparison: Selmer group with coefficients D is the preimage of
Sha in H¹(M). -/
def equiv : Sel G.spec C D ≃+ G.sha.comap p.H1.toAddMonoidHom :=
  (h.exists_equiv C).choose

lemma equiv_cl (z : M.Z1) (hz hm) :
    (h.equiv C (cl D (fun σ => G.galPtsEquiv (p (z σ))) hz hm)).val = classOf z :=
  (h.exists_equiv C).choose_spec z hz hm

lemma equiv_eq_iff (x : Sel G.spec C D) (z : M.Z1) :
    (h.equiv C x).val = classOf z ↔
      ∃ hz hm, x = cl D (fun σ => G.galPtsEquiv (p (z σ))) hz hm := by
  constructor
  · intro e
    have hz := (locallySplit_sub C p z).mpr (e ▸ (h.equiv C x).property)
    exact ⟨hz,fun _ => h.mem _, (h.equiv C).injective (Subtype.ext
      (e.trans (h.equiv_cl C z hz _).symm))⟩
  · rintro ⟨_,_,rfl⟩
    exact h.equiv_cl C z _ _

lemma equiv_eq_iff_of_eq (x : Sel G.spec C D) (z : M.Z1)
    (y : Galois K → G.spec.geom) (e : (fun σ => G.galPtsEquiv (p (z σ))) = y) :
    (h.equiv C x).val = classOf z ↔ ∃ hz hm, x = cl D y hz hm := by
  subst y; exact h.equiv_eq_iff C x z

variable {C} {L : Type} [Field L] [NumberField L] [Places L]
  {G' : GS L} [G'.LocallyFiniteType] {M' : CRep ℤ (GalAbs L)}
  {C' : Completions L} {D' : AddSubgroup G'.spec.geom} {p' : M' ⟶ G'.galPts}

/-- Compare Maps using compatible semilinear maps on coefficients. -/
lemma maps_iff (h' : Match D' p')
    (i : K →+* L) (f : G.bc i ⟶ G') (w : ∀ j : GalLift i, M.res j.restrict ⟶ M')
    (sq : ∀ j, w j ≫ p' = p.res j.restrict ≫ G.galLift j ≫ f.onGalPts)
    (u : Sel G.spec C D → Sel G'.spec C' D') :
    Maps i f.spec u ↔ ∀ x j, (h'.equiv C' (u x)).val =
      CRep.mapH1 _ (w j) (h.equiv C x).val := by
  rw [Sel.maps_iff]
  have E (z : M.Z1) (j : GalLift i) :
      (fun τ => G'.galPtsEquiv (p' (CRep.mapZ1 _ (w j) z τ))) =
        fun τ => f.spec.app (algebraMap L _) (G.spec.map j.hom j.comm
          (G.galPtsEquiv (p (z (j.restrict τ))))) :=
    funext fun τ => congrArg (fun k : M.res j.restrict ⟶ G'.galPts =>
      k (z (j.restrict τ))) (sq j)
  constructor
  · intro hu x j
    cases x using inductionOn with
    | cl y hy hm =>
      obtain ⟨z,rfl⟩ := h.lift y hy hm
      rw [h.equiv_cl C z, CRep.mapH1_mk]
      exact (h'.equiv_eq_iff_of_eq C' _ _ _ (E z j)).mpr (hu _ hy hm j)
  · intro hu y hy hm j
    obtain ⟨z,rfl⟩ := h.lift y hy hm
    specialize hu (cl D _ hy hm) j
    rw [h.equiv_cl C z, CRep.mapH1_mk] at hu
    exact (h'.equiv_eq_iff_of_eq C' _ _ _ (E z j)).mp hu

/-- Single-lift version. -/
lemma maps_iff_at (h' : Match D' p')
    (i : K →+* L) (f : G.bc i ⟶ G') (j : GalLift i) (w : M.res j.restrict ⟶ M')
    (sq : w ≫ p' = p.res j.restrict ≫ G.galLift j ≫ f.onGalPts)
    (u : Sel G.spec C D → Sel G'.spec C' D') :
    Maps i f.spec u ↔ ∀ x, (h'.equiv C' (u x)).val =
      CRep.mapH1 _ w (h.equiv C x).val := by
  choose g hg using fun k => GalLift.exists_conj k j
  let conj k := M.conjResHom _ _ (g k) (k.restrict_conj j _ (hg k))
  have sq' k :
      (conj k ≫ w) ≫ p' = p.res k.restrict ≫ G.galLift k ≫ f.onGalPts := by
    rw [Category.assoc, sq]
    refine CRep.hom_ext fun x => ?_
    change f.onGalPts (G.galLift j (p (M.ρ (g k) x))) = f.onGalPts (G.galLift k (p x))
    rw [p.comm, G.galLift_conj k j _ (hg k)]
  rw [h.maps_iff h' i f (fun k => conj k ≫ w) sq']
  have e k : CRep.mapH1 _ (conj k ≫ w) = CRep.mapH1 _ w :=
    CRep.mapH1_conjugate _ _ (g k) (k.restrict_conj j _ (hg k)) _ _ (fun _ => rfl)
  simp only [e, forall_const]

lemma mapsBase_iff {H : GS K} [H.LocallyFiniteType] {N : CRep ℤ (GalAbs K)}
    {C' : Completions K} {D' : AddSubgroup H.spec.geom} {q : N ⟶ H.galPts}
    (h' : Match D' q) (f : G ⟶ H) (w : M ⟶ N)
    (sq : w ≫ q = p ≫ f.onGalPts)
    (u : Sel G.spec C D → Sel H.spec C' D') :
    MapsBase f.spec u ↔ ∀ x, (h'.equiv C' (u x)).val =
      w.H1 (h.equiv C x).val :=
  h.maps_iff_at h' (.id K) f (.id K) w (by rw [GS.galLift_id]; exact sq) u

end Match

variable (G)

omit [NumberField K] in
lemma topMatch : Match ⊤ (𝟙 G.galPts) where
  injective := fun _ _ h => h
  mem_iff _ := ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩

variable [Places K] (C : Completions K)

/-- Full coefficients give Sha. -/
@[expose] def toSha : Sel G.spec C ⊤ ≃+ G.Sha :=
  ((topMatch G).equiv C).trans (AddEquiv.addSubgroupCongr (by
    rw [CRep.Hom.H1_id]
    rfl))

lemma val_toSha (x) :
    (toSha G C x).val = ((topMatch G).equiv C x).val := rfl

lemma toSha_shaCl (z : G.galPts.Z1) (hz) :
    (toSha G C (shaCl (fun σ => G.galPtsEquiv (z σ)) hz)).val = classOf z :=
  (topMatch G).equiv_cl C z hz _

omit [Places K] in
lemma lift_sha {y : Galois K → G.spec.geom}
    (hy : LocallySplit G.spec C y) :
    ∃ z : G.galPts.Z1, y = fun σ => G.galPtsEquiv (z σ) :=
  (topMatch G).lift y hy (fun _ => trivial)

variable {G C}

/-- Action on Sha. -/
lemma maps_sha_iff {L : Type} [Field L] [NumberField L] [Places L]
    {H : GS L} [H.LocallyFiniteType] {C' : Completions L}
    (i : K →+* L) (f : G.bc i ⟶ H)
    (u : Sel G.spec C ⊤ → Sel H.spec C' ⊤) :
    Maps i f.spec u ↔
      ∀ x, toSha H C' (u x) = f.onSha (G.shaBc i (toSha G C x)) := by
  rw [(topMatch G).maps_iff (topMatch H) i f
    (fun j => G.galLift j ≫ f.onGalPts) (fun _ => rfl)]
  refine forall_congr' fun x => ?_
  rw [Subtype.ext_iff, GS.NatHom.val_onSha, GS.val_shaBc, val_toSha, val_toSha]
  refine Iff.trans ?_ (forall_const (α := GalLift i))
  refine forall_congr' fun j => ?_
  rw [G.galBcH1_apply j, CRep.mapH1_eq, CRep.Hom.H1_comp, CRep.mapH1_eq]
  rfl

lemma mapsBase_sha_iff {H : GS K} [H.LocallyFiniteType] {C' : Completions K}
    (f : G ⟶ H) (u : Sel G.spec C ⊤ → Sel H.spec C' ⊤) :
    MapsBase f.spec u ↔ ∀ x, toSha H C' (u x) = f.onSha (toSha G C x) := by
  refine (maps_sha_iff (.id K) (G := G) f u).trans ?_
  rw [G.shaBc_id]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel
