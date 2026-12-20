module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Formula
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.FormulaField
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Lift

/-!
# Group law over local rings

The polynomial relation uniquely specifies addition. Existence is obtained first
over local domains by the field computation, then by universal lifting in general.
No regularity hypothesis on the test ring is needed.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable {E : Curve}
  {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {F : Type} [Field F]

namespace Proj

variable [E.Smooth R]

open IsLocalRing in
theorem exists_col_prim (P Q : E.Proj R) : ∃ i, (P.col Q i).Prim := by
  have := E.smooth_map (residue R)
  obtain ⟨i, hi⟩ := col_prim_field (P.map (residue R)) (Q.map (residue R))
  refine ⟨i, (Kum.prim_map_iff _ (residue R)).mp ?_⟩
  rw [map_col, Kum.prim_scale_iff]
  exact ⟨hi, ((Units.isUnit _).pow _).mul ((Units.isUnit _).pow _)⟩

theorem AddRel.unique {P Q T U : E.Proj R}
    (ht : P.AddRel Q T) (hu : P.AddRel Q U) : T = U := by
  obtain ⟨i, hi⟩ := exists_col_prim P Q
  exact unique_of_rep hi (ht i) (hu i)

private theorem exists_addRel_domain [IsDomain R] (P Q : E.Proj R) :
    ∃ T, P.AddRel Q T := by
  obtain ⟨F,_,f,_,hf⟩ := smooth_embeds E R
  obtain ⟨p,hp⟩ := Point.toProj_bijective.surjective (P.map f)
  obtain ⟨q,hq⟩ := Point.toProj_bijective.surjective (Q.map f)
  have hpq := p.addRel_toProj q
  rw [hp,hq] at hpq
  have hm (i) : ((P.col Q i).map f).Rep (p+q).toProj.kum :=
    Kum.Rep.trans ⟨_, map_col ..⟩ (hpq i)
  obtain ⟨i, hi⟩ := exists_col_prim P Q
  have he : (P.col Q i).Eqn E :=
    Kum.eqn_of_map hf ((hm i).eqn (p+q).toProj.kum_eqn)
  obtain ⟨T,ht⟩ := Kum.exists_rep hi he
  have ht' : T.map f = (p+q).toProj :=
    unique_of_rep (hi.map f) (rep_map ht f) (hm i)
  refine ⟨T, fun j => rep_of_map hf ?_⟩
  rw [ht']
  exact hm j

theorem exists_addRel (P Q : E.Proj R) : ∃ T, P.AddRel Q T := by
  obtain ⟨D,_,_,f,p,q,_,_,_,_,hp,hq,_⟩ := triple_lift P Q 0
  obtain ⟨T,hT⟩ := exists_addRel_domain p q
  rw [← hp, ← hq]
  exact ⟨_,hT.map f⟩

def add (P Q : E.Proj R) : E.Proj R := (exists_addRel P Q).choose

instance : Add (E.Proj R) := ⟨add⟩

theorem addRel (P Q : E.Proj R) : P.AddRel Q (P+Q) :=
  (exists_addRel P Q).choose_spec

theorem AddRel.eq_add {P Q T : E.Proj R} (h : P.AddRel Q T) : T = P+Q :=
  h.unique (addRel P Q)

@[simp] theorem map_add [E.Smooth S] (f : R →+* S) (P Q : E.Proj R) :
    (P+Q).map f = P.map f + Q.map f :=
  ((addRel P Q).map f).eq_add

end Proj

@[simp] theorem Point.toProj_add [E.Smooth F] (P Q : E.Point F) :
    (P+Q).toProj = P.toProj + Q.toProj :=
  (P.addRel_toProj Q).eq_add

namespace Proj

private def Laws [E.Smooth R] (P Q T : E.Proj R) : Prop :=
  (P+Q)+T = P+(Q+T) ∧ -P + P = 0

private theorem field_laws [E.Smooth F] (P Q T : E.Proj F) : Laws P Q T := by
  obtain ⟨p,rfl⟩ := Point.toProj_bijective.surjective P
  obtain ⟨q,rfl⟩ := Point.toProj_bijective.surjective Q
  obtain ⟨t,rfl⟩ := Point.toProj_bijective.surjective T
  exact ⟨by simp only [← Point.toProj_add, add_assoc],
    by rw [← Point.toProj_neg, ← Point.toProj_add, neg_add_cancel, Point.toProj_zero]⟩

variable [E.Smooth R]

private theorem laws (P Q T : E.Proj R) : Laws P Q T := by
  obtain ⟨D,_,_,g,p,q,t,_,_,_,rfl,rfl,rfl⟩ := triple_lift P Q T
  obtain ⟨F,_,f,_,hf⟩ := smooth_embeds E D
  obtain ⟨ha,hn⟩ := field_laws (p.map f) (q.map f) (t.map f)
  simp only [← map_add] at ha
  rw [← map_neg, ← map_add, ← map_zero (E := E) f] at hn
  constructor
  · simpa only [map_add] using congrArg (map g) (map_injective hf ha)
  · simpa only [map_add, map_neg, map_zero] using congrArg (map g) (map_injective hf hn)

theorem add_laws (P Q T : E.Proj R) : (P+Q)+T = P+(Q+T) ∧ -P + P = 0 :=
  laws P Q T

instance : AddCommGroup (E.Proj R) where
  add_assoc P Q T := (add_laws P Q T).1
  zero_add P := P.addRel_zero.comm.eq_add.symm
  add_zero P := P.addRel_zero.eq_add.symm
  neg_add_cancel P := (add_laws P 0 0).2
  add_comm P Q := (addRel P Q).comm.eq_add
  nsmul := nsmulRec
  zsmul := zsmulRec

variable [E.Smooth S]

@[expose] def mapAddHom (f : R →+* S) : E.Proj R →+ E.Proj S :=
  .mk' (map f) (map_add f)

@[simp] theorem mapAddHom_apply (f : R →+* S) (P : E.Proj R) :
    mapAddHom f P = P.map f := rfl

@[simp] theorem map_sub (f : R →+* S) (P Q : E.Proj R) :
    (P-Q).map f = P.map f - Q.map f :=
  _root_.map_sub (mapAddHom f) P Q

@[simp] theorem map_nsmul (f : R →+* S) (n : ℕ) (P : E.Proj R) :
    (n • P).map f = n • P.map f :=
  _root_.map_nsmul (mapAddHom f) n P

@[simp] theorem map_zsmul (f : R →+* S) (n : ℤ) (P : E.Proj R) :
    (n • P).map f = n • P.map f :=
  _root_.map_zsmul (mapAddHom f) n P

end Proj

/-- Comparison with field points. -/
@[expose] def project (E : Curve) (F : Type) [Field F] [E.Smooth F] : E.Point F ≃+ E.Proj F where
  toEquiv := .ofBijective Point.toProj Point.toProj_bijective
  map_add' := Point.toProj_add

@[simp] theorem project_apply [E.Smooth F] (P : E.Point F) :
    E.project F P = P.toProj := rfl

@[simp] theorem project_symm_toProj [E.Smooth F] (P : E.Point F) :
    (E.project F).symm P.toProj = P :=
  (E.project F).symm_apply_apply P

@[simp] theorem toProj_project_symm [E.Smooth F] (P : E.Proj F) :
    ((E.project F).symm P).toProj = P :=
  (E.project F).apply_symm_apply P

namespace Point

variable [E.Smooth F]

theorem toProj_injective : Function.Injective (Point.toProj : E.Point F → _) :=
  toProj_bijective.injective

@[simp] theorem toProj_inj (P Q : E.Point F) :
    P.toProj = Q.toProj ↔ P = Q :=
  toProj_injective.eq_iff

@[simp] theorem toProj_eq_zero (P : E.Point F) : P.toProj = 0 ↔ P = 0 :=
  toProj_inj P 0

@[simp] theorem toProj_sub (P Q : E.Point F) :
    (P-Q).toProj = P.toProj - Q.toProj :=
  map_sub (E.project F) P Q

@[simp] theorem toProj_nsmul (n : ℕ) (P : E.Point F) :
    (n • P).toProj = n • P.toProj :=
  map_nsmul (E.project F) n P

@[simp] theorem toProj_zsmul (n : ℤ) (P : E.Point F) :
    (n • P).toProj = n • P.toProj :=
  map_zsmul (E.project F) n P

end Point

end OAI.NumberTheory.BSD.RADCOM.Curve
