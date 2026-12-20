module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Low
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Cospan

/-!
# Selmer exact sequence for a cospan
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Cx Function
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Cospan

universe u v w

variable (A : Cospan.{u, v, w})

abbrev diffMap : A.src ⟶ₖ A.allL := A.expanded.diff

abbrev fst (i : ℤ) : A.src.H i →+ A.U.H i :=
  (prod.π₁ ..).H i

def snd (v : Bool) (i : ℤ) : A.src.H i →+ (A.D v).H i :=
  ((pi.π _ v).H i).comp ((prod.π₂ ..).H i)

lemma diffMap_H {i : ℤ} (s : A.src.H i) (v : Bool) :
    (pi.π _ v).H i (A.diffMap.H i s) =
      (A.res v).H i (A.fst i s) - (A.inc v).H i (A.snd v i s) := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H]
  change ((A.res v).comp (prod.π₁ ..) -
    ((A.inc v).comp (pi.π _ v)).comp (prod.π₂ ..)).H i s = _
  rw [Hom.sub_H, Hom.comp_H, Hom.comp_H, Hom.comp_H]
  rfl

lemma fst_snd_ext {i : ℤ} {s t : A.src.H i}
    (h : A.fst i s = A.fst i t)
    (k : ∀ v, A.snd v i s = A.snd v i t) : s = t :=
  prod.H_ext h (pi.H_ext k)

lemma exists_fst_snd {i : ℤ} (x : A.U.H i) (y : ∀ v, (A.D v).H i) :
    ∃ s, A.fst i s = x ∧ ∀ v, A.snd v i s = y v := by
  obtain ⟨y,rfl⟩ := (pi.HEquiv _ _).surjective y
  obtain ⟨s,h⟩ := (prod.HEquiv _ _ _).surjective (x,y)
  rw [prod.HEquiv_apply, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨s,rfl,fun _ => rfl⟩

variable {X : Type*} [AddCommGroup X]
  {Q : Bool → Type*} [∀ v, AddCommGroup (Q v)]

def low (loc : X →+ ∀ v, Q v)
    (e : A.U.H 0 ≃+ X)
    (q : ∀ v, (A.L v).H 0 →+ Q v)
    (inj : ∀ v, Injective ((A.inc v).H 0))
    (ex : ∀ v, Exact ((A.inc v).H 0) (q v))
    (surj : ∀ v, Surjective (q v))
    (h : ∀ u v, q v ((A.res v).H 0 u) = loc (e u) v)
    (neg : Subsingleton (A.allL.H (-1))) :
    Low A.diffMap loc where
  left := e.toAddMonoidHom.comp (A.fst 0)
  right := AddMonoidHom.pi fun v => (q v).comp ((pi.π _ v).H 0)
  comm s := funext fun v => by
    change q v _ = loc (e _) v
    rw [diffMap_H, map_sub, (ex v _).mpr ⟨_,rfl⟩, sub_zero, h]
  neg := neg
  lift x y he := by
    obtain ⟨x,rfl⟩ := e.surjective x
    choose d hd using fun v =>
      (ex v ((A.res v).H 0 x - (pi.π _ v).H 0 y)).mp (by
        rw [map_sub, h, he, sub_eq_zero]
        rfl)
    obtain ⟨s,rfl,hs⟩ := A.exists_fst_snd x d
    exact ⟨s,rfl,pi.H_ext fun v => by rw [diffMap_H, hs, hd, sub_sub_cancel]⟩
  zero s he hd := by
    have hfst : A.fst 0 s = 0 := e.map_eq_zero_iff.mp he
    apply A.fst_snd_ext
    · rwa [map_zero]
    · intro v
      have hz := A.diffMap_H s v
      rw [hd, map_zero, hfst, map_zero] at hz
      apply inj v
      rw [map_zero, map_zero]
      exact (sub_eq_zero.mp hz.symm).symm
  surj a := by
    choose y hy using fun v => surj v (a v)
    obtain ⟨y,rfl⟩ := (pi.HEquiv _ _).surjective y
    exact ⟨y,funext hy⟩

lemma Hom.fst_natural {A : Cospan} {B : Cospan} (f : A.Hom B)
    {i : ℤ} (s : A.src.H i) :
    B.fst i (f.src.H i s) = f.U.H i (A.fst i s) := by
  rw [← AddMonoidHom.comp_apply, fst, ← Cx.Hom.comp_H]
  change (f.U.comp (prod.π₁ ..)).H i s = _
  rw [Cx.Hom.comp_H]; rfl

lemma ker_equiv {i : ℤ} (h : ∀ v, Subsingleton ((A.D v).H i))
    (K : AddSubgroup (A.U.H i))
    (hK : ∀ x, x ∈ K ↔ ∀ v, (A.res v).H i x = 0) :
    Nonempty ((A.diffMap.H i).ker ≃+ K) := by
  have e (s : A.src.H i) :
      A.diffMap.H i s = 0 ↔ A.fst i s ∈ K := by
    have t (v) := A.diffMap_H s v
    simp_rw [show ∀ v, A.snd v i s = 0 from fun _ => Subsingleton.elim ..,
      map_zero, sub_zero] at t
    simp_rw [hK, ← t]
    exact ⟨by intro z v; rw [z, map_zero],
      fun hz => pi.H_ext (by intro v; rw [hz, map_zero])⟩
  refine ⟨AddEquiv.ofBijective
    (((A.fst i).comp (A.diffMap.H i).ker.subtype).codRestrict K
      (fun s => (e _).mp s.property)) ⟨?_,?_⟩⟩
  · intro s t h
    exact Subtype.ext (A.fst_snd_ext (congrArg Subtype.val h) (fun _ => Subsingleton.elim ..))
  · rintro ⟨x,hx⟩
    obtain ⟨s,rfl,_⟩ := A.exists_fst_snd x 0
    exact ⟨⟨s,(e _).mpr hx⟩,rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Cospan
