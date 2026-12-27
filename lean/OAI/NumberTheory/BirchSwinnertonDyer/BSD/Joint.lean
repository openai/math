module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Separation of labels

Joint injectivity in coefficients is preserved (even infinite families).
In particular reduction modulo an unbounded family of moduli is
jointly monic on integral labels.
-/

namespace BSD.Probe.Stone.Privacy

universe u
variable {P : Probe.{u}} {B : P.Stone} (q : B.Privacy)
variable {I : Type*} {M : Type u} {N : I → Type u}
variable [AddCommGroup M] [∀ i, AddCommGroup (N i)]
  (f : ∀ i, M →+ N i) (hf : ∀ x y : M, (∀ i, f i x = f i y) → x = y)
variable {U : P.C}

include hf


lemma push_joint_zero {x : q.W M U} (hx : ∀ i, q.push (f i) x = 0) : x = 0 := by
  apply (q.W M).sheaf.sep
  apply (q.loc_cls x).mono
  rintro V a ⟨y,hy⟩
  rw [PreAb.res_zero, ← hy, cls_eq_zero]
  intro u v h
  apply hf
  intro i
  have r : q.read (y.map (f i)) := by
    rw [← cls_eq_zero, ← push_cls, hy, ← PreAb.Hom.natural, hx, PreAb.res_zero]
  exact r _ _ h

lemma push_joint {x y : q.W M U} (h : ∀ i, q.push (f i) x = q.push (f i) y) : x = y :=
  sub_eq_zero.mp (q.push_joint_zero f hf (fun i => by rw [PreAb.Hom.app_sub,h,sub_self]))

lemma push_joint_mono {X : P.RAb} {x y : X ⟶ q.W M}
    (h : ∀ i, x ≫ q.push (f i) = y ≫ q.push (f i)) : x = y :=
  RAb.hom_ext _ _ (fun z => q.push_joint f hf (fun i => by
    rw [← RAb.comp_apply,h]; rfl))

lemma groupMap_joint_mono (S : B.Privacy) {X : P.RAb} {x y : X ⟶ (S.group q M : P.RAb)}
    (h : ∀ i, x ≫ S.groupMap q (f i) = y ≫ S.groupMap q (f i)) : x = y := by
  rw [← cancel_mono (S.group q M).arrow]
  apply q.push_joint_mono f hf
  intro i
  rw [Category.assoc, Category.assoc, ← groupMap_arrow,
    ← Category.assoc, h, Category.assoc]

end BSD.Probe.Stone.Privacy

namespace BSD.P3.CoeffMod

lemma cast_joint {I : Type*} (n : I → ℕ) (hn : ∀ k, ∃ i, k < n i) (x y : ZMod 0)
    (h : ∀ i, cast (dvd_zero (n i)) x = cast (dvd_zero (n i)) y) : x = y := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  suffices a = b by rw [this]
  obtain ⟨i,hi⟩ := hn (a-b).natAbs
  have e := h i
  rw [cast_int,cast_int,← sub_eq_zero,← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  by_contra ne
  exact hi.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero e (sub_ne_zero.mpr ne))

end BSD.P3.CoeffMod

namespace BSD.P2.Realization

open P3.CoeffMod

variable (R : Realization) {I : Type*} {X : R.sat.RAb}

lemma label_joint (D : R.Rect) {M : ModuleCat ℤ} {N : I → ModuleCat ℤ}
    (f : ∀ i, M ⟶ N i) (hf : ∀ x y, (∀ i, f i x = f i y) → x = y)
    {x y : X ⟶ (R.label D).obj M}
    (h : ∀ i, x ≫ (R.label D).map (f i) = y ≫ (R.label D).map (f i)) : x = y :=
  R.q.up.groupMap_joint_mono (fun i => (f i).hom.toAddMonoidHom) hf _ h

variable (n : I → ℕ) (hn : ∀ k, ∃ i, k < n i)

include hn

lemma label_cast_joint (D : R.Rect)
    {x y : X ⟶ (R.label D).obj (cyc 0)}
    (h : ∀ i, x ≫ (R.label D).map (P3.CoeffMod.cast (dvd_zero (n i))) =
      y ≫ (R.label D).map (P3.CoeffMod.cast (dvd_zero (n i)))) : x = y :=
  R.label_joint D _ (cast_joint n hn) h

lemma trans_joint {x y : X ⟶ R.Wmod 0}
    (h : ∀ i, x ≫ R.trans (dvd_zero (n i)) = y ≫ R.trans (dvd_zero (n i))) : x = y :=
  R.label_cast_joint n hn _ h

lemma red_joint {x y : End (R.Wmod 0)}
    (h : ∀ i, R.red (dvd_zero (n i)) x = R.red (dvd_zero (n i)) y) : x = y :=
  End.coeHom_injective (R.trans_joint n hn (fun i => by
    rw [← trans_red, ← trans_red, h]))

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
