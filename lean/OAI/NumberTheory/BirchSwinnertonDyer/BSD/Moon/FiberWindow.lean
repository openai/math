module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Loom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
Transport the lifting result to an affine base in lands using the pic and function
comparisons.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon
open Common Land

variable {X Y Z V : Land}

section

variable {R S T : Type}
variable [CommRing R] [IsNoetherianRing R] [Countable R]
variable [CommRing S] [IsNoetherianRing S] [Countable S]
variable [CommRing T] [IsNoetherianRing T] [Countable T]
variable {f : X ⟶ spec R} {g : Y ⟶ spec S} {e : Z ⟶ spec T}
variable {a : R →+* S} {b : S →+* T}
variable {i : Y ⟶ X} {j : Z ⟶ Y}

namespace PB

variable (h : PB i g f (specMap a))

def stockPic : (f.view.bc a).Pics ≃+ Y.Pic :=
  let u := i.viewBc a h.w
  have : IsIso u := viewBc_isIso h
  let v : (f.view.bc a).Pics ≃+ g.view.Pics :=
    { u.pullCls with
      invFun := (inv u).pullCls
      left_inv := fun x => show (inv u).pullCls (u.pullCls x) = x by simp
      right_inv := fun x => show u.pullCls ((inv u).pullCls x) = x by simp }
  v.trans g.viewPic.symm

def stockFunc : (f.view.bc a).Func ≃+* Y.Sec :=
  let u := i.viewBc a h.w
  have : IsIso u := viewBc_isIso h
  (Sch.funcEquiv (asIso u)).toRingEquiv.trans g.viewFunc.symm

lemma view_stockPic (p : (f.view.bc a).Pics) :
    g.viewPic (h.stockPic p) = (i.viewBc a h.w).pullCls p :=
  g.viewPic.apply_symm_apply _

lemma view_stockFunc (x : (f.view.bc a).Func) :
    g.viewFunc (h.stockFunc x) = (i.viewBc a h.w).pullFun x :=
  by simp [stockFunc]

lemma stockPic_bcCls (L : X.Pic) :
    h.stockPic (f.view.bcCls a (f.viewPic L)) = i.pic L := by
  apply g.viewPic.injective
  rw [view_stockPic, viewBc_pullCls]

lemma pic_stockPic (hj : j ≫ g = e ≫ specMap b)
    (k : PB (j ≫ i) e f (specMap (b.comp a))) (p : (f.view.bc a).Pics) :
    j.pic (h.stockPic p) = k.stockPic ((f.view.bc a).bcCls b p) := by
  apply e.viewPic.injective
  rw [← viewBc_pullCls hj, view_stockPic, view_stockPic, Sch.bcCls_pullCls,
    Sch.pullCls_pullCls, viewBc_comp]
  rfl

lemma res_stockFunc (hj : j ≫ g = e ≫ specMap b)
    (k : PB (j ≫ i) e f (specMap (b.comp a))) (x : (f.view.bc a).Func) :
    j.res (h.stockFunc x) = k.stockFunc ((f.view.bc a).funcBc b x) := by
  have comm : g.view.funcBc b ((i.viewBc a h.w).pullFun x) =
      ((i.viewBc a h.w).bc b).pullFun ((f.view.bc a).funcBc b x) :=
    Sch.func_ext fun _ => by
      rw [Sch.eval_funcBc, Sch.eval_pullFun, Sch.eval_pullFun, Sch.eval_funcBc]; rfl
  apply e.viewFunc.injective
  rw [← viewBc_pullFun hj, view_stockFunc, view_stockFunc, comm, ← Sch.pullFun_comp,
    viewBc_comp]
  rfl

end PB
end

namespace AffineLift

/-! ### Étale ring extension as a land -/

lemma status {R S : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
    [CommRing S] {a : R →+* S} (ha : Etale (spMap a)) :
    IsNoetherianRing S ∧ Countable S := by
  have ft : a.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (by
      change LocallyOfFiniteType (spMap a)
      infer_instance)
  let := a.toAlgebra
  have : Algebra.FiniteType R S := ft
  exact ⟨Algebra.FiniteType.isNoetherianRing R S, countable_of_finiteType a ft⟩

/-- Factor an outer PB horizontally through a given factorization on the base. -/
lemma factor {i : Z ⟶ X} {g : Z ⟶ V} {f : X ⟶ Y} {x : V ⟶ Y}
    (hp : PB i g f x) {W : Land} (d : V ⟶ W) (b : W ⟶ Y) (e : d ≫ b = x)
    (hb : Et b) :
    ∃ (T : Land) (a : T ⟶ X) (f₁ : T ⟶ W) (r : Z ⟶ T),
      PB a f₁ f b ∧ PB r g f₁ d ∧ r ≫ a = i := by
  subst x
  obtain ⟨T, f₁, a, h⟩ := hb.ft.pb f
  obtain ⟨r, hr, rfl⟩ := h.exists_lift (g ≫ d) i (by rw [Category.assoc, hp.w])
  exact ⟨_, a, f₁, r, h.flip, PB.of_right hp hr h.flip, rfl⟩

variable {R k : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
variable [Field k] [IsAlgClosed k] [Countable k]
variable {i : Z ⟶ X} {g : Z ⟶ spec k} {f : X ⟶ spec R} {x : spec k ⟶ spec R}

lemma root (hf : f.view.FiniteP) (hp : PB i g f x) (m : ℕ) (hm : IsUnit (m : k))
    (L : X.Pic) (N : Z.Pic) (he : m • N = i.pic L) :
    ∃ (Y₁ X₁ : Land) (a : X₁ ⟶ X) (f₁ : X₁ ⟶ Y₁) (b : Y₁ ⟶ spec R)
      (d : spec k ⟶ Y₁) (r : Z ⟶ X₁), Et b ∧ PB a f₁ f b ∧ PB r g f₁ d ∧
      d ≫ b = x ∧ r ≫ a = i ∧
      ∃ M : X₁.Pic, m • M = a.pic L ∧ r.pic M = N := by
  obtain ⟨v, rfl⟩ : ∃ v, specMap v = x := ⟨_, specMap_of_ring x⟩
  obtain ⟨N, rfl⟩ := hp.stockPic.surjective N
  obtain ⟨T, _, b, d, rfl, hb, M, hM, hs⟩ :=
    Sch.loom.root hf v m hm (f.viewPic L) N
      (hp.stockPic.injective (by rw [map_nsmul, PB.stockPic_bcCls, he]))
  obtain ⟨_, _⟩ := status hb
  have et : Et (specMap b) := by unfold Et; rw [specMap_spMap]; exact hb
  obtain ⟨X₁, a, f₁, r, h₁, h₂, rfl⟩ := factor hp _ _ (specMap_comp d b).symm et
  rw [Sch.specializePic_rfl] at hs
  exact ⟨_, X₁, a, f₁, _, _, r, et, h₁, h₂, (specMap_comp d b).symm, rfl,
    h₁.stockPic M, by rw [← map_nsmul, hM, PB.stockPic_bcCls],
    (h₁.pic_stockPic h₂.w hp M).trans (congrArg hp.stockPic hs)⟩

lemma idem (hf : f.view.FiniteP) (hp : PB i g f x) (s : Z.Sec) (hs : IsIdempotentElem s) :
    ∃ (Y₁ X₁ : Land) (a : X₁ ⟶ X) (f₁ : X₁ ⟶ Y₁) (b : Y₁ ⟶ spec R)
      (d : spec k ⟶ Y₁) (r : Z ⟶ X₁), Et b ∧ PB a f₁ f b ∧ PB r g f₁ d ∧
      d ≫ b = x ∧ r ≫ a = i ∧
      ∃ t : X₁.Sec, IsIdempotentElem t ∧ r.res t = s := by
  obtain ⟨v, rfl⟩ : ∃ v, specMap v = x := ⟨_, specMap_of_ring x⟩
  obtain ⟨s, rfl⟩ := hp.stockFunc.surjective s
  obtain ⟨T, _, b, d, rfl, hb, t, ht, he⟩ :=
    Sch.loom.idem hf v s (hp.stockFunc.injective (by rw [map_mul]; exact hs))
  obtain ⟨_, _⟩ := status hb
  have et : Et (specMap b) := by unfold Et; rw [specMap_spMap]; exact hb
  obtain ⟨X₁, a, f₁, r, h₁, h₂, rfl⟩ := factor hp _ _ (specMap_comp d b).symm et
  rw [Sch.specializeFunc_rfl] at he
  exact ⟨_, X₁, a, f₁, _, _, r, et, h₁, h₂, (specMap_comp d b).symm, rfl,
    h₁.stockFunc t, ht.map _, (h₁.res_stockFunc h₂.w hp t).trans (congrArg hp.stockFunc he)⟩

end AffineLift
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
