module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension helpers for section-array codes

The finite places where the crossing argument uses dimension counts.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.G.Cross
open Function Module LinearMap

structure Dim (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (d : ℤ) : Prop where
  fd : FiniteDimensional k V
  eq : (finrank k V : ℤ) = d

namespace Dim

variable {k V W X : Type*} [Field k] [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
  [Module k V] [Module k W] [Module k X]
variable {a b c : ℤ}

lemma adjust (h : Dim k V a) (e : a = b) : Dim k V b := e ▸ h

lemma equiv (h : Dim k V a) (e : V ≃ₗ[k] W) : Dim k W a :=
  have := h.fd
  ⟨e.finiteDimensional, by rw [← e.finrank_eq, h.eq]⟩

lemma range_inj (h : Dim k V a) (f : V →ₗ[k] W) (hi : Injective f) : Dim k (range f) a :=
  h.equiv (LinearEquiv.ofInjective f hi)

lemma ker (h : Dim k V a) (f : V →ₗ[k] W) (hr : Dim k (range f) b) :
    Dim k (LinearMap.ker f) (a - b) := by
  have := h.fd
  refine ⟨inferInstance, ?_⟩
  rw [← h.eq, ← hr.eq, ← finrank_range_add_finrank_ker f]
  omega

lemma top (h : Dim k V a) : Dim k (⊤ : Submodule k V) a :=
  h.equiv (LinearEquiv.ofTop _ rfl).symm

lemma coords (k : Type*) [Field k] (ι : Type*) [Fintype ι] :
    Dim k (ι → k) (Fintype.card ι) :=
  ⟨inferInstance, by rw [finrank_pi]⟩

variable {S : Submodule k V} {T : Submodule k W}

lemma sub_eq (h : Dim k S a) {S' : Submodule k V} (h' : Dim k S' a) (le : S ≤ S') :
    S = S' :=
  have := h'.fd
  Submodule.eq_of_le_of_finrank_eq le (Int.ofNat_inj.mp (h.eq.trans h'.eq.symm))

lemma map (h : Dim k S a) (f : V →ₗ[k] W)
    (hi : ∀ v ∈ S, f v = 0 → v = 0) : Dim k (S.map f) a := by
  rw [← range_domRestrict]
  apply h.range_inj
  rw [injective_iff_map_eq_zero]
  exact fun v hfv => Subtype.ext (hi _ v.property hfv)

lemma kerOn (h : Dim k S a) (f : V →ₗ[k] W) (hr : Dim k (S.map f) b) :
    Dim k ↥(S ⊓ LinearMap.ker f) (a - b) := by
  rw [← range_domRestrict] at hr
  have he := (h.ker _ hr).map S.subtype (fun _ _ hv => Subtype.ext hv)
  rw [ker_domRestrict, Submodule.map_comap_subtype] at he
  exact he

lemma image_dim (h : Dim k S a) (f : V →ₗ[k] W)
    (hk : Dim k ↥(S ⊓ LinearMap.ker f) b) : Dim k (S.map f) (a - b) := by
  have := h.fd
  have hr : Dim k (S.map f) (finrank k (S.map f)) := by
    rw [← range_domRestrict]
    exact ⟨inferInstance,rfl⟩
  exact hr.adjust (by have := hk.eq.symm.trans (h.kerOn f hr).eq; omega)

/-- Exactness step: if left map injective, right map has known image
    dimension, and dimensions add, then a complex is exact here. -/
lemma exactOn (h : Dim k S a) (ht : Dim k T b) (f : V →ₗ[k] W) (g : W →ₗ[k] X)
    (hr : Dim k (T.map g) c)
    (hi : ∀ v ∈ S, f v = 0 → v = 0)
    (hz : ∀ v ∈ S, f v ∈ T ∧ g (f v) = 0)
    (he : a + c = b) : S.map f = T ⊓ LinearMap.ker g := by
  refine (h.map f hi).sub_eq ((ht.kerOn _ hr).adjust (by omega)) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hz v hv

/-- Pigeonhole modulo E. -/
lemma collide (h : Dim k S a) (ht : Dim k T b) (hlt : b < a)
    (f : V →ₗ[k] X) (g : W →ₗ[k] X) (E : Submodule k X)
    (hm : ∀ v ∈ S, ∃ w ∈ T, f v - g w ∈ E) :
    ∃ v ∈ S, v ≠ 0 ∧ f v ∈ E := by
  by_contra! hn
  have hi := h.map (E.mkQ.comp f) (by
    intro v hv hz
    by_contra ne
    exact hn v hv ne (by simpa [LinearMap.comp_apply] using hz))
  have le : S.map (E.mkQ.comp f) ≤ range ((E.mkQ.comp g).domRestrict T) := by
    rw [range_domRestrict]
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,e⟩ := hm v hv
    refine ⟨w,hw,?_⟩
    rw [eq_comm, LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub,
      ← mem_ker, Submodule.ker_mkQ]
    exact e
  have := ht.fd
  rw [← hi.eq, ← ht.eq] at hlt
  exact (Int.ofNat_le.mpr ((Submodule.finrank_mono le).trans (finrank_range_le _))).not_gt hlt

end Dim

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {ι : Type*}

def rows (S : ι → Submodule k V) : Submodule k (ι → V) where
  carrier := {x | ∀ i, x i ∈ S i}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' hx hy i := Submodule.add_mem _ (hx i) (hy i)
  smul_mem' a _ hx i := Submodule.smul_mem _ a (hx i)

lemma mem_rows {S : ι → Submodule k V} {x : ι → V} :
    x ∈ rows S ↔ ∀ i, x i ∈ S i := Iff.rfl

lemma Dim.rows [Fintype ι] {S : ι → Submodule k V} {a : ℤ}
    (h : ∀ i, Dim k (S i) a) : Dim k (Cross.rows S) ((Fintype.card ι : ℤ) * a) := by
  let e : ((i : ι) → S i) ≃ₗ[k] Cross.rows S :=
    { toFun := fun x => ⟨_, fun i => (x i).property⟩
      invFun := fun x i => ⟨x.val i, x.property i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := fun i => (h i).fd
  refine Dim.equiv ⟨inferInstance, ?_⟩ e
  rw [finrank_pi_fintype, Nat.cast_sum]
  simp_rw [fun i => (h i).eq]
  simp

end OAI.NumberTheory.BSD.C11.G.Cross
