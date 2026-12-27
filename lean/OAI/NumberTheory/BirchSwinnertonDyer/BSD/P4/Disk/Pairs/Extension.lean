module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Specialize
public import Mathlib.Order.Filter.FilterProduct

/-!
# Embedding a local extension in an ultraproduct
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open IsLocalRing Polynomial Filter

namespace BSD.P4.Disk.Pairs

variable {R S : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [IsAlgClosed (ResidueField R)] [CommRing S] [IsDomain S] [IsLocalRing S]
    [Algebra R S] [FaithfulSMul R S] [IsLocalHom (algebraMap R S)]

variable (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] [IsAlgClosed F]

include F in
private lemma partialPoint (hm : maximalIdeal R ≠ ⊥) (s : Finset S) (h1 : 1 ∈ s) :
    ∃ f : S → R,
      (∀ x ∈ s, ∀ y ∈ s, x+y ∈ s → f (x+y) = f x + f y) ∧
      (∀ x ∈ s, ∀ y ∈ s, x*y ∈ s → f (x*y) = f x * f y) ∧
      (∀ r, algebraMap R S r ∈ s → f (algebraMap R S r) = r) ∧
      (∀ x ∈ s, x ≠ 0 → f x ≠ 0) := by
  classical
  let v (i : s) := C (i : S) * X
  let B := Algebra.adjoin R (Set.range v)
  let w (i : s) : B := ⟨v i, Algebra.subset_adjoin ⟨i,rfl⟩⟩
  have hw : Algebra.adjoin R (Set.range w) = ⊤ := by
    apply (Subalgebra.map_injective (f := B.val) Subtype.val_injective)
    rw [← Algebra.adjoin_image, ← Set.range_comp]
    change Algebra.adjoin R (Set.range v) = _
    rw [Algebra.map_top, Subalgebra.range_val]
  let L := FractionRing S[X]
  let i := algebraMap S[X] L
  let j := (IsScalarTower.toAlgHom R S[X] L).comp B.val
  have hj : Function.Injective j :=
    (IsFractionRing.injective S[X] L).comp Subtype.val_injective
  have sc (x : L) : ∃ f : B →ₐ[R] L, ∀ k, f (w k) = x * j (w k) := by
    refine ⟨((aeval (x * i X)).restrictScalars R).comp B.val, fun k => ?_⟩
    change aeval (x * i X) (C _ * X) = x * i (C _ * X)
    rw [map_mul, map_mul, aeval_C, aeval_X, IsScalarTower.algebraMap_apply S S[X] L]
    exact mul_left_comm _ _ _
  let q := ((aeval (1 : S)).restrictScalars R).comp B.val
  let t := w ⟨1,h1⟩
  have et : (t : S[X]) = X := by simp [t, w, v]
  have ht : q t = 1 := by change aeval 1 (t : S[X]) = _; rw [et, aeval_X]
  let s' := Finset.univ.filter fun k : s => (k : S) ≠ 0
  let b := ∏ k ∈ s', w k
  have hb : b ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    have : (w k : S[X]) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (Finset.mem_filter.mp hk).2) X_ne_zero
    intro h; rw [h] at this; exact this rfl
  obtain ⟨g,hg,hgb⟩ := conePoint F hm j hj w hw sc q t ht b hb
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hg
  refine ⟨fun x => if h : x ∈ s then g (w ⟨x,h⟩) * d else 0, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    simp only [_root_.dite_eq_left hx, _root_.dite_eq_left hy, _root_.dite_eq_left h]
    have z : w ⟨x+y,h⟩ = w ⟨x,hx⟩ + w ⟨y,hy⟩ := Subtype.ext (by simp [w,v,add_mul])
    rw [z, map_add, add_mul]
  · intro x hx y hy h
    simp only [_root_.dite_eq_left hx, _root_.dite_eq_left hy, _root_.dite_eq_left h]
    have z : w ⟨x,hx⟩ * w ⟨y,hy⟩ = w ⟨x*y,h⟩ * t :=
      Subtype.ext (by simp [w,v,et]; ring)
    rw [mul_mul_mul_comm, ← map_mul, z, map_mul, mul_assoc, ← mul_assoc (g t), hd, one_mul]
  · intro r h
    simp only [_root_.dite_eq_left h]
    have z : w ⟨_,h⟩ = algebraMap R B r * t := Subtype.ext (by
      change _ = algebraMap R S[X] r * (t : S[X])
      rw [et, IsScalarTower.algebraMap_apply R S S[X]]
      rfl)
    rw [z, map_mul, mul_assoc, hd, mul_one, AlgHom.commutes]
    rfl
  · intro x hx h
    simp only [_root_.dite_eq_left hx]
    unfold b at hgb
    rw [map_prod, Finset.prod_ne_zero_iff] at hgb
    exact mul_ne_zero (hgb _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) (right_ne_zero_of_mul_eq_one hd)

include F in
/-- Existential closedness in the form of an embedding of a local extension. -/
lemma embedding (hm : maximalIdeal R ≠ ⊥) :
    ∃ (u : Ultrafilter (Finset S)) (g : S →+* Germ u.toFilter R),
      Function.Injective g ∧ ∀ r, g (algebraMap R S r) = Germ.const r := by
  classical
  choose f af mf ofl nf using fun s : Finset S =>
    partialPoint F hm (insert 1 s) (Finset.mem_insert_self ..)
  let u := Ultrafilter.of (atTop : Filter (Finset S))
  have e (x : S) : ∀ᶠ s in u.toFilter, x ∈ insert 1 s := by
    apply (Ultrafilter.of_le _)
    exact (eventually_ge_atTop ({x} : Finset S)).mono fun s h =>
      Finset.mem_insert_of_mem (h (Finset.mem_singleton_self _))
  let g (x : S) : Germ u.toFilter R := (fun s => f s x)
  have hg (r) : g (algebraMap R S r) = Germ.const r :=
    Germ.coe_eq.mpr ((e _).mono fun s h => ofl s _ h)
  let g' : S →+* Germ u.toFilter R :=
    { toFun := g
      map_one' := by simpa using! hg 1
      map_zero' := by simpa using! hg 0
      map_add' x y := Germ.coe_eq.mpr <| by
        filter_upwards [e x,e y,e (x+y)] with s hx hy h using af s _ hx _ hy h
      map_mul' x y := Germ.coe_eq.mpr <| by
        filter_upwards [e x,e y,e (x*y)] with s hx hy h using mf s _ hx _ hy h }
  refine ⟨u, g', (injective_iff_map_eq_zero g').mpr ?_, hg⟩
  intro x hx
  obtain ⟨s,h,h0⟩ := ((e x).and (Germ.coe_eq.mp hx)).exists
  exact not_ne_iff.mp fun hn => nf s x h hn h0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
