module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.NilOrder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.MapOps

/-!
# Reversal and duplication
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

open scoped TensorProduct

variable {X : Type} [TopologicalSpace X] {a b c : X}
  {R : Type*} [CommRing R] {d e m n : ℕ}

lemma Order.symm {M : Type*} [AddCommGroup M] {f : Arc a b → M} (h : Order n f) :
    Order n (fun p => f p.symm) := by
  induction n generalizing f with
  | zero => simp_all
  | succ n ih =>
    rw [order_succ]
    intro g
    simpa only [symm_comp] using ih (h.append_sub g.symm)

/-- Path reversal. -/
def rev : P R d a b →ₗ[R] P R d b a :=
  lift _ _ _ (order_cls R d).symm

@[simp] lemma rev_cls (p : Arc a b) : rev (cls R d p) = cls R d p.symm := lift_cls ..

@[simp] lemma rev_rev (x : P R d a b) : rev (rev x) = x := by
  induction x <;> simp_all [symm_symm]

lemma rev_comp (x : P R d a b) (y : P R d b c) :
    rev (comp x y) = comp (rev y) (rev x) := by
  induction x <;> simp_all
  induction y <;> simp_all [symm_comp]

lemma nilIndex_append (R : Type*) [CommRing R] (d : ℕ) (a b : X) :
    NilIndex (fun g : Arc b b => ((append (R := R) (a := a) (d := d)
      g).toLinearMap.toAddMonoidHom)) (d+1) := by
  suffices aux : ∀ i j : ℕ, i + j = d + 1 → ∀ x : P R d a b, x ∈ length i →
      NilDeg (fun g : Arc b b => (append g).toLinearMap.toAddMonoidHom) j x from
    fun x => aux 0 _ (zero_add _) x trivial
  intro i j
  induction j generalizing i with
  | zero =>
    intro h x hx
    rw [show i = d+1 from h, length_end] at hx
    exact nilDeg_zero.mpr hx
  | succ j ih =>
    intro h x hx
    exact nilDeg_succ.mpr fun g => ih (i+1) (by omega) _ (append_sub g i x hx)

section
variable {M N Z : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z]

def pullLoop (g : Arc a a) : (Arc a b → M) →+ (Arc a b → M) where
  toFun f p := f (g.trans p)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma order_iff_nilDeg {f : Arc a b → M} :
    Order n f ↔ NilDeg pullLoop n f := by
  induction n generalizing f with
  | zero => simp [funext_iff]
  | succ n ih =>
    simp only [order_succ, nilDeg_succ, ih]
    rfl

lemma Order.pair (t : M →+ N →+ Z) {f : Arc a b → M} {g : Arc a b → N}
    (hf : Order m f) (hg : Order n g) :
    Order (m+n-1) (fun p => t (f p) (g p)) := by
  rw [order_iff_nilDeg] at *
  let T : (Arc a b → M) →+ (Arc a b → N) →+ (Arc a b → Z) :=
    { toFun := fun f =>
        { toFun := fun g p => t (f p) (g p)
          map_zero' := by ext; simp
          map_add' := by intros; ext; simp }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  exact hf.pair T (fun _ _ _ => rfl) hg
end

/-- Duplicate a path. -/
def duplicate (d e : ℕ) : P R (d+e) a b →ₗ[R] P R d a b ⊗[R] P R e a b :=
  lift R _ (fun p => cls R d p ⊗ₜ[R] cls R e p) (by
    rw [show d+e+1 = d+1+(e+1)-1 by omega]
    exact (order_cls R d).pair (LinearMap.toAddMonoidHom'.comp
      (TensorProduct.mk R (P R d a b) (P R e a b)).toAddMonoidHom) (order_cls R e))

@[simp] lemma duplicate_cls (d e : ℕ) (p : Arc a b) :
    duplicate d e (cls R (d+e) p) = cls R d p ⊗ₜ[R] cls R e p :=
  lift_cls ..

variable {Y : Type} [TopologicalSpace Y] {a' b' : Y}
  (f : C(X,Y)) (ha : f a = a') (hb : f b = b')

lemma send_symm (p : Arc a b) : send f hb ha p.symm = (send f ha hb p).symm := by
  subst_vars; simp
  induction p using Path.Homotopic.Quotient.ind
  rfl

lemma rev_mapTo (x : P R d a b) :
    rev (mapTo f ha hb x) = mapTo f hb ha (rev x) := by
  induction x <;> simp_all [send_symm]

lemma duplicate_mapTo (x : P R (d+e) a b) :
    duplicate d e (mapTo f ha hb x) =
      TensorProduct.map (mapTo f ha hb) (mapTo f ha hb) (duplicate d e x) := by
  induction x <;> simp_all

lemma trunc_surjective (h : e ≤ d) :
    Function.Surjective (trunc h : P R d a b →ₗ[R] _) := by
  rw [← LinearMap.range_eq_top, ← span_cls]
  apply le_antisymm
  · rw [span_cls]; exact le_top
  rw [Submodule.span_le]
  rintro _ ⟨p,rfl⟩
  exact ⟨_, trunc_cls h p⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
