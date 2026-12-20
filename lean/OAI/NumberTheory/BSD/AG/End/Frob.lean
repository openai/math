module
public import OAI.NumberTheory.BSD.AG.Curve.Theta

/-!
# Relative Frobenius on the curve

On `Curve` over a field of prime characteristic, relative Frobenius
(viewed as endomorphism by identifying the twist). It acts by p-th
power on all three normalized coordinates.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
set_option autoImplicit false

section
variable (E : Geo) (K : Type) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
  {R : LR}

private def powMap {A : Type} [CommRing A] (i : K →+* A) : A →+* A where
  toFun x := x ^ p
  map_zero' := zero_pow hp.out.ne_zero
  map_one' := one_pow _
  map_mul' _ _ := mul_pow ..
  map_add' x y := by
    nontriviality A
    have := CharP.of_ringHom_of_ne_zero i p hp.out.ne_zero
    exact map_add (frobenius A p) x y

private theorem powMap_local (i : K →+* R) : IsLocalHom (powMap K p i) where
  map_nonunit _ := (isUnit_pow_iff hp.out.ne_zero).mp

/-- Relative Frobenius. -/
def frob : Hom ((Spec K).prod (Curve E)) (Curve E) where
  app x := (Curve E).map (powMap K p x.1) x.2
  plot := by
    intro A _ x hx
    obtain ⟨k, -⟩ := hx.1
    have hx' := hx.2
    refine (show (fun R i => (x R (i.comp (powMap K p k))).2) =
        fun R i => (Curve E).map (S := R) (powMap K p (x R i).1) (x R i).2 from ?_)
      ▸ (Curve E).plot_res hx' (powMap K p k)
    funext R i
    have h : i.comp (powMap K p k) = (powMap K p (x R i).1).comp i :=
      RingHom.ext fun a => map_pow i a p
    rw [h]
    exact ((Curve E).map_plot hx' i _).symm

theorem frob_apply [CharP R p] (x : (Spec K).prod (Curve E) R) :
    frob E K p x = (Curve E).map (S := R) (frobenius R p) x.2 := by rfl

theorem frob_zero (i : Spec K R) :
    frob E K p (i, 0) = (0 : Curve E R) :=
  (Curve E).map_zero (powMap K p i)

theorem frob_add (i : Spec K R) (x y : Curve E R) :
    frob E K p (i, x + y) = frob E K p (i, x) + frob E K p (i, y) :=
  (Curve E).map_add (S := R) (powMap K p i) ..

theorem frob_neg (i : Spec K R) (x : Curve E R) :
    frob E K p (i, -x) = -frob E K p (i, x) :=
  (Curve E).map_neg (S := R) (powMap K p i) ..

section
variable [CoordAPI]

theorem coords_frob (x : (Spec K).prod (Curve E) R) :
    Z E (frob E K p x) = Z E x.2 ^ p ∧
    X E (frob E K p x) = X E x.2 ^ p ∧
    Y E (frob E K p x) = Y E x.2 ^ p :=
  letI := powMap_local K p x.1
  coords_map (S := R) x.2 (powMap K p x.1)

@[simp]
theorem Z_frob (x : (Spec K).prod (Curve E) R) :
    Z E (frob E K p x) = Z E x.2 ^ p :=
  (coords_frob E K p x).1

@[simp]
theorem X_frob (x : (Spec K).prod (Curve E) R) :
    X E (frob E K p x) = X E x.2 ^ p :=
  (coords_frob E K p x).2.1

@[simp]
theorem Y_frob (x : (Spec K).prod (Curve E) R) :
    Y E (frob E K p x) = Y E x.2 ^ p :=
  (coords_frob E K p x).2.2

end

/-! Fixed points of relative Frobenius over local rings. -/

open IsLocalRing in
private theorem fixed_val (j : ZMod p →+* R) (x : R) (hx : x ^ p = x) :
    ∃ a, j a = x := by
  let k := (residue R).comp j
  have := CharP.of_ringHom_of_ne_zero k p hp.out.ne_zero
  have := CharP.of_ringHom_of_ne_zero j p hp.out.ne_zero
  obtain ⟨a, ha⟩ : residue R x ∈ k.fieldRange :=
    (bot_le (a := k.fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr
      (by rw [← map_pow, hx]))
  let y := j a - x
  have hy : residue R y = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr ha)
  have hy' : y ^ p = y :=
    (map_sub (frobenius R p) _ _).trans (by rw [frobenius_def, frobenius_def, hx, ← map_pow,
      ZMod.pow_card])
  have hunit : IsUnit (1 - y ^ (p - 1)) := by
    apply isUnit_of_map_unit (residue R)
    rw [map_sub, map_one, map_pow, hy, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt), sub_zero]
    exact isUnit_one
  have hzero : y = 0 :=
    hunit.mul_left_cancel (by rw [mul_zero, sub_mul, one_mul, ← pow_succ,
      Nat.sub_add_cancel hp.out.one_lt.le, hy', sub_self])
  exact ⟨a, sub_eq_zero.mp hzero⟩

private theorem lift_raw {F : Type} [Field F]
    (j : F →+* R) {z x y : F}
    (h : IsRaw E (j z) (j x) (j y)) : IsRaw E z x y where
  equation := j.injective (by simpa using h.equation)
  cover := h.cover.imp (isUnit_of_map_unit j _) (isUnit_of_map_unit j _)
  bad hF := j.injective (by rw [map_zero]; exact h.bad fun _ => hF (Smooth.of_isLocalHom E j))

theorem frob_fixed [CoordAPI] (i : Spec K R) (P : Curve E R) (j : ZMod p →+* R) :
    frob E K p (i, P) = P ↔
      ∃ Q : Curve E (LR.of (ZMod p)), (Curve E).map (S := R) j Q = P := by
  constructor
  · intro hf
    obtain ⟨hz,hx,hy⟩ := coords_frob E K p (R := R) (i,P)
    rw [hf] at hz hx hy
    obtain ⟨z,hz'⟩ := fixed_val p j _ hz.symm
    obtain ⟨x,hx'⟩ := fixed_val p j _ hx.symm
    obtain ⟨y,hy'⟩ := fixed_val p j _ hy.symm
    have hrep : HasRep P (j z) (j x) (j y) := by rw [hz',hx',hy']; exact hasRep P
    obtain ⟨Q,hQ⟩ := exists_hasRep (R := LR.of (ZMod p)) (lift_raw E j hrep.raw)
    exact ⟨Q, (hQ.map j).eq hrep⟩
  · rintro ⟨Q,rfl⟩
    have := CharP.of_ringHom_of_ne_zero j p hp.out.ne_zero
    have h : (frobenius R p).comp j = j := Subsingleton.elim ..
    rw [frob_apply]
    change (Curve E).map _ ((Curve E).map _ _) = _
    rw [← Space.map_comp, h]

end

/-- Line pullbacks along Frobenius and Frobenius plus or minus the identity. -/
class FrobLineAPI : Prop where
  frob_iso (E : Geo) (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ e : Line.Iso ((θ E).pull (frob E K p)) (p • θOver E (Spec K)), e.val = 1
  frob_sub_iso (E : Geo) (K : Type) [Field K] [IsAlgClosed K] [Smooth E K] (p : ℕ)
      [Fact p.Prime] [CharP K p] :
    Nonempty (Line.Iso
      (((2 : ℕ) • θ E).pull (frob E K p - Hom.snd _ _))
      (Nat.card (Curve E (.of (ZMod p))) • ((2 : ℕ) • θOver E (Spec K))))
  frob_add_iso (E : Geo) (K : Type) [Field K] [IsAlgClosed K] [Smooth E K] (p : ℕ)
      [Fact p.Prime] [CharP K p] :
    Nonempty (Line.Iso
      (((2 : ℕ) • θ E).pull (frob E K p + Hom.snd _ _))
      ((2 * ((p : ℤ) + 1) - Nat.card (Curve E (.of (ZMod p)))) • ((2 : ℕ) • θOver E (Spec K))))

export FrobLineAPI (frob_iso frob_sub_iso frob_add_iso)

end OAI.NumberTheory.BSD.AG.Curve
