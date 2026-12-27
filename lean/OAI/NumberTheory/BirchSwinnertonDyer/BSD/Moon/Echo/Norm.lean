module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Line
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.GroupTheory.Sylow

/-!
Two tools for the algebraic part:

* `write_average`: under a condition on the p-socle (subgroup killed by p), every equivariant endomorphism
  is a sum of conjugates. An integral projectivity calculation.
* `ink`, `wax`: integral and modular traces for divisible cofinite groups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Moon.Echo
open Common Modular.Auto

variable {p : Nat.Primes}
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

section
variable {G : Type} [Group G] [Fintype G]
    (r : G →* AddMonoid.End A)

/-- Sum over conjugates. -/
def avg (L : A →+ A) : A →+ A :=
  ∑ g : G, (r g).comp (L.comp (r g⁻¹))

theorem avg_apply (L : A →+ A) (x : A) :
    avg r L x = ∑ g : G, r g (L (r g⁻¹ x)) :=
  AddMonoidHom.finsetSum_apply ..

omit [Fintype G] in
theorem acts (g h x) : r g (r h x) = r (g*h) x := by rw [map_mul]; rfl

theorem avg_action (L : A →+ A) (g : G) (x : A) :
    avg r L (r g x) = r g (avg r L x) := by
  rw [avg_apply, avg_apply, map_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun i => ?_
  simp only [Equiv.coe_mulLeft, acts, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

private theorem avg_adjust (c : Cofin p A) (L) (hL : Injective (avg r L))
    (F : A →+ A) (h : ∀ g x, F (r g x) = r g (F x)) :
    ∃ L, avg r L = F := by
  -- the average is surjective too; check on all finite layers
  have hsur : Surjective (avg r L) := by
    intro x
    obtain ⟨n,hx⟩ := c.primary x
    have := c.finite_pow n
    have : Injective (ntors.map (p.val ^ n) (avg r L)) :=
      fun _ _ h => Subtype.ext (hL (congrArg Subtype.val h))
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective this ⟨x,hx.eq⟩
    exact ⟨_,congrArg Subtype.val hy⟩
  let e := AddEquiv.ofBijective (avg r L) ⟨hL,hsur⟩
  let S := e.symm.toAddMonoidHom.comp F
  have se (x) : avg r L (S x) = F x := e.apply_symm_apply _
  have ss (g x) : S (r g x) = r g (S x) :=
    hL (by rw [avg_action, se, se, h])
  refine ⟨L.comp S, DFunLike.ext _ _ fun x => ?_⟩
  rw [← se, avg_apply, avg_apply]
  simp only [AddMonoidHom.comp_apply, ss]

omit [Fintype G] in
private theorem test_pgroup (c : Cofin p A) (pg : IsPGroup p.val G)
    (f : A →+ A) (hf : ∀ g x, f (r g x) = r g (f x))
    (hs : ∀ x, p.val • x = 0 → (∀ g, r g x = x) → f x = x) :
    Injective f := by
  apply c.primary.inj_test f
  intro x hx hz
  by_contra h
  let S := ntors A p.val ⊓ f.ker
  let y : S := ⟨x,hz,hx⟩
  have := c.finite
  have : Finite S :=
    Finite.of_injective (AddSubgroup.inclusion (show S ≤ ntors A p.val from inf_le_left))
      (AddSubgroup.inclusion_injective _)
  let act (g) (u : S) : S :=
    ⟨r g u.val,
      show p.val • r g u.val = 0 by rw [← map_nsmul, ntors.mem_iff.mp u.prop.1, map_zero],
      show f (r g u.val) = 0 by rw [hf, show f _ = 0 from u.prop.2, map_zero]⟩
  let : MulAction G S :=
    { smul := act
      one_smul := fun u => Subtype.ext (show r 1 _ = _ by rw [map_one]; rfl)
      mul_smul := fun _ _ _ => Subtype.ext (acts ..).symm }
  have d := addOrderOf_dvd_natCard y
  rw [addOrderOf_eq_prime (show p.val • y = 0 from Subtype.ext hz)
    (fun e => h (congrArg Subtype.val e))] at d
  obtain ⟨u,hu,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point S d
    (a := 0) (fun g => Subtype.ext (map_zero (r g)))
  exact ne (Subtype.ext ((show f _ = 0 from u.prop.2).symm.trans
    (hs _ u.prop.1 (fun g => congrArg Subtype.val (hu g)))))

/-- Surjectivity of group norm onto invariants on the p-socle. -/
def NormSurj (p : Nat.Primes) : Prop :=
  ∀ x : A, p.val • x = 0 → (∀ g, r g x = x) →
    ∃ y : A, p.val • y = 0 ∧ ∑ g : G, r g y = x

private theorem section_aux {K : Type} [Field K] [Module K A] (N : A →ₗ[K] A) :
    ∃ u : A →+ A, ∀ z ∈ Set.range N, N (u z) = z := by
  obtain ⟨v,hv⟩ := N.rangeRestrict.exists_rightInverse_of_surjective N.range_rangeRestrict
  obtain ⟨u,rfl⟩ := v.exists_extend
  refine ⟨u.toAddMonoidHom, fun z hz => ?_⟩
  have e := DFunLike.congr_fun hv (⟨z,hz⟩ : N.range)
  exact congrArg Subtype.val e

private theorem pavg (c : Cofin p A) (d : Divisible A) (pg : IsPGroup p.val G)
    (hs : NormSurj r p) :
    ∃ L, avg r L = AddMonoidHom.id A := by
  let modT : Module (ZMod p.val) (ntors A p.val) := AddCommGroup.zmodModule ntors.smul
  let N := (ntors.map p.val (∑ g : G, (r g : A →+ A))).toZModLinearMap p.val
  obtain ⟨u,hu⟩ := section_aux (K := ZMod p.val) (A := ntors A p.val) N
  obtain ⟨L,hL⟩ := extend_divisible (A := ntors A p.val) d (ntors A p.val).subtype
    Subtype.val_injective ((ntors A p.val).subtype.comp u)
  refine avg_adjust r c L (test_pgroup r c pg _ (avg_action r L) ?_) _
    (fun _ _ => rfl)
  intro x hx hg
  obtain ⟨y,hy,e⟩ := hs x hx hg
  let z : ntors A p.val := ⟨x,hx⟩
  have hz : ntors.map p.val (∑ g, (r g : A →+ A)) ⟨y,hy⟩ = z :=
    Subtype.ext ((AddMonoidHom.finsetSum_apply ..).trans e)
  have l : L x = (u z : A) := hL z
  rw [avg_apply]
  simp only [hg, l]
  exact (AddMonoidHom.finsetSum_apply ..).symm.trans
    (congrArg Subtype.val (hu z ⟨_,hz⟩))

/-- If for every subgroup the norm surjects onto invariants on the p-socle,
every equivariant endomorphism is a sum of conjugates of one endomorphism.
Only uses the hypothesis for a Sylow subgroup. -/
theorem write_average (c : Cofin p A) (d : Divisible A)
    (hs : ∀ (S : Subgroup G) [Fintype S], NormSurj (r.comp S.subtype) p)
    (F : A →+ A) (h : ∀ g x, F (r g x) = r g (F x)) :
    ∃ L, avg r L = F := by
  classical
  let P : Sylow p.val G := default
  let S := P.toSubgroup
  obtain ⟨L,hL⟩ := pavg (r.comp S.subtype) c d P.isPGroup' (hs S)
  refine avg_adjust r c L (c.primary.inj_test _ ?_) _ h
  intro x hx hz
  by_contra ne
  apply P.not_dvd_index
  change p.val ∣ S.index
  rw [← addOrderOf_eq_prime hz ne]
  refine addOrderOf_dvd_of_nsmul_eq_zero ?_
  suffices avg r L x = S.index • x from this.symm.trans hx
  let f : (G ⧸ S) × S ≃ G := Equiv.ofBijective (fun z => z.1.out * z.2.val) (by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,
      Fintype.card_congr Subgroup.groupEquivQuotientProdSubgroup.symm⟩
    intro g
    let a : G ⧸ S := QuotientGroup.mk g
    exact ⟨(a, ⟨a.out⁻¹ * g, QuotientGroup.eq.mp a.out_eq⟩), mul_inv_cancel_left _ _⟩)
  have hf (a b) : f (a,b) = a.out * b.val := rfl
  rw [avg_apply, ← Equiv.sum_comp f, Fintype.sum_prod_type, S.index_eq_card, Nat.card_eq_fintype_card]
  trans ∑ _ : G ⧸ S, x
  · refine Finset.sum_congr rfl fun a _ => ?_
    trans r a.out (avg (r.comp S.subtype) L (r a.out⁻¹ x))
    · rw [avg_apply, map_sum]
      simp only [hf, mul_inv_rev, MonoidHom.comp_apply, Subgroup.coe_subtype,
        acts]
      rfl
    · rw [hL, AddMonoidHom.id_apply, acts, mul_inv_cancel, map_one]; rfl
  · simp

end

/-- Integral trace. -/
def ink (p : Nat.Primes) : (A →+ A) →+ ℤ_[p] := AddMonoidHom.mk'
  (fun f => LinearMap.trace _ _ (Tate.map f)) (fun f g => map_add _ (Tate.map (p := p) f) (Tate.map g))

theorem read_ink (c : Cofin p A) (f : A →+ A) :
    LinearMap.trace _ _ (Vrat.map p f) = algebraMap _ ℚ_[p] (ink p f) := by
  have := c.tate_finite
  exact LinearMap.trace_baseChange (Tate.map (p := p) f) ℚ_[p]

theorem ink_swap (ca : Cofin p A) (cb : Cofin p B) (g : B →+ A) (f : A →+ B) :
    ink p (g.comp f) = ink p (f.comp g) := by
  have := ca.tate_finite
  have := cb.tate_finite
  exact LinearMap.trace_comp_comm' (Tate.map (p := p) f) (Tate.map g)

/-- Level and induced map. -/
abbrev Lvl (p : Nat.Primes) (n : ℕ) (A : Type) [AddCommGroup A] := ntors A (p.val ^ n)

def lev (p : Nat.Primes) (n : ℕ) : (A →+ B) →+ Lvl p n A →+ Lvl p n B :=
  AddMonoidHom.mk' (ntors.map _) (fun _ _ => DFunLike.ext _ _ fun _ => Subtype.ext rfl)

theorem lev_surjective (p : Nat.Primes) (n : ℕ) (d : Divisible B) :
    Surjective (lev p n (A := A) (B := B)) := by
  intro f
  obtain ⟨g,hg⟩ := extend_divisible d (Lvl p n A).subtype Subtype.val_injective
    ((Lvl p n B).subtype.comp f)
  exact ⟨g,DFunLike.ext _ _ fun x => Subtype.ext (hg x)⟩

private theorem ink_lev_zero (n : ℕ) (d : Divisible A)
    (f : A →+ A) (hf : lev p n f = 0) :
    PadicInt.toZModPow n (ink p f) = 0 := by
  let m := p.val ^ n
  let k : A →+ A := nsmulAddMonoidHom m
  have h : k.ker ≤ f.ker :=
    fun x hx => by have e := DFunLike.congr_fun hf ⟨x,hx⟩; exact congrArg Subtype.val e
  choose t ht using (show Surjective k from d m (pow_ne_zero _ p.prop.ne_zero))
  let g := k.liftOfRightInverse t ht ⟨f,h⟩
  have e : m • g = f := by
    apply DFunLike.ext
    intro x
    change m • g x = _
    rw [← map_nsmul]
    exact k.liftOfRightInverse_comp_apply t ht ⟨f,h⟩ x
  rw [← e, map_nsmul, map_nsmul, nsmul_eq_mul,
    show (m : ZMod m) = 0 from ZMod.natCast_self _, zero_mul]

theorem exists_wax (p : Nat.Primes) (n : ℕ) (d : Divisible A) :
    ∃ W : (Lvl p n A →+ Lvl p n A) →+ ZMod (p.val ^ n),
      ∀ f, W (lev p n f) = PadicInt.toZModPow n (ink p f) := by
  choose t ht using lev_surjective (A := A) p n d
  let g := (PadicInt.toZModPow n).toAddMonoidHom.comp (ink p (A := A))
  have h : (lev p n).ker ≤ g.ker := fun f hf => ink_lev_zero n d f hf
  exact ⟨_, (lev p n).liftOfRightInverse_comp_apply t ht ⟨g,h⟩⟩

/-- Modular trace at one level of a divisible cofinite group,
artificially defined through lifts: we need only cyclicity,
linearity, and compatibility with reduction of integrals. -/
def wax (p : Nat.Primes) (n : ℕ) (d : Divisible A) :
    (Lvl p n A →+ Lvl p n A) →+ ZMod (p.val ^ n) :=
  (exists_wax p n d).choose

theorem wax_lev (n : ℕ) (d : Divisible A) (f : A →+ A) :
    wax p n d (lev p n f) = PadicInt.toZModPow n (ink p f) :=
  (exists_wax p n d).choose_spec f

theorem lev_comp {C : Type} [AddCommGroup C] (p : Nat.Primes) (n : ℕ)
    (g : B →+ C) (f : A →+ B) :
    lev p n (g.comp f) = (lev p n g).comp (lev p n f) := rfl

theorem wax_swap (ca : Cofin p A) (cb : Cofin p B) (da : Divisible A) (db : Divisible B)
    {n : ℕ} (g : Lvl p n B →+ Lvl p n A) (f : Lvl p n A →+ Lvl p n B) :
    wax p n da (g.comp f) = wax p n db (f.comp g) := by
  obtain ⟨f,rfl⟩ := lev_surjective p n db f
  obtain ⟨g,rfl⟩ := lev_surjective p n da g
  rw [← lev_comp, ← lev_comp, wax_lev, wax_lev, ink_swap ca cb]

/-- If all the twisted regular traces are zero, then
`g ↦ tr(r_g L)` annihilates class functions. -/
theorem crush {G : Type} [Group G] [Fintype G]
    (c : Cofin p A) (r : G →* AddMonoid.End A) (L : A →+ A)
    (h : ∀ g, ink p ((r g).comp (avg r L)) = 0)
    (n : ℕ) (φ : G → ZMod (p.val ^ n)) (hφ : ∀ g h, φ (g*h) = φ (h*g)) :
    ∑ g : G, φ g * PadicInt.toZModPow n (ink p ((r g).comp L)) = 0 := by
  let w := fun g => ink p ((r g).comp L)
  have hz (g) : ∑ j : G, w (j⁻¹ * g * j) = 0 := by
    rw [← h g,
      show (r g).comp (avg r L) = ∑ j : G, (r g).comp ((r j).comp (L.comp (r j⁻¹))) by
        ext; simp only [AddMonoidHom.comp_apply,avg_apply,map_sum,AddMonoidHom.finsetSum_apply],
      map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    trans ink p ((r j⁻¹).comp ((r g).comp ((r j).comp L)))
    · unfold w
      congr 1
      exact DFunLike.ext _ _ fun x => by
        change r _ (L x) = r _ (r _ (r _ (L x)))
        rw [acts, acts]
    rw [ink_swap c c]; rfl

  have eq (j : G) :
      ∑ g, ((φ g).val : ℤ_[p]) * w (j⁻¹ * g * j) = ∑ g, (φ g).val * w g := by
    refine Fintype.sum_equiv ((Equiv.mulLeft j⁻¹).trans (Equiv.mulRight j)) _ _ fun g => ?_
    change _ = ((φ (j⁻¹*g*j)).val : ℤ_[p]) * w (j⁻¹*g*j)
    rw [hφ (j⁻¹*g) j, mul_inv_cancel_left]
  have zero : ∑ _j : G, ∑ g, ((φ g).val : ℤ_[p]) * w g = 0 := by
    rw [← Finset.sum_congr rfl (fun j _ => eq j), Finset.sum_comm]
    simp only [← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_const, smul_eq_zero] at zero
  have zz := congrArg (PadicInt.toZModPow n) (zero.resolve_left (by simp))
  simpa using zz

end BSD.Moon.Echo

end OAI.NumberTheory.BirchSwinnertonDyer
