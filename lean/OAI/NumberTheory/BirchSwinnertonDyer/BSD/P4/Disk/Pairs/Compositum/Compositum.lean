module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Reduction

/-!
# Compositum of the two residue images
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open IsLocalRing Filter

namespace BSD.P4.Disk.Pairs

namespace Compositum

section

variable {V U : Type} [CommRing V] [CommRing U] (x y : V →+* U)

def sums : Subring U where
  carrier := {z | ∃ (ι : Type) (_ : Fintype ι) (a b : ι → V), z = ∑ i, x (a i) * y (b i)}
  zero_mem' := ⟨Empty,inferInstance,0,0,by simp⟩
  one_mem' := ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,by simp⟩
  add_mem' := by
    rintro _ _ ⟨ι,_,a,b,rfl⟩ ⟨κ,_,a',b',rfl⟩
    exact ⟨ι ⊕ κ,inferInstance,Sum.elim a a',Sum.elim b b',by simp⟩
  neg_mem' := by
    rintro _ ⟨ι,f,a,b,rfl⟩
    exact ⟨ι,f,-a,b,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨ι,_,a,b,rfl⟩ ⟨κ,_,a',b',rfl⟩
    refine ⟨ι × κ, inferInstance,fun i => a i.1 * a' i.2, fun i => b i.1 * b' i.2, ?_⟩
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, mul_mul_mul_comm]

lemma left (v : V) : x v ∈ sums x y :=
  ⟨Unit,inferInstance,fun _ => v,fun _ => 1,by simp⟩

lemma right (v : V) : y v ∈ sums x y :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => v,by simp⟩

variable [IsLocalRing V] [IsLocalRing U] {k : Type} [Field k] (r : U →+* k)

/-- Any linear cancellation in the residue field, with coefficients on the left
and variables on the right, has a specialization to one in the left residue field. -/
def LineTest : Prop :=
  ∀ (n : ℕ) (a₀ : V) (a b : Fin n → V),
    x a₀ + ∑ i, x (a i) * y (b i) ∈ maximalIdeal U →
    ∃ c : Fin n → V, (∀ i, x (c i) = y (c i)) ∧
      a₀ + ∑ i, a i * c i ∈ maximalIdeal V

lemma test (ht : LineTest x y)
    (hx : ∀ z ∈ maximalIdeal V, r (x z) = 0) (hy : ∀ z ∈ maximalIdeal V, r (y z) = 0) :
    ∀ z ∈ sums x y, z ∈ maximalIdeal U → r z = 0 := by
  have small (z : U) (h : r z = 0) : z ∈ maximalIdeal U :=
    fun hu => (hu.map r).ne_zero h
  suffices h : ∀ (n : ℕ) (a b : Fin n → V),
      (∑ i, x (a i) * y (b i)) ∈ maximalIdeal U → r (∑ i, x (a i) * y (b i)) = 0 by
    rintro _ ⟨ι,_,a,b,rfl⟩
    let e := (Fintype.equivFin ι).symm
    rw [← Equiv.sum_comp e]
    exact h _ (a ∘ e) (b ∘ e)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have norm (a₀ : V) (a b : Fin n → V)
        (hs : x a₀ + ∑ i, x (a i) * y (b i) ∈ maximalIdeal U) :
        r (x a₀ + ∑ i, x (a i) * y (b i)) = 0 := by
      obtain ⟨c,hc,l⟩ := ht _ _ _ _ hs
      have e : r (x a₀ + ∑ i, x (a i) * y (c i)) = 0 := by
        simpa only [map_add x, map_sum x, map_mul x, hc] using hx _ l
      rw [← e, ← sub_eq_zero, ← map_sub]
      have d := (maximalIdeal U).sub_mem hs (small _ e)
      simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub, ← map_sub y] at d ⊢
      exact ih _ (b-c) d
    intro a b
    rw [Fin.sum_univ_succ]
    by_cases hu : IsUnit (b 0)
    · obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hu
      intro hs
      have hz := (maximalIdeal U).mul_mem_right (y d) hs
      have yd : r (y d) ≠ 0 := (((IsUnit.of_mul_eq_one _ ((mul_comm d _).trans hd)).map y).map r).ne_zero
      suffices r ((x (a 0) * y (b 0) + ∑ i : Fin n, x (a i.succ) * y (b i.succ)) * y d) = 0 by
        rw [map_mul] at this
        exact (mul_eq_zero.mp this).resolve_right yd
      simp only [add_mul, Finset.sum_mul, mul_assoc, ← map_mul y, hd, map_one, mul_one] at hz ⊢
      exact norm _ (a ∘ Fin.succ) _ hz
    · intro hs
      have e : r (x (a 0) * y (b 0)) = 0 := by rw [map_mul, hy _ hu, mul_zero]
      rw [map_add, e, zero_add]
      exact ih (a ∘ Fin.succ) (b ∘ Fin.succ)
        (((maximalIdeal U).add_mem_iff_right (small _ e)).mp hs)

lemma line_seq {J : Type} (f : (J → V) →+* U)
    (hx : ∀ v, f (fun _ => v) = x v)
    (hy : ∀ v, ∃ c, f c = y v ∧ ∀ i, x (c i) = y (c i)) : LineTest x y := by
  intro n a₀ a b h
  choose c hc he using fun i => hy (b i)
  let z := (fun _ => a₀) + ∑ i, (fun _ => a i) * c i
  have hz : f z ∈ maximalIdeal U := by
    simpa only [z,map_add,hx,map_sum,map_mul,hc] using h
  have e : ∃ i, z i ∈ maximalIdeal V := by
    change ∃ i, ¬ IsUnit (z i)
    by_contra! he'
    choose w hw using fun i => isUnit_iff_exists_inv.mp (he' i)
    exact hz ((IsUnit.of_mul_eq_one w (show z * w = 1 from funext hw)).map f)
  obtain ⟨i,hi⟩ := e
  exact ⟨fun j => c j i, fun j => he j i, by simpa [z] using hi⟩

end

section

variable {K F : Type} [Field K] [Field F] {V : ValuationSubring K}
    {U R : ValuationSubring F}

private lemma zero_of_small (h : U ≤ R) (x : K →+* F) (xu : ∀ z ∈ V, x z ∈ U)
    (xr : Above V R x) (z : V) (hz : z ∈ maximalIdeal V) :
    red h (cut x xu z) = 0 :=
  (residue_eq_zero_iff _).mpr (ValuationSubring.coe_mem_nonunits_iff.mp
    (xr.small _ (ValuationSubring.coe_mem_nonunits_iff.mpr hz)))

lemma both (h : U ≤ R) (x y : K →+* F)
    (xu : ∀ z ∈ V, x z ∈ U) (yu : ∀ z ∈ V, y z ∈ U)
    (xr : Above V R x) (yr : Above V R y)
    (ht : LineTest (cut x xu) (cut y yu)) :
    ∃ L : Subfield (ResidueField R),
      (∀ z, red h (cut x xu z) ∈ L) ∧ (∀ z, red h (cut y yu z) ∈ L) ∧
      ∀ z ∈ L, z ∈ induced h := by
  obtain ⟨L,hl,hl'⟩ := contained_field h _
    (test _ _ _ ht (zero_of_small h x xu xr) (zero_of_small h y yu yr))
  exact ⟨L, fun z => hl _ (left ..), fun z => hl _ (right ..), hl'⟩

end

variable {C K : Type} [Field C] [Field K] {J : Type} (u : Ultrafilter J)
    {O : ValuationSubring C} {V : ValuationSubring K}
    (g : C →+* K) (hg : Above O V g)

include hg in
lemma up_line (y : K →+* Up u K) (yg : ∀ z, y (g z) = diag u (g z))
    (yu : ∀ z ∈ V, y z ∈ upVal u V)
    (yl : ∀ z, y z ∈ Set.range (upMap u g)) :
    LineTest (cut (diag u) (fun z => (diag_mem u V z).mpr)) (cut y yu) := by
  let f := ((upMap u (incl V)).comp (Germ.coeRingHom _)).codRestrict (upVal u V)
    fun z => (mem_upVal ..).mpr ⟨z,rfl⟩
  refine line_seq _ _ f (fun _ => rfl) ?_
  intro z
  obtain ⟨a,ha⟩ := yl z
  have av : a ∈ upVal u O := by
    have h := yu z z.property
    rw [← ha] at h
    obtain ⟨a⟩ := a
    exact (mem_up ..).mpr (((mem_up ..).mp h).mono fun _ hi => (hg _).mp hi)
  obtain ⟨⟨c⟩,rfl⟩ := (mem_upVal ..).mp av
  exact ⟨fun i => cut g hg.maps (c i), Subtype.ext ha, fun i => Subtype.ext (yg _).symm⟩

end Compositum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
