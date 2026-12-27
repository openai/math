module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Sheet
import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Ribbon

A witness that all the chosen charts meet (in the generic fiber).
Use a point over a finite extension of ℚ; put its coordinates
and a monic polynomial in the certificate. By the primitive
element theorem this works starting from any simultaneous point
over an algebraic closure.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
open Polynomial

variable {M : Data} {n N : ℕ} {A : Album}
variable {R K L : Type} [CommRing R] [Field K] [Field L]

/-! ## Field extension -/

def Passes (M : Data) (z : K) (A : Album) (v : M.Tuple K) : Prop :=
  M.OK v ∧ ∀ i, ∀ p ∈ M.leaf A i,
    v i ≠ 0 ∧ mark z p.1 ((v i)⁻¹ • v) ≠ 0

lemma passes_iff (z : K) (v : M.Tuple K) :
    M.Passes z A v ↔ ∀ w, M.Crosses z A v w := by
  constructor
  · rintro ⟨hv,h⟩ w
    refine ⟨hv, fun i p hp => ⟨(h i p hp).1, fun hw => ?_⟩⟩
    rw [eq_inv_of_mul_eq_one_left hw]
    exact (h i p hp).2
  · intro h
    refine ⟨(h 0).1,fun i p hp => ?_⟩
    obtain ⟨hi,k⟩ := (h (v i)⁻¹).2 i p hp
    exact ⟨hi,k (inv_mul_cancel₀ hi)⟩

lemma passes_map (f : K →+* L) (z : K) (v : M.Tuple K) :
    M.Passes (f z) A (f ∘ v) ↔ M.Passes z A v := by
  have eq (i) : f ∘ ((v i)⁻¹ • v) = (f (v i))⁻¹ • (f ∘ v) := by ext; simp
  simp only [Passes,OK,Lies,Function.ne_iff,Pi.zero_apply,Function.comp_apply,
    ← eq,← map_mark,← map_eval,map_eq_zero,ne_eq]

def Ticket (M : Data) (N : ℕ) (A : Album) (v : M.Tuple K) : Prop :=
  M.Passes (N:K)⁻¹ A v

lemma entry_map (f : K →+* L) (v : M.Tuple K) :
    M.Ticket N A (f ∘ v) ↔ M.Ticket N A v := by
  simpa [Ticket] using passes_map (A := A) f (N:K)⁻¹ v

/-! ## Producing a primitive description -/

private def Stores (M : Data) (N : ℕ) (A : Album)
    (f : ℚ[X]) (g : M.Ix → ℚ[X]) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] (t : L), aeval t f = 0 →
    M.Ticket N A (fun i => aeval t (g i))

private lemma stores_finite [Algebra ℚ K] [FiniteDimensional ℚ K]
    {v : M.Tuple K} (h : M.Ticket N A v) :
    ∃ (f : ℚ[X]) (g : M.Ix → ℚ[X]), f.Monic ∧ 0 < f.natDegree ∧ M.Stores N A f g := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  have hb := b.isIntegral_gen
  choose g _ hg using fun i => b.exists_eq_aeval (v i)
  refine ⟨_,g,minpoly.monic hb,minpoly.natDegree_pos hb,?_⟩
  intro L _ _ t ht
  have : (b.lift t ht).toRingHom ∘ v = fun i => aeval t (g i) := by
    ext i
    change b.lift t ht (v i) = _
    rw [hg,← aeval_algHom_apply,b.lift_gen]
  rw [← this,entry_map]
  exact h

private lemma stores [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    {v : M.Tuple K} (h : M.Ticket N A v) :
    ∃ (f : ℚ[X]) (g : M.Ix → ℚ[X]), f.Monic ∧ 0 < f.natDegree ∧ M.Stores N A f g := by
  let L := IntermediateField.adjoin ℚ (Set.range v)
  let : Algebra ℚ L := L.algebra'
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  let w : M.Tuple L :=
    fun i => ⟨v i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self _)⟩
  exact stores_finite ((entry_map L.val.toRingHom w).mp h)

/-! ## Spelling over a common level -/

private abbrev B (d : ℕ) := Floor 0 (Base d)

private def slotB (d) : B d := algebraMap (Base d) _ (slot d)

private lemma lift_set (ps : Finset ℚ[X]) :
    ∃ (k : ℕ) (q : B (k+1) →+* ℚ), ∀ p ∈ ps, p ∈ lifts q := by
  classical
  let cs := ps.biUnion coeffs
  have hd : (∏ c ∈ cs, c.den) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun c _ => c.den_ne_zero)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd
  obtain ⟨a,_⟩ := exists_base_hom (N := k+1) (inv_mul_cancel₀ (show ((k+1 : ℕ) : ℚ) ≠ 0 by positivity))
  let q : B (k+1) →+* ℚ := MvPolynomial.eval₂Hom a 0
  refine ⟨k,q,fun p hp => (lifts_iff_coeffs_subset_range _).mpr ?_⟩
  intro c hc
  have he : c ∈ cs := Finset.mem_biUnion.mpr ⟨p,hp,hc⟩
  obtain ⟨m,hm⟩ : c.den ∣ k+1 := dvd_trans (Finset.dvd_prod_of_mem _ he) (dvd_of_eq hk)
  have h := sent (slot_sent (N := k+1) (algebraMap _ (B (k+1)))) q
  change q (slotB _) * _ = 1 at h
  refine ⟨c.num * (m * slotB (k+1)),?_⟩
  rw [q.map_mul,q.map_mul,map_intCast,map_natCast]
  apply mul_right_cancel₀ (show (c.den : ℚ) ≠ 0 by positivity)
  rw [mul_assoc, mul_comm ((m:ℚ) * _), ← mul_assoc (c.den:ℚ)]
  rw [← Nat.cast_mul,← hm,mul_comm _ (q _),h,mul_one]
  exact (div_eq_iff (by positivity)).mp c.num_div_den

private def single (z : R) (u : Script) := stack (printPoly 0 z u)

private lemma print_lift (f : ℚ[X]) (hf : f.Monic) (hd : 0 < f.natDegree)
    (g : Fin (n+1) → ℚ[X]) :
    ∃ (k : ℕ) (q : B (k+1) →+* ℚ) (r : Root) (u : Fin (n+1) → Script),
      (single (slot (k+1)) (headTerms 0 r)).map q = f ∧
      ∀ i, (single (slot (k+1)) (u i)).map q = g i := by
  classical
  obtain ⟨k,q,hq⟩ := lift_set (insert f (Finset.univ.image g))
  obtain ⟨f',he,hd',hf'⟩ := lifts_and_natDegree_eq_and_monic (hq f (Finset.mem_insert_self ..)) hf
  obtain ⟨r,hr⟩ := exists_spine ink_slot_surjective hf' (by rwa [hd'])
  have hu (i) : ∃ u, (single (slot (k+1)) u).map q = g i := by
    obtain ⟨p,hp⟩ := (mem_lifts _).mp (hq (g i) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    obtain ⟨u,rfl⟩ := (stack.surjective.comp (print_surjective ink_slot_surjective)) p
    exact ⟨u,hp⟩
  choose u h using hu
  exact ⟨k,q,r,u,(congrArg (map q) hr).trans he,h⟩

private lemma single_eval (i : Floor 0 R →+* K) (t : Vec 0 K) (z : R) (u) :
    eval₂ i (t 0) (single z u) = mark (i (algebraMap R _ z)) u t := by
  let := i.toAlgebra
  let := Algebra.compHom K (algebraMap R (Floor 0 R))
  have : IsScalarTower R (Floor 0 R) K := .of_algebraMap_eq' rfl
  change aeval (t 0) (stack _) = _
  rw [stack_eval t (fun j => j.elim0),aeval_print]; rfl

private lemma single_map [Algebra ℚ K] {k} (q : B (k+1) →+* ℚ)
    {z' : K} (h : z'*((k:K)+1)=1) (t : Vec 0 K) (u) :
    aeval (t 0) ((single (slot (k+1)) u).map q) = mark z' u t := by
  change eval₂ _ _ _ = _
  rw [eval₂_map,single_eval]
  let i := (algebraMap ℚ K).comp q
  have hz := sent (slot_sent (algebraMap (Base (k+1)) _)) i
  have h : ((k+1 : ℕ) : K) * z' = 1 := by rw [mul_comm]; simpa
  rw [← left_inv_eq_right_inv hz h]
  rfl

/-! ## Meeting -/

lemma exists_meeting [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    {v : M.Tuple K} (h : M.Ticket N A v) :
    ∃ r, M.Meeting N A r := by
  obtain ⟨f,g,hf,hd,hs⟩ := stores h
  obtain ⟨k,q,r,u,hr,hu⟩ := print_lift f hf hd g
  refine ⟨(k,r,List.ofFn u),?_⟩
  intro L _ _ z z' hz hz' t ht
  have e : aeval (t 0) f = 0 := by
    rw [← hr,single_map q hz' t]; exact ht
  have m : marks z' (List.ofFn u) t = fun i => aeval (t 0) (g i) := by
    ext i
    rw [marks,fetch,← hu,single_map q hz' t]
  dsimp only
  rw [← passes_iff,eq_inv_of_mul_eq_one_left hz,m]
  exact hs L _ e

lemma choose_root [IsAlgClosed K] (z : K) (r : Root) :
    ∃ t : Vec 0 K, root z r t = 0 := by
  let q : Floor 0 K →+* K := MvPolynomial.eval 0
  have hd : 0 < ((spine 0 z r).map q).natDegree := by
    obtain ⟨e,m⟩ := spine_degree (n := 0) z r
    rw [m.natDegree_map,e]
    omega
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hd).ne'
  let t : Vec 0 K := fun _ => a
  change Polynomial.eval (t 0) ((single z (headTerms 0 r)).map q) = 0 at ha
  have he : q (algebraMap K _ z) = z := MvPolynomial.eval_C ..
  rw [eval_map,single_eval,he] at ha
  exact ⟨t,ha⟩

lemma Meeting.entry {r} (h : M.Meeting N A r) (hN : 0 < N)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ v : M.Tuple K, M.Ticket N A v := by
  obtain ⟨t,ht⟩ := choose_root ((r.1 : K)+1)⁻¹ r.2.1
  have hz : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hz' : (r.1 : K) + 1 ≠ 0 := by simpa using (Nat.cast_ne_zero (R := K)).mpr (Nat.succ_ne_zero r.1)
  exact ⟨_,(passes_iff _ _).mpr (h K _ _ (inv_mul_cancel₀ hz) (inv_mul_cancel₀ hz') t ht)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
