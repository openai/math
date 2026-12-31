module

public import OAI.NumberTheory.Langlands.ED.Torsion.Period
public import OAI.NumberTheory.Langlands.ED.GaussRat.GaussDen

/-!
# Deck arithmetic

Multiplication preimages on the torus, and choosing distinct points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

lemma clear (x : P) : ∃ n : ℕ, 0 < n ∧ Period (n*x) := GaussRat.clear x

lemma red_zsmul_surjective {n : ℤ} (hn : n ≠ 0) :
    Function.Surjective (fun x : DeckMod => n • x) := by
  intro y
  obtain ⟨x,rfl⟩ := red_surjective y
  refine ⟨red (x / n), ?_⟩
  change n • _ = _
  rw [← map_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]

/-- Index of a grid of multiplication preimages. -/
abbrev Grid (n : ℤ) := ZMod n.natAbs × ZMod n.natAbs

def preimagePoint (n : ℤ) (t : P) (a b : ℤ) : P :=
  (t + GaussRat.ofInt ⟨a,b⟩) / n

def grid (n : ℤ) (t : P) (i : Grid n) : P :=
  preimagePoint n t i.1.cast i.2.cast

section
variable {n : ℤ} [NeZero n]

lemma preimagePoint_mul (t : P) (a b : ℤ) :
    (n:P) * preimagePoint n t a b = t + GaussRat.ofInt ⟨a,b⟩ :=
  mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)

lemma grid_red_mul (t : P) (i : Grid n) :
    red (n * grid n t i) = red t := by
  rw [grid, preimagePoint_mul, map_add, (period_ofInt _).red_eq, add_zero]

lemma grid_red_zsmul (t : P) (i : Grid n) : n • red (grid n t i) = red t := by
  rw [← map_zsmul, zsmul_eq_mul, grid_red_mul]

lemma preimagePoint_eq_iff (t : P) (a b c d : ℤ) :
    red (preimagePoint n t a b) = red (preimagePoint n t c d) ↔
      (a : ZMod n.natAbs) = c ∧ (b : ZMod n.natAbs) = d := by
  rw [eq_comm, red_eq_iff, ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natAbs_dvd, Int.natAbs_dvd]
  have h : (n:P) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e (z : GaussianInt) :
      GaussRat.ofInt z = preimagePoint n t c d - preimagePoint n t a b ↔
        (n:P) * GaussRat.ofInt z = GaussRat.ofInt ⟨c,d⟩ - GaussRat.ofInt ⟨a,b⟩ := by
    rw [← mul_right_inj' h, mul_sub, preimagePoint_mul, preimagePoint_mul, add_sub_add_left_eq_sub]
  constructor
  · rintro ⟨z,hz⟩
    have h₁ := congrArg QuadraticAlgebra.re ((e z).mp hz).symm
    have h₂ := congrArg QuadraticAlgebra.im ((e z).mp hz).symm
    simp at h₁ h₂
    exact ⟨⟨z.re, by exact_mod_cast h₁⟩, ⟨z.im, by exact_mod_cast h₂⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨⟨x,y⟩,(e _).mpr ?_⟩
    ext <;> simp
    · exact_mod_cast hx.symm
    · exact_mod_cast hy.symm

lemma grid_injective (t : P) : Function.Injective (red ∘ grid n t) := by
  intro i j hij
  dsimp only [Function.comp_apply, grid] at hij
  rw [preimagePoint_eq_iff] at hij
  simp only [ZMod.intCast_zmod_cast] at hij
  exact Prod.ext hij.1 hij.2

lemma grid_cover {x : DeckMod} {t : P} (h : n • x = red t) :
    ∃ i : Grid n, red (grid n t i) = x := by
  obtain ⟨x,rfl⟩ := red_surjective x
  rw [← map_zsmul, zsmul_eq_mul, red_eq_iff] at h
  obtain ⟨⟨a,b⟩,hz⟩ := h
  have he : x = preimagePoint n t a b := by
    apply mul_left_cancel₀ (show (n:P) ≠ 0 by exact_mod_cast NeZero.ne n)
    rw [preimagePoint_mul, hz, add_sub_cancel]
  use (a,b)
  rw [he, grid, preimagePoint_eq_iff]
  simp only [ZMod.intCast_zmod_cast, and_self]

def gridEquiv (t : P) : Grid n ≃ {x : DeckMod // n • x = red t} :=
  Equiv.ofBijective (fun i => ⟨_, grid_red_zsmul t i⟩)
    ⟨fun _ _ h => grid_injective t (congrArg Subtype.val h),
      fun x => (grid_cover x.property).imp fun _ => Subtype.ext⟩

lemma grid_card : Fintype.card (Grid n) = n ^ 2 := by
  simp [Grid, ZMod.card, ← sq]

lemma grid_sum (t : P) : red (∑ i, grid n t i) = n • red t := by
  let f : Grid n → DeckMod := red ∘ grid n t
  have h (i : Grid n) : n • f i = red t := grid_red_zsmul ..
  have he (i j) : f (i,j) + f (0,0) = f (i,0) + f (0,j) := by
    simp only [f, Function.comp_apply, ← map_add, grid, preimagePoint, ← add_div]
    rw [add_add_add_comm, add_add_add_comm t _ t (GaussRat.ofInt ⟨_,_⟩)]
    congr 3
    ext <;> simp [add_comm]
  let z := n.natAbs • f (0,0)
  have hz (i) : n.natAbs • f i = z := by
    simp only [z, ← natCast_zsmul, Int.natCast_natAbs]
    rcases abs_choice n with e|e <;> simp [e,h]
  have hw : n.natAbs • z = n • red t := by
    simp only [z, ← natCast_zsmul, Int.natCast_natAbs]
    rw [← mul_smul, abs_mul_abs_self, mul_smul, h]
  have hr (i) : ∑ j, f (i,j) = ∑ j, f (0,j) := by
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he i j)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, hz] at hh
    exact add_right_cancel (hh.trans (add_comm _ _))
  rw [map_sum]
  change ∑ i, f i = _
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun i _ => hr i)]
  simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, Finset.smul_sum, hz]
  simpa [ZMod.card] using hw

lemma grid_family_injective {ι : Type} {t : ι → P}
    (ht : Function.Injective (red ∘ t)) :
    Function.Injective (red ∘ fun p : ι × Grid n => grid n (t p.1) p.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change red (grid ..) = red (grid ..) at h
  have : i = k := ht (by
    simpa only [Function.comp_apply, grid_red_zsmul] using congrArg (fun x => n • x) h)
  subst k
  exact Prod.ext rfl (grid_injective _ h)

lemma grid_family_sum {ι : Type} [Fintype ι] (t : ι → P) :
    red (∑ p : ι × Grid n, grid n (t p.1) p.2) = n • red (∑ i, t i) := by
  rw [Fintype.sum_prod_type, map_sum, map_sum red t, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact grid_sum (n := n) (t i)

end

open Filter

/-- Genericity on the torus. -/
def gen : Filter P := comap red cofinite

instance : gen.NeBot := by
  refine comap_neBot_iff.mpr fun t ht => ?_
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem ht
  obtain ⟨x,rfl⟩ := red_surjective x
  exact ⟨x,hx⟩

lemma gen_red : Tendsto red gen cofinite := tendsto_comap

lemma gen_ne (z : DeckMod) : ∀ᶠ x in gen, red x ≠ z :=
  gen_red.eventually (eventually_cofinite_ne z)

lemma gen_not_period : ∀ᶠ x in gen, ¬Period x := by simpa using gen_ne 0

lemma gen_affine {a : P} (ha : a ≠ 0) (b : P) :
    Tendsto (fun x => a*x+b) gen gen := by
  refine tendsto_comap_iff.mpr (le_cofinite_iff_eventually_ne.mpr fun z => ?_)
  obtain ⟨t,rfl⟩ := red_surjective z
  obtain ⟨m,hm,hl⟩ := clear a⁻¹
  let u := (m:P) * a⁻¹ * (t-b)
  have : NeZero (m:ℤ) := ⟨by exact_mod_cast hm.ne'⟩
  have h := Set.finite_range (red ∘ grid m u)
  refine eventually_map.mpr ?_
  filter_upwards [gen_red.eventually h.eventually_cofinite_notMem] with x hx
  intro he
  have he' : (m:ℤ) • red x = red u := by
    rw [← map_zsmul, red_eq_iff, zsmul_eq_mul, Int.cast_natCast]
    have e : (m:P)*x-u = (m:P)*a⁻¹*(a*x+b-t) := by unfold u; field_simp; ring
    rw [e]
    exact hl.mul (red_eq_iff.mp he)
  exact hx (grid_cover he')

lemma gen_mul {a : P} (ha : a ≠ 0) : Tendsto (fun x => a*x) gen gen := by
  simpa only [add_zero] using gen_affine ha 0

lemma gen_add (a : P) : Tendsto (fun x => x+a) gen gen := by
  simpa only [one_mul] using gen_affine one_ne_zero a

lemma gen_add' (a : P) : Tendsto (fun x => a+x) gen gen := by
  simpa only [add_comm a] using gen_add a

lemma gen_sub' (a : P) : Tendsto (fun x => a-x) gen gen := by
  simpa only [neg_one_mul, sub_eq_add_neg, add_comm a] using
    gen_affine (neg_ne_zero.mpr one_ne_zero) a

lemma exists_generic (ι : Type) [Fintype ι] [Nonempty ι] {p q : P → Prop}
    (hp : ∀ᶠ x in gen, p x) (hq : ∀ᶠ x in gen, q x) :
    ∃ t : ι → P, Function.Injective (red ∘ t) ∧ (∀ i, p (t i)) ∧ q (∑ i, t i) := by
  let e : ι ↪ DeckMod := ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding).trans
    (Infinite.natEmbedding DeckMod)
  choose s hs using fun i => red_surjective (e i)
  have ha : ∀ᶠ x in gen, ∀ i, p (x + s i) :=
    eventually_all.mpr fun i => (gen_add _).eventually hp
  have hn : (Fintype.card ι : P) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  obtain ⟨x,hx,hx'⟩ := (ha.and ((gen_affine hn (∑ i, s i)).eventually hq)).exists
  refine ⟨fun i => x + s i, fun i j h => e.injective ?_, hx, ?_⟩
  · simpa only [Function.comp_apply, map_add, hs, add_right_inj] using h
  · simpa [Finset.sum_add_distrib, nsmul_eq_mul] using hx'

lemma exists_generic_sum (ι : Type) [Fintype ι] [Nonempty ι] {q : P → Prop}
    (hq : ∀ᶠ x in gen, q x) :
    ∃ t : ι → P, Function.Injective (red ∘ t) ∧ q (∑ i, t i) := by
  obtain ⟨t,h,_,h'⟩ := exists_generic ι hq hq
  exact ⟨t,h,h'⟩

end OAI.NumberTheory.Langlands.ED.Code
