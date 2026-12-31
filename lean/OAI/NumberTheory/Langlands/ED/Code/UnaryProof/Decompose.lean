module

public import OAI.NumberTheory.Langlands.ED.Code.Slices
public import OAI.NumberTheory.Langlands.ED.Code.UnaryProof.Dimension

/-!
# Deck decomposition

In infinite-level integer width, antitwisted code subspaces for
distinct point classes are independent, by their period eigencharacters.
Dimensions give the finite-level decomposition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

variable [Phases]

def periodOp (d : ℤ) (l : P) : Module.End K0 (P → K0) where
  toFun f x := f (x+l) / multiplier d 0 l x
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' _ _ := funext fun _ => mul_div_assoc ..

variable [PhaseLaws] [Division] [TorsionData]

lemma periodOp_untwist {d u f} (hf : f ∈ code d u) {l} (hl : Period l) :
    periodOp d l (untwist u f) = phase l u ^ 2 • untwist u f := by
  funext x
  have e : multiplier d u l x = multiplier d 0 l x * phase l u := by
    rw [multiplier,multiplier,add_zero,phase_add_right,mul_assoc]
  change f (x+l) / phase u (x+l) / multiplier d 0 l x = _ * (f x / phase u x)
  rw [(mem_code.mp hf).1 _ _ hl,e,phase_add_right,phase_swap u l]
  field_simp [phase_ne,multiplier_ne]

variable [TorsionLaws] [Compatible] {ι : Type}

lemma untwist_independent {d : ℤ} {u : ι → P} (hu : Function.Injective (red ∘ u))
    {s : Finset ι} {f : ι → P → K0} (hf : ∀ i ∈ s, f i ∈ code d (u i))
    (h : ∑ i ∈ s, untwist (u i) (f i) = 0) :
    ∀ i ∈ s, f i = 0 := by
  let w (i : ι) (l : lattice) := phase l (u i) ^ 2
  have hw : Function.Injective w := by
    intro i j e
    apply hu
    refine red_eq_iff.mpr ((detect _).mpr (fun l hl => ?_))
    have he : phase l (u i) ^ 2 = phase l (u j) ^ 2 := congrFun e ⟨l,hl⟩
    rw [phase_sub_right,div_pow,he,div_self (pow_ne_zero _ (phase_ne _ _))]
  have he := eigen_independent (fun l : lattice => periodOp d l) w hw
    (v := fun i => untwist (u i) (f i))
    (fun i hi l => periodOp_untwist (hf i hi) l.property) h
  exact fun i hi => untwist_injective (u i) (by rw [he i hi,map_zero])

attribute [local instance] finite

variable [Fintype ι] {u : P} {v : ι → P} {n : ℤ}

def pack (d) (hp : ∀ i, Period (u - n*v i)) :
    ((i : ι) → code d (v i)) →ₗ[K0] code (n^2*d) u where
  toFun f := by
    refine ⟨∑ i, phase (u - n*v i) * fun x => (f i).val (n*x), Submodule.sum_mem _ ?_⟩
    intro i _
    rw [mul_comm (phase _)]
    simpa using mul_phase (scale (f i).property n) (hp i)
  map_add' f g := by
    refine Subtype.ext (funext fun x => ?_)
    simp [Finset.sum_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    refine Subtype.ext (funext fun x => ?_)
    simp [Finset.sum_apply,Finset.mul_sum,mul_left_comm]

omit [Compatible] in
lemma pack_eval (d) (hp : ∀ i, Period (u - n*v i)) (f) (x) :
    (pack d hp f).val x = ∑ i, phase (u-n*v i) x * (f i).val (n*x) := by
  simp [pack, Finset.sum_apply]

omit [Compatible] in
lemma untwist_pack (d) (hp : ∀ i, Period (u - n*v i)) (f) (x) :
    untwist u (pack d hp f).val x = (∑ i, untwist (v i) (f i).val) (n*x) := by
  rw [untwist_apply,div_eq_iff (phase_ne _ _), pack_eval,Finset.sum_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [phase_sub_left,phase_int_mul,untwist_apply]
  ring

lemma pack_injective (hn : n ≠ 0) (d) (hi : Function.Injective (red ∘ v))
    (hp : ∀ i, Period (u - n*v i)) :
    Function.Injective (pack d hp) := by
  refine (injective_iff_map_eq_zero _).mpr (fun f hf => ?_)
  have e : ∑ i, untwist (v i) (f i).val = 0 := by
    funext x
    have he := untwist_pack d hp f (x/n)
    rw [mul_div_cancel₀ _ (by exact_mod_cast hn),hf] at he
    simpa using he.symm
  funext i
  exact Subtype.ext (untwist_independent hi (f := fun i => (f i).val)
    (fun i _ => (f i).property) e i (Finset.mem_univ _))

omit [Phases] [PhaseLaws] [Division] [TorsionData] [TorsionLaws] [Compatible] in
lemma twist_cover (hn : n ≠ 0) (hi : Function.Injective (red ∘ v))
    (hc : Fintype.card ι = n^2) (hp : ∀ i, Period (u - n*v i)) {x : DeckMod}
    (hx : n • x = red u) : ∃ i, red (v i) = x := by
  have : NeZero n := ⟨hn⟩
  let z (i : ι) : {y : DeckMod // n • y = red u} :=
    ⟨red (v i), by rw [← map_zsmul,zsmul_eq_mul]; exact (red_eq_iff.mpr (hp i)).symm⟩
  let E := gridEquiv (n := n) u
  have hj : Function.Injective z := fun _ _ e => hi (congrArg Subtype.val e)
  have hb : Function.Bijective (E.symm ∘ z) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨E.symm.injective.comp hj, by
      have := grid_card (n := n)
      omega⟩
  obtain ⟨i,e⟩ := hb.2 (E.symm ⟨x,hx⟩)
  exact ⟨i,congrArg Subtype.val (E.symm.injective e)⟩

lemma pack_surj (hn : n ≠ 0) (d) (hi : Function.Injective (red ∘ v))
    (hc : Fintype.card ι = n^2) (hp : ∀ i, Period (u - n*v i)) :
    Function.Surjective (pack d hp) := by
  have hj := pack_injective hn d hi hp
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := K0)
    (V := (i : ι) → code d (v i)) (V₂ := code (n^2*d) u) (f := pack d hp) ?_).mp hj
  apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hj)
  rw [Module.finrank_pi_fintype]
  have hn2 := sq_pos_of_ne_zero hn
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · rw [neg (mul_neg_of_pos_of_neg hn2 hd)]
    simp
  · rw [mul_zero]
    by_cases hu : Period u
    · obtain ⟨i,h⟩ := twist_cover hn hi hc hp (x := 0) (by rw [smul_zero,hu.red_eq])
      rw [finrank_zero hu, ← finrank_zero (red_eq_zero.mp h)]
      exact Finset.single_le_sum (f := fun i => Module.finrank K0 (code 0 (v i)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    · rw [zero_not hu]; simp
  · rw [(full (mul_pos hn2 hd) u).finrank, Int.toNat_mul hn2.le hd.le, ← hc]
    simp [(full hd _).finrank]

lemma decomposition {d} (hn : n ≠ 0)
    (hi : Function.Injective (red ∘ v)) (hc : Fintype.card ι = n ^ 2)
    (hp : ∀ i, Period (u - n*v i)) {f} (hf : f ∈ code (n^2*d) u) :
    ∃! g : ι → P → K0, (∀ i, g i ∈ code d (v i)) ∧
      ∀ x, f x = ∑ i, phase (u - n*v i) x * g i (n*x) := by
  obtain ⟨g,hg⟩ := pack_surj hn d hi hc hp ⟨f,hf⟩
  refine ⟨fun i => (g i).val, ⟨fun i => (g i).property, fun x => ?_⟩, ?_⟩
  · simpa only [pack_eval] using congrFun (congrArg Subtype.val hg.symm) x
  · rintro k ⟨hk,e⟩
    let k' (i) : code d (v i) := ⟨k i,hk i⟩
    have h : k' = g := by
      apply pack_injective hn d hi hp
      rw [hg]
      refine Subtype.ext (funext fun x => ?_)
      rw [pack_eval]
      exact (e x).symm
    rw [← h]

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code
