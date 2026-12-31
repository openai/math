module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerCalc
import Mathlib.Algebra.Module.Torsion.Field

/-! # Power bases over a point and the rank-two case -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg

variable {R : Type} [Field R] {A B C : GAlg R} {d i n : ℕ}
variable {t : B 2} {f : A.Hom B}

/-- Powers below d form a basis of the graded vector space. -/
structure Tower (d : ℕ) (t : B 2) : Prop where
  nonzero {i : ℕ} : i < d → B.pow t i ≠ 0
  span (M : ∀ i, Submodule R (B i)) (hm : ∀ i, i < d → B.pow t i ∈ M (2*i)) :
    ∀ i, ∀ x, x ∈ M i

namespace Tower

lemma powerBasis (h : Tower d t) (ha : A.Point) (f : A.Hom B) :
    PowerBasis f d t := by
  let L := expand f (fun i : Fin d => 2 * i.val) (fun i => B.pow t i.val)
  intro n
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    intro x hx
    funext s
    rcases s with ⟨i, j, e⟩
    by_cases hj : j = 0
    · subst j
      obtain rfl : n = 2*i.val := by omega
      let s : PSlot d (2*i.val) := ⟨i,0, e⟩
      change x s = 0
      rw [expand_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)] at hx
      · obtain ⟨a, ha'⟩ := ha.1.2 (x s)
        rw [← ha'] at hx ⊢
        change B.cup e (f 0 (a • A.one)) (B.pow t i.val) = 0 at hx
        rw [map_smul, Hom.map_one, map_smul, LinearMap.smul_apply, one_cup] at hx
        obtain rfl := (smul_eq_zero.mp hx).resolve_right (h.nonzero i.isLt)
        exact zero_smul _ _
      · intro s' _ hs'
        have : s'.j ≠ 0 := by
          intro h0
          apply hs'
          refine Slot.i_injective (Fin.ext ?_)
          have hh := s'.eq
          change s'.j + 2*s'.i.val = _ at hh
          change s'.i.val = i.val
          omega
        rw [(ha.2 _ this).allEq (x s') 0]
        simp
    · exact (ha.2 j hj).allEq _ _
  intro x
  refine h.span (fun i => LinearMap.range (L i)) ?_ n x
  intro i hi
  let s : PSlot d (2*i) := ⟨⟨i, hi⟩, 0, Nat.zero_add _⟩
  refine ⟨Pi.single s A.one, ?_⟩
  unfold L
  rw [expand_single]
  change B.cup _ (f 0 A.one) (B.pow t i) = _
  rw [Hom.map_one, one_cup]

lemma pow_top (h : Tower d t) : B.pow t d = 0 := by
  let M (i) : Submodule R (B i) := if i < 2*d then ⊤ else ⊥
  have := h.span M (fun i hi => by simp [M, hi]) _ (B.pow t d)
  simpa [M] using this

lemma point (ha : A.Point) (x : A 2) : Tower 1 x where
  nonzero {i} hi := by
    obtain rfl : i = 0 := by omega
    change A.one ≠ 0
    exact fun h => (one_ne_zero : (1 : R) ≠ 0) (ha.1.1 (by simp [h]))
  span M hm i z := by
    by_cases hi : i = 0
    · subst i
      obtain ⟨_, rfl⟩ := ha.1.2 z
      exact Submodule.smul_mem _ _ (hm 0 Nat.zero_lt_one)
    rw [(ha.2 _ hi).allEq z 0]
    exact zero_mem _

lemma iso (h : Tower d t) (g : B.Hom C) (hg : ∀ i, Function.Bijective (g i)) :
    Tower d (g 2 t) where
  nonzero hi := by rw [← Hom.map_pow]; exact fun e => h.nonzero hi ((hg _).1 (by rwa [map_zero]))
  span M hm i z := by
    obtain ⟨x, rfl⟩ := (hg i).2 z
    refine h.span (fun i => (M i).comap (g i)) ?_ i x
    intro i hi
    simpa using hm i hi

end Tower

lemma PowerBasis.tower (h : PowerBasis f d t) (ha : A.Point) : Tower d t where
  nonzero {i} hi e := by
    have : A.one = 0 := by
      apply h.injective_left ⟨i, hi⟩ 0 rfl
      simp [e]
    exact (one_ne_zero : (1 : R) ≠ 0) (ha.1.1 (by simp [this]))
  span M hm n x := by
    induction x using h.induction with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | cup s x =>
      rcases s with ⟨i, j, e⟩
      change B.cup e (f j x) (B.pow t i.val) ∈ M n
      by_cases hj : j = 0
      · subst j
        obtain rfl : n = 2*i.val := by omega
        obtain ⟨a, rfl⟩ := ha.1.2 x
        simpa using Submodule.smul_mem _ a (hm _ i.isLt)
      rw [(ha.2 j hj).allEq x 0]
      simp

namespace PowerBasis

variable (h : PowerBasis f 2 t)
include h

lemma cup_injective (n) :
    Function.Injective (fun x => B.cup rfl (f n x) t) := by
  intro x y e
  apply h.injective_left ⟨1, by decide⟩ n rfl
  simpa using e

variable (s : B.Hom A)
variable (hs : ∀ i x, s i (f i x) = x) (ht : s 2 t = 0)
include hs ht

lemma reduce (M : Submodule R (B n))
    (hm : ∀ i (e : i+2=n) x, B.cup e (f i x) t ∈ M) (y : B n) :
    y - f n (s n y) ∈ M := by
  induction y using h.induction with
  | zero => simp
  | add _ _ a b =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem a b
  | cup p x =>
    rcases p with ⟨⟨i, hi⟩, j, e⟩
    change j + 2*i = n at e
    let y := B.cup e (f j x) (B.pow t i)
    change y - f n (s n y) ∈ M
    unfold y
    clear y
    rcases i with _ | _ | i
    · obtain rfl : j = n := by omega
      rw [pow_zero, cup_one, hs, sub_self]
      exact zero_mem _
    · rw [pow_first, Hom.map_cup, ht, map_zero, map_zero, sub_zero]
      exact hm _ _ _
    · omega


/-- Increasing the length of a tower via a cone. -/
lemma cone {x : A 2} (ha : Tower d x) (hxt : B.cup rfl (f 2 x - t) t = 0)
    (g : C.Hom B) (hg : ∀ i, Function.Injective (g i))
    (hsg : ∀ i, i ≠ 0 → ∀ z, s i (g i z) = 0) (hc : C.Connected)
    {u : C 2} (hu : g 2 u = t) :
    Tower (d+1) u := by
  have key (i : ℕ) : g _ (C.pow u (i+1)) = B.cup rfl (f _ (A.pow x i)) t := by
    rw [Hom.map_pow, Hom.map_pow, hu]
    exact B.pow_succ_of_sub_zero hxt i
  constructor
  · rintro (_ | i) hi e
    · change C.one = 0 at e
      exact (one_ne_zero : (1 : R) ≠ 0) (hc.1 (by simp [e]))
    apply ha.nonzero (show i < d by omega)
    apply h.cup_injective
    refine (key i).symm.trans ?_
    rw [e]
    simp
  intro M hm
  let N i := (M i).map (g i)
  have hm' (i) (z) : B.cup rfl (f i z) t ∈ N (i+2) := by
    refine ha.span (fun i => (N (i+2)).comap (((B.cup rfl).flip t).comp (f i))) ?_ i z
    intro j hj
    exact ⟨_, hm (j+1) (by omega), key j⟩
  intro i z
  by_cases hi : i = 0
  · subst i
    obtain ⟨_, rfl⟩ := hc.2 z
    exact Submodule.smul_mem _ _ (hm 0 (by omega))
  have hz : g i z ∈ N i := by
    have := h.reduce s hs ht (N i) (by rintro j rfl; exact hm' j) (g i z)
    rwa [hsg i hi, map_zero, sub_zero] at this
  obtain ⟨w, hw, ew⟩ := hz
  rwa [← hg _ ew]

end PowerBasis
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
