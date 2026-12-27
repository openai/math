module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Grouping embeddings: permutation character argument
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Aug

open Module
open scoped Classical

variable {k : Type} [Field k]
variable {D : Type} [AddCommGroup D] [Module k D]

open LinearMap in
lemma trace_ker [FiniteDimensional k D] {V : Type} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : D →ₗ[k] V) (h : Function.Surjective f)
    (a : End k D) (b : End k V) (c : End k (ker f))
    (hf : ∀ x, f (a x) = b (f x)) (hc : ∀ x, (c x : D) = a x) :
    trace k D a = trace k V b + trace k (ker f) c := by
  obtain ⟨s, hs⟩ := exists_rightInverse_of_surjective f (range_eq_top.mpr h)
  have he (x) : f (s x) = x := LinearMap.congr_fun hs x
  let p := (a - s ∘ₗ f ∘ₗ a).codRestrict (ker f) (fun x => by
    change f (a x - s (f (a x))) = 0
    rw [map_sub, he, sub_self])
  have eq : a = s ∘ₗ f ∘ₗ a + (ker f).subtype ∘ₗ p := (add_sub_cancel _ _).symm
  have eb : (f ∘ₗ a) ∘ₗ s = b := LinearMap.ext fun x => (hf _).trans (congrArg b (he x))
  have ec : p ∘ₗ (ker f).subtype = c := LinearMap.ext fun x => Subtype.ext (by
    change a x - s (f (a x)) = _
    rw [hc, hf, show f x = 0 from x.property, map_zero, map_zero, sub_zero])
  rw [eq, map_add, trace_comp_comm', eb, trace_comp_comm', ec]

variable {X : Type}

def perm (σ : Equiv.Perm X) : End k (X → k) :=
  LinearMap.pi fun i => LinearMap.proj (σ.symm i)

lemma perm_at (σ : Equiv.Perm X) (x : X → k) (i) :
    perm σ x (σ i) = x i := congrArg x (σ.symm_apply_apply i)

variable [Fintype X]

def fixed (σ : Equiv.Perm X) : Finset X := Finset.univ.filter fun i => σ i = i

lemma mem_fixed (σ : Equiv.Perm X) (i) : i ∈ fixed σ ↔ σ i = i := by simp [fixed]

lemma trace_perm (σ : Equiv.Perm X) :
    LinearMap.trace k (X → k) (perm σ) = (fixed σ).card := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k X), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, perm, LinearMap.pi_apply, LinearMap.proj_apply, Pi.single_apply]
  simp [σ.symm_apply_eq, eq_comm, fixed]

variable (k X)

def total : (X → k) →ₗ[k] k := ∑ i, LinearMap.proj i

abbrev V : Submodule k (X → k) := LinearMap.ker (total k X)

variable {k X}

lemma total_apply (x : X → k) : total k X x = ∑ i, x i := by
  simp [total, LinearMap.sum_apply]

lemma total_perm (σ : Equiv.Perm X) (x : X → k) : total k X (perm σ x) = total k X x := by
  rw [total_apply, total_apply, ← Equiv.sum_comp σ (perm σ x)]
  simp only [perm_at]

def std (σ : Equiv.Perm X) : End k (V k X) :=
  (perm σ).restrict (fun x hx => (total_perm σ x).trans hx)

lemma at_std (σ : Equiv.Perm X) (x : V k X) (i) :
    (std σ x).val (σ i) = x.val i := perm_at σ _ _

def center : (X → k) →ₗ[k] V k X :=
  ((Fintype.card X : k) • LinearMap.id - LinearMap.pi (fun _ => total k X)).codRestrict _
    (fun x => by
      change total k X ((Fintype.card X : k) • x - (fun _ => total k X x)) = 0
      rw [map_sub, map_smul, sub_eq_zero, total_apply (fun _ => total k X x)]
      simp)

lemma center_perm (σ : Equiv.Perm X) (x : X → k) :
    center (perm σ x) = std σ (center x) := by
  refine Subtype.ext (funext fun i => ?_)
  change _ * perm σ x i - total k X (perm σ x) = _
  rw [total_perm]
  rfl

lemma total_single (i : X) (a : k) : total k X (Pi.single i a) = a := by
  simp [total_apply, Pi.single_apply]

def diff (i j : X) : V k X :=
  ⟨Pi.single i 1 - Pi.single j 1, LinearMap.mem_ker.mpr
    (by rw [map_sub, total_single, total_single, sub_self])⟩

lemma diff_action (σ : Equiv.Perm X) (i j : X) :
    std (k := k) σ (diff i j) = diff (σ i) (σ j) := by
  refine Subtype.ext (funext fun l => ?_)
  obtain ⟨l, rfl⟩ := σ.surjective l
  rw [at_std]
  simp [diff, Pi.single_apply]

lemma swap_action (x : V k X) (i j : X) (ne : i ≠ j) :
    x - std (Equiv.swap i j) x = (x.val i - x.val j) • diff i j := by
  refine Subtype.ext (funext fun l => ?_)
  change x.val l - x.val ((Equiv.swap i j).symm l) =
    _ * ((Pi.single i 1 : X → k) l - (Pi.single j 1 : X → k) l)
  simp only [Pi.single_apply, Equiv.symm_swap]
  by_cases a : l = i
  · subst l
    simp [ne]
  by_cases b : l = j
  · subst l
    simp [ne.symm]
  · simp [Equiv.swap_apply_of_ne_of_ne a b, a, b]

variable [Nonempty X]

lemma trace_std (σ : Equiv.Perm X) :
    LinearMap.trace k (V k X) (std σ) = (fixed σ).card - 1 := by
  have h : Function.Surjective (total k X) :=
    fun a => ⟨_, total_single (Classical.arbitrary X) a⟩
  have e := trace_ker _ h (perm σ) LinearMap.id (std σ) (total_perm σ) (fun _ => rfl)
  rw [trace_perm, LinearMap.trace_id, finrank_self, Nat.cast_one] at e
  rw [e, add_sub_cancel_left]

variable [CharZero k]

lemma zero_of_const (x : V k X) (h : ∀ i j, x.val i = x.val j) : x = 0 := by
  refine Subtype.ext (funext fun i => ?_)
  have hz : total k X x = 0 := x.property
  rw [show x.val = fun _ => x.val i from funext fun j => h j i, total_apply,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma center_same {x : X → k} {i j : X} :
    (center x).val i = (center x).val j ↔ x i = x j := by
  change (Fintype.card X : k) * x i - total k X x = (Fintype.card X : k) * x j - total k X x ↔ _
  rw [sub_left_inj, mul_right_inj' (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma all (S : Submodule k (V k X)) (stable : ∀ σ x, x ∈ S → std σ x ∈ S)
    (x : V k X) (hx : x ∈ S) (ne : x ≠ 0) (y : V k X) : y ∈ S := by
  obtain ⟨i, j, h⟩ : ∃ i j, x.val i ≠ x.val j := by
    by_contra! r
    exact ne (zero_of_const x r)
  have ij : i ≠ j := fun he => h (he ▸ rfl)
  have e : diff i j ∈ S :=
    (S.smul_mem_iff (sub_ne_zero.mpr h)).mp
      ((swap_action x i j ij) ▸ S.sub_mem hx (stable _ _ hx))

  have pieces (a) : diff a j ∈ S := by
    by_cases aj : a = j
    · subst a
      rw [show diff j j = (0 : V k X) by exact Subtype.ext (sub_self _)]
      exact S.zero_mem
    · have r := stable (Equiv.swap i a) _ e
      rwa [diff_action, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ij.symm (Ne.symm aj)] at r
  have eq : ∑ a : X, y.val a • diff a j = y := by
    ext b
    have hz : ∑ a : X, y.val a = 0 := (total_apply _).symm.trans y.property
    simp [diff, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, hz]
  exact eq ▸ S.sum_mem (fun a _ => S.smul_mem _ (pieces a))

variable {J : Type} {h : J}

variable (X) in
structure Projection (r : J → End k D) (h : J) where
  action : J → Equiv.Perm X
  full : Function.Surjective action
  free : fixed (action h) = ∅
  map : D →ₗ[k] V k X
  intertwines (g : J) (x : D) : map (r g x) = std (action g) (map x)

variable {r : J → End k D}

lemma Projection.surj (p : Projection X r h) {x} (hx : p.map x ≠ 0) :
    Function.Surjective p.map := by
  refine all (LinearMap.range p.map) ?_ _ ⟨x, rfl⟩ hx
  rintro σ _ ⟨y, rfl⟩
  obtain ⟨g, rfl⟩ := p.full σ
  exact ⟨_, p.intertwines g y⟩

def Projection.kernel (p : Projection X r h) (g : J) : End k (LinearMap.ker p.map) :=
  (r g).restrict (fun x hx => LinearMap.mem_ker.mpr (by
    rw [p.intertwines, LinearMap.mem_ker.mp hx, map_zero]))

variable (X) in
def Visible (r : J → End k D) (h : J) : Prop :=
  ∀ x : D, x ≠ 0 → ∃ p : Projection X r h, p.map x ≠ 0

omit [Nonempty X] [CharZero k] in
lemma Visible.kernel (v : Visible X r h) (p : Projection X r h) :
    Visible X p.kernel h := by
  intro x hx
  obtain ⟨q, hq⟩ := v x (fun e => hx (Subtype.ext e))
  exact ⟨⟨q.action, q.full, q.free, q.map.comp (LinearMap.ker p.map).subtype,
    fun g y => q.intertwines g y⟩, hq⟩

variable [FiniteDimensional k D]

lemma Projection.trace (p : Projection X r h) {x} (hx : p.map x ≠ 0) :
    LinearMap.trace k D (r h) = -1 + LinearMap.trace k _ (p.kernel h) := by
  rw [trace_ker _ (p.surj hx) _ _ (p.kernel h) (p.intertwines h) (fun _ => rfl),
    trace_std, p.free, Finset.card_empty, Nat.cast_zero, zero_sub]

lemma Visible.trace (v : Visible X r h) :
    ∃ n : ℕ, LinearMap.trace k D (r h) = -n ∧ (n = 0 → Subsingleton D) := by
  induction nd : finrank k D using Nat.strong_induction_on generalizing D with
  | h n ih =>
    rcases subsingleton_or_nontrivial D with hs | hn
    · exact ⟨0, by rw [Subsingleton.elim (r h) 0, map_zero, Nat.cast_zero, neg_zero], fun _ => hs⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : D)
    obtain ⟨p, hp⟩ := v x hx
    have lt : finrank k (LinearMap.ker p.map) < n :=
      nd ▸ Submodule.finrank_lt (by intro e; exact hp (show x ∈ LinearMap.ker p.map by simp [e]))
    obtain ⟨m, hm, _⟩ := ih _ lt (v.kernel p) rfl
    exact ⟨m+1, by rw [p.trace hp, hm]; simp, by omega⟩

variable {Y : Type} [Fintype Y] [Nonempty Y]

def player (q : J → Equiv.Perm Y) (g : J) : End k (V k Y) := std (q g)

lemma Projection.bijective (q : J → Equiv.Perm Y) (v : Visible (k := k) X (player q) h)
    (p : Projection (k := k) X (player q) h) {x} (hx : p.map x ≠ 0) :
    Function.Bijective p.map := by
  obtain ⟨n, e, h0⟩ := (v.kernel p).trace
  have t := p.trace hx
  rw [player, trace_std, e] at t
  have bound : ((fixed (q h)).card : ℕ) + n = 0 := by
    apply Nat.cast_injective (R := k)
    rw [Nat.cast_add, Nat.cast_zero, ← sub_add_cancel ((fixed (q h)).card : k) 1, t]
    abel
  have := h0 (by omega)
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun y hy => ?_), p.surj hx⟩
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨y, hy⟩ : LinearMap.ker p.map) (0 : LinearMap.ker p.map))

open scoped Fin.CommRing in
/-- Cycle with no short return. -/
lemma cycle :
    ∃ σ : Equiv.Perm X, ∀ d : ℕ, 0 < d → d < Fintype.card X →
      ∀ x, (σ ^ d) x ≠ x := by
  let e := Fintype.equivFin X
  let σ := e.symm.permCongr (Equiv.addRight 1)
  refine ⟨σ, fun d hd hlt x h => ?_⟩
  have step (x) : e (σ x) = e x + 1 := e.apply_symm_apply _
  have iter (n : ℕ) : e ((σ ^ n) x) = e x + (n : Fin (Fintype.card X)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, step, ih, Nat.cast_succ, add_assoc]
  have eq := iter d
  rw [h] at eq
  have zero := congrArg Fin.val (add_left_cancel (eq.symm.trans (add_zero _).symm))
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt] at zero
  exact hd.ne' zero

omit [Nonempty X] in
lemma card_off (x : X) : Fintype.card {a // a ≠ x} = Fintype.card X - 1 := by
  simp

omit [Nonempty X] in
lemma near_cycle (x : X) (two : 2 ≤ Fintype.card X) :
    ∃ σ : Equiv.Perm X, ∀ d : ℕ, 0 < d → d < Fintype.card X - 1 →
      fixed (σ ^ d) = {x} := by
  have : Nonempty {a // a ≠ x} := Fintype.card_pos_iff.mp (by rw [card_off]; omega)
  obtain ⟨s, hs⟩ := cycle (X := {a // a ≠ x})
  refine ⟨Equiv.Perm.ofSubtype s, fun d hd hlt => ?_⟩
  ext y
  rw [mem_fixed, ← map_pow, Finset.mem_singleton]
  constructor
  · intro h
    by_contra ne
    apply hs d hd (by rw [card_off]; exact hlt) ⟨y, ne⟩
    exact Subtype.ext ((Equiv.Perm.ofSubtype_apply_coe _ _).symm.trans h)
  · rintro rfl
    exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_not.mpr rfl)

omit [Nonempty Y] in
lemma near_transitive (y : Y) (σ : Equiv.Perm Y) (hy : σ y = y)
    (h : ∀ d : ℕ, 0 < d → d < Fintype.card Y - 1 → (fixed (σ ^ d)).card = 1)
    {u v : Y} (hu : u ≠ y) (hv : v ≠ y) : ∃ n : ℕ, (σ ^ n) u = v := by
  have stays := Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hy
  let f (n : Fin (Fintype.card Y - 1)) : {b // b ≠ y} :=
    ⟨(σ ^ n.val) u, fun e => hu ((σ ^ n.val).injective (e.trans (stays _).symm))⟩
  have diff (i j) (lt : i < j) : f i ≠ f j := by
    intro eq
    have r : (σ ^ (j.val - i.val)) u = u := by
      apply (σ ^ i.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (Fin.le_def.mp lt.le)]
      exact congrArg Subtype.val eq.symm
    change i.val < j.val at lt
    apply hu
    exact Finset.card_le_one.mp (h (j.val-i.val) (by omega) (by omega)).le
      _ ((mem_fixed _ _).mpr r) _ ((mem_fixed _ _).mpr (stays _))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j e => le_antisymm (not_lt.mp (fun lt => diff j i lt e.symm))
      (not_lt.mp (fun lt => diff i j lt e)), by rw [Fintype.card_fin, card_off]⟩
  obtain ⟨n, hn⟩ := bij.surjective ⟨v, hv⟩
  exact ⟨n, congrArg Subtype.val hn⟩

variable [Group J] (p : J →* Equiv.Perm X) (q : J →* Equiv.Perm Y)

def Correspond (x : X) (y : Y) : Prop := ∀ g, p g x = x → q g y = y

structure Match where
  e : X ≃ Y
  equiv (g : J) (x : X) : e (p g x) = q g (e x)
  unique (x : X) (y : Y) : Correspond p q x y → y = e x

variable (full : Function.Surjective p) (three : 3 ≤ Fintype.card X)
  (e : V k Y ≃ₗ[k] V k X)
  (he : ∀ g x, e (std (q g) x) = std (p g) (e x))
include he

lemma count (g : J) : (fixed (p g)).card = (fixed (q g)).card := by
  have h : e.conj (std (q g)) = std (p g) := LinearMap.ext fun x => by
    change e (std _ (e.symm x)) = _
    rw [he, e.apply_symm_apply]
  have t := LinearMap.trace_conj' (std (q g)) e
  rw [h, trace_std, trace_std, sub_left_inj] at t
  exact Nat.cast_injective t

lemma size : Fintype.card X = Fintype.card Y := by
  simpa [fixed] using count p q e he 1

include three

omit [Nonempty Y] in
/-- A nonzero augmentation vector invariant by the stabilizer. -/
lemma invariant (x : X) :
    ∃ y : V k Y, y ≠ 0 ∧ ∀ g, p g x = x → ∀ i, y.val (q g i) = y.val i := by
  let a : X → k := Pi.single x 1
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hy⟩ := e.surjective (center a)
  refine ⟨y, ?_, ?_⟩
  · rintro rfl
    obtain ⟨z, hz⟩ := exists_ne x
    have aa : a z = a x := center_same.mp (by rw [← hy, map_zero]; rfl)
    simp [a, hz] at aa
  · intro g h i
    have r : perm (p g) a = a := by
      funext j
      obtain ⟨j, rfl⟩ := (p g).surjective j
      rw [perm_at]
      simp [a, Pi.single_apply, show p g j = x ↔ j = x from
        by simpa only [h] using ((p g).injective.eq_iff (a := j) (b := x))]
    have s : std (q g) y = y := e.injective (by rw [he, hy, ← center_perm, r])
    exact (congrArg (fun v : V k Y => v.val (q g i)) s.symm).trans (at_std _ _ _)

include full

lemma correspond (x : X) : ∃! y, Correspond p q x y := by
  obtain ⟨σ, hσ⟩ := near_cycle x (by omega)
  obtain ⟨g, rfl⟩ := full σ
  have hx : p g x = x :=
    (mem_fixed _ _).mp (by simpa using (hσ 1 (by omega) (by omega)).symm ▸ Finset.mem_singleton_self x)
  have cnt (d : ℕ) (hd : 0 < d) (hlt : d < Fintype.card Y - 1) :
      (fixed (q g ^ d)).card = 1 := by
    rw [← size p q e he] at hlt
    rw [← map_pow, ← count p q e he, map_pow, hσ d hd hlt, Finset.card_singleton]
  obtain ⟨y, hy⟩ : ∃ y, fixed (q g) = {y} :=
    Finset.card_eq_one.mp (by simpa using cnt 1 (by omega) (by rw [← size p q e he]; omega))
  have stay : q g y = y := (mem_fixed _ _).mp (by rw [hy]; simp)
  refine ⟨y, fun t ht => ?_, fun z hz => ?_⟩
  · by_contra moved
    obtain ⟨w, hw, hi⟩ := invariant p q three e he x
    have constant (i) : w.val i = w.val y := by
      by_cases h : i = y
      · rw [h]
      obtain ⟨n, rfl⟩ := near_transitive y (q g) stay cnt moved h
      clear h
      induction n with
      | zero => simpa using hi t ht y
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hi g hx]
        exact ih
    exact hw (zero_of_const w (fun i j => by rw [constant i, constant j]))
  · have h := (mem_fixed _ _).mpr (hz g hx)
    rwa [hy, Finset.mem_singleton] at h

lemma matching (transitive : ∀ i j : Y, ∃ g, q g i = j) : Nonempty (Match p q) := by
  choose f hf un using correspond p q full three e he
  have equiv (g : J) (x) : f (p g x) = q g (f x) := by
    refine (un _ _ (fun t ht => ?_)).symm
    have hx : p (g⁻¹ * t * g) x = x := by
      rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht]
      exact (p g).symm_apply_apply _
    have h := hf x _ hx
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
    exact (q g).symm_apply_eq.mp h
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨g, rfl⟩ := transitive (f (Classical.arbitrary X)) y
    exact ⟨_, equiv _ _⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨surj, size p q e he⟩
  exact ⟨Equiv.ofBijective _ bij, equiv, un⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Aug
