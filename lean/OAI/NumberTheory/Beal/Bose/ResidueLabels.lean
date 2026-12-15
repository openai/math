module
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.Bose.SeedBasic

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel
open Filter Polynomial

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

section split

open Finset
variable {D : Type} [Fintype D] {x : D → B} {P : Polynomial B}

private structure Good (P : Polynomial B) (x : D → B) : Prop where
  monic : P.Monic
  deg : P.natDegree = Fintype.card D
  inj : Function.Injective x
  root : ∀ i, P.eval (x i) = 0
  mem : ∀ i, x i ∈ L.O
  der : ∀ i, L.av ((derivative P).eval (x i)) = 1

namespace Good
variable {L} (h : Good L P x)
include h

private theorem split : P = ∏ i, (X - C (x i)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) h.monic
    (prod_dvd_of_coprime (Pairwise.set_pairwise (pairwise_coprime_X_sub_C h.inj) _)
      (fun i _ => dvd_iff_isRoot.mpr (h.root i))) ?_
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), h.deg]
  simp

private theorem sep : Pairwise fun i j => L.av (x i - x j) = 1 := by
  intro i j hij
  classical
  have e := h.der i
  rw [h.split, ← mul_prod_erase univ _ (mem_univ i), derivative_mul] at e
  have e' : ∏ k ∈ univ.erase i, L.av (x i - x k) = 1 := by
    simpa [eval_prod] using e
  have le (k : D) : L.av (x i - x k) ≤ 1 :=
    L.av_le_one (L.O.sub_mem (h.mem i) (h.mem k))
  refine le_antisymm (le j) ?_
  rw [← e', ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  exact mul_le_of_le_one_right (L.av.nonneg _) (prod_le_one₀ (fun _ _ => L.av.nonneg _)
    (fun _ _ => le _))

private theorem close {z : B} (hz : L.av (P.eval z) < 1) :
    ∃ i, L.av (z - x i) = L.av (P.eval z) := by
  classical
  have eq : L.av (P.eval z) = ∏ i, L.av (z - x i) := by rw [h.split]; simp [eval_prod]
  rw [eq] at hz ⊢
  obtain ⟨i, hi⟩ : ∃ i, L.av (z - x i) < 1 := by
    by_contra! hn
    exact hz.not_ge (one_le_prod₀ (fun i _ => hn i))
  use i
  rw [prod_eq_single i]
  · intro j _ hji
    rw [← sub_add_sub_cancel z (x i) (x j),
      L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _) (by rwa [h.sep hji.symm]), h.sep hji.symm]
  · simp

end Good
end split

section Teich

open Seed
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)

omit [CharZero B] in
private theorem teich_integral' (i : Fin (q p n)) :
    IsIntegral ℤ (emb (teich A i)) :=
  (teich_integral A i).map emb.toIntAlgHom

omit [CharZero B] in
private theorem teich_pow' (i : Fin (q p n)) :
    emb (teich A i) ^ q p n = emb (teich A i) := by
  rw [← map_pow, teich_pow]

private theorem teich_good :
    Good L (X ^ q p n - X) (fun i : Fin (q p n) => emb (teich A i)) where
  monic := (monic_X_pow _).sub_of_left (by simpa using one_lt_q p n)
  deg := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using one_lt_q p n)]
    simp
  inj := emb.injective.comp (teich_injective A)
  root i := by simp [teich_pow']
  mem i := L.mem_O_of_isIntegral (teich_integral' emb n i)
  der i := by
    have hq : L.av (q p n : B) < 1 := by
      rw [q, Nat.cast_pow, map_pow]
      exact pow_lt_one₀ (L.av.nonneg _) L.av_p_lt (Nat.succ_ne_zero _)
    have h := L.av_le_one (L.O.pow_mem
      (L.mem_O_of_isIntegral (teich_integral' emb n i)) (q p n - 1))
    rw [map_sub, derivative_X_pow, derivative_X, eval_sub, eval_one, eval_mul, eval_pow, eval_X,
      eval_C, sub_eq_add_neg, L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _)]
    · simp
    · rw [map_mul, L.av.map_neg, map_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (L.av.nonneg _) h) hq

public theorem teich_mem (i : Fin (q p n)) : emb (teich A i) ∈ L.O :=
  (L.teich_good emb n).mem i

public theorem teich_sep :
    Pairwise fun i j : Fin (q p n) => L.av (emb (teich A i) - emb (teich A j)) = 1 :=
  (L.teich_good emb n).sep

private theorem teich_add_aux (i j : Fin (q p n)) :
    let z := emb (teich A i) + emb (teich A j)
    L.av (eval z (X ^ q p n - X)) ≤ L.av p.val := by
  let x : L.O := ⟨_, L.teich_mem emb n i⟩
  let y : L.O := ⟨_, L.teich_mem emb n j⟩
  have hx : x ^ q p n = x := Subtype.ext (teich_pow' emb n i)
  have hy : y ^ q p n = y := Subtype.ext (teich_pow' emb n j)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq p.property x y (n+1)
  have h : (x + y) ^ q p n - (x + y) = p.val * (x * y * r) := by
    unfold q at *
    rw [hr, hx, hy]; ring
  dsimp only
  rw [eval_sub, eval_pow, eval_X]
  change L.av ((((x + y) ^ q p n - (x + y)) : L.O) : B) ≤ _
  rw [h, Subring.coe_mul, Subring.coe_natCast, map_mul]
  exact mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one (x*y*r).property)

public theorem teich_add (i j : Fin (q p n)) :
    ∃ k : Fin (q p n), ∃ y ∈ L.O,
      emb (teich A i) + emb (teich A j) = emb (teich A k) + p.val * y := by
  let c (i : Fin (q p n)) := emb (teich A i)
  obtain ⟨k, hk⟩ := (L.teich_good emb n).close
    (lt_of_le_of_lt (L.teich_add_aux emb n i j) L.av_p_lt)
  have hv : L.av (c i + c j - c k) ≤ L.av p.val :=
    hk.trans_le (L.teich_add_aux emb n i j)
  have ha (i : Fin (q p n)) : IsAlgebraic ℚ (c i) :=
    (teich_integral' emb n i).tower_top.isAlgebraic
  refine ⟨k, (c i + c j - c k) / p.val, L.mem_O_of_alg ?_ ?_, ?_⟩
  · rw [map_div₀]
    exact (div_le_one L.av_p_pos).mpr hv
  · rw [div_eq_mul_inv]
    exact (((ha i).add (ha j)).sub (ha k)).mul
      (isIntegral_natCast (R := ℚ) _).isAlgebraic.inv
  · rw [mul_div_cancel₀ _ (L.av.pos_iff.mp L.av_p_pos)]
    exact (add_sub_cancel (c k) _).symm

end Teich

/-- Residue-separated roots for the power-root branching argument. -/
public theorem branches {m : ℕ} (hm : 0 < m) (h : L.av m = 1) :
    ∃ x : Fin m → B, (∀ i, x i ∈ L.O) ∧ (∀ i, x i ^ m = 1) ∧
      Pairwise (fun i j => L.av (x i - x j) = 1) := by
  obtain ⟨emb⟩ := L.hasQbar
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) m
  let x (i : Fin m) := emb (ζ ^ i.val)
  have hx (i : Fin m) : x i ^ m = 1 := by
    rw [← map_pow, pow_right_comm, hζ.pow_eq_one, one_pow, map_one]
  have hx' (i : Fin m) : L.av (x i) = 1 := by
    apply (pow_left_inj₀ (L.av.nonneg _) zero_le_one hm.ne').mp
    rw [← map_pow, hx, map_one, one_pow]
  have g : Good L (X ^ m - C 1) x := {
    monic := monic_X_pow_sub_C _ hm.ne'
    deg := by rw [natDegree_X_pow_sub_C, Fintype.card_fin]
    inj := fun i j e => Fin.ext (hζ.pow_inj i.isLt j.isLt (emb.injective e))
    root := fun i => by simp [hx]
    mem := fun i => L.mem_O_of_isIntegral <| IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one)
    der := fun i => by simp [derivative_X_pow, h, hx']
  }
  exact ⟨x, g.mem, hx, g.sep⟩

public section

variable {m : ℕ}

/-- A test domain for capacity from a finite group. It decomposes as a list
of labels plus a small-noise coordinate. -/
structure Extn (R : Type) [AddCommGroup R] (m : ℕ) where
  X : Type
  [group : AddCommGroup X]
  [finite : Finite X]
  f : X →+ R
  Y : Type
  [finiteY : Finite Y]
  [nonemptyY : Nonempty Y]
  equiv : Fin m × Y ≃ X
  noise : Y → R

attribute [instance] Extn.group Extn.finite Extn.finiteY Extn.nonemptyY

instance (R : Type) [AddCommGroup R] [NeZero m] : Nonempty (Extn R m) :=
  ⟨{ X := Fin m
     f := 0
     Y := Unit
     equiv := Equiv.prodPUnit _
     noise := fun _ => 0 }⟩

private theorem extn_aux {i : ι B} {c : Fin m → L.R i}
    {Z : AddSubgroup (L.R i)} (hz : ∃ j, c j = 0)
    (hadd : ∀ x y, ∃ z, c x + c y - c z ∈ Z)
    (hinj : Pairwise (fun x y => c x - c y ∉ Z))
    (g : Z → L.R i) (hg : ∀ z, p.val * g z = z) :
    ∃ e : Extn (L.R i) m, (∀ j, c j ∈ Set.range e.f) ∧
      ∀ j y, e.f (e.equiv (j, y)) = c j + p.val * e.noise y := by
  let r : Fin m × Z → L.R i := fun p => c p.1 + p.2
  have hr : Function.Injective r := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change c x + a = c y + b at h
    have : x = y := by
      by_contra ne
      apply hinj ne
      rw [show c x - c y = b.val - a.val by rw [← add_sub_cancel_right (c x) a.val, h]; abel]
      exact Z.sub_mem b.property a.property
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  let H : AddSubmonoid (L.R i) := {
    carrier := Set.range r
    zero_mem' := by obtain ⟨j,h⟩ := hz; exact ⟨(j,0), by simp [r,h]⟩
    add_mem' := by
      rintro _ _ ⟨⟨x,a⟩,rfl⟩ ⟨⟨y,b⟩,rfl⟩
      obtain ⟨z,h⟩ := hadd x y
      exact ⟨(z,(⟨_,h⟩ : Z) + a + b), by simp [r]; abel⟩
  }
  let G : AddSubgroup (L.R i) := {
    H with
    neg_mem' := by
      intro a ha
      obtain ⟨b,hb⟩ := Finite.surjective_of_injective
        (add_right_injective (⟨a,ha⟩ : H)) 0
      have e : a + (b : L.R i) = 0 := congrArg Subtype.val hb
      rw [neg_eq_of_add_eq_zero_right e]
      exact b.property
  }
  refine ⟨{ X := G, f := G.subtype, Y := Z, equiv := Equiv.ofInjective r hr, noise := g }, ?_,
    fun j y => (congrArg (c j + ·) (hg y)).symm⟩
  intro j
  exact ⟨⟨c j, ⟨(j,0), by simp [r]⟩⟩, rfl⟩

/-- Distinct residues in the stage subring remain distinct modulo p times the lab. -/
theorem not_red_sub_mem_p {i : ι B} {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i)
    (h : L.av (x - y) = 1) :
    L.red i x - L.red i y ∉ (AddMonoidHom.mulLeft (p.val : L.R i)).range := by
  rintro ⟨z,hz⟩
  have hmul := L.red_mul (natCast_mem (L.S i) p.val) (L.lift_mem z)
  rw [red_natCast, red_lift] at hmul
  have eq := (L.red_eq_iff ((L.S i).sub_mem hx hy)
    ((L.S i).mul_mem (natCast_mem (L.S i) p.val) (L.lift_mem z))).mp
      (by rw [L.red_sub hx hy, hmul]; exact hz.symm)
  have lt : L.av (-(p.val * L.lift i z)) < L.av (x-y) := by
    rw [L.av.map_neg, map_mul, h]
    exact (mul_le_of_le_one_right (L.av.nonneg _) (L.lift_av z)).trans_lt L.av_p_lt
  rw [sub_eq_add_neg _ (p.val * L.lift i z), L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) lt, h] at eq
  exact (L.threshold_lt i).not_ge eq

theorem sep_lift_red {i : ι B} {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i)
    (h : L.av (x - y) = 1) :
    L.av (L.lift i (L.red i x) - L.lift i (L.red i y)) = 1 := by
  let a := L.lift i (L.red i x)
  let b := L.lift i (L.red i y)
  change L.av (a-b) = 1
  have lt : L.av ((a-x) - (b-y)) < L.av (x-y) := by
    rw [h, sub_eq_add_neg (a-x)]
    exact (L.ultra _ _).trans_lt (by
      rw [L.av.map_neg]
      exact lt_of_le_of_lt (max_le (L.lift_red_sub hx) (L.lift_red_sub hy)) (L.threshold_lt i))
  rw [show a-b = x-y + ((a-x) - (b-y)) by ring, L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) lt, h]

private theorem choose_eventually {α : Type*} {u : Filter α} {X : α → Type*}
    [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop} (h : ∀ᶠ i in u, ∃ x, P i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in u, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

open Seed

/-- Extend Teichmüller labels by a small noise coordinate. -/
theorem teich_extn {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (emb : A →+* B) (n : ℕ) :
    ∃ e : ∀ i, Extn (L.R i) (q p n), ∀ᶠ i in U B,
      (∀ j : Fin (q p n), L.red i (emb (teich A j)) ∈ Set.range (e i).f) ∧
      ∀ j y, (e i).f ((e i).equiv (j, y)) =
        L.red i (emb (teich A j)) + p.val * (e i).noise y := by
  let c (j : Fin (q p n)) := emb (teich A j)
  apply choose_eventually (P := fun i (e : Extn (L.R i) (q p n)) =>
    (∀ j, L.red i (c j) ∈ Set.range e.f) ∧
    ∀ j y, e.f (e.equiv (j, y)) = L.red i (c j) + p.val * e.noise y)
  choose k z hzo hz using L.teich_add emb n
  have ez : ∀ᶠ i in U B, ∀ j l, z j l ∈ L.S i :=
    eventually_all.mpr fun j => eventually_all.mpr fun l => L.eventually_mem_S (hzo j l)
  have ec : ∀ᶠ i in U B, ∀ j, c j ∈ L.S i :=
    eventually_all.mpr fun j => L.eventually_mem_S (L.teich_mem emb n j)
  filter_upwards [ec, ez] with i hc he
  let Z := (AddMonoidHom.mulLeft (p.val : L.R i)).range
  choose g hg using fun z : Z => z.property
  refine L.extn_aux (c := L.red i ∘ c) ⟨0, by simp [c]⟩ ?_ ?_ g hg
  · intro j l
    refine ⟨k j l, L.red i (z j l), ?_⟩
    change _ = L.red i (c j) + L.red i (c l) - L.red i (c (k j l))
    rw [← L.red_add (hc _) (hc _), show c j + c l = _ from hz j l,
      L.red_add (hc _) ((L.S i).mul_mem (natCast_mem _ _) (he j l)), add_sub_cancel_left,
      L.red_mul (natCast_mem _ _) (he j l), red_natCast]
    rfl
  · exact fun j l h => L.not_red_sub_mem_p (hc j) (hc l) (L.teich_sep emb n h)

end
end OAI.NumberTheory.Beal.LocalModel
