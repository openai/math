module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136.RankData
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136.Impl

/-!
## Proof of interpolation

We check the rank and the proposed residues modulo 1000003, then take centered lifts.
-/

/-! ### The checks -/

def four : List (Fin 4) := [0, 1, 2, 3]

def keys : List Key := do
  let i ← four
  let j ← four
  let a ← four
  let b ← four
  let m := (i, j, a, b)
  if h : keyOK m then [⟨m, h⟩] else []

def den (n : ℕ) : ℕ :=
  let x := k (sample n)
  (x 1).den.lcm ((x 2).den.lcm (x 3).den)

def prim (n : ℕ) (i : Fin 4) : ℤ :=
  let v := k (sample n) i
  ((den n / v.den : ℕ) : ℤ) * v.num

def p : ℕ := 1000003

/-! Centered lifts. -/

def mon (t : Term) : Mon := (t.i, t.j, t.k, t.l)

def coeff : Quartic → (Key → ℤ)
| [] => fun _ => 0
| t :: l => fun m => (if mon t = m.val then t.c else 0) + coeff l m

def proposal (i : Fin 4) (m : Key) : ZMod p :=
  coeff (deltaForm i) m

def center (i : Fin 4) (m : Key) : ℤ :=
  (proposal i m).valMinAbs

def verifiedEval (i : Fin 4) (x : Fin 4 → ℤ) : ℤ :=
  (keys.map fun m => center i m * mono x m.val).sum

def verifies : Bool :=
  verifiedEval 3 (ori ℤ) == 1 &&
  (List.range 48).all fun n =>
    let x := prim n
    let y := prim (2 * n + 3)
    four.all fun i =>
      y 0 * verifiedEval i x == y i * verifiedEval 0 x

def centered : Bool :=
  four.all fun i => keys.all fun m =>
    center i m == coeff (deltaForm i) m

/-! Elimination, with each row packed into a single natural number.
`hd` reads the first entry mod `p`; one step `kill a x` strikes
it off by a linear combination with pivot `a`. -/

def base : ℕ := 2 ^ 1472
def hd (x : ℕ) : ℕ := x % base % p

def kill (a x : ℕ) : ℕ :=
  hd a * (x / base) + (p - hd x) * (a / base)

def pivot? : List ℕ → Option (ℕ × List ℕ)
| [] => none
| a :: l =>
  if hd a != 0 then some (a, l) else
    (pivot? l).map fun (b, l') => (b, a :: l')

def eliminate : ℕ → List ℕ → Option (List ℕ)
| 0, l => some l
| n + 1, l =>
  (pivot? l).bind fun (a, l') => eliminate n (l'.map (kill a))

def res (x : ℤ) : ℕ := (x % (p : ℤ)).toNat

def block (x : Fin 4 → ℤ) : List Key → ℕ
| [] => 0
| m :: l => res (mono x m.val) + base * block x l

/-- Monomial row scaled by `u`, then the row scaled by `v`, concatenated. -/
def row (x : Fin 4 → ℤ) (u v : ℤ) : ℕ :=
  let z := block x keys
  res u * z + base ^ 34 * (res v * z)

def rows (i : Fin 4) : List ℕ :=
  ((List.range 48).map fun n =>
    let y := prim (2 * n + 3)
    row (prim n) (y 0) (-y i)) ++
  if i = 3 then [row (ori ℤ) 1 0] else []

def chunk (i : Fin 4) : Option (List ℕ) :=
  eliminate 34 (rows i)

def finish : Option (List ℕ) := do
  let a ← chunk 1
  let b ← chunk 2
  let c ← chunk 3
  eliminate 34 (a ++ b ++ c)

def goodSamples : Bool :=
  (List.range 97).all fun n => (sample n).t != 0

def allGood : Bool :=
  centered && (verifies && (goodSamples && finish.isSome))

-- One kernel decision to share work.
theorem success : allGood = true := by decide +kernel

noncomputable section

/-! ### Samples, keys, and the linear system -/

private theorem tests :
    centered = true ∧ verifies = true ∧ goodSamples = true ∧ finish.isSome = true := by
  simpa only [allGood, Bool.and_eq_true] using success

theorem sample_t (n : ℕ) (hn : n < 97) : (sample n).t ≠ 0 := by
  exact bne_iff_ne.mp (List.all_eq_true.mp tests.2.2.1 n (List.mem_range.mpr hn))

theorem den_pos (n : ℕ) : 0 < den n :=
  Nat.lcm_pos (Rat.den_pos _) (Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _))

theorem prim_eq (n : ℕ) (i : Fin 4) :
    (prim n i : ℚ) = den n * k (sample n) i := by
  have hd : (k (sample n) i).den ∣ den n := by
    fin_cases i
    · exact one_dvd _
    · exact Nat.dvd_lcm_left _ _
    · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
    · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
  simp only [prim, Int.cast_mul, Int.cast_natCast]
  rw [← Rat.den_mul_eq_num, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd]

theorem prim_zero (n : ℕ) : prim n 0 = den n := by
  have h : (prim n 0 : ℚ) = den n := by rw [prim_eq]; exact mul_one _
  exact_mod_cast h

theorem prim_prim (n : ℕ) : Prim (prim n) := by
  intro q hq
  by_contra! h
  obtain ⟨d, hd⟩ := Int.natCast_dvd_natCast.mp ((prim_zero n) ▸ h 0)
  have dpos : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ den_pos n)
  have hdvd (i : Fin 4) : (k (sample n) i).den ∣ d := by
    obtain ⟨a, ha⟩ := h i
    have e := prim_eq n i
    rw [ha, hd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc] at e
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hx : k (sample n) i = Rat.divInt a d := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by positivity), mul_comm]
      exact mul_left_cancel₀ hq0 e.symm
    rw [hx]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have hle : den n ≤ d :=
    Nat.le_of_dvd dpos (Nat.lcm_dvd (hdvd 1) (Nat.lcm_dvd (hdvd 2) (hdvd 3)))
  have hlt : d < q * d := lt_mul_of_one_lt_left dpos hq.one_lt
  exact (hd ▸ hle).not_gt hlt

private theorem mem_four : ∀ i : Fin 4, i ∈ four := by decide

theorem mem_keys (m : Key) : m ∈ keys := by
  rcases m with ⟨⟨i, j, a, b⟩, h⟩
  refine List.mem_flatMap.mpr ⟨i, mem_four i, ?_⟩
  refine List.mem_flatMap.mpr ⟨j, mem_four j, ?_⟩
  refine List.mem_flatMap.mpr ⟨a, mem_four a, ?_⟩
  refine List.mem_flatMap.mpr ⟨b, mem_four b, ?_⟩
  simpa

theorem nodup_keys : keys.Nodup := by decide +kernel
theorem length_keys : keys.length = 34 := by decide +kernel

private theorem keys_finset : keys.toFinset = Finset.univ := by ext; simp [mem_keys]

theorem card_key : Fintype.card Key = 34 := by
  rw [← Finset.card_univ, ← keys_finset, List.toFinset_card_of_nodup nodup_keys, length_keys]

variable {R T : Type} [CommRing R] [CommRing T]

private theorem keys_sum (f : Key → R) : (keys.map f).sum = ∑ m, f m := by
  rw [← List.sum_toFinset f nodup_keys, keys_finset]

/-- Evaluation at an integer vector. -/
def atZ (q : Key → R) (x : Fin 4 → ℤ) : R :=
  ∑ m : Key, q m * ((mono x m.val : ℤ) : R)

/-- Solution of the system of 136 unknowns, with normalization constant `c`. -/
structure Solution (c : R) (q : Fin 4 → Key → R) : Prop where
  norm : atZ (q 3) (ori ℤ) = c
  cross : ∀ n < 48, ∀ i,
    prim (2 * n + 3) 0 * atZ (q i) (prim n) =
    prim (2 * n + 3) i * atZ (q 0) (prim n)

private theorem atZ_map (f : R →+* T) (q : Key → R) (x : Fin 4 → ℤ) :
    atZ (fun m => f (q m)) x = f (atZ q x) := by
  simp [atZ]

theorem Solution.map {c : R} {q : Fin 4 → Key → R} (h : Solution c q)
    (f : R →+* T) : Solution (f c) (fun i m => f (q i m)) where
  norm := by rw [atZ_map, h.norm]
  cross n hn i := by
    simpa only [atZ_map, map_mul, map_intCast] using congrArg f (h.cross n hn i)

private theorem atZ_sub (q r : Key → R) (x : Fin 4 → ℤ) :
    atZ (q - r) x = atZ q x - atZ r x := by
  simp [atZ, sub_mul, Finset.sum_sub_distrib]

theorem Solution.sub {c d : R} {q r : Fin 4 → Key → R} (h : Solution c q) (h' : Solution d r) :
    Solution (c - d) (q - r) where
  norm := by rw [Pi.sub_apply, atZ_sub, h.norm, h'.norm]
  cross n hn i := by
    simp only [Pi.sub_apply, atZ_sub, mul_sub]
    rw [h.cross n hn, h'.cross n hn]

/-! ### Packed elimination

Each packed row, with entries ≤ B, shadows an integer row
with the same entries mod `p`. We reason about its dot product
with a list of unknowns (over the coefficient ring `R`).
-/

inductive Shadow (B : ℕ) : List R → ℕ → R → Prop where
| nil : Shadow B [] 0 0
| cons {l : List R} {a : R} {n : ℕ} (x : R) (z : ℤ) (d : ℕ)
    (eqn : (d : ZMod p) = z) (le : d ≤ B) (tail : Shadow B l n a) :
    Shadow B (x :: l) (d + base * n) (x * (z : R) + a)

namespace Shadow

variable {B C : ℕ} {l l' : List R} {a b : R} {n m : ℕ}

theorem append (h : Shadow B l n a) (h' : Shadow B l' m b) :
    Shadow B (l ++ l') (n + base ^ l.length * m) (a + b) := by
  induction h with
  | nil => simpa using h'
  | cons x z d e hd _ ih =>
    rw [List.length_cons, pow_succ', mul_assoc, add_assoc d, ← mul_add, add_assoc]
    exact cons x z d e hd ih

theorem scale (h : Shadow B l n a) (u : ℤ) (k : ℕ)
    (e : (k : ZMod p) = u) (hk : k ≤ C) :
    Shadow (C * B) l (k * n) ((u : R) * a) := by
  induction h with
  | nil => rw [mul_zero, mul_zero]; exact nil
  | cons x z d ed hd _ ih =>
    rw [mul_add, mul_left_comm k, mul_add, mul_left_comm (u : R), ← Int.cast_mul]
    exact cons x _ _ (by simp [ed, e]) (Nat.mul_le_mul hk hd) ih

theorem add (h : Shadow B l n a) (h' : Shadow C l m b) :
    Shadow (B + C) l (n + m) (a + b) := by
  induction h generalizing m b with
  | nil => cases h'; rw [add_zero, add_zero]; exact nil
  | cons x z d ed hd _ ih =>
    cases h' with
    | cons _ z' d' ed' hd' tl =>
      rw [add_add_add_comm d, ← mul_add, add_add_add_comm (x * _), ← mul_add, ← Int.cast_add]
      exact cons x _ _ (by simp [ed, ed']) (Nat.add_le_add hd hd') (ih tl)

theorem zero (h : Shadow B l n a) (hz : ∀ x ∈ l, x = 0) : a = 0 := by
  induction h with
  | nil => rfl
  | cons x z d e hd _ ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp hz
    rw [hx, zero_mul, ih ht, zero_add]

theorem pop {x : R} (h : Shadow B (x :: l) n a) (hb : B < base) :
    ∃ z : ℤ, (hd n : ZMod p) = z ∧ Shadow B l (n / base) (a - x * z) := by
  cases h with
  | cons _ z d e le tl =>
    have lt : d < base := lt_of_le_of_lt le hb
    have pos : 0 < base := Nat.zero_lt_of_lt lt
    refine ⟨z, ?_, ?_⟩
    · rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt, ← e]
      exact ZMod.natCast_mod _ _
    · rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lt, zero_add, add_sub_cancel_left]
      exact tl

end Shadow

def Pivots (S : Type) [CommRing S] : Prop :=
  ∀ z : ℤ, (z : ZMod p) ≠ 0 → IsUnit (z : S)

def bound (k : ℕ) : ℕ := (p + p) ^ k * (p * p)

private theorem bound_lt {k : ℕ} (hk : k ≤ 68) : bound k < base :=
  lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))
    (by decide +kernel)

private theorem bound_succ (k : ℕ) : bound (k + 1) = p * bound k + p * bound k := by
  rw [bound, bound, pow_succ', mul_assoc, add_mul]

private theorem hd_lt (a : ℕ) : hd a < p := Nat.mod_lt _ (by decide)

theorem shadow_kill {k a b : ℕ} (hk : k ≤ 68) {x : R} {l : List R}
    (ha : Shadow (bound k) (x :: l) a 0) (hb : Shadow (bound k) (x :: l) b 0) :
    Shadow (bound (k + 1)) l (kill a b) 0 := by
  obtain ⟨z, ez, h₁⟩ := ha.pop (bound_lt hk)
  obtain ⟨y, ey, h₂⟩ := hb.pop (bound_lt hk)
  have e : ((p - hd b : ℕ) : ZMod p) = ((-y : ℤ) : ZMod p) := by
    rw [Nat.cast_sub (hd_lt b).le, ZMod.natCast_self, zero_sub, ey, Int.cast_neg]
  have h := (h₂.scale _ _ ez (hd_lt a).le).add
    (h₁.scale _ _ e (Nat.sub_le ..))
  rw [bound_succ, kill]
  rw [Int.cast_neg, zero_sub, zero_sub, mul_neg, neg_mul_neg,
    mul_left_comm (z : R), mul_left_comm (y : R), mul_comm (z : R), neg_add_cancel] at h
  exact h

theorem pivot_zero (hp : Pivots R) {k a : ℕ} (hk : k ≤ 68) {x : R} {l : List R}
    (ha : Shadow (bound k) (x :: l) a 0) (hd0 : hd a ≠ 0) (hl : ∀ y ∈ l, y = 0) :
    x = 0 := by
  obtain ⟨z, e, h⟩ := ha.pop (bound_lt hk)
  have hz : (z : ZMod p) ≠ 0 := by
    intro hz
    exact hd0 ((ZMod.val_natCast_of_lt (hd_lt a)).symm.trans (by rw [e, hz, ZMod.val_zero]))
  exact (hp z hz).mul_left_eq_zero.mp ((sub_eq_zero.mp (h.zero hl)).symm)

theorem pivot_spec {t : List ℕ} {a : ℕ} {s : List ℕ} (h : pivot? t = some (a, s)) :
    hd a ≠ 0 ∧ a ∈ t ∧ s ⊆ t := by
  induction t generalizing s with
  | nil => cases h
  | cons b t ih =>
    rw [pivot?] at h
    split at h
    · cases h; exact ⟨bne_iff_ne.mp ‹_›, .head _, fun _ => .tail _⟩
    · obtain ⟨⟨_, _⟩, hh, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨hn, ha, hs⟩ := ih hh
      exact ⟨hn, .tail b ha, List.cons_subset_cons b hs⟩

def Satisfies (k : ℕ) (l : List R) (t : List ℕ) :=
  ∀ a ∈ t, Shadow (bound k) l a 0

/-- Eliminate the variables in `l`, keeping `r`. -/
theorem eliminate_spec (hp : Pivots R) (l r : List R)
    {k n : ℕ} {t s : List ℕ} (hlen : l.length = n) (hk : k + n ≤ 68)
    (e : eliminate n t = some s) (h : Satisfies k (l ++ r) t) :
    Satisfies (k + n) r s ∧ ((∀ x ∈ r, x = 0) → ∀ x ∈ l, x = 0) := by
  induction l generalizing k n t with
  | nil =>
    subst n; cases e
    exact ⟨h, fun _ _ h' => by cases h'⟩
  | cons x l ih =>
    subst n
    rw [List.length_cons] at hk e ⊢
    rw [eliminate] at e
    obtain ⟨⟨a, u⟩, eu, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨hn, ha, hu⟩ := pivot_spec eu
    have hkb : k ≤ 68 := by omega
    rw [show k + (l.length + 1) = k + 1 + l.length by omega] at hk ⊢
    have hs : Satisfies (k + 1) (l ++ r) (u.map (kill a)) := by
      intro _ hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
      exact shadow_kill hkb (h a ha) (h b (hu hb))
    obtain ⟨hs, hz⟩ := ih rfl hk e hs
    refine ⟨hs, fun hr => ?_⟩
    refine List.forall_mem_cons.mpr ⟨pivot_zero hp hkb (h a ha) hn ?_, hz hr⟩
    intro y hy
    exact (List.mem_append.mp hy).elim (hz hr y) (hr y)

/-! ### The blocks and the full rank conclusion -/

private theorem cast_res_int (x : ℤ) : (res x : ℤ) = x % (p : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))

private theorem res_le (x : ℤ) : res x ≤ p := by
  rw [← Int.ofNat_le, cast_res_int]
  exact (Int.emod_lt_of_pos x (by decide)).le

private theorem cast_res (x : ℤ) : (res x : ZMod p) = x := by
  rw [← Int.cast_natCast, cast_res_int, ZMod.intCast_mod]

theorem block_shadow (x : Fin 4 → ℤ) (q : Key → R) :
    Shadow p (keys.map q) (block x keys) (atZ q x) := by
  rw [atZ, ← keys_sum]
  generalize keys = l
  induction l with
  | nil => exact .nil
  | cons m l ih =>
    simp only [List.map_cons, block, List.sum_cons]
    exact .cons _ _ _ (cast_res _) (res_le _) ih

theorem row_shadow (x : Fin 4 → ℤ) (u v : ℤ) (q r : Key → R) :
    Shadow (bound 0) (keys.map q ++ keys.map r) (row x u v)
      (u * atZ q x + v * atZ r x) := by
  have h := ((block_shadow x q).scale _ _ (cast_res u) (res_le _)).append
    ((block_shadow x r).scale _ _ (cast_res v) (res_le _))
  rw [List.length_map, length_keys] at h
  exact h

theorem satisfies_rows {q : Fin 4 → Key → R} (h : Solution 0 q) (i : Fin 4) :
    Satisfies 0 (keys.map (q i) ++ keys.map (q 0)) (rows i) := by
  intro _ hm
  unfold rows at hm
  rcases List.mem_append.mp hm with hmem | hmem
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hmem
    have g := row_shadow (prim n) (prim (2 * n + 3) 0) (-prim (2 * n + 3) i) (q i) (q 0)
    rw [h.cross n (List.mem_range.mp hn), Int.cast_neg, neg_mul, add_neg_cancel] at g
    exact g
  · split at hmem
    · subst i
      rw [List.mem_singleton.mp hmem]
      simpa only [h.norm, Int.cast_zero, mul_zero, zero_mul, add_zero] using
        row_shadow (ori ℤ) 1 0 (q 3) (q 0)
    · cases hmem

private theorem Satisfies.append {k : ℕ} {l : List R} {a b : List ℕ}
    (h : Satisfies k l a) (h' : Satisfies k l b) : Satisfies k l (a ++ b) :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (h' x)

theorem homogeneous (hp : Pivots R)
    {q : Fin 4 → Key → R} (h : Solution 0 q) : q = 0 := by
  -- First eliminate separately against each of the three panels
  -- (each with the same 34 remaining unknowns).
  let l (i : Fin 4) := keys.map (q i)
  have len i : (l i).length = 34 := by simp [l, length_keys]
  let zero i := ∀ x ∈ l i, x = 0
  have panel (i : Fin 4) (t : List ℕ) (e : chunk i = some t) :
      Satisfies 34 (l 0) t ∧ (zero 0 → zero i) := by
    rw [chunk] at e
    exact eliminate_spec (k := 0) (n := 34) (t := rows i) (s := t) hp
      (l i) (l 0) (len i) (by decide) e (satisfies_rows h i)
  obtain ⟨_, hf⟩ := Option.isSome_iff_exists.mp tests.2.2.2
  rw [finish] at hf
  obtain ⟨a, ha, hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨b, hb, hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨c, hc, hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨sa, za⟩ := panel 1 a ha
  obtain ⟨sb, zb⟩ := panel 2 b hb
  obtain ⟨sc, zc⟩ := panel 3 c hc
  -- Pool the remaining equations to eliminate the shared unknowns.
  have sim : Satisfies 34 (l 0 ++ []) (a ++ b ++ c) := by
    rw [List.append_nil]; exact (sa.append sb).append sc
  have z0 : zero 0 :=
    (eliminate_spec (k := 34) hp (l 0) [] (len 0) (by decide) hf sim).2 (by simp)
  have z (i : Fin 4) : zero i := by
    fin_cases i
    · exact z0
    · exact za z0
    · exact zb z0
    · exact zc z0
  funext i m
  exact z i _ (List.mem_map_of_mem (mem_keys m))

theorem Solution.unique (hp : Pivots R) {c : R} {q r : Fin 4 → Key → R}
    (h : Solution c q) (h' : Solution c r) : q = r :=
  sub_eq_zero.mp (homogeneous hp (by simpa only [sub_self] using h.sub h'))

theorem prime_p : Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, fun m h k => ?_⟩
  have b : Nat.sqrt p < 1001 := Nat.sqrt_lt.mpr (by decide)
  have test : ∀ n < 1001, 2 ≤ n → ¬ n ∣ p := by decide +kernel
  exact test m (k.trans_lt b) h

theorem pivots_mod : Pivots (ZMod p) := by
  have : Fact p.Prime := ⟨prime_p⟩
  exact fun _ h => isUnit_iff_ne_zero.mpr h

theorem pivots_rat : Pivots ℚ := by
  intro z h
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (fun hz => h (by rw [hz, Int.cast_zero])))

theorem full_mod {q : Fin 4 → Key → ZMod p} (h : Solution 0 q) : q = 0 :=
  homogeneous pivots_mod h

/-! ### Verification of centered lifts -/

private theorem verifiedEval_eq (i : Fin 4) (x : Fin 4 → ℤ) :
    verifiedEval i x = atZ (center i) x := by
  simp only [verifiedEval, keys_sum, atZ, Int.cast_id]

theorem solution_center : Solution 1 center := by
  have h := tests.2.1
  simp only [verifies, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, verifiedEval_eq] at h
  refine ⟨h.1, fun n hn i => ?_⟩
  simpa only [Int.cast_id] using h.2 n hn i (mem_four i)

theorem solution_proposal : Solution 1 proposal := by
  have e : (fun i m => Int.castRingHom (ZMod p) (center i m)) = proposal := by
    funext i m
    exact ZMod.coe_valMinAbs (proposal i m)
  simpa only [e, map_one] using solution_center.map (Int.castRingHom (ZMod p))

theorem proposal_unique {r : Fin 4 → Key → ZMod p} (h : Solution 1 r) : r = proposal :=
  h.unique pivots_mod solution_proposal

/-! ### Identifying the displayed forms -/

theorem center_eq (i : Fin 4) (m : Key) : center i m = coeff (deltaForm i) m :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp tests.1 i (mem_four i)) m (mem_keys m))

private theorem eligible (i : Fin 4) : ∀ t ∈ deltaForm i, keyOK (mon t) := by
  fin_cases i <;> decide

private theorem coeff_spec (l : Quartic) (h : ∀ t ∈ l, keyOK (mon t))
    (x : Fin 4 → R) :
    ∑ m : Key, (coeff l m : R) * mono x m.val = value l x := by
  induction l with
  | nil => simp [coeff]
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.forall_mem_cons.mp h
    simp only [coeff, Int.cast_add, add_mul, Finset.sum_add_distrib, ih hl, value_cons]
    congr 1
    rw [Finset.sum_eq_single (⟨mon t, ht⟩ : Key)]
    · simp [mono, mon, mul_assoc]
    · intro m _ hne
      rw [_root_.ite_eq_right (fun e => hne (Subtype.ext e.symm)), Int.cast_zero, zero_mul]
    · simp

theorem eval_center [Algebra ℚ R] (x : Fin 4 → R) (i : Fin 4) :
    eval (fun m => (center i m : ℚ)) x = δ x i := by
  simp only [eval, map_intCast, center_eq]
  exact coeff_spec _ (eligible i) x

/-! ### Passing from the equations on raw vectors -/

private theorem atZ_prop (q : Key → ℚ) (x : Fin 4 → ℤ) (c : ℚ) (y : Fin 4 → ℚ)
    (h : ∀ i, (x i : ℚ) = c * y i) :
    atZ q x = c ^ 4 * eval q y := by
  rw [atZ, eval, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [mono, Int.cast_mul, h, Algebra.algebraMap_self, RingHom.id_apply]
  ring

private theorem atZ_ori (q : Key → ℚ) : atZ q (ori ℤ) = eval q (ori ℚ) := by
  have h (i : Fin 4) : (ori ℤ i : ℚ) = 1 * ori ℚ i := by
    rw [one_mul]
    exact congrFun (ori_map (Int.castRingHom ℚ)).symm i
  simpa only [one_pow, one_mul] using atZ_prop q _ _ _ h

private theorem atZ_prim (q : Key → ℚ) (n : ℕ) :
    atZ q (prim n) = (den n : ℚ) ^ 4 * eval q (k (sample n)) :=
  atZ_prop q _ _ _ (prim_eq n)

theorem recover (q : Fin 4 → Key → ℚ) (hn : eval (q 3) (ori ℚ) = 1)
    (hp : ∀ n < 48, ∀ i, eval (q i) (k (sample n)) =
      eval (q 0) (k (sample n)) * k (sample (2 * n + 3)) i)
    {R : Type} [CommRing R] [Algebra ℚ R] (x : Fin 4 → R) (i : Fin 4) :
    eval (q i) x = δ x i := by
  have h : Solution 1 q := by
    refine ⟨(atZ_ori _).trans hn, fun n hn i => ?_⟩
    rw [prim_zero, Int.cast_natCast, prim_eq, atZ_prim, atZ_prim, hp n hn,
      ← mul_assoc ((den n : ℚ) ^ 4), mul_comm (_ * eval _ _) (k _ i), ← mul_assoc]
  have h' : Solution (1 : ℚ) (fun j m => (center j m : ℚ)) := by
    simpa only [map_one, Int.coe_castRingHom] using solution_center.map (Int.castRingHom ℚ)
  rw [h.unique pivots_rat h']
  exact eval_center x i

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136.Impl
