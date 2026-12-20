module

public import OAI.NumberTheory.RankCircuits.W.Digit

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Courier

open RankCircuits Spectrum W Set
open scoped RealInnerProductSpace Pointwise

variable {p : Nat.Primes} {S : Scene}
  {M : Model S (Cp p)} {F : Frame S}

/-- Sloped digit depths based on unbounded positive halfspaces. -/
@[expose]
def Slope (M : Model S (Cp p)) (F : Frame S) (d : F.M) (k : ℕ) (x : W p M.A) : Prop :=
  ∀ b : ℝ, 0 < b → Deep k b (M.wact.e F (half (-d) (-b)) x)

namespace Slope
variable {k : ℕ} {d : F.M} {b : ℝ} {U : Set F.M} {x y : W p M.A}

private lemma cell (d : F.M) (hb : 0 < b) : IsCell (half (-d) (-b)) :=
  isCell_half _ (neg_ne_zero.mpr hb.ne')

private lemma disj (d : F.M) (b : ℝ) : Disjoint (half (-d) (-b)) (half d b) := by
  simp only [Set.disjoint_left, mem_half, inner_neg_left, neg_lt_neg_iff]
  exact fun _ h => h.not_gt

private lemma split (d : F.M) (hb : 0 < b) (x : W p M.A) :
    M.wact.e F (half d b) x + M.wact.e F (half (-d) (-b)) x = x := by
  by_cases hd : d = 0
  · subst d
    rw [show half (0:F.M) b = univ by ext; simp [hb],
      show half (-(0:F.M)) (-b) = ∅ by ext; simp [hb.le],
      M.wact.univ, M.wact.empty, add_zero]
  have c : IsCut univ d b := ⟨.univ, hd, fun _ => hb.ne'⟩
  simpa only [univ_inter, M.wact.univ] using M.wact.cut F c x

lemma shorten (hx : Slope M F d k x) {n} (hn : n ≤ k) :
    Slope M F d n x :=
  fun _ hb => (hx _ hb).shorten hn

lemma project (hx : Slope M F d k x) (hu : IsCell U) :
    Slope M F d k (M.wact.e F U x) := by
  intro b hb
  rw [M.wact.inter F (cell d hb) hu, inter_comm,
    ← M.wact.inter F hu (cell d hb)]
  exact Model.deep_e _ _ (hx b hb)

lemma deep (hx : Slope M F d k x) (hu : IsCell U) (ht : ∀ q ∈ U, b ≤ ⟪d, q⟫) :
    Deep k b (M.wact.e F U x) := by
  apply deep_of_lt
  intro c hc
  rcases le_or_gt c 0 with h|h
  · exact deep_nonpos h
  have sub : U ⊆ half (-d) (-c) := fun q hq => by
    rw [mem_half, inner_neg_left, neg_lt_neg_iff]
    exact hc.trans_le (ht _ hq)
  rw [← M.wact.e_subset F hu (cell d h) sub]
  exact Model.deep_e _ _ (hx c h)

lemma empty : Slope M F d 0 x := fun _ _ => deep_empty

lemma zero : Slope M F d k 0 := fun _ _ => by simp

lemma of_scalar (r : Ainf p) : Slope M F d k (scalar M.A r) := by
  intro b hb
  have hz : 0 ∉ half (-d) (-b) := by simp [hb.le]
  rw [← M.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
    map_smul, M.wact.one_zero F (cell d hb) hz, smul_zero]
  exact deep_zero

lemma add (hx : Slope M F d k x) (hy : Slope M F d k y) :
    Slope M F d k (x+y) := by
  intro b hb
  rw [map_add]
  exact (hx _ hb).add (hy _ hb)

lemma mul (hx : Slope M F d k x) (hy : Slope M F d k y) :
    Slope M F d k (x*y) := by
  intro b hb
  apply deep_of_lt
  intro c hc
  let H := half (-d) (-b)
  -- Recursive subdivision with step b-c, stopping as soon
  -- as the first factor has attained the target depth c.
  suffices step : ∀ (n : ℕ) (a : ℝ), 0 ≤ a → c - a ≤ n * (b - c) →
      ∀ z : W p M.A, Slope M F d k z → Deep k a z →
        Deep k c (M.wact.e F H (z*y)) by
    obtain ⟨n, hn⟩ := exists_nat_gt (c / (b-c))
    rw [div_lt_iff₀ (sub_pos.mpr hc)] at hn
    exact step n 0 le_rfl (by rw [sub_zero]; exact hn.le) x hx (deep_nonpos le_rfl)
  intro n
  induction n with
  | zero =>
    intro a ha han z hz dz
    have h : c ≤ a := by simpa using han
    exact Model.deep_e _ _ ((dz.mono h).mul_right _)
  | succ n ih =>
    intro a ha han z hz dz
    rcases le_or_gt c a with h|h
    · exact Model.deep_e _ _ ((dz.mono h).mul_right _)
    have ht : 0 < a + (b - c) := add_pos_of_nonneg_of_pos ha (sub_pos.mpr hc)
    have hu : 0 < c - a := sub_pos.mpr h
    rw [← split d ht z, add_mul, map_add]
    refine Deep.add ?_ (ih _ ht.le ?_ _ (hz.project (cell d ht)) (hz _ ht))
    · rw [← split d hu y, mul_add, map_add]
      apply Deep.add
      · have sub : half d (a + (b - c)) + half d (c - a) ⊆ half d b := by
          rintro _ ⟨u, u1, v, v1, rfl⟩
          rw [mem_half, inner_add_right]
          exact (add_lt_add u1 v1).trans_eq (by ring)
        have t := isCell_half d ht.ne'
        have u := isCell_half d hu.ne'
        have s := isCell_half d hb.ne'
        rw [M.wact.disjoint_range F (cell d hb) s (disj d b)
          (M.wact.mul F t u s sub (M.wact.idempotent F t z) (M.wact.idempotent F u y))]
        exact deep_zero
      · exact Model.deep_e _ _ (((Model.deep_e _ _ dz).mul (hy _ hu)).mono (by linarith))
    · push_cast at han
      linarith

lemma phi (hx : Slope M F d k x) (j : ℤ) :
    Slope M F d k (W.phi j x) := by
  intro b hb
  let t := (p.val:ℝ)^j
  have ht : 0 < t := qpow_pos p j
  rw [← mul_div_cancel₀ b ht.ne', ← mul_neg, ← half_smul _ _ ht,
    ← M.phi_e F (cell d (div_pos hb ht))]
  exact (deep_phi j).mpr (hx _ (div_pos hb ht))

lemma filtered (M : Model S (Cp p)) (F : Frame S) (d : F.M) (k : ℕ) :
    Filtered (fun _ => Slope M F d k) :=
  ⟨fun _ => zero, fun n => by simpa using of_scalar (M:=M) (F:=F) (d:=d) (k:=k) n,
    add, mul, fun j hx => hx.phi j⟩

private lemma error_deep (hx : Slope M F d k x) (hb : 0 < b) :
    Deep k b (D (M.wact.e F (half (-d) (-b)) x) -
      M.wact.e F (half (-d) (-b)) (D x)) := by
  have c := cell d hb
  have l := isCell_half d hb.ne'
  have s := (filtered ..).error_add (h := 0) (hx.project l) (hx.project c)
  rw [split d hb] at s
  have t := s b hb
  have dl := M.D_support F l (M.wact.idempotent F l x)
  have dc := M.D_support F c (M.wact.idempotent F c x)
  rwa [map_sub, map_add, dc, M.wact.disjoint_range F c l (disj d b) dl, zero_add] at t

lemma D (hx : Slope M F d (k+1) x) : Slope M F d k (W.D x) := by
  intro b hb
  have s := (hx.shorten k.le_succ).error_deep hb
  simpa using (deep_succ.mp (hx b hb)).2.sub s

lemma succ :
    Slope M F d (k+1) x ↔ Slope M F d 1 x ∧ Slope M F d k (W.D x) := by
  refine ⟨fun hx => ⟨hx.shorten (by omega), hx.D⟩, ?_⟩
  rintro ⟨hx, hy⟩
  induction k with
  | zero => exact hx
  | succ k ih =>
    intro b hb
    refine deep_succ.mpr ⟨(deep_succ.mp (hx b hb)).1, ?_⟩
    have s := (ih (hy.shorten k.le_succ)).error_deep hb
    simpa using s.add (hy b hb)

lemma iff_one :
    Slope M F d k x ↔ ∀ i < k, Slope M F d 1 (W.D^[i] x) := by
  induction k generalizing x with
  | zero => simp [empty]
  | succ k ih =>
    rw [succ, ih]
    constructor
    · rintro ⟨hx, hy⟩ (_|i) hi
      · exact hx
      · exact hy i (by omega)
    · exact fun h => ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩

end Slope

variable {α : Type} {w : World S p α} {d : F.M} {k : ℕ}

private lemma slope_const (r : Ainf p) :
    Slope w.M F d k (w.x.wval (fun _ => r)) := by
  change Slope _ _ _ _ (w.x.wval (algebraMap _ _ r))
  rw [AlgHom.commutes, w.M.algebraMap_apply]
  exact Slope.of_scalar r

private def slopeRing (w : World S p α) (F : Frame S) (d : F.M) (k : ℕ) :
    Subring (α → Ainf p) where
  carrier := {f | Slope w.M F d k (w.x.wval f)}
  zero_mem' := slope_const 0
  one_mem' := slope_const 1
  add_mem' := by
    simp only [Set.mem_ofPred_eq, map_add]
    exact Slope.add
  neg_mem' := by
    simp only [Set.mem_ofPred_eq, map_neg]
    exact (Slope.filtered ..).neg (h := 0)
  mul_mem' := by
    simp only [Set.mem_ofPred_eq, map_mul]
    exact Slope.mul

variable [Finite α]

lemma finite_digit (x : α → ℤ)
    (hx : Slope w.M F d k (w.x.wval (fun a => x a)))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (n : ℕ) :
    Slope w.M F d n (w.x.wval f) := by
  rw [Slope.iff_one]
  intro m _
  rw [← w.x.wval_iter]
  apply interpolate (slopeRing w F d 1) (fun _ => slope_const _)
  intro i j h
  obtain ⟨l, hl, u⟩ := digit_separate
    (show ¬x i ≡ x j [ZMOD (p.val:ℤ)^k] from fun e => h (congrArg _ (hf i j e)))
  refine ⟨fun a => D^[l] (x a:Ainf p), ?_, u⟩
  change Slope ..
  rw [w.x.wval_iter]
  exact Slope.iff_one.mp hx l hl

/-- Integer residue bits meet the displaced thresholds in every cell. -/
lemma digit_readout (x : α → ℤ)
    (hx : Slope w.M F d k (w.x.wval (fun a => x a)))
    (z : α → Bool) (hz : ∀ i j, x i ≡ x j [ZMOD (p.val : ℤ)^k] → z i = z j)
    {U : Set F.M} (hu : IsCell U) {b : ℝ} (hb : ∀ q ∈ U, b ≤ ⟪d, q⟫) :
    w.N ((Word.leaf (fun j => if z j then 1 else 0)).cut F U hu) ≤ Real.exp (-b) := by
  let f : α → Ainf p := fun j => if z j then 1 else 0
  have s := finite_digit x hx f (fun i j h => by simp [f, hz i j h])
  have g := norm_le_of_deep (fun n => (s n).deep hu hb)
  rw [w.M.ghost_e F hu, zpow_zero, one_smul, w.x.ghost_wval] at g
  simpa [World.N, Model.Symbol.eval, f, apply_ite] using g

end OAI.NumberTheory.BSD.C02.Courier
