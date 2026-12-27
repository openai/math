module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Billow.Chime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# Residual relation tests

At a fixed good place we can lift eigenvalues together. For any finite
collection of multiplicative relations, its truth pattern (including
failures) persists through reduction at all large primes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open Polynomial Function

open Filter

private lemma detects_zero {z : ℂ} (hz : IsAlgebraic ℤ z) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (S : Subring ℂ) (f : S →+* AlgebraicClosure (ZMod p))
      (x : S), (x : ℂ) = z → f x = 0 → z = 0 := by
  by_cases hz0 : z = 0
  · exact .of_forall fun _ _ _ _ _ _ => hz0
  obtain ⟨P, hP, e⟩ := hz.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hz0)
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop (P.coeff 0).natAbs)] with p hp S f x hx h
  exfalso
  have hxP : aeval x P = 0 := by
    apply (show Function.Injective S.subtype.toIntAlgHom from Subtype.val_injective)
    rw [← aeval_algHom_apply, map_zero]
    change aeval (x : ℂ) P = _
    rw [hx, e]
  replace hxP := congrArg f.toIntAlgHom hxP
  rw [← aeval_algHom_apply, map_zero, show f.toIntAlgHom x = 0 from h] at hxP
  have hd : (p.val : ℤ) ∣ P.coeff 0 := by
    apply (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p.val _).mp
    simpa [aeval_def] using hxP
  replace hd := Int.natAbs_dvd_natAbs.mpr hd
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hP) hd)


local notation "k(" p ")" => AlgebraicClosure (ZMod (p : ℕ))

namespace Billow

namespace Chime

variable {A : AV ℚ} {v : Nat.Primes} (c : Chime A v)


lemma song_integral (x) : IsIntegral ℤ (play c.t x) := by
  induction x using Multiset.induction with
  | empty => rw [play_zero]; exact isIntegral_one
  | cons i x ih =>
    rw [← Multiset.singleton_add, play_add, play_singleton]
    exact (c.key_int i).mul ih

lemma lift_relation (x y) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : c.Echo p,
      play e.note x = play e.note y → (x, y) ∈ c.key := by
  filter_upwards [detects_zero ((c.song_integral x).sub (c.song_integral y)).isAlgebraic]
    with p hp e h
  exact sub_eq_zero.mp (hp e.S e.f (play e.w x - play e.w y)
    (by rw [←e.lift_play, ←e.lift_play];rfl)
    (by rw [map_sub, ←play_map, ←play_map];exact sub_eq_zero.mpr h))

lemma sharp (d : ℕ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : c.Echo p,
      Sharp c.key d e.note := by
  let f := finite_bars (2 * A.dim) d
  filter_upwards [f.eventually_all.mpr (fun x _ =>
    f.eventually_all.mpr (fun y _ => c.lift_relation x y))]
    with p hp e
  exact ⟨e.on_key, fun x y hx hy => hp x hx y hy e⟩

/-- The scale test on the Frobenius packet. -/
def Test (l : Scale (2 * A.dim)) : Prop :=
  ∃ q : Equiv.Perm (Fin (2 * A.dim)), l ⊆ scale (c.t ∘ Option.map q)

private lemma move {n : ℕ} {R : Type} [CommMonoid R] (t : Key n → R)
    (q : Equiv.Perm (Fin n)) (x : Bar n) :
    play (t ∘ Option.map q) x = play t (x.map (Option.map q)) := by
  rw [play, play, Multiset.map_map]

lemma specialize {l} (h : c.Test l) {p : Nat.Primes} (hp : p ≠ v) :
    Sounds l (A.shortPoly p (ratPlace v).arithFrob) v.val := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨e⟩ := c.echo_exists hp
  refine ⟨_, (form_relabel e.note q).trans e.shape, e.depth, ?_⟩
  rintro ⟨x, y⟩ hm
  have e0 : play (c.t ∘ Option.map q) x = play (c.t ∘ Option.map q) y := hq hm
  change play _ x = play _ y
  rw [move, move] at e0 ⊢
  exact e.on_key (a := (_, _)) e0

lemma generic (l) :
    ∀ᶠ p : Nat.Primes in cofinite, Sounds l (A.shortPoly p (ratPlace v).arithFrob) v.val →
      c.Test l := by
  have single (q : Equiv.Perm (Fin (2 * A.dim))) :
      ∀ᶠ p : Nat.Primes in cofinite, ∀ e : c.Echo p,
        l ⊆ scale (e.note ∘ Option.map q) → l ⊆ scale (c.t ∘ Option.map q) := by
    by_cases h : l ⊆ scale (c.t ∘ Option.map q)
    · exact .of_forall fun _ _ _ => h
    obtain ⟨⟨x, y⟩, hx, hne⟩ := Set.not_subset.mp h
    filter_upwards [c.lift_relation (x.map (Option.map q)) (y.map (Option.map q))]
      with p hp e he
    refine False.elim (hne ?_)
    have h' : play (e.note ∘ Option.map q) x = play (e.note ∘ Option.map q) y := he hx
    change play _ x = play _ y
    rw [move, move] at h' ⊢
    exact hp e h'
  filter_upwards [eventually_all.mpr single, eventually_cofinite_ne v]
  rintro p hp ne ⟨t, h1, h2, h3⟩
  obtain ⟨e⟩ := c.echo_exists ne
  obtain ⟨q, rfl⟩ := form_eq e.note t (h1.trans e.shape.symm) (h2.trans e.depth.symm)
  exact ⟨q, hp q e h3⟩

private lemma track {p : Nat.Primes} (e : c.Echo p) (a : ℕ) (X : Multiset k(p))
    (hx : ∀ x ∈ X, (A.shortPoly p (ratPlace v).arithFrob).IsRoot x) :
    ∃ b : Bar (2 * A.dim), b.card = X.card + a ∧ weight b = X.card + 2*a ∧
      play e.note b = X.prod * (v.val:k(p))^a := by
  induction X using Multiset.induction with
  | empty =>
      refine ⟨Multiset.replicate a none, by simp, ?_, ?_⟩
      · simp [weight, meter, mul_comm]
      · simp [play, e.depth]
  | cons x X ih =>
      obtain ⟨b, hb, w, r⟩ := ih (fun y hy => hx _ (by simp [hy]))
      rw [←e.shape] at hx
      obtain ⟨i, rfl⟩ := (form_root_iff ..).mp (hx x (by simp))
      refine ⟨some i ::ₘ b, by simp [hb, add_right_comm], ?_, ?_⟩
      · simp [weight, meter] at w ⊢
        omega
      · rw [← Multiset.singleton_add, play_add, play_singleton, r, Multiset.prod_cons, mul_assoc]

end Chime
end Billow
open Billow

variable (A : AV ℚ) (v : Nat.Primes) (hv : A.GoodAt (ratPlace v))

include hv in
/-- Bounded residual multiplicative relations must respect weights. -/
theorem short_pure_aux (d : ℕ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (X Y : Multiset k(p)) (a b : ℕ),
      (∀ x ∈ X, (A.shortPoly p (ratPlace v).arithFrob).IsRoot x) →
      (∀ y ∈ Y, (A.shortPoly p (ratPlace v).arithFrob).IsRoot y) →
      X.card ≤ d → Y.card ≤ d → a ≤ d → b ≤ d →
      X.prod * (v.val : k(p)) ^ a = Y.prod * (v.val : k(p)) ^ b →
      X.card + 2 * a = Y.card + 2 * b := by
  obtain ⟨c⟩ := chime_exists A v hv
  filter_upwards [eventually_cofinite_ne v, c.sharp (2 * d)]
    with p ne hp X Y a b hx hy hX hY ha hb h
  obtain ⟨e⟩ := c.echo_exists ne
  obtain ⟨x, hx0, w, r⟩ := c.track e a X hx
  obtain ⟨y, hy0, w', r'⟩ := c.track e b Y hy
  rw [← w, ← w']
  exact c.balanced _ _ ((hp e).2 x y (by omega) (by omega) (by rw [r, r', h]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings
