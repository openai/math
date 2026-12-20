module

public import OAI.NumberTheory.BSD.C11.D.Random.Core
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Site and grid calculus

Sites are infinite countable, deep multipliers are eventually divisible
by any given positive integer, and fixed finite sets pulled back through
multiplication eventually lie in the grid.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology

namespace deep

theorem basis : deep.HasBasis (fun _ : ℕ+ => True) (fun d => {n | d ∣ n}) := by
  apply hasBasis_iInf_principal
  exact fun a b => ⟨a * b,
    fun _ h => dvd_trans (dvd_mul_right a b) h,
    fun _ h => dvd_trans (dvd_mul_left b a) h⟩

instance : deep.NeBot :=
  basis.neBot_iff.mpr fun {d} _ => ⟨d, dvd_refl d⟩

instance : deep.IsCountablyGenerated :=
  basis.isCountablyGenerated

theorem eventually_iff {p : ℕ+ → Prop} :
    (∀ᶠ n in deep, p n) ↔ ∃ d, ∀ n, d ∣ n → p n := by
  simp only [basis.eventually_iff, true_and, Set.mem_ofPred]

theorem dvd (d : ℕ+) : ∀ᶠ n in deep, d ∣ n :=
  eventually_iff.mpr ⟨d, fun _ h => h⟩

theorem ge (d : ℕ+) : ∀ᶠ n in deep, d ≤ n :=
  (dvd d).mono fun _ => PNat.le_of_dvd

theorem le_atTop : deep ≤ atTop :=
  tendsto_id'.mp (tendsto_atTop.mpr ge)

theorem tendsto_nat : Tendsto (fun n : ℕ+ => (n : ℕ)) deep atTop :=
  tendsto_atTop.mpr fun b => (ge b.succPNat).mono fun _ h => (Nat.le_succ b).trans h

theorem tendsto_real : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) deep atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_nat

theorem eventually_mul {p : ℕ+ → Prop} (h : ℕ+) :
    (∀ᶠ n in deep, p (h * n)) ↔ ∀ᶠ n in deep, p n := by
  rw [eventually_iff, eventually_iff]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨h * d, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [mul_assoc]
    exact hd (d * k) (dvd_mul_right ..)
  · rintro ⟨d, hd⟩
    exact ⟨d, fun k hk => hd _ (hk.trans (dvd_mul_left k h))⟩

/-- Fixed multiplication preserves the filter exactly. -/
theorem map_mul (h : ℕ+) : map (h * ·) deep = deep := by
  ext s
  exact eventually_mul (p := (· ∈ s)) h

theorem tendsto_mul (h : ℕ+) : Tendsto (h * ·) deep deep :=
  (map_mul h).le

theorem tendsto_mul_iff {α : Type*} {l : Filter α} {f : ℕ+ → α} (h : ℕ+) :
    Tendsto (fun n => f (h * n)) deep l ↔ Tendsto f deep l := by
  rw [show (fun n => f (h * n)) = f ∘ (h * ·) from rfl,
    ← tendsto_map'_iff, map_mul]

end deep

variable {T : Type} [AddCommGroup T]

theorem mem_mu {t : T} {m : ℕ+} :
    t ∈ mu T m ↔ (m : ℕ) • t = 0 := .rfl

theorem mu_le {d m : ℕ+} (h : d ∣ m) :
    mu T d ≤ mu T m := by
  obtain ⟨k, rfl⟩ := h
  intro t ht
  rw [mem_mu, mul_comm, PNat.mul_coe, mul_smul, mem_mu.mp ht, smul_zero]

theorem mem_grid {t : T} {m : ℕ+} :
    t ∈ grid T m ↔ (m : ℕ)^4 • t = 0 := by
  rw [grid, mem_mu, PNat.pow_coe]

theorem mu_le_grid (m : ℕ+) : mu T m ≤ grid T m :=
  mu_le (dvd_pow_self _ (by decide))

theorem grid_le {d m : ℕ+} (h : d ∣ m) :
    grid T d ≤ grid T m :=
  mu_le (pow_dvd_pow_of_dvd h _)

variable [Sites T]

variable (T) in
theorem card_mu (m : ℕ+) : Fintype.card (mu T m) = (m : ℕ)^2 := by
  rw [← Nat.card_eq_fintype_card, Sites.card]

variable (T) in
theorem card_grid (m : ℕ+) : Fintype.card (grid T m) = (m : ℕ)^8 := by
  change Fintype.card (mu T (m ^ 4)) = _
  rw [card_mu, PNat.pow_coe, ← pow_mul]

theorem eventually_mem_mu (t : T) : ∀ᶠ m in deep, t ∈ mu T m := by
  obtain ⟨n, hn⟩ := Sites.tors t
  exact (deep.dvd n).mono fun _ h => mu_le h (mem_mu.mpr hn)

theorem eventually_mem_grid (t : T) : ∀ᶠ m in deep, t ∈ grid T m :=
  (eventually_mem_mu t).mono fun m h => mu_le_grid m h

namespace Sites
variable (T)

theorem infinite : Infinite T := by
  rw [← not_finite_iff_infinite]
  intro h
  let n := (Nat.card T).succPNat
  have hd : Nat.card (mu T n) ≤ Nat.card T :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Sites.card] at hd
  exact (Nat.not_succ_le_self _) ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hd)

theorem countable : Countable T := by
  apply Function.Surjective.countable (f := fun p : (Σ n, mu T n) => (p.2 : T))
  intro t
  obtain ⟨n, hn⟩ := Sites.tors t
  exact ⟨⟨n, t, hn⟩, rfl⟩

end Sites

/-- A fiber of multiplication, as a Finset. -/
def siteFiber (m : ℕ+) (t : T) : Finset T :=
  Finset.univ.map
    (show mu T m ↪ T from
      ⟨fun x => (x : T) + (Sites.div m t).choose,
        fun _ _ h => Subtype.ext (add_right_cancel h)⟩)

@[simp] theorem mem_siteFiber {m : ℕ+} {t x : T} :
    x ∈ siteFiber m t ↔ (m : ℕ) • x = t := by
  rw [siteFiber, Finset.mem_map]
  constructor
  · rintro ⟨y, _, rfl⟩
    change (m : ℕ) • ((y : T) + _) = _
    rw [smul_add, mem_mu.mp y.prop, zero_add]
    exact (Sites.div m t).choose_spec
  · intro h
    refine ⟨⟨x - (Sites.div m t).choose, ?_⟩,
      Finset.mem_univ _, sub_add_cancel ..⟩
    rw [mem_mu, smul_sub, h, (Sites.div m t).choose_spec, sub_self]

@[simp] theorem card_siteFiber (m : ℕ+) (t : T) :
    (siteFiber m t).card = (m : ℕ)^2 := by
  rw [siteFiber, Finset.card_map, Finset.card_univ, card_mu]

open Classical in
/-- Pullback of a mask under multiplication. -/
def pullSites (m : ℕ+) (J : Finset T) : Finset T :=
  J.biUnion (siteFiber m)

@[simp] theorem mem_pullSites {m : ℕ+} {J : Finset T} {t : T} :
    t ∈ pullSites m J ↔ (m : ℕ) • t ∈ J := by
  classical
  simp [pullSites]

@[simp] theorem card_pullSites (m : ℕ+) (J : Finset T) :
    (pullSites m J).card = J.card * (m : ℕ)^2 := by
  classical
  rw [pullSites, Finset.card_biUnion]
  · simp
  · intro a _ b _ h
    refine Finset.disjoint_left.mpr fun t ha hb => ?_
    exact h ((mem_siteFiber.mp ha).symm.trans (mem_siteFiber.mp hb))

theorem eventually_pullSites_grid (J : Finset T) :
    ∀ᶠ m in deep, ∀ t ∈ pullSites m J, t ∈ grid T m := by
  have H : ∀ᶠ m in deep, ∀ t ∈ J, t ∈ mu T m :=
    (eventually_all_finset J).mpr fun t _ => eventually_mem_mu t
  filter_upwards [H] with m hm t ht
  rw [mem_grid, pow_succ, pow_succ, mul_smul, mul_smul,
    mem_mu.mp (hm _ (mem_pullSites.mp ht)), smul_zero]

theorem eventually_pullSites_grid_mul (J : Finset T) (h : ℕ+) :
    ∀ᶠ m in deep, ∀ t ∈ pullSites m J, t ∈ grid T (h * m) :=
  (eventually_pullSites_grid J).mono fun m hm t ht =>
    grid_le (dvd_mul_left m h) (hm t ht)

namespace Sites

theorem exists_shift_avoiding (I J : Finset T) :
    ∃ b, ∀ t ∈ I, t + b ∉ J := by
  classical
  let := infinite T
  obtain ⟨b, hb⟩ :=
    ((I ×ˢ J).image (fun p => p.2 - p.1)).exists_notMem
  refine ⟨b, fun t ht h => hb ?_⟩
  exact Finset.mem_image.mpr ⟨(t, t+b), Finset.mem_product.mpr ⟨ht, h⟩, add_sub_cancel_left ..⟩

/-- For degree at least two, realize any twist by a set of distinct
torsion sites disjoint from a prescribed finite mask. -/
theorem exists_finset_sum {d : ℕ} (hd : 2 ≤ d) (t : T) (J : Finset T) :
    ∃ I : Finset T, I.card = d ∧ ∑ x ∈ I, x = t ∧ Disjoint I J := by
  classical
  let := infinite T
  induction d, hd using Nat.le_induction generalizing t J with
  | base =>
    obtain ⟨b, hb⟩ :=
      (J ∪ J.image (t - ·) ∪ siteFiber 2 t).exists_notMem
    rw [Finset.mem_union, Finset.mem_union, not_or, not_or, mem_siteFiber] at hb
    have htb : t - b ∉ J := fun h =>
      hb.1.2 (Finset.mem_image.mpr ⟨_, h, sub_sub_cancel t b⟩)
    have hne : t - b ≠ b := fun e =>
      hb.2 ((two_nsmul b).trans (sub_eq_iff_eq_add.mp e).symm)
    exact ⟨{t-b, b}, by simp [hne, htb, hb.1.1]⟩
  | succ d hd ih =>
    obtain ⟨b, hb⟩ := J.exists_notMem
    obtain ⟨I, hc, hs, hi⟩ := ih (t - b) (insert b J)
    rw [Finset.disjoint_insert_right] at hi
    exact ⟨insert b I, by simp [hi, hc, hs, hb]⟩

end Sites
end OAI.NumberTheory.BSD.C11.D
