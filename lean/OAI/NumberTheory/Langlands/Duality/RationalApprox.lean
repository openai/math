module

public import OAI.NumberTheory.Langlands.Duality.Minor

/-! Slope counting for systems of linear equations modulo pⁿ. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open Function Filter Topology

/-- Cardinality sequence, positive, with eventual successive ratio p^d. -/
structure Growth (p : ℕ) (s : ℕ → ℕ) (d : ℕ) : Prop where
  pos (n) : 0 < s n
  step : ∀ᶠ n in atTop, s (n+1) = p^d * s n

/-- Additive space of solutions, preserving and reflecting inclusion into the
coefficients one level up, and preserved by projection. -/
structure Approx (p : ℕ) [Fact p.Prime] (I B : Type) where
  s (n : ℕ) : AddSubgroup (B → Red p I n)
  down {m n : ℕ} (h : m ≤ n) : ∀ x ∈ s n, post (lower h) x ∈ s m
  up {n : ℕ} (x) : post raise x ∈ s (n+1) ↔ x ∈ s n

namespace Approx

variable {p : ℕ} [Fact p.Prime] {I B : Type} (a : Approx p I B)

def limit : AddSubgroup (B → Vec p I) :=
  ⨅ n, (a.s n).comap (post (reduce p I n))

theorem mem_limit (x) :
    x ∈ a.limit ↔ ∀ n, post (reduce p I n) x ∈ a.s n := by
  simp [limit]


def image : AddSubgroup (B → Red p I 1) :=
  a.limit.map (post (reduce p I 1))

theorem image_le : a.image ≤ a.s 1 := by
  rintro _ ⟨x,hx,rfl⟩
  exact (a.mem_limit x).mp hx _

private theorem lower_post {m n : ℕ} (h : m ≤ n) (x : B → Vec p I) :
    post (lower h) (post (reduce p I n) x) = post (reduce p I m) x :=
  funext fun _ => lower_reduce h _

theorem post_reduce_surjective {n : ℕ} :
    Surjective (post (B := B) (reduce p I n)) := by
  intro x
  choose y hy using fun b => reduce_surjective (x b)
  exact ⟨y,funext hy⟩

/-- Possible reductions modulo p after solving to finite depth eventually stabilize. -/
theorem stable (fin : ∀ n, Finite (a.s n)) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ a.s (n+1),
      post (lower (Nat.succ_pos n)) x ∈ a.image := by
  let t (n : ℕ) : Set (B → Vec p I) :=
    (post (reduce p I n)) ⁻¹' (a.s n) ∩
    (post (reduce p I 1)) ⁻¹' (↑(a.s 1) \ ↑a.image)
  have td : Antitone t := by
    intro m n h x hx
    refine ⟨?_, hx.2⟩
    rw [Set.mem_preimage, ← lower_post h x]
    exact a.down h _ hx.1
  have cont (n) : Continuous (post (B := B) (reduce p I n)) :=
    continuous_pi fun _ => continuous_reduce.comp (continuous_apply _)
  have f (n) : (a.s n : Set (B → Red p I n)).Finite := fin _
  have closed n : IsClosed (t n) :=
    ((f n).isClosed.preimage (cont _)).inter ((f 1).sdiff.isClosed.preimage (cont _))
  obtain ⟨m, hm⟩ : ∃ m, ¬(t m).Nonempty := by
    by_contra! h
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      t (fun i => td (Nat.le_succ i)) h (closed 0).isCompact closed
    rw [Set.mem_iInter] at hx
    exact (hx 0).2.2 ⟨x,(a.mem_limit x).mpr (fun i => (hx i).1),rfl⟩
  filter_upwards [eventually_ge_atTop m] with n hn x hx
  obtain ⟨x,rfl⟩ := post_reduce_surjective x
  by_contra hh
  refine hm ⟨x,td (Nat.le_succ_of_le hn) ⟨hx,?_⟩⟩
  rw [Set.mem_preimage, ← lower_post (Nat.succ_pos n) x]
  exact ⟨a.down _ _ hx, hh⟩

private theorem post_exact {n : ℕ} :
    Exact (post raise) (post (B := B) (lower (p := p) (I := I) (Nat.succ_pos n))) := by
  intro x
  constructor
  · intro hx
    choose y hy using fun b => (raise_exact (x b)).mp (congrFun hx b)
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    exact funext fun _ => raise_exact.apply_apply_eq_zero _

theorem step (fin : ∀ n, Finite (a.s n)) :
    ∀ᶠ n : ℕ in atTop, Nat.card (a.s (n+1)) = Nat.card a.image * Nat.card (a.s n) := by
  filter_upwards [a.stable fin] with n hn
  let f : a.s n → a.s (n+1) := fun x => ⟨_, (a.up _).mpr x.prop⟩
  let g : a.s (n+1) →+ a.image :=
    AddMonoidHom.mk' (fun x => ⟨_,hn _ x.prop⟩) fun _ _ => Subtype.ext (map_add ..)
  refine card_exact f g ?_ ?_ ?_
  · intro x y h
    exact Subtype.ext (funext fun _ => raise_injective (congrFun (congrArg Subtype.val h) _))
  · intro x
    constructor
    · intro hx
      obtain ⟨y,he⟩ := (post_exact x.val).mp (congrArg Subtype.val hx)
      exact ⟨⟨y,(a.up y).mp (he.symm ▸ x.prop)⟩, Subtype.ext he⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (post_exact.apply_apply_eq_zero y.val)
  · rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨_, (a.mem_limit x).mp hx _⟩, Subtype.ext (lower_post _ _)⟩

theorem lift_after (fin : ∀ n, Finite (a.s n)) :
    ∃ k : ℕ, ∀ n x, x ∈ a.s n → ∃ y ∈ a.limit, post (reduce p I n) y = p ^ k • x := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (a.stable fin)
  refine ⟨k,?_⟩
  intro n
  induction n with
  | zero =>
    intro x _
    refine ⟨0, zero_mem _, ?_⟩
    have : x = 0 := funext fun b => by simpa using pow_red (x b)
    rw [this, map_zero, smul_zero]
  | succ n ih =>
    intro x hx
    by_cases h : k ≤ n
    · obtain ⟨y,hy,he⟩ := hk n h x hx
      obtain ⟨z,hz⟩ := (post_exact (x - post (reduce p I _) y)).mp (by
        rw [map_sub, lower_post, he, sub_self])
      have hzm := (a.up z).mp (hz.symm ▸ sub_mem hx ((a.mem_limit y).mp hy _))
      obtain ⟨w,hw,e⟩ := ih z hzm
      refine ⟨p • w + p ^ k • y, add_mem (nsmul_mem hw _) (nsmul_mem hy _), ?_⟩
      have e' : post (reduce p I (n+1)) (p • w) = post raise (post (reduce p I n) w) :=
        funext fun _ => (raise_reduce _).symm
      rw [map_add, e', e, map_nsmul, hz, map_nsmul, smul_sub, sub_add_cancel]
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero]
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_not_ge h)
      rw [pow_add p _ d, mul_smul]
      exact funext fun _ => (pow_red _).symm

theorem slope (fin : ∀ n, Finite (a.s n))
    {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    (ev : V →ₗ[ℚ_[p]] (B → RatVec p I))
    (hi : Injective ev) (hb : Bounded ev)
    (h : a.limit = integral ev) :
    FiniteDimensional ℚ_[p] V ∧
      Growth p (fun n => Nat.card (a.s n)) (Module.finrank ℚ_[p] V) := by
  have : Finite a.image := Finite.of_injective
    (fun x => (⟨x.val,a.image_le x.prop⟩ : a.s 1))
    (fun _ _ e => Subtype.ext (congrArg (fun x : a.s 1 => x.val) e))
  have hi' : a.image = residue ev := by rw [image,h,residue]
  obtain ⟨hfin,he⟩ := count_minor ev hi hb (by rw [← hi']; exact Nat.card_pos)
  exact ⟨hfin,fun _ => Nat.card_pos, by rw [← he, ← hi']; exact a.step fin⟩

end Approx

namespace Growth

variable {p d e : ℕ} {s t : ℕ → ℕ}

theorem mul (g : Growth p s d) (h : Growth p t e) :
    Growth p (fun n => s n * t n) (d+e) := by
  refine ⟨fun n => Nat.mul_pos (g.pos n) (h.pos n), ?_⟩
  filter_upwards [g.step, h.step] with n hd he
  rw [hd, he, pow_add, mul_mul_mul_comm]

theorem pow (g : Growth p s d) (k : ℕ) :
    Growth p (fun n => s n ^ k) (d*k) := by
  refine ⟨fun n => pow_pos (g.pos n) _, ?_⟩
  filter_upwards [g.step] with n hd
  rw [hd, mul_pow, pow_mul]

variable [Fact p.Prime]

theorem same (g : Growth p s d) (h : Growth p t e) (st : ∀ n, s n = t n) :
    d = e := by
  obtain ⟨n,hs,ht⟩ := (g.step.and h.step).exists
  exact (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective
    (mul_right_cancel₀ (h.pos n).ne' (by rw [← ht, ← st, ← hs, st]))

variable (p)

theorem red (I : Type) [Finite I] :
    Growth p (fun n => Nat.card (Red p I n)) (Nat.card I) := by
  refine ⟨fun _ => Nat.card_pos, .of_forall fun n => ?_⟩
  rw [card_red, card_red, pow_succ', mul_pow]
