module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Growth.Refine

/-!
# Protecting one ratio
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open Filter Set Growth
open scoped Topology

variable {M : Type*} [CommMonoid M] [Preorder M]

/-- Abstract resources graded by matching degree, with some old
(degree-zero) prices and a distributive relation of direct sum. -/
structure Stock (M : Type*) [CommMonoid M] [Preorder M] where
  deg : M → ℕ
  deg_le {x y} : x ≤ y → deg x = deg y
  deg_mul x y : deg (x*y) = deg x + deg y
  Price : M → ℝ → Prop
  nn {x a} : Price x a → 0 ≤ a
  old {x a} : Price x a → deg x = 0
  one : Price 1 1
  mul {x y a b} : Price x a → Price y b → Price (x*y) (a*b)
  diag : M → M → M → Prop
  same {x y z} : diag x y z → deg x = deg z ∧ deg y = deg z
  distrib {x y z} : diag x y z → ∀ w, diag (x*w) (y*w) (z*w)
  pack {x y z a b r s w} : diag x y z → Price r a → Price s b →
    x ≤ w * r → y ≤ w * s → ∃ t, Price t (a+b) ∧ z ≤ w * t

namespace Stock

variable (S : Stock M) {x y z : M} {a b : ℝ}

/-- A bid on x: start with a copy of the generator for each slot, then
buy the additional degree-zero resource needed to make x. -/
def bids (g x : M) : Set ℝ := {a | ∃ r, S.Price r a ∧ x ≤ g ^ S.deg x * r}

def Reach (g x : M) := (S.bids g x).Nonempty

variable {g p : M} {c : ℝ}

theorem bid_price (hx : S.Price x a) : a ∈ S.bids g x :=
  ⟨x,hx,by rw [S.old hx,pow_zero,one_mul]⟩

theorem bid_gen (hg : S.deg g = 1) : 1 ∈ S.bids g g :=
  ⟨1,S.one,by rw [hg,pow_one,mul_one]⟩

variable {S}

theorem bid_mono (h : x ≤ y) : S.bids g y ⊆ S.bids g x := by
  rintro _ ⟨r,hr,h'⟩
  exact ⟨r,hr,by rw [S.deg_le h]; exact h.trans h'⟩

theorem bid_diag (hx : a ∈ S.bids g x) (hy : b ∈ S.bids g y)
    (hz : S.diag x y z) : a+b ∈ S.bids g z := by
  obtain ⟨r,hr,h⟩ := hx
  obtain ⟨s,hs,k⟩ := hy
  rw [(S.same hz).1] at h; rw [(S.same hz).2] at k
  exact S.pack hz hr hs h k

theorem Reach.mono (hy : S.Reach g y) (h : x ≤ y) : S.Reach g x :=
  Nonempty.mono (bid_mono h) hy

theorem Reach.diag (hx : S.Reach g x) (hy : S.Reach g y)
    (hz : S.diag x y z) : S.Reach g z :=
  let ⟨_,ha⟩ := hx; let ⟨_,hb⟩ := hy; ⟨_,bid_diag ha hb hz⟩

theorem reach_price (S : Stock M) (hx : S.Price x a) : S.Reach g x :=
  ⟨_,S.bid_price hx⟩

theorem reach_gen (S : Stock M) (hg : S.deg g = 1) : S.Reach g g :=
  ⟨_,S.bid_gen hg⟩

section
variable [IsOrderedMonoid M]

theorem bid_mul (hx : a ∈ S.bids g x) (hy : b ∈ S.bids g y) : a*b ∈ S.bids g (x*y) := by
  obtain ⟨r,hr,h⟩ := hx
  obtain ⟨s,hs,k⟩ := hy
  exact ⟨_,S.mul hr hs,by rw [S.deg_mul,pow_add,mul_mul_mul_comm]; exact mul_le_mul' h k⟩

theorem Reach.mul (hx : S.Reach g x) (hy : S.Reach g y) : S.Reach g (x*y) :=
  let ⟨_,ha⟩ := hx; let ⟨_,hb⟩ := hy; ⟨_,bid_mul ha hb⟩

end

variable (S)

/-- One degree-one generator g and one protected degree-one
tensor p; retain value at least c on p when g is priced at most 1. -/
structure Generates (g p : M) (c : ℝ) : Prop where
  target : S.deg p = 1
  gen : S.deg g = 1
  reach (x : M) : S.Reach g x
  nonneg : 0 ≤ c
  test {x y : M} {a b : ℝ} : S.Price x a → S.Price y b →
    ∀ n : ℕ, p ^ n * x ≤ g ^ n * y → c ^ n * a ≤ b

structure Gauge (p : M) (c : ℝ) (q : M → ℝ) : Prop extends Scale q where
  mono : Monotone q
  add {x y z : M} : S.diag x y z → q z ≤ q x + q y
  price {x : M} {a : ℝ} : S.Price x a → q x = a
  protect {x : M} {a : ℝ} : S.Price x a → ∀ n : ℕ, c ^ n * a ≤ q (p ^ n * x)

def cost (g x : M) := sInf (S.bids g x)

private theorem lower (g x : M) : 0 ∈ lowerBounds (S.bids g x) := by
  rintro _ ⟨_,h,_⟩; exact S.nn h

theorem cost_le (ha : a ∈ S.bids g x) : S.cost g x ≤ a := csInf_le ⟨_,S.lower ..⟩ ha

namespace Generates

variable {S} (H : S.Generates g p c)
include H

private theorem price_power (hx : S.Price x a) (n : ℕ) :
    c ^ n * a ≤ S.cost g (p^n*x) := by
  refine le_csInf (H.reach _) ?_
  rintro _ ⟨y,hy,h⟩
  have hd : S.deg (p ^ n) = n := by
    clear h
    induction n with
    | zero => rw [pow_zero,S.old S.one]
    | succ n ih => rw [pow_succ,S.deg_mul,ih,H.target]
  rw [S.deg_mul,S.old hx,hd,add_zero] at h
  exact H.test hx hy n h

private theorem price_old (hx : S.Price x a) : S.cost g x = a :=
  le_antisymm (S.cost_le (S.bid_price hx)) (by simpa using H.price_power hx 0)

private theorem pass (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (h : ∀ a ∈ S.bids g x, ∀ b ∈ S.bids g y, f a b ∈ S.bids g z) :
    S.cost g z ≤ f (S.cost g x) (S.cost g y) := by
  have cl (x) : S.cost g x ∈ closure (S.bids g x) :=
    csInf_mem_closure (H.reach x) ⟨_,S.lower ..⟩
  have sub : S.bids g x ×ˢ S.bids g y ⊆ {t | S.cost g z ≤ f t.1 t.2} :=
    fun _ ht => S.cost_le (h _ ht.1 _ ht.2)
  exact closure_minimal sub (isClosed_le continuous_const hf)
    (show (S.cost g x, S.cost g y) ∈ _ by rw [closure_prod_eq]; exact ⟨cl x,cl y⟩)

theorem cost_gauge [IsOrderedMonoid M] : S.Gauge p c (S.cost g) where
  nonneg x := le_csInf (H.reach x) (S.lower ..)
  one := H.price_old S.one
  mul _ _ := H.pass (· * ·) (continuous_fst.mul continuous_snd)
    (fun _ ha _ hb => bid_mul ha hb)
  mono := fun _ y h => le_csInf (H.reach y) (fun _ ha => S.cost_le (bid_mono h ha))
  add h := H.pass (· + ·) (continuous_fst.add continuous_snd)
    (fun _ ha _ hb => bid_diag ha hb h)
  price := H.price_old
  protect := H.price_power

end Generates

variable {S} {q : M → ℝ}

namespace Gauge

private theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → M → ℝ}
    (h : ∀ i, S.Gauge p c (f i)) (t : ∀ x, Tendsto (fun i => f i x) l (𝓝 (q x))) :
    S.Gauge p c q where
  nonneg x := ge_of_tendsto' (t x) (fun i => (h i).nonneg x)
  one := tendsto_nhds_unique (t 1) (by simp [fun i => (h i).one])
  mul _ _ := le_of_tendsto_of_tendsto' (t _) ((t _).mul (t _)) (fun i => (h i).mul ..)
  mono := fun _ _ k => le_of_tendsto_of_tendsto' (t _) (t _) (fun i => (h i).mono k)
  add k := le_of_tendsto_of_tendsto' (t _) ((t _).add (t _)) (fun i => (h i).add k)
  price k := tendsto_nhds_unique (t _) (by simp [fun i => (h i).price k])
  protect k n := ge_of_tendsto' (t _) (fun i => (h i).protect k n)

theorem minimal (h : S.Gauge p c q) : ∃ r ≤ q, Minimal (S.Gauge p c) r := by
  refine zorn_le_nonempty₀ (α:=(M → ℝ)ᵒᵈ) {q | S.Gauge p c q} ?_ q h
  intro K sub chain y hy
  have : Nonempty K := ⟨⟨y,hy⟩⟩
  have : IsDirectedOrder K := chain.directedOn.isDirectedOrder
  let f (g : K) : M → ℝ := g.val
  have h (g) : S.Gauge p c (f g) := sub g.2
  have bdd (x) : BddBelow (range (f · x)) :=
    ⟨0,by rintro _ ⟨g,rfl⟩; exact (h g).nonneg x⟩
  exact ⟨_,limit h (fun x => tendsto_atTop_ciInf
      (fun i j e => (show f j ≤ f i from e) x) (bdd x)),
    fun g hg x => ciInf_le (bdd x) ⟨g,hg⟩⟩

end Gauge

theorem pow_price (S : Stock M) (h : S.Price x a) (n : ℕ) :
    S.Price (x^n) (a^n) := by
  induction n with
  | zero => simpa using S.one
  | succ n ih => simpa [pow_succ] using S.mul ih h

variable [IsOrderedMonoid M]

private theorem saturate (m : Minimal (S.Gauge p c) q)
    (u : M) (hom : ∀ n : ℕ, q (u^n) = q u ^ n)
    (test : ∀ {x a}, S.Price x a → ∀ i j : ℕ,
      c ^ i * a * q u ^ j ≤ q (p^i * x * u^j)) (x : M) :
    q (x*u) = q x * q u := by
  have h := m.1
  have k := h.toScale
  apply le_antisymm (h.mul ..)
  rcases (h.nonneg u).eq_or_lt with e|hu
  · simpa [← e] using h.nonneg (x*u)
  have lower {x a} (hx : S.Price x a) (n : ℕ) :
      c ^ n * a ≤ sat q u (p^n*x) := k.sat_lower hu (test hx n)
  have good : S.Gauge p c (sat q u) :=
    { toScale := k.sat_scale hu hom
      mono := fun _ _ e => k.sat_mono hu (fun _ => h.mono (by gcongr))
      add := fun e => k.sat_add hu (fun w => h.add (S.distrib e w))
      price := fun hx => ((k.sat_le hu _).trans_eq (h.price hx)).antisymm (by simpa using lower hx 0)
      protect := lower }
  exact (mul_le_mul_of_nonneg_right (m.2 good (k.sat_le hu) x) hu.le).trans (k.sat_step hu x)

theorem multiplicative (hc : 0 ≤ c) (m : Minimal (S.Gauge p c) q) (x y : M) :
    q (x*y) = q x * q y := by
  have h := m.1
  -- Saturation by old factors
  have old {u b} (hu : S.Price u b) (z : M) : q (z*u) = q z * b := by
    rw [← h.price hu]
    refine saturate m u (fun n => ?_) (fun hw i j => ?_) z
    · rw [h.price (S.pow_price hu n),h.price hu]
    · rw [h.price hu,mul_assoc,mul_assoc]
      exact h.protect (S.mul hw (S.pow_price hu j)) i
  -- Power roots
  have k := h.toScale
  have good : S.Gauge p c (root q) :=
    { toScale := k.root_scale
      mono := fun _ _ e => k.root_mono (fun _ => h.mono (by gcongr))
      add := fun e => k.root_add (fun w => h.add (S.distrib e w))
      price := fun hu => k.root_constant (fun n => h.price (S.pow_price hu n))
      protect := fun hu i => k.le_root (mul_nonneg (pow_nonneg hc i) (S.nn hu)) (fun j => by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul]; exact h.protect (S.pow_price hu j) _) }
  have hom (x) (n : ℕ) : q (x^n) = q x ^ n := by
    rw [show q = root q from le_antisymm (m.2 good k.root_le) k.root_le,k.root_pow]
  -- Saturation by protected factor
  have step (z) : q (z*p) = q z * q p := by
    refine saturate m p (hom p) (fun hu i j => ?_) z
    rw [mul_right_comm (p^i),old hu, ← pow_add, hom, pow_add,mul_right_comm (q p ^ i),
      ← hom p i, ← old hu]
    exact mul_le_mul_of_nonneg_right (h.protect hu i) (pow_nonneg (h.nonneg p) _)
  have target (i : ℕ) (z) : q (p^i * z) = q p ^ i * q z := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_right_comm _ p,step,ih,mul_right_comm _ (q z),pow_succ]
  -- And finally arbitrary factor
  refine saturate m y (hom y) (fun hu i j => ?_) x
  rw [mul_right_comm (p^i),old hu,target,hom,mul_right_comm (q p ^ i), ← hom p i,
    ← old hu]
  exact mul_le_mul_of_nonneg_right (h.protect hu i) (pow_nonneg (h.nonneg y) _)

theorem Generates.build (H : S.Generates g p c) :
    ∃ q, S.Gauge p c q ∧ (∀ x y, q (x*y) = q x * q y) ∧ q g ≤ 1 ∧ c ≤ q p := by
  obtain ⟨q,le,m⟩ := H.cost_gauge.minimal
  exact ⟨q,m.1,multiplicative H.nonneg m,(le g).trans (S.cost_le (S.bid_gen H.gen)),
    by simpa using m.1.protect S.one 1⟩

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard
