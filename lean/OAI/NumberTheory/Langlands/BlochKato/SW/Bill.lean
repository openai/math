module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Basics

/-!
# Bills for the numerical calculus

A bank converts bills (revenue coefficients) into prices. Only required
to be additive and monotone on a "valid" domain; this way we do not
have to impose measurability throughout `Earn`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Test
open scoped Classical

/-- Charge, band, axis. -/
abbrev Bill (P R A : Type) := ℝ × (R → ℝ → ℝ) × (A → P → ℝ)

variable {P R A : Type} {i : Input P} (g : Layout i R A)

namespace Bill

def Le (x y : Bill P R A) : Prop :=
  y.1 ≤ x.1 ∧
  (∀ r, ∀ u ∈ (g.band r).span, x.2.1 r u ≤ y.2.1 r u) ∧
  (∀ a, ∀ p ∈ g.primes, x.2.2 a p ≤ y.2.2 a p)

def clip (p : P) (c : Clip R A) : Bill P R A :=
  (c.charge, c.band (g.q p), fun a r => if r = p then c.axis a else 0)

def charge (z : ℝ) : Bill P R A := (z,0,0)

def band (r : R) (f : ℝ → ℝ) : Bill P R A :=
  (0, fun s x => Clip.same s r (f x), 0)

def axis (p : P) (a : A) (v : ℝ) : Bill P R A :=
  (0,0, fun b q => if q = p then Clip.same b a v else 0)

def caps (c k : ℝ) : Bill P R A :=
  (c, fun r _ => k * g.bandCap r, fun a p => k * g.axisCap a p)

variable {I : Type} [Fintype I]

def receipt (r : Run P R A I) : Bill P R A :=
  ∑ p ∈ g.primes, r.multiplier p • (∑ j, clip g p (r.clip p j))

lemma le_receipt (r : Run P R A I) :
    Le g (r.charge g, r.band g, r.axis) (receipt g r) := by
  refine ⟨?_, fun s x _ => ?_, fun a p hp => ?_⟩
  · simp [receipt, Run.charge, clip, Prod.fst_sum]
  · simp [receipt, Run.band, clip, Prod.fst_sum, Prod.snd_sum]
  simp [receipt, Run.axis, clip, Prod.snd_sum, hp]

variable {g} {x y z : Bill P R A}

lemma Le.trans (h : Le g x y) (k : Le g y z) : Le g x z :=
  ⟨k.1.trans h.1, fun r u hu => (h.2.1 r u hu).trans (k.2.1 _ _ hu),
    fun a p hp => (h.2.2 a p hp).trans (k.2.2 _ _ hp)⟩

lemma Le.add {w} (h : Le g x y) (k : Le g z w) : Le g (x+z) (y+w) :=
  ⟨add_le_add h.1 k.1, fun _ _ hu => add_le_add (h.2.1 _ _ hu) (k.2.1 _ _ hu),
    fun _ _ hp => add_le_add (h.2.2 _ _ hp) (k.2.2 _ _ hp)⟩

end Bill

/-- Accepted prices. -/
structure Bank where
  pay : Bill P R A → ℝ → Prop
  zero : pay 0 0
  add {x y a b} : pay x a → pay y b → pay (x+y) (a+b)
  smul {x a} : pay x a → ∀ c : ℝ, pay (c • x) (c*a)
  mono {x y a b} : pay x a → pay y b → Bill.Le g x y → a ≤ b

namespace Bank

variable {g} (b : Bank g)

lemma sum {I : Type} (s : Finset I) {x : I → Bill P R A} {a : I → ℝ}
    (h : ∀ j ∈ s, b.pay (x j) (a j)) :
    b.pay (∑ j ∈ s, x j) (∑ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty => simpa using b.zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact b.add (h j (Finset.mem_insert_self ..))
      (ih (fun _ hk => h _ (Finset.mem_insert_of_mem hk)))

def Capped (limit : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (r : Run P R A I) (ω : ℝ), r.Good g ω →
    ∃ v ≤ ω * limit, b.pay (Bill.receipt g r) v

lemma earn {limit} (h : b.Capped limit) {ω c r a}
    (k : Earn g ω c r a) {v} (hv : b.pay (c,r,a) v) :
    v ≤ ω * limit := by
  suffices ∃ x y, b.pay x y ∧ Bill.Le g (c,r,a) x ∧ y ≤ ω * limit by
    obtain ⟨_,_,p,l,e⟩ := this
    exact (b.mono hv p l).trans e
  clear hv
  induction k with
  | @run I _ ω x k =>
    obtain ⟨_,hy,p⟩ := h x _ k
    exact ⟨_,_,p,Bill.le_receipt g x,hy⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨_,_,p,l,e⟩ := ih₁
    obtain ⟨_,_,q,k,f⟩ := ih₂
    exact ⟨_,_,b.add p q,l.add k, by rw [add_mul]; exact add_le_add e f⟩
  | relax _ hc hb ha ih =>
    obtain ⟨_,_,p,l,e⟩ := ih
    exact ⟨_,_,p,Bill.Le.trans ⟨hc,hb,ha⟩ l,e⟩

end Bank

namespace Bill

def fee (c : Clip R A) : Bill P R A := charge c.charge

def seek (p : P) (c : Clip R A) (r : R) (n : ℤ) (v : ℝ) : Bill P R A :=
  band r (fun x => c.region.indicator (fun _ => v)
    (c.move.side.pitch ((g.band r).side.pitch x - n * g.q p)))

def plant (p : P) (c : Clip R A) (a : A) (v : ℝ) : Bill P R A :=
  axis p a (v * c.length)

variable {p : P} {c : Clip R A}

lemma plus {e m a d h} (k : c.move = .plus e m a d h) (s : (g.band a).side = e) :
    clip g p c = seek g p c a 0 c.ask.a + plant p c d c.ask.b + plant p c h c.ask.c + fee c := by
  cases e <;> ext <;> simp [clip, seek, plant, fee, charge, band, axis, Clip.band, Clip.axis,
    k, Clip.part, s, Move.side, Side.pitch] <;>
    (split <;> simp)

lemma square {m h l z r a} (k : c.move = .square m h l z r a)
    (s : (g.band h).side = .high) (t : (g.band l).side = .low) (u : (g.band z).side = .low) :
    clip g p c = seek g p c h 1 c.ask.a + seek g p c l 0 c.ask.b +
      seek g p c z (-1) c.ask.c + fee c := by
  ext <;> simp [clip, seek, fee, charge, band, Clip.band, Clip.axis,
    k, Clip.part, s, t, u, Move.side, Side.pitch]
  rw [sub_eq_add_neg, add_comm]

lemma bridge {m n u a v r b} (k : c.move = .bridge m n u a v r b)
    (s : (g.band u).side = .low) (t : (g.band v).side = .low) :
    clip g p c = seek g p c u 0 c.ask.a + plant p c a c.ask.b +
      seek g p c v (-2) c.ask.c + fee c := by
  ext <;> simp [clip, seek, plant, fee, charge, band, axis, Clip.band, Clip.axis,
    k, Clip.part, s, t, Move.side, Side.pitch]
  rw [sub_eq_add_neg, add_comm]

lemma subsidy {u a v} (k : c.move = .subsidy u a v)
    (s : (g.band u).side = .low) (t : (g.band v).side = .low) :
    clip g p c = seek g p c u 0 c.ask.a + plant p c a c.ask.b +
      seek g p c v (-1) c.ask.c + fee c := by
  ext <;> simp [clip, seek, plant, fee, charge, band, axis, Clip.band, Clip.axis,
    k, Clip.part, s, t, Move.side, Side.pitch]
  rw [sub_eq_add_neg, add_comm]

lemma empty (e : c.region = ∅) : clip g p c = 0 := by
  cases h : c.move <;> ext <;>
    simp [clip, Clip.band, Clip.axis, Clip.part, Clip.charge, Clip.length, h, e, Clip.same]

end Bill

/-- Layout energy budget in terms of some horizontal and vertical leaked
velocities, with tolerance. -/
def limit (N h v ε : ℝ) :=
  g.s.t * (v + N * i.C) + g.s.t * g.spectral * (h + v) + ε

structure Waterline (N h v ε : ℝ) (b : Bank g) : Prop where
  v_nonneg : 0 ≤ v
  rank : N * i.rank ≤ g.s.t * (h + N * i.C) + ε
  value (c k : ℝ) (hk : 0 ≤ k) :
    ∃ z, b.pay (Bill.caps g c k) z ∧ k * g.s.t * (h + v) - N * c ≤ z
  capped : b.Capped (limit g N h v ε)

/-- Layout insolvency. For small tolerance there are no valid banks
respecting the energy budget. -/
lemma insolvent (hi : i.Good) (hw : Win g) (N : ℝ) (hN : 0 < N) :
    ∃ ε > 0, ∀ h v b, ¬ Waterline g N h v ε b := by
  obtain ⟨hg, ω,c,k, po, ko, margin, earned⟩ := hw
  let K := k - ω * g.spectral
  change ω ≤ K at ko
  have pk := po.trans_le ko
  have pt := hg.scale.t_pos
  have kpos : 0 < k := pk.trans_le (sub_le_self _ (mul_pos po
    (mul_pos (hi.kernel_pos ..) pt)).le)
  let d := K * (i.rank - g.cat) - (c + ω * g.cat)
  have pd : 0 < d := sub_pos.mpr margin
  let ε := N * d / (2 * (K + ω))
  refine ⟨ε, by unfold ε; positivity, ?_⟩
  intro h v b hb
  obtain ⟨z,pz,hz⟩ := hb.value c k kpos.le
  have E := hz.trans (b.earn hb.capped earned pz)
  have : N * d ≤ ε * (K + ω) := by
    have vp := hb.v_nonneg
    dsimp only [d, Layout.cat]
    unfold limit at E
    -- use K def folded
    have ke : K = k - ω * g.spectral := rfl
    linear_combination
      E + K * hb.rank + (g.s.t * v) * ko + g.s.t * (h+v) * ke
  unfold ε at this
  have hp := add_pos pk po
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hp.ne'] at this
  exact (half_lt_self (mul_pos hN pd)).not_ge this

end OAI.NumberTheory.Langlands.BlochKato.SW
