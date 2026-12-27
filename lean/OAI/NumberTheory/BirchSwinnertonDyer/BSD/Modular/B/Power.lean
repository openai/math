module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Stage
public import Mathlib.GroupTheory.PGroup

/-!
# Power and depth

* Shallow vectors are fixed under high powers; for smooth actions of the
  second GL₂ congruence group, shallow implies small level.
* Vectors in finite p-modules for p-groups are shallow for some n.
* An extra exact formula `Shallow.binomial` in small depth, useful for
  PBW.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


variable {p : Primes} {G V : Type*} [Group G] [AddCommGroup V]
  {a : G →* AddMonoid.End V} {n m : ℕ} {x : V}

section
variable (f g : AddMonoid.End V) (y : V)
lemma end_zero : (0 : AddMonoid.End V) y = 0 := rfl
lemma end_add : (f+g) y = f y + g y := rfl
lemma end_sub : (f-g) y = f y - g y := rfl
lemma end_mul : (f*g) y = f (g y) := rfl
lemma end_nsmul (c : ℕ) : (c • f) y = c • (f y) := rfl
lemma end_sum {I : Type*} (s : Finset I) (d : I → AddMonoid.End V) :
    (∑ i ∈ s, d i) y = ∑ i ∈ s, d i y := AddMonoidHom.finsetSum_apply _ _ _
end

namespace Shallow

/-- A power of a difference. -/
lemma iter (h : Shallow p a (n+m) x) (g : G) :
    Shallow p a n (((a g - 1)^m : AddMonoid.End V) x) := by
  induction m generalizing x with
  | zero => simpa using h
  | succ m ih => rw [pow_succ]; exact ih (h.delta g)

private lemma choose {k : ℕ} (hk : 0 < k) (hlt : k < (p:ℕ)^m) :
    ∃ i, m ≤ i+k ∧ (p:ℕ)^(i+1) ∣ ((p:ℕ)^m).choose k := by
  have e : (p:ℕ)^m ∣ ((p:ℕ)^m).choose k * k := by
    generalize (p:ℕ)^m = N
    cases k; · omega
    cases N
    · simp
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_right ..
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp e
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow p.prop).mp (show a ∣ (p:ℕ)^m by rw [← hab];simp)
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow p.prop).mp (show b ∣ (p:ℕ)^m by rw [← hab];simp)
  rw [← pow_add] at hab
  have ji : i+j = m := (pow_right_strictMono₀ p.prop.one_lt).injective hab
  have h := Nat.le_of_dvd hk hb
  cases i
  · simp at ji; subst j; omega
  have := Nat.lt_pow_self (n := j) p.prop.one_lt
  exact ⟨_, by omega, ha⟩


lemma iter_times (h : Shallow p a (n+m) x) :
    Shallow p a n ((p:ℕ)^m • x) := by
  induction m generalizing x with
  | zero => simpa using h
  | succ m ih => rw [pow_succ,mul_nsmul']; exact ih h.times

lemma binomial_depth (h : Shallow p a (n+m) ((p:ℕ) • x)) (g : G) :
    Shallow p a n (a (g^((p:ℕ)^m)) x - x - (((a g - 1)^((p:ℕ)^m) : AddMonoid.End V) x)) := by
  let N := (p:ℕ)^m
  let d := a g - 1
  have hpow := (Commute.one_right d).add_pow N
  rw [show d + 1 = a g by exact sub_add_cancel ..] at hpow
  simp only [one_pow,mul_one, ← nsmul_eq_mul'] at hpow
  rw [Finset.sum_range_succ, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr
    (show 0 < N by exact pow_pos p.prop.pos _))] at hpow
  simp only [Nat.choose_zero_right,Nat.choose_self,pow_zero,one_smul] at hpow
  rw [map_pow,hpow]
  simp only [end_add,AddMonoid.End.one_apply]
  rw [add_assoc,add_sub_cancel_left,add_sub_cancel_right,end_sum]
  apply AddSubgroup.sum_mem
  intro k hk
  obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
  obtain ⟨i,hi,c,e⟩ := choose (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hk)
  rw [end_nsmul,e,mul_comm _ c,mul_nsmul',pow_succ,mul_nsmul', ← map_nsmul]
  exact ((h.mono (by omega)).iter g).iter_times.nsmul _


lemma binomial (h : Shallow p a m ((p:ℕ) • x)) (g : G) :
    (((a g - 1)^((p:ℕ)^m) : AddMonoid.End V) x) = a (g^((p:ℕ)^m)) x - x :=
  (sub_eq_zero.mp <| shallow_zero.mp <| (h.mono (Nat.le_add_left m 0)).binomial_depth g).symm

lemma delta_power (h : Shallow p a (n+m+1) x) (g : G) :
    Shallow p a n (a (g^((p:ℕ)^m)) x - x) := by
  have ht : m < (p:ℕ)^m := Nat.lt_pow_self p.prop.one_lt
  simpa only [sub_add_cancel] using (h.times.binomial_depth g).add ((h.mono (by omega)).iter (m := (p:ℕ)^m) g)

lemma fixed_power (h : Shallow p a n x) (g : G) :
    a (g^((p:ℕ)^n)) x = x :=
  sub_eq_zero.mp <| shallow_zero.mp <| (h.mono (by omega)).delta_power g

lemma fixed_power' (h : Shallow p a ((p:ℕ)^n) x) (hp : (p:ℕ) • x = 0) (g : G) :
    a (g^((p:ℕ)^n)) x = x := by
  apply sub_eq_zero.mp
  rw [← Shallow.binomial (by rw [hp];exact Shallow.zero) g]
  exact shallow_zero.mp <| (h.mono (by omega)).iter g

end Shallow


/-- Stabilizer of a vector modulo a depth. -/
def stabilizer (p : Primes) (a : G →* AddMonoid.End V) (n : ℕ) (x : V) : Subgroup G where
  carrier := {g | Shallow p a n (a g x - x)}
  one_mem' := by simp
  mul_mem' := by
    intro g f hg hf
    change Shallow .. at hg hf ⊢
    simpa [map_mul,end_mul] using (hf.act g).add hg
  inv_mem' := by
    intro g hg
    change Shallow .. at hg ⊢
    have := Shallow.zero.sub (hg.act g⁻¹)
    rwa [map_sub, ← end_mul, ← map_mul,inv_mul_cancel,map_one,AddMonoid.End.one_apply,
      zero_sub,neg_sub] at this

lemma fixed_ball_power {a : glBall p 2 →* AddMonoid.End V}
    (deep : ∀ g : glBall p 2, g.val ∈ glBall p m → a g x = x)
    (pow : ∀ g, a (g^((p:ℕ)^n)) x = x) :
    ∀ g : glBall p 2, g.val ∈ glBall p (n+2) → a g x = x := by
  have e (g) : g ∈ stabilizer p a 0 x ↔ a g x = x := (shallow_zero (p := p) (a := a)).trans sub_eq_zero
  simp_rw [← e] at deep pow ⊢
  exact glBall_power _ deep pow


lemma Shallow.fixed_ball {a : glBall p 2 →* AddMonoid.End V} (h : Shallow p a n x)
    (deep : ∀ g : glBall p 2, g.val ∈ glBall p m → a g x = x) :
    ∀ g : glBall p 2, g.val ∈ glBall p (n+2) → a g x = x :=
  fixed_ball_power deep h.fixed_power

lemma Shallow.fixed_ball' {a : glBall p 2 →* AddMonoid.End V}
    (h : Shallow p a ((p:ℕ)^n) x) (hp : (p:ℕ) • x = 0)
    (deep : ∀ g : glBall p 2, g.val ∈ glBall p m → a g x = x) :
    ∀ g : glBall p 2, g.val ∈ glBall p (n+2) → a g x = x :=
  fixed_ball_power deep (h.fixed_power' hp)

section Exhaust

lemma exhaust (a : G →* AddMonoid.End V) (hp : IsPGroup p.val G)
    [Finite V] (hv : ∀ x : V, ∃ m : ℕ, (p:ℕ)^m • x = 0) :
    ∃ n : ℕ, ∀ x, Shallow p a n x := by

  obtain ⟨n,hn⟩ := WellFoundedGT.monotone_chain_condition ⟨depth p a, depth_mono⟩
  have stable : depth p a n = depth p a (n+1) := hn _ (Nat.le_succ _)
  let D := depth p a n
  let b (g) := QuotientAddGroup.map D D (a g) (fun _ hx => Shallow.act hx g)
  let π := QuotientAddGroup.mk' D
  have sur : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  have act (g x) : b g (π x) = π (a g x) := rfl
  have ker (x) : π x = 0 ↔ Shallow p a n x := QuotientAddGroup.eq_zero_iff _
  let : MulAction G (V ⧸ D) :=
    { smul := fun g => b g
      one_smul := by
        rintro y; obtain ⟨x,rfl⟩ := sur y
        change b _ _ = _
        rw [act,map_one]; rfl
      mul_smul := by
        rintro g h y; obtain ⟨x,rfl⟩ := sur y
        change b _ _ = b _ (b _ _)
        rw [act,act,act,map_mul]; rfl }
  refine ⟨n, fun x => ?_⟩
  by_contra hx
  have hx' := (ker x).not.mpr hx
  have hg : IsPGroup p.val (Multiplicative (V ⧸ D)) := by
    intro y
    change ∃ m : ℕ, (p:ℕ)^m • y.toAdd = 0
    obtain ⟨x,e⟩ := sur y.toAdd
    obtain ⟨m,hm⟩ := hv x
    exact ⟨m, by rw [← e, ← map_nsmul,hm,map_zero]⟩

  have : Nontrivial (V ⧸ D) := ⟨_, _, hx'⟩
  have dvd : p.val ∣ Nat.card (V ⧸ D) := hg.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨y,hy,ne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point _
    dvd (show 0 ∈ MulAction.fixedPoints G (V ⧸ D) from fun g => (b g).map_zero)
  obtain ⟨z,rfl⟩ := sur y
  apply ne
  symm
  suffices ∀ m : ℕ, π ((p:ℕ)^m • z) = 0 → π z = 0 by
    obtain ⟨m,hm⟩ := hv z
    exact this m (by rw [hm,map_zero])
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro h
    apply ih
    rw [ker,shallow_iff,stable,← shallow_iff,shallow_succ]
    constructor
    · rw [← mul_nsmul', ← pow_succ']; exact (ker _).mp h
    intro g
    rw [← ker,map_nsmul, ← smul_sub,map_nsmul,map_sub, ← act]
    rw [show b g (π z) = π z from hy g, sub_self,smul_zero]


namespace Action

variable {H : AddSubgroup V} {b : G → AddMonoid.End V}

def rep (w : Action H b) : G →* AddMonoid.End H where
  toFun g := ((b g).comp H.subtype).codRestrict H (fun x => w.mem _ _ x.property)
  map_one' := AddMonoidHom.ext fun x => Subtype.ext (w.one _ x.property)
  map_mul' _ _ := AddMonoidHom.ext fun x => Subtype.ext (w.mul _ _ _ x.property)

@[simp] lemma coe_rep (w : Action H b) (g) (y : H) : (w.rep g y).val = b g y := rfl

lemma shallow_rep (w : Action H b) {y : H} :
    Shallow p w.rep n y ↔ Shallow p b n y.val :=
  ⟨fun h => h.map H.subtype (fun i _ => ⟨i,rfl⟩),
   fun h => Shallow.of_map H.subtype Subtype.val_injective h (fun i _ => ⟨i,rfl⟩)⟩

lemma exhaust (w : Action H b) (hp : IsPGroup p.val G) [Finite H]
    (hv : ∀ x ∈ H, ∃ m : ℕ, (p:ℕ)^m • x = 0) :
    ∃ n : ℕ, ∀ x ∈ H, Shallow p b n x := by
  obtain ⟨n,hn⟩ := B.exhaust w.rep hp (fun x => by
    obtain ⟨m,h⟩ := hv _ x.property
    exact ⟨m,Subtype.ext h⟩)
  exact ⟨n, fun x hx => w.shallow_rep.mp (hn ⟨x,hx⟩)⟩

end Action

end Exhaust

lemma Jet.pGroup (p : Primes) (m : ℕ) : IsPGroup p.val (Jet p m) :=
  fun x => ⟨m,Jet.exponent x⟩


lemma Diamonds.exponent {Q : Type*} (d : Diamonds p m Q) : d^((p:ℕ)^m) = 1 := by
  funext q
  change (p:ℕ)^m • (d q).toAdd = 0
  rw [nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]

lemma Deck.exponent {Q : Type*} (g : Deck p m Q) : g^((p:ℕ)^m) = 1 :=
  Prod.ext (Jet.exponent g.1) (Diamonds.exponent g.2)

lemma Deck.pGroup (p : Primes) (m : ℕ) (Q : Type*) : IsPGroup p.val (Deck p m Q) :=
  fun g => ⟨m, Deck.exponent g⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
