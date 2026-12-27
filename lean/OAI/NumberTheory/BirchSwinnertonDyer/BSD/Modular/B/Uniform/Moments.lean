module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Uniform

/-!
# Moment coordinates in the regular module, and cofree symbol lifting

This is a finite-dual PBW argument. The group-theoretic cardinal bound
guarantees the moments in an exponent box are independent.
For a cofree module, all possible socle-valued symbols lift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


namespace Uniform

variable {p : Primes} {m : ℕ} {G I V : Type*} [Group G] [AddCommGroup V] [Fintype I]
  (u : Uniform p m G I) {a : G →* AddMonoid.End V} {n : ℕ}

/-- Killing at an overflow exponent.
One only needs a depth bound for px, not x itself. -/
lemma overflow (v : Option I → ℕ) (i : I) (hi : p.val^m ≤ v (some i)) {x : V}
    (h : Shallow p a (wt v + 1) x) (hp : Shallow p a m (p.val • x)) :
    u.op a v x = 0 := by
  obtain ⟨w,e⟩ := exists_add_of_le (single_le hi)
  rw [add_comm] at e; subst v
  rw [u.op_add _ _ h]
  rw [op_single,show u.letter a (some i) = a (u.gen i) - 1 from rfl,
    hp.binomial,u.exponent,map_one,AddMonoid.End.one_apply,sub_self,map_zero]


abbrev Box (p : Primes) (m : ℕ) (I : Type*) := I → Fin (p.val^m)

def vec (b : Box p m I) : Option I → ℕ
  | none => 0
  | some i => b i

omit [Fintype I] in
lemma box (v : Option I → ℕ) (h : ∀ i, v (some i) < p.val^m) :
    ∃ (b : Box p m I) (k : ℕ), v = single none k + vec b := by
  refine ⟨(fun i => ⟨_,h i⟩),v none,?_⟩
  ext (_|i) <;> simp [vec,single]

lemma op_box (b : Box p m I) (k) {x : V} (h : Shallow p a (wt (single none k + vec b)+1) x) :
    u.op a (single none k + vec b) x = p.val^k • u.op a (vec b) x := by
  have e (j : ℕ) (y : V) : ((u.letter a none)^j : AddMonoid.End V) y = p.val^j • y := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',end_mul,ih,pow_succ',mul_nsmul']; rfl
  rw [u.op_add _ _ h,op_single,e]


def regular (G V : Type*) [Group G] [AddCommGroup V] : G →* AddMonoid.End (G → V) where
  toFun h :=
    { toFun := fun x g => x (h⁻¹ * g)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_one' := AddMonoidHom.ext fun _ => funext fun g => by simp; rfl
  map_mul' _ _ := AddMonoidHom.ext fun _ => funext fun g => by simp [mul_assoc]; rfl

lemma reg (h : G) (x : G → V) (g) : regular G V h x g = x (h⁻¹ * g) := rfl

lemma constant {x : G → V} (h : Shallow p (regular G V) 1 x) (g : G) :
    x g = x 1 := by
  have e := congrFun ((shallow_one.mp h).2 (g⁻¹)) 1
  simpa [reg] using e

def moment (b : Box p m I) : (G → V) →+ V :=
  (Pi.evalAddMonoidHom _ 1).comp (u.op (regular G V) (vec b))

section

variable [Finite V] [Finite G] (hv : ∀ y : V, p.val^m • y = 0)

include hv

/-- Shallow iff the high moments vanish (the converse, not used, is easy). -/
lemma of_moment (x : G → V) (hn : n ≤ m)
    (h : ∀ b k, n ≤ k + wt (vec b) → p.val^k • u.moment b x = 0) :
    Shallow p (regular G V) n x := by
  have hk (x : G → V) : p.val^m • x = 0 := funext fun g => hv _
  obtain ⟨t,ht⟩ := exhaust (regular G V) u.pGroup (fun y => ⟨_,hk y⟩)

  obtain ⟨d,hd⟩ : ∃ d : ℕ, p.val^d • x = 0 := ⟨_,hk x⟩
  induction d generalizing x with
  | zero => simp at hd; simp [hd]
  | succ d ih =>
    rw [pow_succ,mul_nsmul'] at hd
    have hp : Shallow p (regular G V) m (p.val • x) :=
      (ih (p.val • x) (fun b k hk => by
        rw [map_nsmul, ← mul_nsmul', ← pow_succ]
        exact h b _ (by omega)) hd).mono hn
    apply u.bound ⟨_,ht x⟩
    intro v hv hx
    by_cases e : ∀ i, v (some i) < p.val^m
    · obtain ⟨b,k,rfl⟩ := box v e
      funext g
      rw [constant (u.symbol _ hx),u.op_box b k hx]
      exact h b k (by simpa using hv)
    · push Not at e
      obtain ⟨i,hi⟩ := e
      exact u.overflow v i hi hx hp


lemma moment_surj :
    Function.Surjective (fun (x : G → V) b => u.moment b x) := by
  let f (x : G → V) (b) := u.moment b x
  have inj : Function.Injective f := by
    intro x y e
    apply sub_eq_zero.mp
    apply shallow_zero.mp
    refine u.of_moment hv (x-y) (Nat.zero_le _) (fun b k _ => ?_)
    rw [map_sub,show u.moment b x = _ from congrFun e b, sub_self,smul_zero]
  have eq : Nat.card (G → V) = Nat.card (Box p m I → V) := by
    refine le_antisymm (Nat.card_le_card_of_injective f inj) ?_
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fun,Nat.card_fin]
    exact Nat.pow_le_pow_right Nat.card_pos u.card_lower
  obtain ⟨e⟩ := Finite.card_eq.mp eq
  exact (Finite.injective_iff_surjective_of_equiv e).mp inj


lemma regular_symbol (lift : ∀ k < m, ∀ y : V, p.val • y = 0 → ∃ z, p.val^k • z = y)
    (hn : n < m) (s : (Option I → ℕ) → V)
    (hs : ∀ v, wt v = n → p.val • s v = 0) :
    ∃ x : G → V, Shallow p (regular G V) (n+1) x ∧
      ∀ v, wt v = n → ∀ g, u.op (regular G V) v x g = s v := by
  have prep (b : Box p m I) :
      ∃ z : V,
        (∀ k, n < k + wt (vec b) → p.val^k • z = 0) ∧
        (∀ k, k + wt (vec b) = n → p.val^k • z = s (single none k + vec b)) := by
    rcases le_or_gt (wt (vec b)) n with h|h
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      have w := hs (single none k + vec b) (by simp [hk,add_comm])
      obtain ⟨z,hz⟩ := lift k (by omega) _ w
      refine ⟨z, fun j hj => ?_, fun j hj => by rw [show j=k by omega,hz]⟩
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k+1 ≤ j)
      rw [add_comm,pow_add,pow_succ',mul_nsmul',mul_nsmul',hz,w,smul_zero]
    · exact ⟨0,by simp,fun k hk => by omega⟩
  choose z hi hm using prep
  obtain ⟨x,hx⟩ := u.moment_surj hv z
  replace hx (b) : u.moment b x = z b := congrFun hx b

  have hy := u.of_moment hv x hn (fun b k e => by rw [hx]; exact hi b k e)
  refine ⟨x, hy, fun v e g => ?_⟩
  obtain ⟨b,k,rfl⟩ := box (p := p) (m := m) v (fun i =>
    (le_wt v _).trans_lt (by rw [e]; exact hn.trans (Nat.lt_pow_self p.prop.one_lt)))
  have h' := hy.mono (le_of_eq (congrArg Nat.succ e.symm))
  rw [constant (u.symbol _ h'),u.op_box _ _ h']
  change p.val^k • u.moment b x = _
  rw [hx,hm b k (by simpa using e)]

end

def retract [Fintype G] (a : G →* AddMonoid.End V) (r : V →+ V) : (G → V) →+ V where
  toFun x := ∑ g, a g (r (x g))
  map_zero' := by simp
  map_add' := by simp [Finset.sum_add_distrib]

lemma retract_comm [Fintype G] (r : V →+ V) (g) (x) :
    retract a r (regular G V g x) = a g (retract a r x) := by
  simp only [retract,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,reg]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun i => ?_)
  rw [Equiv.coe_mulLeft,inv_mul_cancel_left,map_mul,end_mul]


structure Cofree (p : Primes) (m : ℕ) (a : G →* AddMonoid.End V) : Prop where
  killed (x : V) : p.val^m • x = 0
  lift : ∀ k < m, ∀ y : V, p.val • y = 0 → ∃ z, p.val^k • z = y
  averaging : ∀ [Fintype G], ∃ r : V →+ V, ∀ x, ∑ g, a g (r (a g⁻¹ x)) = x

theorem lift_symbol [Finite G] [Finite V] (c : Cofree p m a)
    (hn : n < m) (s : (Option I → ℕ) → V)
    (hs : ∀ v, wt v = n → Shallow p a 1 (s v)) :
    ∃ y : V, Shallow p a (n+1) y ∧
      ∀ v, wt v = n → u.op a v y = s v := by
  obtain ⟨x,hx,w⟩ := u.regular_symbol c.killed c.lift hn s
    (fun v e => (shallow_one.mp (hs v e)).1)
  cases nonempty_fintype G
  obtain ⟨r,hr⟩ := c.averaging
  refine ⟨retract a r x, hx.map _ (fun g y => ⟨g,(retract_comm ..).symm⟩),
    fun v e => ?_⟩
  rw [← u.op_map a (retract a r) (retract_comm r)]
  convert hr (s v) using 1
  simp [retract,w v e,(shallow_one.mp (hs v e)).2]


/-- Binary triangular independence. -/
lemma triangular {J : Type*} [Fintype J] {W : AddSubgroup V} [Finite W]
    (cost : J → ℕ) (test : J → AddMonoid.End V)
    (lift : ∀ j, ∃ x ∈ W, test j x ≠ 0 ∧
      ∀ i, cost j ≤ cost i → i ≠ j → test i x = 0) :
    2^Nat.card J ≤ Nat.card W := by
  classical
  choose x hx diag off using lift
  let enc (f : J → Fin 2) : W :=
    ⟨∑ j, (f j).val • x j, W.sum_mem fun j _ => W.nsmul_mem (hx j) _⟩
  rw [← Nat.card_fin 2,← Nat.card_fun]
  refine Nat.card_le_card_of_injective enc (fun f g e => ?_)
  by_contra ne
  obtain ⟨i,hi,max⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun j => f j ≠ g j)) cost (by simpa [Finset.Nonempty] using Function.ne_iff.mp ne)
  have w := congrArg (fun z : W => test i z) e
  simp only [enc,map_sum,map_nsmul] at w
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,Fintype.sum_eq_single i] at w
  · apply (Finset.mem_filter.mp hi).2
    generalize f i = a, g i = b at w ⊢
    fin_cases a <;> fin_cases b <;> simp [diag] at w ⊢
  · intro j e
    by_cases h : f j = g j
    · rw [h,sub_self]
    · rw [off j i (max j (by simpa)) e.symm]; simp


variable [Finite G] [Finite V]

/-- Lift the symbol of x shifted by a given exponent vector b. -/
lemma shift (c : Cofree p m a)
    (b : Option I → ℕ) (h : n + wt b < m)
    {x : V} (hx : Shallow p a (n+1) x) :
    ∃ y, Shallow p a (n + wt b + 1) y ∧
      Shallow p a n (u.op a b y - x) ∧
      ∀ e : Option I → ℕ, wt b ≤ wt e → (wt b = wt e → ∃ i, n + e i < b i) →
        Shallow p a n (u.op a e y) := by
  classical
  let s (v) := if b ≤ v then u.op a (v-b) x else 0
  have hs (v) (hv : wt v = n + wt b) : Shallow p a 1 (s v) := by
    unfold s
    split
    · rename_i le
      apply u.symbol
      have eq : wt (v-b) = n := by
        rw [← add_left_inj (wt b),← wt_add,show v-b+b=v by ext i; exact Nat.sub_add_cancel (le i),hv]
      rwa [eq]
    · exact Shallow.zero
  obtain ⟨y,hy,sy⟩ := u.lift_symbol c h s hs
  have weak (e) (le : wt b ≤ wt e) : Shallow p a (n+1) (u.op a e y) :=
    u.op_shallow _ (hy.mono (by omega))
  refine ⟨y,hy,u.detect ((weak b le_rfl).sub hx) ?_,fun e le ne => ?_⟩

  · intro v hv
    rw [map_sub, ← u.op_add _ _ (by rwa [wt_add,hv]),sy _ (by rw [wt_add,hv])]
    simp [s,show v+b-b=v by ext; simp]
  · rcases le.eq_or_lt with he|lt
    · refine u.detect (weak e le) (fun v hv => ?_)
      have bad : ¬ b ≤ v + e := by
        obtain ⟨i,hi⟩ := ne he
        exact fun h => hi.not_ge ((h i).trans (Nat.add_le_add_right (hv ▸ le_wt v i) _))
      rw [← u.op_add _ _ (by rwa [wt_add,hv,← he]),sy _ (by rw [wt_add,hv,he])]
      simp [s,bad]
    · exact u.op_shallow _ (hy.mono (by omega))


def scale (D d : ℕ) : ℕ := (D+1)*(d+1)

include u in
theorem growth (c : Cofree p m a)
    (f : AddMonoid.End V) (hf : ∀ g x, f (a g x) = a g (f x))
    {D d N : ℕ} (hd : ∃ x, Shallow p a d x ∧ f x ≠ 0)
    (dim : Nat.card I + 1 = D)
    (hn : 0 < n) (h : scale D d * n ≤ N) (hN : N ≤ m) :
    2^(n^D) ≤ Nat.card ((depth p a N).map f) := by
  classical
  have lit : ∃ d, ∃ x, Shallow p a d x ∧ f x ≠ 0 := ⟨_,hd⟩
  obtain ⟨k,hk⟩ : ∃ k, Nat.find lit = k+1 := by
    obtain ⟨x,hx,ne⟩ := Nat.find_spec lit
    exact Nat.exists_eq_succ_of_ne_zero (by intro e; simp [e] at hx; simp [hx] at ne)
  obtain ⟨x,hx,ne⟩ := hk ▸ Nat.find_spec lit
  have kd : k+1 ≤ d := hk ▸ Nat.find_min' lit hd
  have dark (y) (hy : Shallow p a k y) : f y = 0 := by
    by_contra ne
    exact Nat.find_min lit (show k < _ by omega) ⟨_,hy,ne⟩
  let b (i : Option I → Fin n) (t) := (d+1)*(i t).val
  have di : Fintype.card (Option I) = D := by
    simp only [Nat.card_eq_fintype_card] at dim
    rwa [Fintype.card_option]

  rw [show n^D = Nat.card (Option I → Fin n) by
    rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,di]]
  apply triangular (wt ∘ b) (u.op a ∘ b)
  intro j
  have bound : k + wt (b j) < N := by
    have w : wt (b j) ≤ D*((d+1)*n) := by
      simpa only [wt,Finset.sum_const,Finset.card_univ,di,smul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (f := b j) (g := fun _ => (d+1)*n)
          (fun t _ => Nat.mul_le_mul_left _ (j t).isLt.le)
    have : d+1 ≤ (d+1)*n := Nat.le_mul_of_pos_right _ hn
    rw [scale,mul_assoc,add_mul,one_mul] at h
    omega
  obtain ⟨y,hy,w,v⟩ := u.shift c (b j) (bound.trans_le hN) hx
  have commute i : ((u.op a ∘ b) i) (f y) = f (u.op a (b i) y) :=
    (u.op_map a f hf _ _).symm
  refine ⟨f y, ⟨y,hy.mono bound,rfl⟩, ?_,fun i le neq => ?_⟩
  · rw [commute]
    have e := dark _ w
    rw [map_sub,sub_eq_zero] at e
    rwa [e]
  · rw [commute]
    refine dark _ (v _ le (fun eq => ?_))
    have e : ∃ t, (i t).val < (j t).val := by
      by_contra! h
      apply eq.not_lt
      apply Finset.sum_lt_sum (fun t _ => Nat.mul_le_mul_left _ (h t))
      obtain ⟨t,ne⟩ := Function.ne_iff.mp neq
      exact ⟨t,Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left
        ((h t).lt_of_ne (fun e => ne (Fin.ext e.symm))) (by omega)⟩
    obtain ⟨t,ht⟩ := e
    refine ⟨t,?_⟩
    unfold b
    have := Nat.mul_le_mul_left (d+1) (show (i t).val+1 ≤ (j t).val from ht)
    rw [mul_add,mul_one] at this
    omega

end Uniform

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
