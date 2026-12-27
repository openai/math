module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Uniform.Moments

/-!
# Thin fibers and a regularizer

Suppose a uniform-group module has fewer than 2^(N*N) vectors to depth 2N.
Then symbols restricted to any pair of letters satisfy rigid identities:
for K=K(N), X^(2K)Y^K = X^K Y^(2K) on symbols.
Proof: line sequences are finite state. A first branch in the middle
would give a triangular array of translates. Then periodicity by pigeonhole.

From the identity we build a single operator z controlling depths in three letters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


namespace Uniform

def period (N : ℕ) := (2*N+1) * (2^(N*N)).factorial

lemma period_pos (N) : 0 < period N := Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)

variable {V : Type*} [AddCommGroup V] {N : ℕ}

private lemma line (s : ℕ → V) (W : AddSubgroup V) [Finite W]
    (test : ℕ → ℕ → AddMonoid.End V)
    (thin : Nat.card W < 2^(N*N))
    (windows : ∀ k < N, ∀ i, i+N+k ≤ 3*period N →
      ∃ x ∈ W, (∀ j < N, test k j x = s (i+j)) ∧
        ∀ k' > k, ∀ j < N, test k' j x = 0) :
    s (period N) = s (2*period N) := by
  let B := 2^(N*N)
  have hN : 0 < N := by
    by_contra! h; interval_cases N
    simp at thin; exact Nat.card_pos.ne' thin
  have L : 2*N ≤ period N :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

  have bnd : B ≤ period N :=
    (Nat.self_le_factorial B).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have rep (i : Fin B) : ∃ x : W, ∀ j < N, test 0 j x = s (i.val+j) := by
    obtain ⟨x,h,w,_⟩ := windows 0 hN i.val (by omega)
    exact ⟨⟨x,h⟩,w⟩
  choose f hf using rep
  obtain ⟨a,b,lt,eq⟩ : ∃ a b : Fin B, a < b ∧ f a = f b := by
    by_contra! h
    apply thin.not_ge
    rw [show 2^(N*N) = Nat.card (Fin B) by rw [Nat.card_fin]]
    apply Nat.card_le_card_of_injective f
    intro i j e
    exact le_antisymm (le_of_not_gt (fun he => h _ _ he e.symm))
      (le_of_not_gt (fun he => h _ _ he e))
  let d := b.val - a.val
  have prop (i) (lo : a.val ≤ i) (hi : i+d ≤ 2*period N) : s i = s (i+d) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i < a.val + N
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
        rw [show a.val+j+d=b.val+j by omega, ← hf a j (by omega),
          ← hf b j (by omega),eq]
      by_contra ne
      apply thin.not_ge
      rw [show N*N = Nat.card (Fin N × Fin N) by simp]
      apply triangular (cost := fun p => p.1.val*N + N - p.2.val)
        (test := fun p => test p.1.val p.2.val)

      rintro ⟨k,j⟩
      obtain ⟨x,xw,wx,hx⟩ := windows k k.isLt (i-j.val) (by omega)
      obtain ⟨y,yw,wy,hy⟩ := windows k k.isLt (i-j.val+d) (by omega)
      simp only
      refine ⟨x-y,W.sub_mem xw yw, ?_, ?_⟩
      · rw [map_sub,wx _ j.isLt,wy _ j.isLt,add_right_comm _ d,
          Nat.sub_add_cancel (by omega)]
        exact sub_ne_zero.mpr ne
      · rintro ⟨l,z⟩ le neq
        dsimp at le ⊢
        rw [map_sub,sub_eq_zero]
        rcases lt_trichotomy k.val l.val with hkl|hkl|hkl
        · rw [hx l hkl _ z.isLt,hy l hkl _ z.isLt]
        · obtain rfl := Fin.ext hkl
          have : z.val < j.val := by
            have : z.val ≠ j.val := fun h => neq (by rw [Fin.ext h])
            omega
          rw [wx _ z.isLt,wy _ z.isLt,add_right_comm _ d]
          exact ih _ (by omega) (by omega) (by omega)
        · have t := Nat.mul_le_mul_right N (show l.val+1 ≤ k.val by omega)
          rw [add_mul,one_mul] at t
          omega
  have pp (n) (h : d*n ≤ period N) : s (period N) = s (period N + d*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ] at h ⊢
      exact (ih (by omega)).trans (by rw [← add_assoc]; exact prop _ (by omega) (by omega))
  obtain ⟨n,hn⟩ : d ∣ period N := dvd_mul_of_dvd_right
    (Nat.dvd_factorial (by omega) (by omega : d ≤ B)) _
  simpa [← hn,two_mul] using pp n (le_of_eq hn.symm)


variable {p : Primes} {m : ℕ} {G I : Type*} [Group G] [Fintype I]
  (u : Uniform p m G I) {a : G →* AddMonoid.End V}

structure Thin (p : Primes) (a : G →* AddMonoid.End V) (Y : AddSubgroup V) (N : ℕ) :
    Prop where
  stable : ∀ g, ∀ x ∈ Y, a g x ∈ Y
  small : Nat.card ↥(Y ⊓ depth p a (2*N)) < 2^(N*N)

omit [Fintype I] in
lemma single_add (i : I) (k l) : single i (k+l) = single i k + single i l := by
  ext j; by_cases e : i = j <;> simp [single,e]

variable {Y : AddSubgroup V} {x : V}

lemma pair [Finite V] (t : Thin p a Y N) (i j : Option I)
    (v : Option I → ℕ) (hy : x ∈ Y)
    (h : Shallow p a (wt v + 3*period N + 1) x) :
    let A := single i (period N)
    let B := single j (period N)
    u.op a (v+A+B+B) x = u.op a (v+A+A+B) x := by
  let pair k l := single i k + single j (l-k)
  have deg k l (le : k ≤ l) : wt (pair k l) = l := by simp [pair]; omega
  let M := 3*period N
  let s k := u.op a (pair k M + v) x
  dsimp only
  suffices s (period N) = s (2*period N) by
    dsimp [s,pair] at this
    rw [show M-period N=period N+period N by omega,
      show M-2*period N=period N by omega,two_mul,single_add,single_add] at this
    convert this using 3 <;> ac_rfl

  apply line s _ (fun k z => u.op a (pair z (N+k))) t.small
  intro k hk z hz
  let w := pair z (M-(N+k)) + v
  have dw : wt w = M-(N+k) + wt v := by rw [wt_add,deg _ _ (by omega)]
  have sh : Shallow p a (N+k+1) (u.op a w x) :=
    u.op_shallow _ (h.mono (by omega))
  refine ⟨_, ⟨u.op_mem _ t.stable w hy, sh.mono (by omega)⟩, fun r hr => ?_, ?_⟩
  · have e : pair (z+r) M + v = pair r (N+k) + w := by
      dsimp [w,pair]
      rw [show M-(z+r)=N+k-r+(M-(N+k)-z) by omega,single_add,single_add]
      ac_rfl
    rw [← u.op_add _ _ (h.mono (by rw [wt_add,deg _ _ (by omega)]; omega)),← e]
  · intro k' hk' r hr
    exact shallow_zero.mp (u.op_shallow _ (sh.mono (by rw [deg _ _ (by omega)];omega)))


/-- Three-letter regularizer, chosen to be nonzero projectively when nonzero
coordinates agree. -/
def z (a : G →* AddMonoid.End V) (N : ℕ) (i j l : Option I) : AddMonoid.End V :=
  let A := single i (period N)
  let B := single j (period N)
  let C := single l (period N)
  let F := u.op a
  F (A+A+A) + F (B+B+B) + F (C+C+C) - F (A+A+B) - F (B+B+C) - F (C+C+A) +
    F (A+B+C)

variable (N) (i j l : Option I)

lemma rotate : u.z a N i j l = u.z a N j l i := by
  dsimp only [z]
  rw [add_assoc (single i _) (single j _),add_comm (single i _) (_ + _)]
  abel

lemma z_shallow {n} (h : Shallow p a (n+1) x) :
    Shallow p a n (u.z a N i j l x) := by
  have := period_pos N
  simp only [z,end_add,end_sub]
  repeat' first | apply Shallow.add | apply Shallow.sub
  all_goals exact u.op_shallow _ (h.mono (by simp; omega))

lemma z_comm (f : AddMonoid.End V) (hf : ∀ g y, f (a g y) = a g (f y)) (x) :
    f (u.z a N i j l x) = u.z a N i j l (f x) := by
  have w (v) : f (u.op a v x) = u.op a v (f x) := u.op_map a f hf v x
  simp only [z,end_add,end_sub,map_add,map_sub,w]


variable {N}

lemma z_first [Finite V] (t : Thin p a Y N) (hy : x ∈ Y) (hz : u.z a N i j l x = 0)
    (v : Option I → ℕ) (h : Shallow p a (wt v + 4*period N+1) x) :
    u.op a (v + single i (4*period N)) x = 0 := by
  let A := single i (period N)
  let B := single j (period N)
  let C := single l (period N)
  let F w := u.op a (v+A) (u.op a w x)
  have eq := congrArg (u.op a (v+A)) hz
  simp only [z,end_add,end_sub,map_add,map_sub,map_zero] at eq
  change F (A+A+A) + F (B+B+B) + F (C+C+C) - F (A+A+B) - F (B+B+C) -
    F (C+C+A) + F (A+B+C) = 0 at eq
  have de (w) (hw : wt w = 3*period N) : F w = u.op a (v+A+w) x :=
    (u.op_add _ _ (h.mono (by simp [A,hw]; omega))).symm
  have pass (z r : Option I) :
      let Z := single z (period N)
      let R := single r (period N)
      F (Z+Z+R) = F (A+Z+R) := by
    dsimp only
    rw [de _ (by simp; omega), de _ (by simp [A]; omega)]
    have e := u.pair t i z (v + single r (period N)) hy
      (h.mono (by simp; omega))
    dsimp only at e
    unfold A
    convert e using 3 <;> ac_rfl

  have e₁ : F (B+B+B) = F (A+A+B) := by
    trans F (A+B+B)
    · exact pass j j
    rw [show A+B+B=B+B+A by ac_rfl,show A+A+B=A+B+A by ac_rfl]
    exact pass j i
  have e₂ : F (C+C+C) = F (C+C+A) := by
    rw [show C+C+A=A+C+C by ac_rfl]
    exact pass l l
  have e₃ : F (B+B+C) = F (A+B+C) := pass j l
  rw [e₁,e₂,e₃] at eq
  have w : F (A+A+A) = 0 := by rw [← eq]; abel
  rw [de _ (by simp [A]; omega)] at w
  rwa [show 4*period N = period N + (period N + period N + period N) by omega,
    single_add,single_add,single_add,← add_assoc v]


lemma z_bound [Finite V] (t : Thin p a Y N) (hy : x ∈ Y)
    (hz : u.z a N i j l x = 0)
    (other : ∀ k, k ≠ i → k ≠ j → k ≠ l → u.letter a k x = 0)
    (ex : ∃ n, Shallow p a n x) :
    Shallow p a ((Nat.card I+1) * (4*period N)) x := by
  apply u.bound ex
  intro v hv h
  obtain ⟨k,hk⟩ : ∃ k, 4*period N ≤ v k := by
    by_contra! w
    apply hv.not_gt
    simpa [wt,Nat.card_eq_fintype_card] using Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty : (Finset.univ : Finset (Option I)).Nonempty) (fun k _ => w k)
  have kill (b c) (e : u.z a N k b c x = 0) : u.op a v x = 0 := by
    obtain ⟨v',rfl⟩ := exists_add_of_le (single_le hk)
    rw [add_comm]
    exact u.z_first k b c t hy e v' (h.mono (by simp; omega))
  by_cases hi : k = i
  · exact kill j l (by rw [hi,hz])
  rw [u.rotate] at hz
  by_cases hj : k = j
  · exact kill l i (by rw [hj,hz])
  rw [u.rotate] at hz
  by_cases hl : k = l
  · exact kill i j (by rw [hl,hz])
  obtain ⟨w,e⟩ := exists_add_of_le (single_le (show 1 ≤ v k by have := period_pos N; omega))
  rw [add_comm] at e; subst v
  rw [u.op_add _ _ h,op_single,pow_one,other _ hi hj hl,map_zero]


/-- Counting fibers by differences. -/
lemma card_fiber [Finite V] {T : Type*} [Finite T]
    (S K : AddSubgroup V) (f : S → T)
    (h : ∀ x y : S, f x = f y → x.val - y.val ∈ K) :
    Nat.card S ≤ Nat.card T * Nat.card K := by
  let g := Function.invFun f
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun x =>
    (f x, ⟨x.val - (g (f x)).val, h _ _ (Function.invFun_eq ⟨x,rfl⟩).symm⟩)) ?_
  intro x y e
  simp only [Prod.mk.injEq,Subtype.mk.injEq] at e
  rw [e.1,sub_left_inj] at e
  exact Subtype.ext e.2

def capacity (b d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => capacity b d n ^ d * b

include u in
lemma card_depth [Finite V] {b : ℕ} (h : Nat.card (depth p a 1) ≤ b) (n) :
    Nat.card (depth p a n) ≤ capacity b (Nat.card I+1) n := by
  induction n with
  | zero => simp [depth,capacity]
  | succ n ih =>
    let f (x : depth p a (n+1)) (k) : depth p a n :=
      ⟨u.letter a k x,u.letter_shallow k x.property⟩
    refine (card_fiber _ (depth p a 1) f ?_).trans ?_
    swap
    · rw [Nat.card_fun,show Nat.card (Option I) = Nat.card I+1 by simp [Nat.card_eq_fintype_card],capacity]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left ih _) h
    · intro x y e
      apply u.shallow_step.mpr
      intro k; rw [map_sub,shallow_zero,sub_eq_zero]
      exact congrArg Subtype.val (congrFun e k)


/-- Cost of cutting to the kernel inside f(depth n). -/
lemma z_cost [Finite V] (f : AddMonoid.End V) (hf : ∀ g y, f (a g y) = a g (f y))
    (n : ℕ) :
    Nat.card ((depth p a n).map f) ≤
      Nat.card ↥((depth p a n).map f ⊓ (u.z a N i j l).ker) ^ n := by
  let Z := u.z a N i j l
  let M k := (depth p a k).map f
  let L := M n ⊓ Z.ker
  suffices ∀ k ≤ n, Nat.card (M k) ≤ Nat.card L ^ k from this n le_rfl
  intro k hk
  induction k with
  | zero => simp [M,depth]
  | succ k ih =>
    have mem (x) (h : x ∈ M (k+1)) : Z x ∈ M k := by
      obtain ⟨y,hy,rfl⟩ := h
      exact ⟨_,u.z_shallow _ i j l hy,u.z_comm _ _ _ _ f hf y⟩
    have le : M (k+1) ≤ M n := AddSubgroup.map_mono (depth_mono hk)
    rw [pow_succ]
    refine (card_fiber _ L (fun x => (⟨_,mem _ x.property⟩ : M k)) ?_).trans
      (Nat.mul_le_mul_right _ (ih (by omega)))
    intro x y e
    refine ⟨le ((M _).sub_mem x.property y.property), ?_⟩
    show Z _ = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val e

end Uniform

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
