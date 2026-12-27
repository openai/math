module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GK.Rows

/-!
# Cost of the flatness steps

We filter a finite abelian group Y (of residual classes) by flatness
of its images at a fixed finite list of disk tests. Each step costs
bounded index by defect digits over the local fixed scope; we assume
index one whenever the step number has a large prime factor (the Hecke
argument). Combined with the final component bound, we get a polynomial
bound on log-cardinality in terms of log-level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace GK
open Auto GF Geo Common Real Filter
open scoped LaurentSeries MatrixGroups

variable {p : Nat.Primes} {S : Scope}

private def hard (M D : ℕ) : Finset ℕ := by
  classical
  exact {d ∈ Finset.range D | 0 < d ∧ ∀ q : Nat.Primes, q.val ∣ d → q.val < M}

private lemma mem_hard {M D d : ℕ} :
    d ∈ hard M D ↔ d < D ∧ 0 < d ∧ ∀ q : Nat.Primes, q.val ∣ d → q.val < M := by
  simp [hard]

private lemma hard_bound {M D k : ℕ} (k0 : 0 < k) (h : D ≤ 2^k) :
    (hard M D).card ≤ k^M := by
  have lt (d : hard M D) (q : ℕ) : d.val.factorization q < k := by
    obtain ⟨hd,hd0,_⟩ := mem_hard.mp d.2
    by_cases hp : q.Prime
    · by_contra! l
      refine hd.not_ge (h.trans ?_)
      calc
        2^k ≤ q^d.val.factorization q := by have := hp.two_le; have := hp.pos; gcongr
        _ ≤ _ := Nat.le_of_dvd hd0 (Nat.ordProj_dvd ..)
    · rwa [Nat.factorization_eq_zero_of_not_prime _ hp]
  have zero (d : hard M D) (q : ℕ) (l : ¬ q < M) : d.val.factorization q = 0 := by
    by_cases hp : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd
        (fun dvd => l ((mem_hard.mp d.2).2.2 ⟨q,hp⟩ dvd))
    · exact Nat.factorization_eq_zero_of_not_prime _ hp
  let code (d : hard M D) (i : Fin M) : Fin k := ⟨_, lt d i.val⟩
  have inj : Function.Injective code := by
    intro a b e
    refine Subtype.ext <| Nat.eq_of_factorization_eq (mem_hard.mp a.2).2.1.ne'
      (mem_hard.mp b.2).2.1.ne' fun q => ?_
    by_cases l : q < M
    · exact congrArg Fin.val (congrFun e ⟨q,l⟩)
    · rw [zero a q l, zero b q l]
  simpa using Fintype.card_le_of_injective _ inj

/-- The condition at step d for every test in a list. -/
def Together (S : Scope) {Y T : Type} [AddCommGroup Y]
    (tests : T → Y →+ Wild p) (d : ℕ) (y : Y) :=
  ∀ i, Flat (S.localGrp p) d (tests i y)

private lemma step_bound (S : Scope) (p : Nat.Primes) (T : Type) [Finite T] :
    ∃ C : ℕ, ∀ (Y : Type) [AddCommGroup Y] [Finite Y] (tests : T → Y →+ Wild p) (d : ℕ),
      0 < d →
      Nat.card {y // Together S tests d y} ≤
        2^C * Nat.card {y // Together S tests (d+1) y} := by
  obtain ⟨D,fd,code⟩ := S.codes p
  obtain ⟨f,hf⟩ := code 1
  refine ⟨Nat.card (T → Fin (2*1) → D), ?_⟩
  intro Y _ _ tests d d0
  let U := {y // Together S tests d y}
  let V := {y // Together S tests (d+1) y}
  let key (x : U) (i : T) := f (x.2 i).choose
  have sub (x y : U) (e : key x = key y) : Together S tests (d+1) (x.val - y.val) := by
    intro i
    have l : (1:ℝ) ≤ (p.val:ℝ)^1 := by simpa using (show (1:ℝ) ≤ p.val by
      exact_mod_cast p.property.pos)
    have hx := (x.2 i).choose_spec
    have hy := (y.2 i).choose_spec
    rw [map_sub]
    apply (hx.sub hy d0).step d0
    rw [norm_p]
    simpa using hf _ _ (fun _ => hx.fixed) (fun _ => hy.fixed) (hx.norm.trans l)
      (hy.norm.trans l) (congrFun e i)
  have : Nonempty U := ⟨0, fun i => by rw [map_zero]; exact .zero d0⟩
  let enc (x : U) : (T → Fin (2*1) → D) × V :=
    (key x, ⟨_, sub x (Function.invFun key (key x)) (Function.invFun_eq ⟨x,rfl⟩).symm⟩)
  have inj : Function.Injective enc := by
    intro x y e
    have h : key x = key y := congrArg Prod.fst e
    exact Subtype.ext (by
      simpa [enc, h] using congrArg Subtype.val (congrArg Prod.snd e))
  refine (Nat.card_le_card_of_injective _ inj).trans ?_
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)

/-- Uniform in n, N, Y and the particular choice of tests. The test type
must be fixed and finite. -/
theorem cost_bound (S : Scope) (p : Nat.Primes) (B K : ℕ) (T : Type) [Finite T] :
    ∀ᶠ n : ℕ in atTop,
      ∀ (N : ℕ) (Y : Type) [AddCommGroup Y] [Finite Y] (tests : T → Y →+ Wild p),
        0 < scale N →
        scale N ^ 2 ≤ 2 ^ (n^2) →
        (∀ x, Together S tests 1 x) →
        (∀ d, 0 < d → ∀ q : Nat.Primes, B ≤ q.val → q.val ∣ d →
          ∀ x, Together S tests d x → Together S tests (d+1) x) →
        Nat.card {x // Together S tests (scale N ^ 2) x} ≤ scale N ^ K →
        Nat.card Y ≤ 2 ^ (n ^ (2*B+4)) := by
  obtain ⟨C,hC⟩ := step_bound S p T
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop C, eventually_ge_atTop K]
    with n n2 nc nk
  intro N Y _ _ tests pos size start free tail
  let c (d : ℕ) := Nat.card {x // Together S tests d x}
  have cost (D : ℕ) (hD : 1 ≤ D) :
      Nat.card Y ≤ 2 ^ (C * (hard B D).card) * c D := by
    induction D, hD using Nat.le_induction with
    | base =>
      apply le_trans _ (Nat.le_mul_of_pos_left (c 1) (by positivity))
      exact Nat.card_le_card_of_injective (fun x => ⟨x,start x⟩)
        (fun _ _ e => congrArg Subtype.val e)
    | succ d hd ih =>
      have mono : hard B d ⊆ hard B (d+1) := by
        intro a ha
        obtain ⟨l,r⟩ := mem_hard.mp ha
        exact mem_hard.mpr ⟨l.trans d.lt_succ_self,r⟩
      apply ih.trans
      by_cases h : ∀ q : Nat.Primes, q.val ∣ d → q.val < B
      · have ss : hard B d ⊂ hard B (d+1) := by
          refine ⟨mono, fun i => ?_⟩
          have := i (mem_hard.mpr ⟨d.lt_succ_self,hd,h⟩)
          exact lt_irrefl _ (mem_hard.mp this).1
        refine (Nat.mul_le_mul_left _ (hC Y tests d hd)).trans ?_
        rw [← mul_assoc, ← pow_add, ← Nat.mul_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left C (Finset.card_lt_card ss)))
      · push Not at h
        obtain ⟨q,dvd,hq⟩ := h
        refine Nat.mul_le_mul ?_ (Nat.card_le_card_of_injective
          (fun x => ⟨x, free d hd q hq dvd _ x.2⟩) ?_)
        · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left C (Finset.card_le_card mono))
        · exact fun _ _ e => Subtype.ext (by have h := congrArg Subtype.val e; exact h)
  have n0 : 0 < n := by omega
  have t : c (scale N ^ 2) ≤ 2 ^ (n ^ 3) := tail.trans <| by
    rw [pow_succ n 2, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.le_self_pow (by decide) _).trans size) _ |>.trans
      (Nat.pow_le_pow_right (by positivity) nk)
  refine (cost _ (pow_pos pos 2)).trans ((Nat.mul_le_mul_left _ t).trans ?_)
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  calc
    _ ≤ n * (n ^ 2) ^ B + n ^ 3 :=
      Nat.add_le_add_right (Nat.mul_le_mul nc (hard_bound (by positivity) size)) _
    _ ≤ n ^ (2*B+3) + n ^ (2*B+3) := by
      rw [← pow_mul, ← pow_succ']
      gcongr <;> omega
    _ ≤ _ := by rw [← two_mul, pow_succ' n (2*B+3)]; gcongr

/-! ### Cost of invariants under a p-group -/

section

variable {P Y : Type} [Group P] [AddCommGroup Y] [Finite Y]
  (kill : ∀ y : Y, p.val • y = 0)
  (ρ : P → Y →+ Y)
  (one : ∀ y, ρ 1 y = y)
  (mul : ∀ g h y, ρ (g*h) y = ρ g (ρ h y))
  (pow : ∀ g, ∃ n : ℕ, ∀ y, ρ (g ^ (p.val ^ n)) y = y)

include kill one mul pow

private lemma sub_zero (K : AddSubgroup Y)
    (hk : ∀ g y, y ∈ K → ρ g y ∈ K)
    (none : ∀ y ∈ K, (∀ g, ρ g y = y) → y = 0) {x : Y} (hx : x ∈ K) : x = 0 := by
  by_contra xn
  let : MulAction P K := {
    smul g z := ⟨ρ g z, hk _ _ z.2⟩
    one_smul z := Subtype.ext (one z)
    mul_smul g h z := Subtype.ext (mul g h z)
  }
  let f := MulAction.toPermHom P K
  have pg : IsPGroup p.val f.range := by
    rintro ⟨_,g,rfl⟩
    obtain ⟨n,e⟩ := pow g
    refine ⟨n, Subtype.ext ?_⟩
    change f g ^ _ = 1
    rw [← map_pow]
    exact Equiv.ext (fun z => Subtype.ext (e z))
  have a : addOrderOf (⟨x,hx⟩ : K) = p.val :=
    addOrderOf_eq_prime (Subtype.ext (kill x)) (fun e => xn (congrArg Subtype.val e))
  have z : 0 ∈ MulAction.fixedPoints f.range K := by
    rintro ⟨_,g,rfl⟩
    exact Subtype.ext (map_zero (ρ g))
  obtain ⟨y,h,n⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point K
    (a ▸ addOrderOf_dvd_natCard _) z
  refine n (Subtype.ext (none y y.2 ?_)).symm
  intro g
  exact congrArg Subtype.val (h ⟨_,g,rfl⟩)

omit kill one mul pow [Finite Y] in
private lemma retract_field {R : Type} [Field R] [Module R Y] (U : Submodule R Y) :
    ∃ r : Y →+ U, ∀ y : U, r y = y := by
  obtain ⟨r,e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  exact ⟨r.toAddMonoidHom, DFunLike.congr_fun e⟩

omit one mul pow [Finite Y] in
private lemma retract (H : AddSubgroup Y) :
    ∃ r : Y →+ H, ∀ y : H, r y = y := by
  let := AddCommGroup.zmodModule kill
  let U := AddSubgroup.toZModSubmodule p.val H
  exact retract_field U

/-- If a group of additive automorphisms acts through a p-group, the cost of taking
invariants is bounded by the number of acting operators. -/
lemma invariant_cost {ι : Type} [Finite ι]
    (code : P → ι) (factors : ∀ g h, code g = code h → ρ g = ρ h) :
    Nat.card Y ≤ Nat.card {y // ∀ g, ρ g y = y} ^ Nat.card ι := by
  let H : AddSubgroup Y := {
    carrier := {y | ∀ g, ρ g y = y}
    zero_mem' g := map_zero _
    add_mem' hx hy g := by rw [map_add, hx g, hy g]
    neg_mem' hx g := by rw [map_neg, hx g]
  }
  obtain ⟨r,hr⟩ := retract kill H
  let f : Y →+ (ι → H) := AddMonoidHom.pi (fun i => r.comp (ρ (Function.invFun code i)))
  have ker (y : Y) : y ∈ f.ker ↔ ∀ g, r (ρ g y) = 0 := by
    constructor
    · intro h g
      rw [← factors _ _ (Function.invFun_eq (f := code) ⟨g,rfl⟩)]
      exact congrFun (show f y = 0 from h) (code g)
    · exact fun h => funext fun i => h _
  suffices Function.Injective f by
    rw [show _ ^ _ = Nat.card (ι → H) by rw [Nat.card_fun]; rfl]
    exact Nat.card_le_card_of_injective _ this
  refine (injective_iff_map_eq_zero _).mpr fun y hy =>
    sub_zero kill ρ one mul pow f.ker ?_ ?_ hy
  · intro g z h
    rw [ker]
    intro g'
    rw [← mul, (ker _).mp h]
  · intro z h fixed
    have k := (ker _).mp h 1
    rw [one] at k
    exact congrArg Subtype.val ((hr ⟨z,fixed⟩).symm.trans k)

end

/-! ### Simple growth estimates -/

lemma level_top (p : Nat.Primes) (M : ℕ) [NeZero M] :
    Tendsto (fun n => M * p.val^(2*n) * p.val) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt)
  intro n
  exact (Nat.pow_le_pow_right p.property.pos (show n ≤ 2*n by omega)).trans
    ((Nat.le_mul_of_pos_left _ (NeZero.pos M)).trans (Nat.le_mul_of_pos_right _ p.property.pos))

lemma level_bound (p : Nat.Primes) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, scale (M * p.val^(2*n) * p.val) ^ 2 ≤ 2 ^ (n^2) := by
  let C := (M * p.val^2 * p.val)^(6*2)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop C] with n n1 cn
  calc
    _ ≤ C ^ n := by
      rw [scale, ← pow_mul, show C ^ n = ((M * p.val^2 * p.val)^n)^(6*2) from
        pow_right_comm _ _ _, mul_pow _ _ n, mul_pow _ _ n, ← pow_mul]
      exact Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by omega) M) le_rfl)
          (Nat.le_self_pow (by omega) _)) _
    _ ≤ (2^n)^n := Nat.pow_le_pow_left (cn.trans Nat.lt_two_pow_self.le) n
    _ = _ := by rw [← pow_mul, sq]

lemma growth_gap (p : Nat.Primes) (k D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((2 ^ (n^k)) ^ (p.val^n)) ^ D < (2 : ℕ) ^ (p.val^n * p.val^n) := by
  have l : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have t := (tendsto_pow_const_div_const_pow_of_one_lt k l).const_mul (D : ℝ)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change (_ * (_ / _)) < _ at hn
  rw [← mul_div_assoc, div_lt_one (pow_pos (lt_trans zero_lt_one l) n)] at hn
  rw [← pow_mul, ← pow_mul, mul_comm (p.val^n) D, ← mul_assoc, mul_comm (n^k) D]
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right
    (by exact_mod_cast hn) (pow_pos p.property.pos n))

end GK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
