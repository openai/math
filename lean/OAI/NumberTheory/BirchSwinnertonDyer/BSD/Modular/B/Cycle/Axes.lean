module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Cycle.Cycle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo

/-!
# Tools for finite chains and crossed homomorphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Cycle

open Nat (Primes)

open Function Common

variable {p : Primes}

/-- Inverse cyclotomic. -/
def ψ : Gq p →ₜ* ℤ_[p] where
  toFun g := χ g⁻¹
  map_one' := by simp
  map_mul' := by simp [mul_comm]
  continuous_toFun := χ.continuous.comp continuous_inv

lemma cancel (g : Gq p) : χ g * ψ g = 1 := by
  change χ g * χ _ = _
  rw [← map_mul,mul_inv_cancel,map_one]

local notation "π" => algebraMap ℤ_[p] (ZMod p)

def Doubles (p : Primes) : Prop :=
  ∀ g : Gq p, algebraMap ℤ_[p] (ZMod p) (ψ g) = algebraMap ℤ_[p] (ZMod p) (χ g)

lemma psi_detect (hn : ¬ Doubles p) :
    ∃ x : Fin 2 → Gq p, ∀ y ∈ crosses (ψ (p:=p)) (ZMod p), (∀ i, y (x i) = 0) → ∀ g, y g = 0 := by
  obtain ⟨g,hg⟩ := not_forall.mp hn
  let H := crosses (ψ (p:=p)) (ZMod p)
  have h : Nat.card H = p.val ^ 2 := crosses_other _ hg
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ p.2.ne_zero)
  let f (x : Gq p) : H →+ ZMod p := ⟨⟨fun y => y.val x,rfl⟩,fun _ _ => rfl⟩

  obtain ⟨x,hx⟩ := cut (fun y : H => ∀ g, y.val g = 0) (fun _ => rfl) (fun _ => f)
    (fun _ _ => id) h.le
  exact ⟨x,fun y hy => hx ⟨y,hy⟩⟩

variable (odd : (2 : ZMod p) ≠ 0)

include odd in
lemma x_card : Nat.card (X p) = p.val ^ 2 := by
  obtain ⟨g,-,hg⟩ := cyc_Iq_surjective p (-1)
  refine crosses_other 1 (g:=g) ?_
  change π 1 ≠ π (cyc ℚ_[p] p g)
  rw [hg,Units.val_neg,Units.val_one,map_neg,map_one]
  intro h
  apply odd
  linear_combination h

include odd in
lemma expand (A : Axes p) (z : X p) (g : Gq p) :
    z.val g = A.a.val g * z.val A.s + A.b.val g * z.val A.t := by
  let f (x : ZMod p × ZMod p) := x.1.val • A.a + x.2.val • A.b
  have eq x h : (f x).val h = x.1*A.a.val h + x.2*A.b.val h := by
    change x.1.val • A.a.val h + x.2.val • A.b.val h = _
    simp
  let u (z : X p) := (z.val A.s,z.val A.t)
  have left : LeftInverse u f := fun x => Prod.ext
    (by simp [u,eq,A.as_one,A.bs_zero]) (by simp [u,eq,A.at_zero,A.bt_one])
  have : Finite (X p) := Nat.finite_of_card_ne_zero (by rw [x_card odd]; exact pow_ne_zero _ p.2.ne_zero)
  have onto : Surjective f := (Nat.bijective_iff_injective_and_card f |>.mpr
    ⟨left.injective,by rw [Nat.card_prod,(cyclic_mod p).card,x_card odd,pow_two]⟩).2
  obtain ⟨x,rfl⟩ := onto z
  simp [eq,A.as_one,A.bs_zero,A.at_zero,A.bt_one,mul_comm]

/-- δ ≡ (1 - χ⁻²)/p when χ⁻¹ ≡ χ. -/
def Tuned (a : X p) : Prop :=
  Doubles p → ∀ g : Gq p, ∃ z : ℤ_[p], π z = a.val g ∧ ψ g = χ g * (1 - p.val*z)

include odd in
lemma tuned : ∃ a : X p, a ≠ 0 ∧ Tuned a := by
  by_cases dbl : Doubles p
  swap
  · have : Nontrivial (X p) := by
      by_contra! h
      have e : 1 < Nat.card (X p) := by rw [x_card odd]; exact one_lt_pow₀ p.2.one_lt (by decide)
      rw [Nat.card_unique] at e; omega
    obtain ⟨x,hx⟩ := exists_ne (0 : X p)
    exact ⟨x,hx,fun h => (dbl h).elim⟩
  have dne : (p.val : ℤ_[p]) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have d (g : Gq p) : (p.val : ℤ_[p]) ∣ 1 - ψ g ^ 2 := by
    rw [← PadicInt.norm_lt_one_iff_dvd,← red_eq_zero,map_sub,map_one,map_pow,pow_two]
    nth_rw 1 [dbl]
    rw [← map_mul,cancel,map_one,sub_self]
  choose f hf using d
  have c : Continuous f := by
    have c : Continuous (fun x : ℤ_[p] => (p.val : ℤ_[p]) * x) := by fun_prop
    apply (c.isClosedEmbedding (mul_right_injective₀ dne)).isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, ← hf]
    fun_prop
  have mul (g h : Gq p) : f (g*h) = f g + f h - p.val * f g * f h := by
    apply mul_left_cancel₀ dne
    rw [← hf,map_mul]

    linear_combination hf g * ψ h ^ 2 + (1 - p.val*f g) * hf h
  let a : X p := ⟨fun g => π (f g), (continuous_algebraMap ..).comp c,
    by intros; simp [mul]⟩
  refine ⟨a,?_,fun _ g => ⟨f g,rfl,?_⟩⟩
  · have u : IsUnit (1 + (p.val : ℤ_[p])) := by
      rw [PadicInt.isUnit_iff]
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
      rw [← red_eq_zero]; simp
    obtain ⟨σ,-,e⟩ := cyc_Iq_surjective p u.unit
    have g : ψ σ⁻¹ = 1 + p.val := by
      change (cyc ℚ_[p] p σ⁻¹⁻¹).val = _
      rw [inv_inv,e]; rfl
    have v : f σ⁻¹ = -(2 + p.val) := by
      apply mul_left_cancel₀ dne
      rw [← hf,g]; ring
    intro h
    have e : π (f σ⁻¹) = 0 := congrArg (fun z => z.val σ⁻¹) h
    simp [v,map_ofNat,odd] at e
  · rw [← hf,sub_sub_cancel,pow_two,← mul_assoc,cancel,one_mul]

include odd in
lemma axes : ∃ A : Axes p, Tuned A.a := by
  have pow (x : X p) g (n : ℕ) : x.val (g^n) = n * x.val g := by
    induction n with
    | zero => simpa using plus x 1 1
    | succ n ih => rw [pow_succ,plus,ih,Nat.cast_succ,add_mul,one_mul]
  have one (x : X p) (nx : x ≠ 0) : ∃ g, x.val g = 1 := by
    obtain ⟨g,h⟩ : ∃ g, x.val g ≠ 0 := not_forall.mp (fun h => nx (Subtype.ext (funext h)))
    exact ⟨g ^ (x.val g)⁻¹.val, by rw [pow,ZMod.natCast_zmod_val, inv_mul_cancel₀ h]⟩
  obtain ⟨a,na,tune⟩ := tuned odd
  obtain ⟨s,hs⟩ := one a na
  obtain ⟨b,hb,nb⟩ : ∃ b : X p, b.val s = 0 ∧ b ≠ 0 := by
    by_contra! h
    let e : X p →+ ZMod p := ⟨⟨fun x => x.val s,rfl⟩, fun _ _ => rfl⟩
    have le := Nat.card_le_card_of_injective e ((injective_iff_map_eq_zero e).mpr h)
    rw [x_card odd,(cyclic_mod p).card,pow_two] at le
    exact not_lt_of_ge le (lt_mul_of_one_lt_left p.2.pos p.2.one_lt)
  obtain ⟨t,ht⟩ := one b nb
  refine ⟨⟨a,b,s,t * s ^ (-a.val t).val,hs,?_,hb,?_⟩,tune⟩
  · simp [plus,pow,hs]
  · simp [plus,pow,hb,ht]

lemma map_probe {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ_[p] M] [Module ℤ_[p] N]
    (u : M →ₗ[ℤ_[p]] N) (c : Chain p) (a : X p) (f : Gq p → M) :
    u (probe c a f) = probe c a (fun g => u (f g)) :=
  run_map c u.toAddMonoidHom (by simp [pulse])

variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R] {c : Chain p} {I J : Ideal R}
    {f : Gq p → R}

lemma relation (a b : X p) (x y : R) (h : run (diff f) c ∈ J)
    (r : ∀ g t, diff f g t + (x * pulse a f g t + y * pulse b f g t) ∈ J) :
    x * probe c a f + y * probe c b f ∈ J := by
  have main (w : Chain p) : run (diff f) w + (x * probe w a f + y * probe w b f) ∈ J := by
    unfold probe
    induction w using FreeAbelianGroup.induction_on with
    | zero => simp
    | of v => rw [run_of, run_of, run_of]; exact r _ _
    | neg v ih =>
      rw [map_neg,map_neg,map_neg,mul_neg,mul_neg,← neg_add, ← neg_add]
      exact neg_mem ih
    | add _ _ h₁ h₂ =>
      rw [map_add,map_add,map_add]
      convert add_mem h₁ h₂ using 1
      ring
  simpa using sub_mem (main c) h

lemma coe_probe (a : X p) (f : Gq p → I) :
    (probe c a f).val = probe c a (fun g => (f g : R)) :=
  map_probe (I.restrictScalars ℤ_[p]).subtype c a f

lemma probe_mem (c : Chain p) (a : X p) (hf : ∀ g, f g ∈ I) : probe c a f ∈ I := by
  rw [← coe_probe a (fun g => (⟨f g,hf g⟩ : I))]
  exact Subtype.property _

private lemma membership (hp : ∀ x ∈ I, (p : R)*x ∈ J) (z : I)
    (h : ∀ u : I →ₗ[ℤ_[p]] ZMod p, (∀ y : I, y.val ∈ J → u y = 0) → u z = 0) :
    z.val ∈ J := by
  refine char_detect (p:=p) (H:=J.toAddSubgroup.comap I.toAddSubgroup.subtype)
    (x:=z) ?_ ?_
  · intro y
    change p.val • y.val ∈ J
    rw [nsmul_eq_mul]
    exact hp _ y.property
  · intro u hu
    refine h { u with map_smul' := ?_ } hu
    intro a y
    let n := (π a).val
    obtain ⟨b,e⟩ : (p.val : ℤ_[p]) ∣ a - n := by
      rw [← PadicInt.norm_lt_one_iff_dvd,← red_eq_zero,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
    rw [sub_eq_iff_eq_add] at e
    change u _ = a • u y
    rw [e,add_smul,add_smul,mul_smul,mul_smul]
    simp only [Nat.cast_smul_eq_nsmul,map_add,map_nsmul]
    simp

variable [Module.Finite ℤ_[p] R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [ContinuousSMul ℤ_[p] R]

private lemma cont (u : I →ₗ[ℤ_[p]] ZMod p) : Continuous u := by
  let M := I.restrictScalars ℤ_[p]
  have := Module.Finite.of_injective M.subtype M.subtype_injective
  have lc := linear_continuous (p:=p) (M:=M) (N:=ZMod p)
  exact lc u

include odd in
lemma expand_mod (A : Axes p) (hp : ∀ x ∈ I, (p : R)*x ∈ J)
    (hf : Continuous f) (mem : ∀ g, f g ∈ I)
    (add : ∀ g h, f (g*h) - (f g + f h) ∈ J) (g : Gq p) :
    f g - ((A.a.val g).val • f A.s + (A.b.val g).val • f A.t) ∈ J := by
  let z (g) : I := ⟨_,mem g⟩
  refine membership hp (z g - ((A.a.val g).val • z A.s + (A.b.val g).val • z A.t)) ?_
  intro u hu
  have law g h : u (z (g*h)) = u (z g) + 1 * u (z h) := by
    rw [one_mul,← sub_eq_zero,← map_add,← map_sub]
    exact hu _ (add g h)
  let y : X p := ⟨_,(cont u).comp (hf.subtype_mk mem), fun g h => by simpa using law g h⟩
  rw [map_sub,map_add,map_nsmul,map_nsmul,sub_eq_zero]
  simpa [y,z] using expand odd A y g

lemma Sharp.mem {A : Axes p} {τ : Gq p} (s : Sharp A c τ)
    (hp : ∀ x ∈ I, (p : R)*x ∈ J)
    (hf : Continuous f) (mem : ∀ g, f g ∈ I)
    (law : ∀ g h, diff f g h ∈ J)
    (ha : probe c A.a f ∈ J) (hb : probe c A.b f ∈ J) (ht : f τ ∈ J)
    (g : Gq p) : f g ∈ J := by
  let z (g) : I := ⟨_,mem g⟩
  refine membership hp (z g) ?_
  intro u hu
  have cross g h : u (z (g*h)) = u (z g) + χ g • u (z h) := by
    rw [← sub_eq_iff_eq_add',← sub_eq_zero,← map_smul,← map_sub,← map_sub]
    exact hu _ (law _ _)
  let y : Y p := ⟨fun g => u (z g),(cont u).comp (hf.subtype_mk mem),cross⟩
  have zero a (h : probe c a f ∈ J) : probe c a y.val = 0 := by
    rw [show y.val = _ from rfl, ← map_probe u c a z]
    apply hu
    rw [coe_probe]
    exact h
  exact congrArg (fun w => w.val g) (s y (zero _ ha) (zero _ hb) (hu _ ht))

lemma detect_pair (A : Axes p) {n : ℕ} (pos : n ≠ 0)
    {f t : Gq p → R} (hf : Continuous f) (ht : Continuous t) :
    ∃ c τ, Sharp A c τ ∧
      (p : R)^n ∣ run (diff f) c ∧ (p : R)^n ∣ run (diff t) c := by
  let I := Ideal.span {(p : R)^n}
  let q := Ideal.Quotient.mkₐ ℤ_[p] I
  have cq : Continuous q := continuous_quot_mk
  have : DiscreteTopology (R ⧸ I) := quot_discrete (Ideal.mem_span_singleton_self _)
  have k : KilledBy (p.val^n) (R ⧸ I) := by
    have : q ((p:R)^n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    intro x
    rw [nsmul_eq_mul,Nat.cast_pow,← map_natCast q p.val,← map_pow,this,zero_mul]
  have : ContinuousSMul ℤ_[p] (R ⧸ I) := by
    apply continuousSMul_of_algebraMap
    simp_rw [show algebraMap ℤ_[p] (R ⧸ I) = q.toRingHom.comp (algebraMap ℤ_[p] R) from
      RingHom.ext (fun _ => (q.commutes _).symm)]
    exact cq.comp (continuous_algebraMap ..)
  let z g := (q (f g),q (t g))
  obtain ⟨c,τ,hc,s⟩ := detect A pos (f:=z) (fun _ => Prod.ext (k _) (k _))
    ((cq.comp hf).prodMk (cq.comp ht))
  have step (φ : (R ⧸ I) × (R ⧸ I) →+ R ⧸ I) (u)
      (e : ∀ g h, φ (diff z g h) = q (diff u g h)) :
      (p : R)^n ∣ run (diff u) c := by
    have v := run_map c φ (f := diff z) (t:=fun g h => q (diff u g h)) e
    rw [hc,map_zero,← run_map c q.toLinearMap.toAddMonoidHom (f:=diff u) (by intros; rfl)] at v
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp v.symm)
  exact ⟨c,τ,s,step (AddMonoidHom.fst ..) f (by simp [z,diff]),
    step (AddMonoidHom.snd ..) t (by simp [z,diff])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Cycle
