module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Rare

/-! # Block entropy and concentration -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Info
open Real Finset

variable {X Y A B C : Type*}

/-- Coordinatewise application over a block indexed by I. -/
def block (I : Type*) (f : X → A) (x : I → X) : I → A := fun i => f (x i)

/-- Variance under uniform sampling. -/
def variance (h : X → ℝ) := avg fun x => (h x - avg h)^2

/-- L¹ deviation of surprise from a target. -/
def deviation (f : X → A) (r : ℝ) := avg fun x => |surprise f x - r|

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

section Mean

omit [Nonempty X] in
theorem variance_nonneg [Nonempty X] (h : X → ℝ) : 0 ≤ variance h :=
  avg_nonneg fun _ => sq_nonneg _

theorem variance_eq (h : X → ℝ) : variance h = avg (fun x => (h x)^2) - (avg h)^2 := by
  simp_rw [variance, sub_sq, avg_add, avg_sub, avg_const, avg_mul_right, avg_mul]
  ring

theorem avg_sq (h : X → ℝ) : (avg h)^2 ≤ avg (fun x => (h x)^2) :=
  sub_nonneg.mp ((variance_nonneg h).trans_eq (variance_eq h))

omit [Nonempty X] in
theorem abs_avg [Nonempty X] (h : X → ℝ) : |avg h| ≤ avg (fun x => |h x|) := by
  refine abs_le.mpr ⟨?_, avg_mono (fun _ => le_abs_self _)⟩
  rw [← avg_neg]
  exact avg_mono fun _ => neg_abs_le _

theorem variance_const (c : ℝ) : variance (fun _ : X => c) = 0 := by
  simp [variance]

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem variance_relabel [Finite X] [Nonempty X]
    [Finite Y] [Nonempty Y] (e : X ≃ Y) (h : Y → ℝ) :
    variance (fun x => h (e x)) = variance h := by
  rw [variance, avg_relabel e h]
  exact avg_relabel e (fun y => (h y - avg h)^2)

theorem variance_prod (h : X → ℝ) (k : Y → ℝ) :
    variance (fun z : X × Y => h z.1 + k z.2) = variance h + variance k := by
  simp only [variance_eq, add_sq, avg_add]
  rw [avg_fst (fun x => (h x)^2), avg_snd (fun y => (k y)^2),
    avg_prod_mul (fun x => 2 * h x), avg_mul, avg_fst, avg_snd]
  ring

end Mean

section Deviation

omit [Nonempty X] in
theorem deviation_nonneg [Nonempty X] (f : X → A) (r : ℝ) : 0 ≤ deviation f r :=
  avg_nonneg fun _ => abs_nonneg _

variable (f : X → A)

theorem deviation_sq : deviation f (shannon f) ^ 2 ≤ variance (surprise f) := by
  unfold deviation
  refine (avg_sq _).trans_eq (avg_congr fun x => ?_)
  rw [sq_abs]
  rfl

theorem shannon_sub_le (r : ℝ) : |shannon f - r| ≤ deviation f r := by
  simpa [shannon, avg_sub, deviation] using abs_avg (fun x => surprise f x - r)

theorem Determines.deviation {f : X → A} {g : X → B} (h : Determines f g) (r : ℝ) :
    Info.deviation f r ≤ Info.deviation g r + given f g := by
  rw [show given f g = shannon f - shannon g from by rw [h.chain]; ring]
  unfold shannon Info.deviation
  rw [← avg_sub, ← avg_add]
  refine avg_mono fun x => ?_
  rw [add_comm]
  exact (abs_sub_le (surprise f x) (surprise g x) r).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr (h.surprise_le x))])

theorem deviation_both (g : X → B) (r : ℝ) :
    deviation (both f g) r ≤ deviation f r + given g f := by
  refine (Determines.left.deviation r).trans_eq ?_
  congr 1
  have h : Determines (both f g) f := .left
  have e := h.chain
  rw [shannon_swap f g, chain] at e
  exact (add_right_cancel e).symm

theorem deviation_shift (r s : ℝ) : deviation f r ≤ deviation f s + |s-r| := by
  unfold deviation
  rw [← avg_const (X:=X) |s-r|, ← avg_add]
  exact avg_mono fun _ => abs_sub_le _ _ _

end Deviation

section Pi

variable {I : Type*} [Fintype I] {Z : I → Type*} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]

theorem avg_eval (i : I) (h : Z i → ℝ) :
    avg (fun z : ∀ i, Z i => h (z i)) = avg h := by
  classical
  exact (avg_relabel (Equiv.piSplitAt i Z) (fun z => h z.1)).trans (avg_fst h)

theorem avg_eval_mul {i j : I} (hne : i ≠ j) (h : Z i → ℝ) (k : Z j → ℝ) :
    avg (fun z : ∀ i, Z i => h (z i) * k (z j)) = avg h * avg k := by
  classical
  let k' (y : ∀ j : { j // j ≠ i }, Z j.val) := k (y ⟨j,hne.symm⟩)
  have e : avg k' = avg k :=
    avg_eval (Z := fun j : { j // j ≠ i } => Z j.val) ⟨j,hne.symm⟩ k
  refine (avg_relabel (Equiv.piSplitAt i Z) (fun z => h z.1 * k' z.2)).trans ?_
  rw [avg_prod_mul,e]

theorem avg_pi_sum (h : ∀ i, Z i → ℝ) :
    avg (fun z : ∀ i, Z i => ∑ i, h i (z i)) = ∑ i, avg (h i) := by
  rw [avg_sum]
  exact sum_congr rfl (fun i _ => avg_eval i _)

theorem variance_pi_sum (h : ∀ i, Z i → ℝ) :
    variance (fun z : ∀ i, Z i => ∑ i, h i (z i)) = ∑ i, variance (h i) := by
  rw [variance, avg_pi_sum]
  simp_rw [← sum_sub_distrib, sq, sum_mul, mul_sum]
  rw [avg_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [avg_sum, sum_eq_single_of_mem i (mem_univ _)]
  · simp_rw [← sq]
    exact avg_eval i (fun a => (h i a - avg (h i))^2)
  · intro j _ hne
    rw [avg_eval_mul hne.symm (fun a => h i a - avg (h i)) (fun b => h j b - avg (h j)),
      avg_sub, avg_const, sub_self, zero_mul]

omit [∀ i, Nonempty (Z i)] in
theorem prob_pi [∀ i, Nonempty (Z i)] (p : ∀ i, Z i → Prop) :
    prob (fun z : ∀ i, Z i => ∀ i, p i (z i)) = ∏ i, prob (p i) := by
  let e : { z : ∀ i, Z i // ∀ i, p i (z i) } ≃ (∀ i, { x // p i x }) := {
    toFun z i := ⟨z.val i, z.prop i⟩
    invFun y := ⟨fun i => (y i).val, fun i => (y i).prop⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  simp_rw [prob_eq_card]
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod,
    prod_div_distrib]

variable {L : I → Type*} (f : ∀ i, Z i → L i)

theorem mass_pi (a : ∀ i, L i) :
    mass (fun z : ∀ i, Z i => fun i => f i (z i)) a = ∏ i, mass (f i) (a i) := by
  unfold mass
  rw [← prob_pi (fun i x => f i x = a i)]
  exact prob_congr fun _ => funext_iff

theorem surprise_pi (z : ∀ i, Z i) :
    surprise (fun z : ∀ i, Z i => fun i => f i (z i)) z = ∑ i, surprise (f i) (z i) := by
  unfold surprise
  rw [mass_pi, log_prod, sum_neg_distrib]
  exact fun _ _ => (mass_pos _ _).ne'

theorem shannon_pi_map :
    shannon (fun z : ∀ i, Z i => fun i => f i (z i)) = ∑ i, shannon (f i) := by
  unfold shannon
  rw [funext (surprise_pi f), avg_pi_sum (fun i => surprise (f i))]

end Pi

section Block

omit [Finite X] [Nonempty X] in section

theorem block_apply [Finite X] [Nonempty X] (I : Type*) [Finite I]
    (f : X → A) (z : I → X) (i : I) : block I f z i = f (z i) := rfl

theorem block_id [Finite X] [Nonempty X] (I : Type*) [Finite I] :
    block I (@id X) = id := rfl

theorem Determines.block [Finite X] [Nonempty X]
    {f : X → A} {g : X → B} (h : Determines f g) (I : Type*) :
    Determines (block I f) (block I g) :=
  fun _ _ e => funext fun i => h (congrFun e i)

end

variable (I : Type*) [Finite I] (f : X → A)

theorem bits_pow (X : Type*) : bits (I → X) = Nat.card I * bits X := by
  rw [bits, Nat.card_fun, Nat.cast_pow, log_pow]
  rfl

theorem shannon_block : shannon (block I f) = Nat.card I * shannon f := by
  cases nonempty_fintype I
  unfold block
  simpa [Nat.card_eq_fintype_card] using
    shannon_pi_map (Z:= fun _ : I => X) (fun _ => f)

theorem variance_block :
    variance (surprise (block I f)) = Nat.card I * variance (surprise f) := by
  cases nonempty_fintype I
  unfold block
  rw [funext (surprise_pi (Z:=fun _ : I => X) (fun _ => f)),
    variance_pi_sum (Z:=fun _ : I => X) (fun _ => surprise f)]
  simp [Nat.card_eq_fintype_card]

theorem deviation_block :
    deviation (block I f) (Nat.card I * shannon f)
      ≤ Real.sqrt (Nat.card I) * Real.sqrt (variance (surprise f)) := by
  rw [← Real.sqrt_mul (by positivity), ← variance_block, ← shannon_block]
  exact Real.le_sqrt_of_sq_le (deviation_sq _)

theorem given_block (g : X → B) :
    given (block I f) (block I g) = Nat.card I * given f g := by
  have h : shannon (both (block I f) (block I g)) = shannon (block I (both f g)) := by
    apply Determines.eq
    · intro x y e
      exact funext fun i => Prod.ext (congrFun (congrArg Prod.fst e) i)
        (congrFun (congrArg Prod.snd e) i)
    · exact (Determines.left.block I).pair (Determines.right.block I)
  rw [given, given, h, shannon_block, shannon_block, mul_sub]

end Block

/-- Balanced label (and an exact equal-fiber presentation).
Slots called Hot (label) and Cold (residual) in preparation for
the application to readings. -/
structure Cell (X : Type) where
  Hot : Type
  Cold : Type
  eqv : X ≃ Hot × Cold

namespace Cell

variable {U V : Type} (p : Cell U)

def label (x : U) := (p.eqv x).1

def resid (x : U) := (p.eqv x).2

def flip : Cell U :=
  ⟨p.Cold, p.Hot, p.eqv.trans (Equiv.prodComm ..)⟩

instance [Nonempty U] : Nonempty p.Hot := (inferInstance : Nonempty U).map p.label

instance [Nonempty U] : Nonempty p.Cold := (inferInstance : Nonempty U).map p.resid

instance [Nonempty U] [Finite U] : Finite p.Hot :=
  Finite.of_surjective p.label (Prod.fst_surjective.comp p.eqv.surjective)

instance [Nonempty U] [Finite U] : Finite p.Cold :=
  Finite.of_surjective p.resid (Prod.snd_surjective.comp p.eqv.surjective)

def pre (e : V ≃ U) : Cell V := ⟨_, _, e.trans p.eqv⟩

def prod (q : Cell V) : Cell (U × V) :=
  ⟨p.Hot × q.Hot, p.Cold × q.Cold,
    (p.eqv.prodCongr q.eqv).trans (Equiv.prodProdProdComm ..)⟩

def full (U : Type) : Cell U := ⟨U, Unit, (Equiv.prodPUnit U).symm⟩

def pow (I : Type) : Cell (I → U) :=
  ⟨I → p.Hot, I → p.Cold,
    ((Equiv.refl I).arrowCongr p.eqv).trans (Equiv.arrowProdEquivProdArrow ..)⟩

/-- Swap the residual with a fresh copy. -/
def exchange : Equiv.Perm (U × p.Cold) where
  toFun z := (p.eqv.symm (p.label z.1, z.2), p.resid z.1)
  invFun z := (p.eqv.symm (p.label z.1, z.2), p.resid z.1)
  left_inv _ := by simp [label,resid]
  right_inv _ := by simp [label,resid]

@[simp] theorem exchange_label (z) : p.label (p.exchange z).1 = p.label z.1 := by
  simp [exchange,label]

theorem involutive : Function.Involutive p.exchange := p.exchange.left_inv

variable [Finite U] [Nonempty U]

theorem sizes : bits U = bits p.Hot + bits p.Cold :=
  (bits_congr p.eqv).trans (bits_prod ..)

theorem mass_label (a) : mass p.label a = (Nat.card p.Hot : ℝ)⁻¹ :=
  (congrFun (mass_relabel p.eqv Prod.fst) a).trans ((mass_fst id a).trans (prob_single a))

theorem surprise_label (x) : surprise p.label x = bits p.Hot := by
  simp [surprise,p.mass_label,bits]

theorem shannon_label : shannon p.label = bits p.Hot :=
  shannon_split p.eqv

theorem deviation_label (r) : deviation p.label r = |bits p.Hot - r| := by
  simp [deviation,p.surprise_label]

end Cell

section Involution

/-- Prune an involution, keeping the swaps internal to fibers. -/
private def involPrune (e : Equiv.Perm X) (f : X → A) (x : X) : X :=
  by classical exact if f (e x) = f x then e x else x

omit [Finite X] [Nonempty X] in
private theorem prune_involutive [Finite X] [Nonempty X]
    {e : Equiv.Perm X} (h : Function.Involutive e) (f : X → A) :
    Function.Involutive (involPrune e f) := by
  classical
  intro x
  by_cases h' : f (e x) = f x
  · simp [involPrune, h', h x]
  · simp [involPrune, h']

/-- An involution preserving a label g that decodes f well, is close to
a permutation also preserving f. -/
theorem exists_prune (e : Equiv.Perm X) (he : Function.Involutive e)
    (g : X → B) (hg : ∀ x, g (e x) = g x) (f : X → A) :
    ∃ τ : Equiv.Perm X, (∀ x, f (τ x) = f x) ∧
      prob (fun x => e x ≠ τ x) ≤ 2 * miss f g := by
  classical
  refine ⟨⟨_, _, prune_involutive he f, prune_involutive he f⟩, fun x => ?_, ?_⟩
  · change f (involPrune e f x) = f x
    by_cases h : f (e x) = f x <;> simp [involPrune,h]
  obtain ⟨p,h,hp⟩ := exists_miss f g
  rw [← hp, two_mul]
  calc
    _ ≤ prob (fun x => p (e x) ∨ p x) := by
      refine prob_mono fun x hx => ?_
      by_contra! hh
      exact hx (by simp [involPrune, h hh.1 hh.2 (hg x)])

    _ ≤ _ := (prob_or_le _ _).trans_eq (by rw [prob_relabel])

theorem Cell.exists_exchange_approx {U : Type} [Finite U] [Nonempty U]
    (p : Cell U) (f : U → A) :
    ∃ τ : Equiv.Perm (U × p.Cold), (∀ x, f (τ x).1 = f x.1) ∧
      prob (fun x => p.exchange x ≠ τ x) ≤ 2 * miss f p.label := by
  rw [← miss_fst (Y:=p.Cold) f p.label]
  exact exists_prune p.exchange p.involutive _ p.exchange_label (fun x => f x.1)

end Involution
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info
