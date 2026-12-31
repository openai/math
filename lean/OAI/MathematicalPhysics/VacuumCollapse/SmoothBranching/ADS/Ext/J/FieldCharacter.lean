module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldProfile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif

/-!
# Characters and profiles

This file contains algebraic and differential rules for profiles,
characters, support, and baseline regularity.

The regularity predicate `Reg` used at stations doesn't bound
amplitudes, just the price width needed for smoothness. This file
collects elementary closure and composition rules. In particular
it's an algebra; all tensor jet manipulations below can be done
componentwise. We use `difZ` and the generic differential calculus
in `Cal` on such functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Reg
open ZoomCalc
open Filter Set
open scoped ComplexConjugate

variable [Zoom]
variable {X T A R B S : Type} [Prices X] [Arcs X] [Reps X T]
         [Arcs A] [Reps A R] [Arcs B] [Reps B S]
         {f g : X → A} {p : ℝ}

section
variable [Sub X]

theorem of_uniform (h : UniformZ p f) : Reg f := ⟨_, h⟩

theorem suffices_atTop : Reg f ↔ ∀ᶠ p in atTop, UniformZ p f :=
  ⟨fun ⟨_, h⟩ => (eventually_ge_atTop _).mono fun _ => h.mono', fun h => h.exists⟩

theorem eventually (h : Reg f) : ∀ᶠ p in atTop, UniformZ p f := suffices_atTop.mp h

theorem id : Reg (fun x : X => x) := ⟨0, .id⟩

theorem const (a : A) : Reg (fun _ : X => a) := ⟨0, .const a⟩

theorem zero [Zero A] : Reg (0 : X → A) := const 0

theorem cong (hf : Reg f) (h : ∀ x, f x = g x) : Reg g :=
  funext h ▸ hf

theorem join {g : X → B} (hf : Reg f) (hg : Reg g) :
    ∃ p, UniformZ p f ∧ UniformZ p g :=
  (hf.eventually.and hg.eventually).exists

theorem pair {g : X → B} (hf : Reg f) (hg : Reg g) : Reg (fun x => (f x, g x)) :=
  let ⟨_, u, v⟩ := hf.join hg
  ⟨_, u.pair v⟩

theorem fst {f : X → A × B} (hf : Reg f) : Reg (fun x => (f x).1) :=
  let ⟨_, h⟩ := hf; ⟨_, h.fst⟩

theorem snd {f : X → A × B} (hf : Reg f) : Reg (fun x => (f x).2) :=
  let ⟨_, h⟩ := hf; ⟨_, h.snd⟩

theorem post {g : A → B} (hf : Reg f) (hl : Lifts g) (hg : Hol g univ) :
    Reg (fun x => g (f x)) :=
  let ⟨_, h⟩ := hf; ⟨_, h.post hl hg⟩

section
variable {ι : Type} {E D : ι → Type} [∀ i, Arcs (E i)] [∀ i, Reps (E i) (D i)]
         {h : X → ∀ i, E i}

theorem apply (hh : Reg h) (i : ι) : Reg (fun x => h x i) :=
  let ⟨_, u⟩ := hh; ⟨_, u.apply i⟩

theorem pi [Finite ι] (hh : ∀ i, Reg (fun x => h x i)) : Reg h :=
  let ⟨_, u⟩ := (eventually_all.mpr fun i => (hh i).eventually).exists
  ⟨_, .pi u⟩

theorem pi_iff [Finite ι] : Reg h ↔ ∀ i, Reg (fun x => h x i) := ⟨apply, pi⟩

end

section
variable {m n : Type} {h : X → Matrix m n A}

theorem entry (hh : Reg h) (i : m) (j : n) : Reg (fun x => h x i j) :=
  let ⟨_, u⟩ := hh; ⟨_, u.entry i j⟩

theorem matrix [Finite m] [Finite n] (hh : ∀ i j, Reg (fun x => h x i j)) : Reg h :=
  pi (h := fun x i j => h x i j) (fun i => pi (hh i))

theorem matrix_iff [Finite m] [Finite n] : Reg h ↔ ∀ i j, Reg (fun x => h x i j) :=
  ⟨entry, matrix⟩

end

/-! ## Algebra -/

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem add (hf : Reg f) (hg : Reg g) : Reg (f + g) :=
  let ⟨_, u, v⟩ := hf.join hg; ⟨_, u.add' v⟩

theorem neg (hf : Reg f) : Reg (-f) :=
  let ⟨_, u⟩ := hf; ⟨_, u.neg'⟩

theorem sub (hf : Reg f) (hg : Reg g) : Reg (f - g) :=
  let ⟨_, u, v⟩ := hf.join hg; ⟨_, u.sub' v⟩

theorem fun_add (hf : Reg f) (hg : Reg g) : Reg (fun x => f x + g x) := hf.add hg

theorem fun_neg (hf : Reg f) : Reg (fun x => -f x) := hf.neg

theorem fun_sub (hf : Reg f) (hg : Reg g) : Reg (fun x => f x - g x) := hf.sub hg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → A}
    (hf : ∀ i ∈ s, Reg (f i)) : Reg (∑ i ∈ s, f i) :=
  Finset.sum_induction _ Reg (fun _ _ => add) zero hf

theorem fun_sum {ι : Type*} {s : Finset ι} {f : X → ι → A}
    (hf : ∀ i ∈ s, Reg (fun x => f x i)) : Reg (fun x => ∑ i ∈ s, f x i) := by
  convert sum (f := fun i x => f x i) hf using 1
  ext; rw [Finset.sum_apply]

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
         [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem linear (hf : Reg f) (L : A →ₗ[K] B) : Reg (fun x => L (f x)) :=
  let ⟨_, u⟩ := hf; ⟨_, u.linear' L⟩

theorem bilinear {C D : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C D] [AddCommGroup D] [Module ℝ D] [RepsCart C D]
    {g : X → B} (hf : Reg f) (hg : Reg g) (L : A →ₗ[K] B →ₗ[K] C) :
    Reg (fun x => L (f x) (g x)) :=
  let ⟨_, u, v⟩ := hf.join hg; ⟨_, u.bilinear v L⟩

end

section
variable [Ring A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]

section
variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
         [AddCommGroup S] [Module ℝ S] [RepsCart B S]
         [Module A B] [IsScalarTower K A B] [SMulCommClass K A B]

theorem smul {g : X → B} (hf : Reg f) (hg : Reg g) :
    Reg (fun x => f x • g x) :=
  let ⟨_, u, v⟩ := hf.join hg; ⟨_, u.smul v⟩

end
end

section
variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
         [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem const_smul {R' : Type*} [Monoid R'] [DistribMulAction R' B] [SMulCommClass K R' B]
    {g : X → B} (hg : Reg g) (c : R') : Reg (c • g) :=
  hg.linear {
    toFun := (c • ·)
    map_add' := smul_add c
    map_smul' := fun _ _ => (smul_comm _ _ _).symm
  }

end

section
variable [Ring A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]
         [IsScalarTower K A A] [SMulCommClass K A A]

theorem mul (hf : Reg f) (hg : Reg g) : Reg (f * g) :=
  hf.smul hg

theorem fun_mul (hf : Reg f) (hg : Reg g) : Reg (fun x => f x * g x) :=
  hf.mul hg

theorem pow (hf : Reg f) (n : ℕ) : Reg (fun x => (f x) ^ n) :=
  let ⟨_, u⟩ := hf; ⟨_, u.pow n⟩

theorem matMul {m n l : Type} [Fintype n]
    {f : X → Matrix m n A} {g : X → Matrix n l A}
    (hf : Reg f) (hg : Reg g) :
    Reg (fun x => f x * g x) :=
  let ⟨_, u, v⟩ := hf.join hg; ⟨_, u.matMul v⟩

theorem mulVec {m n : Type} [Fintype n]
    {f : X → Matrix m n A} {g : X → n → A}
    (hf : Reg f) (hg : Reg g) :
    Reg (fun x => (f x).mulVec (g x)) :=
  let ⟨_, u, v⟩ := hf.join hg; ⟨_, u.mulVec v⟩

end

theorem det [CommRing A] [Module K A] [Prices A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n A} (hf : Reg f) :
    Reg (fun x => (f x).det) :=
  let ⟨_, u⟩ := hf; ⟨_, u.det⟩

section
variable [ArcTheory]
         [Field A] [Module K A] [Prices A] [Cart A]
         [IsScalarTower K A A] [SMulCommClass K A A] [PriceOne A] [PriceMul A] [PriceInv A]
         [Inv R] [RepsInv A R]

theorem inv (hf : Reg f) (hp : ∀ x, ExactPrice p (f x)) : Reg (fun x => (f x)⁻¹) :=
  let ⟨_, u⟩ := hf; ⟨_, u.inv hp⟩

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem div (hf : Reg f) (hg : Reg g) (hp : ∀ x, ExactPrice p (g x)) :
    Reg (fun x => f x / g x) :=
  let ⟨_, u, v⟩ := hf.join hg; ⟨_, u.div v hp⟩

theorem inv_matrix {n : Type} [Fintype n] [DecidableEq n]
    {f : X → Matrix n n A} (hf : Reg f) (hp : ∀ x, ExactPrice p (f x).det) :
    Reg (fun x => (f x)⁻¹) :=
  let ⟨_, u⟩ := hf; ⟨_, u.inv_matrix hp⟩

end

theorem ofK {f : X → K} (hf : Reg f) : Reg (fun x => (f x : KC)) :=
  let ⟨_, u⟩ := hf; ⟨_, u.ofK⟩

theorem mkKC {f g : X → K} (hf : Reg f) (hg : Reg g) :
    Reg (fun x => KC.mk (f x) (g x)) :=
  let ⟨_, u, v⟩ := hf.join hg; ⟨_, u.mkKC v⟩

theorem re {f : X → KC} (hf : Reg f) : Reg (fun x => (f x).re) :=
  let ⟨_, u⟩ := hf; ⟨_, u.re⟩

theorem im {f : X → KC} (hf : Reg f) : Reg (fun x => (f x).im) :=
  let ⟨_, u⟩ := hf; ⟨_, u.im⟩

theorem conjKC {f : X → KC} (hf : Reg f) : Reg (fun x => conj (f x)) :=
  let ⟨_, u⟩ := hf; ⟨_, u.conjKC⟩

end

/-! ## Precompositions -/

section
variable [Sub X] [Sub A] [Prices A]

theorem comp {g : A → B} (hg : Reg g) (hf : Reg f)
    (h : ∀ v, ∃ w, ∀ x, MapsTo f (disc w x) (disc v (f x))) :
    Reg (fun x => g (f x)) := by
  obtain ⟨v, u⟩ := hg
  obtain ⟨w, hw⟩ := h v
  obtain ⟨p, hp, uf⟩ := ((eventually_ge_atTop w).and hf.eventually).exists
  exact ⟨p, u.comp uf (fun x y hy => hw x (disc_anti hp hy))⟩

theorem pre_fst {f : X → B} (hf : Reg f) : Reg (fun z : X × A => f z.1) :=
  let ⟨_, u⟩ := hf; ⟨_, u.pre_fst⟩

theorem pre_snd {f : A → B} (hf : Reg f) : Reg (fun z : X × A => f z.2) :=
  let ⟨_, u⟩ := hf; ⟨_, u.pre_snd⟩

end

section
variable [AddCommGroup X] [PriceGroup X] [Sub A] [Prices A]

theorem fix_fst {f : X × A → B} (hf : Reg f) (x : X) : Reg (fun a => f (x,a)) :=
  let ⟨_, u⟩ := hf; ⟨_, u.fix_fst x⟩

theorem fix_snd {f : A × X → B} (hf : Reg f) (x : X) : Reg (fun a => f (a,x)) :=
  let ⟨_, u⟩ := hf; ⟨_, u.fix_snd x⟩

end

section
variable [AddCommGroup X] [Module K X] [Cart X]

theorem sqrt [ArcTheory] [ElemTheory] {f : X → K} (hf : Reg f)
    (hp : ∀ x, ExactPrice p (f x)) : Reg (fun x => (f x).sqrt) :=
  let ⟨_, u⟩ := hf; ⟨_, u.sqrt hp⟩

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem uniform_continuous [ArcTheory] (hf : Reg f) (hp : Price p f) (v : ℝ) :
    ∃ w, ∀ x, MapsTo f (disc w x) (disc v (f x)) := by
  obtain ⟨w, u⟩ := hf
  refine ⟨v+w-p, fun x y hy => ?_⟩
  have h := u.high_sub hp (mem_disc.mp hy)
  rw [add_comm p, sub_add_cancel, add_sub_cancel_right] at h
  exact h

theorem comp_price [ArcTheory] {g : A → B} (hg : Reg g) (hf : Reg f) (hp : Price p f) :
    Reg (fun x => g (f x)) :=
  hg.comp hf (hf.uniform_continuous hp)

end

variable [AddCommGroup T] [Module ℝ T] [RepsCart X T]

theorem translate (hf : Reg f) (c : X) : Reg (fun x => f (x+c)) :=
  let ⟨_, u⟩ := hf; ⟨_, u.translate c⟩

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem pre_linear {f : A → B} (hf : Reg f) (L : X →ₗ[K] A) :
    Reg (fun x => f (L x)) := by
  obtain ⟨w, u⟩ := hf
  have h := eventually_nhdsZ_iff.mp (((LimZ.id (x := 0)).linear L).high w)
  simp only [map_zero, sub_zero] at h
  obtain ⟨v, h⟩ := h
  exact ⟨v, u.pre_linear L (fun x hx => h x hx.price)⟩

end

section
variable [ElemTheory]

theorem phase : Reg KC.phase := ⟨_, .phase⟩

theorem wave : Reg KC.wave := ⟨_, .wave⟩

theorem smoothTransition : Reg K.smoothTransition := ⟨_, .smoothTransition⟩

end

/-! ## Calculus -/

section
variable [AddCommGroup B] [Module K B] [Prices B]
         {ι α β : Type} [Fintype ι] [DecidableEq ι] [Finite α] [Finite β]

theorem nice {f : (ι → K) → B} (hf : Reg f) (x) : Cal.nice f x :=
  hf.holAt x

theorem niceV {f : (ι → K) → α → B} (hf : Reg f) (x) : Cal.niceV f x :=
  Cal.niceV_zoom.mpr (hf.holAt x)

theorem niceM {f : (ι → K) → Matrix α β B} (hf : Reg f) (x) : Cal.niceM f x :=
  Cal.niceM_zoom.mpr (hf.holAt x)

variable [Cart B] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
         [ArcTheory] [TransferTheory] [FilterTheory]
         [AddCommGroup X] [Module K X] [Cart X]
         [AddCommGroup T] [Module ℝ T] [RepsCart X T]

theorem difZ_joint {g : X → B} (hg : Reg g) :
    Reg (fun z : X × X => difZ g z.1 z.2) :=
  let ⟨_, u⟩ := hg; ⟨_, u.difZ_joint⟩

theorem difZ_dir {g : X → B} (hg : Reg g) (v : X) :
    Reg (fun x => difZ g x v) :=
  hg.difZ_joint.fix_snd v

theorem D {f : (ι → K) → B} (hf : Reg f) (i) : Reg (Cal.D i f) :=
  hf.difZ_dir _

end

end Reg
end

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom] {l l' : Label}

/-! ## Character arithmetic -/

/-- Labels agreeing as translation characters. -/
def Label.Syn (l l' : Label) : Prop :=
  l.1 = l'.1 ∧ IntK (l.2 - l'.2)

theorem ph_ne (l : Label) (y u k : K) : ph l y u k ≠ 0 := KC.phase_ne_zero _

theorem ph_zero (y u k : K) : ph 0 y u k = 1 := by
  change KC.phase ((0:K)*_ + 0*_ + _*(0*_)) = _
  simp only [zero_mul, mul_zero, add_zero, KC.phase_zero]

theorem ph_add (l l' : Label) (y u k : K) :
    ph (l+l') y u k = ph l y u k * ph l' y u k := by
  simp only [ph, Label.b, Label.q, Label.ell, Prod.fst_add, Prod.snd_add, ← KC.phase_add]
  congr 1; ring

theorem conj_ph (l : Label) (y u k : K) : conj (ph l y u k) = ph (-l) y u k := by
  simp only [ph, Label.b, Label.q, Label.ell, Prod.fst_neg, Prod.snd_neg,
    KC.conj_phase, neg_mul, mul_neg, ← neg_add]

private theorem phase_var {a b : K} (h : ∀ x, KC.phase (a*x) = KC.phase (b*x)) : a = b := by
  by_contra hn
  let y := K.pi / (a-b)
  have e : a*y - b*y = K.pi := by
    rw [← sub_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]
  have : (-1 : KC) = 1 := by
    rw [← KC.phase_pi, ← e, KC.phase_sub, h, div_self (KC.phase_ne_zero _)]
  exact (by norm_num : (-1 : KC) ≠ 1) this

theorem Label.syn_iff :
    l.Syn l' ↔ ∀ y u k, IntK k → ph l y u k = ph l' y u k := by
  constructor
  · rintro ⟨e,h⟩ y u k hk
    rw [ph, ph, KC.phase_add, KC.phase_add (l'.b * y + _)]
    have : KC.wave (l.ell*k) = KC.wave (l'.ell*k) := by
      rw [KC.wave_eq_wave_iff, ← sub_mul]
      exact h.mul hk
    simp only [Label.b, Label.q, e]
    exact congrArg (_ * ·) this
  · intro h
    refine ⟨Prod.ext (phase_var fun y => ?_) (phase_var fun u => ?_), ?_⟩
    · simpa only [ph, mul_zero, add_zero] using h y 0 0 .zero
    · simpa only [ph, mul_zero, add_zero, zero_add] using h 0 u 0 .zero
    · apply KC.wave_eq_wave_iff.mp
      simpa only [ph, KC.wave, Label.ell, mul_zero, mul_one, zero_add] using h 0 0 1 .one

namespace Label.Syn

theorem refl (l : Label) : l.Syn l := syn_iff.mpr (fun _ _ _ _ => rfl)

theorem symm (h : l.Syn l') : l'.Syn l :=
  syn_iff.mpr (fun y u k hk => (syn_iff.mp h y u k hk).symm)

theorem trans {j : Label} (h : l.Syn l') (g : l'.Syn j) : l.Syn j :=
  syn_iff.mpr (fun y u k hk => (syn_iff.mp h y u k hk).trans (syn_iff.mp g y u k hk))

theorem add {i j : Label} (h : l.Syn l') (g : i.Syn j) : (l+i).Syn (l'+j) :=
  syn_iff.mpr (fun y u k hk => by
    rw [ph_add, ph_add, syn_iff.mp h y u k hk, syn_iff.mp g y u k hk])

theorem neg (h : l.Syn l') : (-l).Syn (-l') :=
  syn_iff.mpr (fun y u k hk => by rw [← conj_ph, ← conj_ph, syn_iff.mp h y u k hk])

end Label.Syn

variable {A B : Type} {f g : K4 → A}

/-! ## Translation symmetry -/

theorem section4_shift (X : K4) :
    section4 (X 2) (X 3) + shift4 (X 0) (X 1) 0 = X := by
  funext i
  fin_cases i <;> simp [section4, shift4]

namespace Still

theorem section_eq (hf : Still f) (X : K4) : f (section4 (X 2) (X 3)) = f X := by
  rw [← hf _ (X 0) (X 1) 0 .zero, section4_shift]

theorem const (a : A) : Still (fun _ => a) := fun _ _ _ _ _ => rfl

theorem post (hf : Still f) (g : A → B) : Still (fun X => g (f X)) :=
  fun _ _ _ _ hk => congrArg g (hf _ _ _ _ hk)

theorem pair {g : K4 → B} (hf : Still f) (hg : Still g) : Still (fun X => (f X, g X)) :=
  fun _ _ _ _ hk => Prod.ext (hf _ _ _ _ hk) (hg _ _ _ _ hk)

theorem add [Add A] (hf : Still f) (hg : Still g) : Still (f+g) :=
  (hf.pair hg).post (fun v => v.1 + v.2)

theorem sub [Sub A] (hf : Still f) (hg : Still g) : Still (f-g) :=
  (hf.pair hg).post (fun v => v.1 - v.2)

theorem smul [SMul A B] {g : K4 → B} (hf : Still f) (hg : Still g) :
    Still (fun X => f X • g X) :=
  (hf.pair hg).post (fun v => v.1 • v.2)

theorem mul [Mul A] (hf : Still f) (hg : Still g) : Still (f * g) :=
  (hf.pair hg).post (fun v => v.1 * v.2)

section
variable {ι : Type} {E : ι → Type} {h : K4 → ∀ i, E i}

theorem apply (hh : Still h) (i : ι) : Still (fun X => h X i) :=
  fun _ _ _ _ hk => congrFun (hh _ _ _ _ hk) i

theorem pi (hh : ∀ i, Still (fun X => h X i)) : Still h :=
  fun _ _ _ _ hk => funext (fun i => hh i _ _ _ _ hk)

theorem pi_iff : Still h ↔ ∀ i, Still (fun X => h X i) := ⟨apply, pi⟩

end

section
variable {m n : Type} {h : K4 → Matrix m n A}

theorem matrix_iff : Still h ↔ ∀ i j, Still (fun X => h X i j) :=
  (pi_iff (h := fun X i j => h X i j)).trans (forall_congr' fun _ => pi_iff)

theorem entry (hh : Still h) : ∀ i j, Still (fun X => h X i j) :=
  matrix_iff.mp hh

theorem matrix (hh : ∀ i j, Still (fun X => h X i j)) : Still h :=
  matrix_iff.mpr hh

end

end Still

section
variable [MulAction KC A]

theorem Still.flo (hf : Still f) : Flo 0 f :=
  fun X y u k hk => by rw [hf X y u k hk, ph_zero, one_smul]

theorem Flo.still (hf : Flo 0 f) : Still f :=
  fun X y u k hk => by rw [hf X y u k hk, ph_zero, one_smul]

end

namespace Flo
section
variable [SMul KC A]

theorem syn (hf : Flo l f) (e : l.Syn l') : Flo l' f :=
  fun X y u k hk => by rw [hf X y u k hk, Label.syn_iff.mp e y u k hk]

theorem from_section (hf : Flo l f) (X : K4) :
    f X = ph l (X 0) (X 1) 0 • f (section4 (X 2) (X 3)) := by
  rw [← hf _ _ _ _ .zero, section4_shift]

theorem ext_section (hf : Flo l f) (hg : Flo l g)
    (h : ∀ x s, f (section4 x s) = g (section4 x s)) : f = g := by
  funext X
  rw [hf.from_section X, hg.from_section X, h]

section
variable {ι : Type} {E : ι → Type} [∀ i, SMul KC (E i)] {h : K4 → ∀ i, E i}

theorem apply (hh : Flo l h) (i : ι) : Flo l (fun X => h X i) :=
  fun _ _ _ _ hk => congrFun (hh _ _ _ _ hk) i

theorem pi (hh : ∀ i, Flo l (fun X => h X i)) : Flo l h :=
  fun _ _ _ _ hk => funext (fun i => hh i _ _ _ _ hk)

theorem pi_iff : Flo l h ↔ ∀ i, Flo l (fun X => h X i) := ⟨apply, pi⟩

end

section
variable {m n : Type} {h : K4 → Matrix m n A}

theorem matrix_iff : Flo l h ↔ ∀ i j, Flo l (fun X => h X i j) :=
  (pi_iff (h := fun X i j => h X i j)).trans (forall_congr' fun _ => pi_iff)

theorem entry (hh : Flo l h) : ∀ i j, Flo l (fun X => h X i j) :=
  matrix_iff.mp hh

theorem matrix (hh : ∀ i j, Flo l (fun X => h X i j)) : Flo l h :=
  matrix_iff.mpr hh

end

end

section
variable [AddCommGroup A] [Module KC A]

theorem unique (hf : Flo l f) (hg : Flo l' f) (hne : f ≠ 0) : l.Syn l' := by
  obtain ⟨X,hX⟩ : ∃ X, f X ≠ 0 :=
    Classical.byContradiction fun h => hne (funext fun X =>
      Classical.byContradiction fun e => h ⟨X,e⟩)
  rw [Label.syn_iff]
  intro y u k hk
  have h := (hf X y u k hk).symm.trans (hg X y u k hk)
  rw [← sub_eq_zero, ← sub_smul] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hX)

theorem zero : Flo l (0 : K4 → A) := fun _ _ _ _ _ => (smul_zero _).symm

theorem add (hf : Flo l f) (hg : Flo l g) : Flo l (f+g) :=
  fun X y u k hk => by rw [Pi.add_apply, Pi.add_apply, hf _ _ _ _ hk, hg _ _ _ _ hk, smul_add]

theorem neg (hf : Flo l f) : Flo l (-f) :=
  fun X y u k hk => by rw [Pi.neg_apply, Pi.neg_apply, hf _ _ _ _ hk, smul_neg]

theorem sub (hf : Flo l f) (hg : Flo l g) : Flo l (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K4 → A}
    (hf : ∀ i ∈ s, Flo l (f i)) : Flo l (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Flo l) (fun _ _ => add) zero hf

end

theorem const_smul {R : Type*} [SMul KC A] [SMul R A] [SMulCommClass KC R A]
    (hf : Flo l f) (c : R) : Flo l (c • f) :=
  fun X y u k hk => by rw [Pi.smul_apply, Pi.smul_apply, hf X y u k hk, ← smul_comm _ c]

theorem smul [SMul KC A] [MulAction KC B] [SMul A B]
    [IsScalarTower KC A B] [SMulCommClass KC A B] {g : K4 → B}
    (hf : Flo l f) (hg : Flo l' g) : Flo (l+l') (fun X => f X • g X) :=
  fun X y u k hk => by
    beta_reduce; rw [hf X y u k hk, hg X y u k hk, ph_add, smul_assoc, ← smul_comm _ (f X), mul_smul]

theorem mul [MulAction KC A] [Mul A] [IsScalarTower KC A A] [SMulCommClass KC A A]
    (hf : Flo l f) (hg : Flo l' g) : Flo (l+l') (f*g) :=
  hf.smul hg

theorem linear [AddCommGroup A] [Module KC A] [AddCommGroup B] [Module KC B]
    (hf : Flo l f) (L : A →ₗ[KC] B) : Flo l (fun X => L (f X)) :=
  fun X y u k hk => by beta_reduce; rw [hf X y u k hk, map_smul]

theorem conjKC {f : K4 → KC} (hf : Flo l f) : Flo (-l) (fun X => conj (f X)) :=
  fun X y u k hk => by beta_reduce; rw [hf X y u k hk, smul_eq_mul, map_mul, conj_ph, smul_eq_mul]

end Flo

/-! ## Bounded support -/

namespace Short
open Filter

section
variable [Zero A]

theorem zero : Short (0 : K4 → A) := ⟨0,fun _ h => (h rfl).elim⟩

theorem iff_eventually :
    Short f ↔ ∀ᶠ p in atBot, ∀ X, ¬ Price p (X 2) → f X = 0 := by
  constructor
  · rintro ⟨p,h⟩
    exact (eventually_le_atBot p).mono fun q hq X hx =>
      Classical.byContradiction fun e => hx ((h X e).mono hq)
  · rintro h
    obtain ⟨p,h⟩ := h.exists
    exact ⟨p, fun X hX => Classical.byContradiction fun hx => hX (h X hx)⟩

theorem mono [Zero B] {g : K4 → B} (hf : Short f) (h : ∀ X, f X = 0 → g X = 0) : Short g :=
  let ⟨p,u⟩ := hf
  ⟨p, fun X hX => u X fun e => hX (h X e)⟩

theorem pair [Zero B] {g : K4 → B} (hf : Short f) (hg : Short g) :
    Short (fun X => (f X, g X)) := by
  rw [iff_eventually] at *
  exact (hf.and hg).mono fun _ h X hx => Prod.ext (h.1 X hx) (h.2 X hx)

end

section
variable [AddCommGroup A]

theorem add (hf : Short f) (hg : Short g) : Short (f+g) := by
  rw [iff_eventually] at *
  exact (hf.and hg).mono fun _ h X hx => by rw [Pi.add_apply, h.1 X hx, h.2 X hx, add_zero]

theorem neg (hf : Short f) : Short (-f) := hf.mono fun _ h => by rw [Pi.neg_apply, h, neg_zero]

theorem sub (hf : Short f) (hg : Short g) : Short (f-g) := sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K4 → A}
    (hf : ∀ i ∈ s, Short (f i)) : Short (∑ i ∈ s, f i) :=
  Finset.sum_induction _ Short (fun _ _ => add) zero hf

end

theorem smul_right [Zero A] {R : Type*} [SMulZeroClass R A]
    (hf : Short f) (g : K4 → R) : Short (fun X => g X • f X) :=
  hf.mono fun X h => by rw [h, smul_zero]

theorem smul_left [Zero A] [Zero B] [SMulWithZero A B]
    (hf : Short f) (g : K4 → B) : Short (fun X => f X • g X) :=
  hf.mono fun X h => by rw [h, zero_smul]

section
variable {ι : Type} {E : ι → Type} [∀ i, Zero (E i)] {h : K4 → ∀ i, E i}

theorem apply (hh : Short h) (i : ι) : Short (fun X => h X i) :=
  hh.mono (fun _ e => congrFun e i)

theorem pi [Finite ι] (hh : ∀ i, Short (fun X => h X i)) : Short h :=
  iff_eventually.mpr ((eventually_all.mpr fun i => iff_eventually.mp (hh i)).mono
    fun _ hp X hX => funext fun i => hp i X hX)

theorem pi_iff [Finite ι] : Short h ↔ ∀ i, Short (fun X => h X i) := ⟨apply, pi⟩

end

section
variable [Zero A] {m n : Type} {h : K4 → Matrix m n A}

theorem entry (hh : Short h) (i : m) (j : n) : Short (fun X => h X i j) :=
  hh.mono (fun _ e => Matrix.ext_iff.mpr e i j)

theorem matrix [Finite m] [Finite n] (hh : ∀ i j, Short (fun X => h X i j)) : Short h :=
  pi (h := fun X i j => h X i j) (fun i => pi (hh i))

theorem matrix_iff [Finite m] [Finite n] : Short h ↔ ∀ i j, Short (fun X => h X i j) :=
  ⟨entry, matrix⟩

end

end Short

/-! ## Differential rules -/

section
open Filter
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem Short.difZ_dir (hf : Short f) (v : K4) : Short (fun X => difZ f X v) := by
  apply Short.iff_eventually.mpr
  refine (Short.iff_eventually.mp hf).mono fun p hp X hX => ?_
  have e : f =ᶠ[nhdsZ X] (fun _ => 0) :=
    (eventually_high_nhdsZ p).mono fun Y hY =>
      hp Y (fun h => hX (by simpa only [Pi.sub_apply, sub_sub_cancel] using h.sub (hY.price.apply 2)))
  exact (difZ_congr e v).trans (difZ_const _ _ _)

theorem Short.D (hf : Short f) (i : Fin 4) : Short (Cal.D i f) :=
  hf.difZ_dir _

theorem Still.difZ_dir (hf : Still f) (v : K4) : Still (fun X => difZ f X v) := by
  intro X y u k hk
  refine difZ_congr_line (.of_forall fun t => ?_)
  rw [add_right_comm, hf _ _ _ _ hk]

theorem Still.D (hf : Still f) (i : Fin 4) : Still (Cal.D i f) :=
  hf.difZ_dir _

variable [Module KC A] [SMulCommClass K KC A]

theorem Flo.difZ_dir [ArcTheory] (hf : Flo l f) (hr : ∀ X, HolAt f X) (v : K4) :
    Flo l (fun X => difZ f X v) := by
  intro X y u k hk
  let L : A →ₗ[K] A :=
    { toFun := (ph l y u k • ·)
      map_add' := smul_add _
      map_smul' := fun _ _ => (smul_comm _ _ _).symm }
  beta_reduce
  refine Eq.trans ?_ ((hr X).difZ_linear L v)
  refine difZ_congr_line (.of_forall fun t => ?_)
  rw [add_right_comm, hf _ _ _ _ hk]
  rfl

theorem Flo.D [ArcTheory] (hf : Flo l f) (hr : ∀ X, HolAt f X) (i : Fin 4) : Flo l (Cal.D i f) :=
  hf.difZ_dir hr _

end

section
variable [ElemTheory]
         [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
         [Module KC A] [IsScalarTower K KC A]

theorem Flo.difZ_toric (hf : Flo l f) (X : K4) (y u : K) :
    difZ f X (shift4 y u 0) = (KC.I * ↑(l.b * y + l.q * u)) • f X := by
  let L : KC →ₗ[K] A :=
    { toFun := (· • f X)
      map_add' := fun _ _ => add_smul ..
      map_smul' := fun _ _ => smul_assoc .. }
  have h := ((hasDifZ_phase 0 (l.b*y + l.q*u)).linear L).difZ
  rw [KC.phase_zero, one_mul] at h
  refine Eq.trans ?_ h
  refine difZ_congr_line (.of_forall fun t => ?_)
  have e : t • shift4 y u 0 = shift4 (t*y) (t*u) 0 := by
    funext i
    fin_cases i <;> simp [shift4]
  rw [e, hf _ _ _ _ .zero, ph, zero_add, smul_eq_mul]
  have : l.b*(t*y)+l.q*(t*u)+2*K.pi*(l.ell*0) = t*(l.b*y+l.q*u) := by ring
  rw [this]
  rfl

theorem Flo.D_Y (hf : Flo l f) (X : K4) :
    Cal.D 0 f X = (KC.I * ↑l.b) • f X := by
  have e : Pi.single 0 1 = shift4 1 0 0 := by
    funext i
    fin_cases i <;> simp [shift4]
  rw [Cal.D_zoom, e, hf.difZ_toric, mul_one, mul_zero, add_zero]

theorem Flo.D_U (hf : Flo l f) (X : K4) :
    Cal.D 1 f X = (KC.I * ↑l.q) • f X := by
  have e : Pi.single 1 1 = shift4 0 1 0 := by
    funext i
    fin_cases i <;> simp [shift4]
  rw [Cal.D_zoom, e, hf.difZ_toric, mul_one, mul_zero, zero_add]

end

/-! ## Profiles -/

namespace Profile

variable {R S : Type} [Arcs A] [Reps A R] [Arcs B] [Reps B S]

section
variable [Zero A] [SMul KC A]

theorem syn (hf : Profile l f) (e : l.Syn l') : Profile l' f :=
  ⟨hf.reg, hf.short, hf.flo.syn e⟩

theorem cong (hf : Profile l f) (h : ∀ X, f X = g X) : Profile l g :=
  funext h ▸ hf

section
variable {m n : Type} {h : K4 → Matrix m n A}

theorem entry (hh : Profile l h) (i : m) (j : n) : Profile l (fun X => h X i j) :=
  ⟨hh.reg.entry i j, hh.short.entry i j, hh.flo.entry i j⟩

theorem matrix [Finite m] [Finite n] (hh : ∀ i j, Profile l (fun X => h X i j)) :
    Profile l h :=
  ⟨.matrix fun i j => (hh i j).reg,
    .matrix fun i j => (hh i j).short,
    .matrix fun i j => (hh i j).flo⟩

theorem matrix_iff [Finite m] [Finite n] : Profile l h ↔ ∀ i j, Profile l (fun X => h X i j) :=
  ⟨entry, matrix⟩

end

end

section
variable {ι : Type} {E D : ι → Type}
         [∀ i, Arcs (E i)] [∀ i, Reps (E i) (D i)]
         [∀ i, Zero (E i)] [∀ i, SMul KC (E i)]
         {h : K4 → ∀ i, E i}

theorem apply (hh : Profile l h) (i : ι) : Profile l (fun X => h X i) :=
  ⟨hh.reg.apply i, hh.short.apply i, hh.flo.apply i⟩

theorem pi [Finite ι] (hh : ∀ i, Profile l (fun X => h X i)) : Profile l h :=
  ⟨.pi fun i => (hh i).reg, .pi fun i => (hh i).short, .pi fun i => (hh i).flo⟩

theorem pi_iff [Finite ι] : Profile l h ↔ ∀ i, Profile l (fun X => h X i) :=
  ⟨apply, pi⟩

end

theorem conjKC {f : K4 → KC} (hf : Profile l f) : Profile (-l) (fun X => conj (f X)) :=
  ⟨hf.reg.conjKC, hf.short.mono (fun _ e => by rw [e, map_zero]), hf.flo.conjKC⟩

section
variable [AddCommGroup A] [Module KC A]

theorem zero : Profile l (0 : K4 → A) := ⟨.zero, .zero, .zero⟩

variable [Module K A] [Prices A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem add (hf : Profile l f) (hg : Profile l g) : Profile l (f+g) :=
  ⟨hf.reg.add hg.reg, hf.short.add hg.short, hf.flo.add hg.flo⟩

theorem neg (hf : Profile l f) : Profile l (-f) :=
  ⟨hf.reg.neg, hf.short.neg, hf.flo.neg⟩

theorem sub (hf : Profile l f) (hg : Profile l g) : Profile l (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem fun_add (hf : Profile l f) (hg : Profile l g) :
    Profile l (fun X => f X + g X) := hf.add hg

theorem fun_neg (hf : Profile l f) : Profile l (fun X => -f X) := hf.neg

theorem fun_sub (hf : Profile l f) (hg : Profile l g) :
    Profile l (fun X => f X - g X) := hf.sub hg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K4 → A}
    (hf : ∀ i ∈ s, Profile l (f i)) : Profile l (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Profile l) (fun _ _ => add) zero hf

theorem fun_sum {ι : Type*} {s : Finset ι} {f : K4 → ι → A}
    (hf : ∀ i ∈ s, Profile l (fun X => f X i)) :
    Profile l (fun X => ∑ i ∈ s, f X i) :=
  (sum (f := fun i X => f X i) hf).cong fun _ => Finset.sum_apply ..

theorem const_smul {R' : Type*} [Monoid R'] [DistribMulAction R' A]
    [SMulCommClass K R' A] [SMulCommClass KC R' A]
    (hf : Profile l f) (c : R') : Profile l (c • f) :=
  ⟨hf.reg.const_smul c, hf.short.smul_right _, hf.flo.const_smul c⟩

theorem linear [AddCommGroup B] [Module K B] [Prices B] [Cart B] [Module KC B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [IsScalarTower K KC A] [IsScalarTower K KC B]
    (hf : Profile l f) (L : A →ₗ[KC] B) : Profile l (fun X => L (f X)) :=
  ⟨hf.reg.linear (L.restrictScalars K),
    hf.short.mono (fun _ e => by rw [e,map_zero]), hf.flo.linear L⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [SMulCommClass K KC A]

theorem difZ_dir (hf : Profile l f) (v : K4) :
    Profile l (fun X => difZ f X v) :=
  ⟨hf.reg.difZ_dir v, hf.short.difZ_dir v, hf.flo.difZ_dir hf.reg.holAt v⟩

theorem D (hf : Profile l f) (i : Fin 4) : Profile l (Cal.D i f) :=
  hf.difZ_dir _

end

section
variable [Ring A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]

section
variable [AddCommGroup B] [Module K B] [Prices B] [Cart B] [MulAction KC B]
         [AddCommGroup S] [Module ℝ S] [RepsCart B S]
         [Module A B] [IsScalarTower K A B] [SMulCommClass K A B] [SMulCommClass KC A B]
         {g : K4 → B}

theorem still_smul (hg : Profile l g) (hs : Still f) (hr : Reg f) :
    Profile l (fun X => f X • g X) :=
  ⟨hr.smul hg.reg, hg.short.smul_right _, fun X y u k hk => by
    rw [hs _ _ _ _ hk, hg.flo _ _ _ _ hk, ← smul_comm _ (f X)]⟩

variable [SMul KC A] [IsScalarTower KC A B]

theorem flo_smul (hg : Profile l g) (hf : Flo l' f) (hr : Reg f) :
    Profile (l'+l) (fun X => f X • g X) :=
  ⟨hr.smul hg.reg, hg.short.smul_right _, hf.smul hg.flo⟩

theorem smul (hf : Profile l f) (hg : Profile l' g) :
    Profile (l+l') (fun X => f X • g X) :=
  hg.flo_smul hf.flo hf.reg

theorem smul_flo (hf : Profile l f) (hg : Flo l' g) (hr : Reg g) :
    Profile (l+l') (fun X => f X • g X) :=
  ⟨hf.reg.smul hr, hf.short.smul_left _, hf.flo.smul hg⟩

theorem smul_still (hf : Profile l f) (hg : Still g) (hr : Reg g) :
    Profile l (fun X => f X • g X) :=
  add_zero l ▸ hf.smul_flo hg.flo hr

end

variable [MulAction KC A] [IsScalarTower K A A] [SMulCommClass K A A]
         [IsScalarTower KC A A] [SMulCommClass KC A A]

theorem mul (hf : Profile l f) (hg : Profile l' g) :
    Profile (l+l') (f*g) :=
  hf.smul hg

theorem fun_mul (hf : Profile l f) (hg : Profile l' g) :
    Profile (l+l') (fun X => f X * g X) := hf.mul hg

theorem mul_flo (hf : Profile l f) (hg : Flo l' g) (hr : Reg g) :
    Profile (l+l') (fun X => f X * g X) :=
  hf.smul_flo hg hr

theorem flo_mul (hg : Profile l g) (hf : Flo l' f) (hr : Reg f) :
    Profile (l'+l) (fun X => f X * g X) :=
  hg.flo_smul hf hr

theorem mul_still (hf : Profile l f) (hg : Still g) (hr : Reg g) :
    Profile l (fun X => f X * g X) :=
  hf.smul_still hg hr

omit [IsScalarTower KC A A] in
theorem still_mul (hg : Profile l g) (hf : Still f) (hr : Reg f) :
    Profile l (fun X => f X * g X) :=
  hg.still_smul hf hr

end

end Profile

/-! ## Reduction to the fundamental section -/

open Set

/-- Move a point into the fundamental circuit by an allowed translation. -/
theorem exists_section (X : K4) :
    ∃ s ∈ Icc (0:K) (2*K.pi), ∃ k, IntK k ∧
      section4 (X 2) s + shift4 (X 0) (X 1) k = X := by
  have hp := mul_pos zero_lt_two K.pi_pos
  obtain ⟨k,hk,h₀,h₁⟩ := IntK.exists_floor (X 3 / (2*K.pi))
  rw [le_div_iff₀' hp] at h₀
  rw [div_lt_iff₀' hp, mul_add, mul_one, add_comm] at h₁
  refine ⟨X 3 - 2*K.pi*k, ⟨sub_nonneg.mpr h₀, sub_le_iff_le_add.mpr h₁.le⟩, k, hk, ?_⟩
  funext i
  fin_cases i <;> simp [section4, shift4]

theorem Flo.price_of_section [Prices A] [SMul KC A] [PriceSMul KC A]
    (hf : Flo l f) {p : ℝ} (X : K4)
    (h : ∀ s ∈ Icc (0:K) (2*K.pi), Price p (f (section4 (X 2) s))) :
    Price p (f X) := by
  obtain ⟨s,hs,k,hk,e⟩ := exists_section X
  rw [← e, hf _ _ _ _ hk, ph, ← zero_add p]
  exact (Price.phase _).smul (h s hs)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
