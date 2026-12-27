module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Coeff

/-!
# Modular symbols

Raw module of smooth endpoint symbols on `G` covariant for `GQ`.
And its localized submodule with trivial central character.

Conventions: left group action (`h` shifts argument on right).
No continuity/topology on coefficients. Cocycles are additive in oriented paths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

/-- Covariant, smooth symbols. -/
structure Raw (A : Type*) [AddCommGroup A] where
  val (g : G) (a b : OnePoint ℚ) : A
  cocycle (g a b c) : val g a b + val g b c = val g a c
  covariant (r : GQ) (g a b) : val (ratG r * g) (r • a) (r • b) = val g a b
  smooth' : ∃ K : Level, ∀ h ∈ K.sub, ∀ g a b, val (g*h) a b = val g a b

namespace Raw

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

instance : CoeFun (Raw A) (fun _ => G → OnePoint ℚ → OnePoint ℚ → A) := ⟨val⟩

lemma val_injective : Function.Injective (val (A := A)) := by
  intro x y h
  cases x; cases y; cases h; rfl

@[ext] lemma ext {x y : Raw A} (h : ∀ g a b, x g a b = y g a b) : x = y :=
  val_injective (by funext; exact h ..)


instance : Zero (Raw A) :=
  ⟨⟨fun _ _ _ => 0, by simp, by simp, ⊤, by simp⟩⟩

instance : Add (Raw A) where
  add x y := ⟨fun g a b => x g a b + y g a b,
    fun _ _ _ _ => by rw [add_add_add_comm, x.cocycle, y.cocycle],
    fun _ _ _ _ => by rw [x.covariant, y.covariant], by
      obtain ⟨K,hx⟩ := x.smooth'
      obtain ⟨L,hy⟩ := y.smooth'
      refine ⟨K ⊓ L, fun h hh g a b => ?_⟩
      rw [hx _ (Level.sub_mono inf_le_left hh), hy _ (Level.sub_mono inf_le_right hh)]⟩

instance : Neg (Raw A) where
  neg x := ⟨fun g a b => -x g a b,
    fun _ _ _ _ => by rw [← neg_add, x.cocycle],
    fun _ _ _ _ => by rw [x.covariant], by
      obtain ⟨K,hx⟩ := x.smooth'
      exact ⟨K, fun h hh g a b => by rw [hx h hh]⟩⟩

instance : Sub (Raw A) := ⟨fun x y => x + -y⟩

variable {R : Type*} [Semiring R]

instance [Module R A] : SMul R (Raw A) where
  smul c x := ⟨fun g a b => c • x g a b,
    fun _ _ _ _ => by rw [← smul_add, x.cocycle],
    by simp [x.covariant], x.smooth'.imp fun _ hx _ h _ _ _ => by rw [hx _ h]⟩


instance : AddCommGroup (Raw A) :=
  Function.Injective.addCommGroup val val_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => by rw [sub_eq_add_neg]; rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [Module R A] : Module R (Raw A) :=
  Function.Injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    val_injective (fun _ _ => rfl)

@[simp] lemma zero_apply (g a b) : (0 : Raw A) g a b = 0 := rfl

@[simp] lemma add_apply (x y : Raw A) (g a b) :
    (x+y) g a b = x g a b + y g a b := rfl

@[simp] lemma neg_apply (x : Raw A) (g a b) :
    (-x) g a b = -x g a b := rfl

@[simp] lemma sub_apply (x y : Raw A) (g a b) :
    (x-y) g a b = x g a b - y g a b := by simp [sub_eq_add_neg]

@[simp] lemma smul_apply [Module R A] (c : R) (x : Raw A) (g a b) :
    (c • x) g a b = c • x g a b := rfl

instance : SMul G (Raw A) where
  smul t x := ⟨fun g => x (g*t), fun _ => x.cocycle _,
    by simp [mul_assoc, x.covariant], by
      obtain ⟨K,hx⟩ := x.smooth'
      obtain ⟨L,hL⟩ := K.shrink t
      exact ⟨L, fun h hh g a b => by
        simpa [mul_assoc] using hx _ (hL h hh) (g*t) a b⟩⟩

@[simp] lemma translate_apply (t : G) (x : Raw A) (g a b) :
    (t • x) g a b = x (g*t) a b := rfl

instance : DistribMulAction G (Raw A) where
  one_smul x := by ext; simp
  mul_smul g h x := by ext; simp [mul_assoc]
  smul_zero _ := ext fun _ _ _ => rfl
  smul_add _ _ _ := ext fun _ _ _ => rfl

instance [Module R A] : SMulCommClass G R (Raw A) where
  smul_comm _ _ _ := ext fun _ _ _ => rfl

lemma smooth (x : Raw A) : Smooth x :=
  x.smooth'.imp fun _ hx g hg => ext (hx g hg)

lemma shift {x : Raw A} {K : Level} (hx : Fixed K x)
    (g : G) {h} (hh : h ∈ K.sub) (a b) :
    x (g*h) a b = x g a b :=
  congrArg (fun y : Raw A => y g a b) (hx h hh)

lemma covariance (x : Raw A) (r : GQ) (g a b) :
    x (ratG r * g) a b = x g (r⁻¹ • a) (r⁻¹ • b) := by
  simpa using x.covariant r g (r⁻¹ • a) (r⁻¹ • b)

@[simp] lemma self (x : Raw A) (g a) : x g a a = 0 := by
  simpa using x.cocycle g a a a

lemma swap (x : Raw A) (g a b) : x g b a = -x g a b := by
  rw [eq_neg_iff_add_eq_zero, x.cocycle, self]


def eval (g : G) (a b : OnePoint ℚ) : Raw A →+ A where
  toFun x := x g a b
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Raw A) (g a b) :
    (∑ i ∈ s, f i) g a b = ∑ i ∈ s, f i g a b :=
  map_sum (eval g a b) f s

def map (f : A →+ B) : Raw A →+ Raw B where
  toFun x := ⟨fun g a b => f (x g a b),
    fun _ _ _ _ => by rw [← map_add, x.cocycle],
    by simp [x.covariant],
    x.smooth'.imp fun _ hx _ hh _ _ _ => by rw [hx _ hh]⟩
  map_zero' := ext fun _ _ _ => f.map_zero
  map_add' _ _ := ext fun _ _ _ => f.map_add _ _

@[simp] lemma map_apply (f : A →+ B) (x : Raw A) (g a b) :
    map f x g a b = f (x g a b) := rfl

lemma map_translate (f : A →+ B) (g : G) (x : Raw A) :
    map f (g • x) = g • map f x := ext fun _ _ _ => rfl

end Raw

variable {p : Nat.Primes}

def Packet.space (t : Packet p) : Submodule ℤ_[p] (Raw (PMod p)) where
  carrier := {x | Central x ∧ Localized t x}
  zero_mem' := ⟨.zero, .zero⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  smul_mem' c _ hx := ⟨hx.1.smul c, hx.2.smul c⟩


/-- Our central automorphic module. -/
def H (t : Packet p) : Type := t.space

namespace H

variable {t : Packet p}

instance : AddCommGroup (H t) := inferInstanceAs (AddCommGroup t.space)
instance : Module ℤ_[p] (H t) := inferInstanceAs (Module ℤ_[p] t.space)

/-- Inclusion. -/
def raw : H t →ₗ[ℤ_[p]] Raw (PMod p) := t.space.subtype

lemma raw_injective : Function.Injective (raw (t := t)) :=
  Subtype.val_injective

@[ext] lemma ext {x y : H t} (h : x.raw = y.raw) : x = y := raw_injective h

lemma central_raw (x : H t) : Central x.raw := x.2.1
lemma localized_raw (x : H t) : Localized t x.raw := x.2.2

def mk (x : Raw (PMod p)) (hc : Central x) (hl : Localized t x) : H t :=
  ⟨x, hc, hl⟩

@[simp] lemma raw_mk (x : Raw (PMod p)) (hc : Central x) (hl : Localized t x) :
    (mk x hc hl).raw = x := rfl

instance : SMul G (H t) :=
  ⟨fun g x => mk _ (x.central_raw.translate g)
    (x.localized_raw.translate x.raw.smooth g)⟩

@[simp] lemma raw_translate (g : G) (x : H t) :
    (g • x).raw = g • x.raw := rfl

instance : DistribMulAction G (H t) :=
  Function.Injective.distribMulAction raw.toAddMonoidHom raw_injective
    (fun _ _ => rfl)

instance : SMulCommClass G ℤ_[p] (H t) where
  smul_comm _ _ _ := raw_injective (smul_comm ..)


@[simp] lemma fixed_raw {K : Level} {x : H t} :
    Fixed K x.raw ↔ Fixed K x :=
  forall_congr' fun _ => forall_congr' fun _ => by rw [← raw_translate, raw_injective.eq_iff]

@[simp] lemma fixedAt_raw {q : Nat.Primes} {L : LocalLevel q} {x : H t} :
    FixedAt q L x.raw ↔ FixedAt q L x :=
  forall_congr' fun _ => forall_congr' fun _ => by rw [← raw_translate, raw_injective.eq_iff]

lemma smooth (x : H t) : Smooth x := by
  simpa [Smooth] using x.raw.smooth

lemma central (x : H t) : Central x :=
  fun g hg => raw_injective (x.central_raw g hg)

@[simp] lemma raw_up (q : Nat.Primes) (x : H t) :
    (up q x).raw = up q x.raw := by simp [up_apply]

@[simp] lemma raw_hecke (q : Nat.Primes) (x : H t) :
    (hecke q x).raw = hecke q x.raw := by simp [hecke_apply]

@[simp] lemma raw_trK (q : Nat.Primes) (x : H t) :
    (trK q x).raw = trK q x.raw := by simp [trK_apply]

lemma raw_diff_pow (q : Nat.Primes) (x : H t) (n : ℕ) :
    ((t.diff q ^ n) x).raw = (t.diff q ^ n) x.raw := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', end_mul_apply, Packet.diff_apply, map_sub,
      raw_hecke, map_zsmul, ih]

lemma localized (x : H t) : Localized t x :=
  x.localized_raw.mono fun _ h => h.imp fun _ hn =>
    raw_injective (by rw [raw_diff_pow, hn, map_zero])

end H

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
