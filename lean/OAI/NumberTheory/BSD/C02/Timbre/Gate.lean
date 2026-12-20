module

public import OAI.NumberTheory.BSD.C02.Chime.Signals

/-!
# Gates for spectral tests

A gate summarizes a program compiled to evaluate an expression. The gate
has an extended signal space (including auxiliary variables), an output,
a method to charge for running with a given continuation, and an operational
semantics for the auxiliary variables in the form of a world lift. We
compile uniformly over centers with shift and interpolation compatibility.
We'll have gates for binary split and for composition.

The key property is `descend`: comparing two continuations *relative to*
the lifted world lets us compare their costs relative to the root. Especially
when the gate itself is free there: for instance then we can reflect
comparisons involving signals that were already at the root.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Timbre

open RankCircuits Bell Set Filter

structure Gate (p : Nat.Primes) (A : Type) [CommRing A] [Algebra (Cp p) A] where
  V : Type
  [ring : CommRing V]
  [alg : Algebra (Cp p) V]
  f : A →ₐ[Cp p] V
  out : V
  pay : Base → Bell p V → Bell p A
  positive (x) {k} : 1 ≤ k → 1 ≤ pay x k
  base (x b k) : pay x (send f b * k) = b * pay x k
  shift_pay (d x k) : slide d (pay x k) = pay (x+d) (slide d k)
  mix_pay {s} (hs : s ∈ Icc (0 : ℝ) 1) (x y) {k l m} (h : Mix s k l m) :
    Mix s (pay x k) (pay y l) (pay ((1-s) • x + s • y) m)
  lift : Base → Bell p A → Bell p V
  rise (x) {b c : Bell p A} : b.Absorbs c → (lift x b).Absorbs (send f c)
  descend {x b k l} :
    lift x b * k ≤ lift x b * l → b * pay x k ≤ b * pay x l

attribute [instance] Gate.ring Gate.alg

namespace Gate

variable {p : Nat.Primes} {A B : Type}
  [CommRing A] [Algebra (Cp p) A] [CommRing B] [Algebra (Cp p) B]
  (E : Gate p A) {x : Base} {b : Bell p A}

def Free (x : Base) (b : Bell p A) : Prop := b.Absorbs (E.pay x 1)

lemma rise_tap (x) {y z a} (h : b.Absorbs (tap p y z a)) :
    (E.lift x b).Absorbs (tap p (E.f y) z a) := by
  simpa using E.rise x h

lemma descend_eq {k l} (h : E.lift x b * k = E.lift x b * l) :
    b * E.pay x k = b * E.pay x l :=
  le_antisymm (E.descend h.le) (E.descend h.ge)

variable {E}

lemma Free.pay_one (h : E.Free x b) : b * E.pay x 1 = b :=
  Absorbs.eq h (E.positive x le_rfl)

lemma Free.pay_send (h : E.Free x b) (c) : b * E.pay x (send E.f c) = b * c := by
  rw [← mul_one (send E.f c), E.base, mul_comm c, ← mul_assoc, h.pay_one]

lemma Free.reflect (h : E.Free x b) {c d}
    (k : E.lift x b * send E.f c ≤ E.lift x b * send E.f d) : b * c ≤ b * d := by
  simpa only [h.pay_send] using E.descend k

lemma Free.absorbs_iff (h : E.Free x b) (c) :
    (E.lift x b).Absorbs (send E.f c) ↔ b.Absorbs c := by
  refine ⟨fun k => ?_, E.rise x⟩
  have s : b * c ≤ b * 1 := h.reflect (by simpa using k.le)
  simpa [Bell.Absorbs] using s

variable (E)

abbrev pure (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A] (y : A) :
    Gate p A where
  V := A
  f := AlgHom.id _ _
  out := y
  pay _ k := k
  positive _ _ h := h
  base _ _ _ := by rw [send_id]
  shift_pay _ _ _ := rfl
  mix_pay _ _ _ _ _ _ h := h
  lift _ b := b
  rise _ _ _ h := by rwa [send_id]
  descend h := h

lemma free_pure (y : A) : (pure p y).Free x b :=
  (mul_one b).le

abbrev chain (F : Gate p E.V) (out : F.V) : Gate p A where
  V := F.V
  f := F.f.comp E.f
  out := out
  pay x k := E.pay x (F.pay x k)
  positive x _ h := E.positive x (F.positive x h)
  base _ _ _ := by rw [← send_send, F.base, E.base]
  shift_pay _ _ _ := by rw [E.shift_pay, F.shift_pay]
  mix_pay hs x y _ _ _ h := E.mix_pay hs x y (F.mix_pay hs x y h)
  lift x b := F.lift x (E.lift x b)
  rise x _ _ h := by rw [← send_send]; exact F.rise x (E.rise x h)
  descend h := E.descend (F.descend h)

lemma Free.chain {E : Gate p A} {F : Gate p E.V} (h : E.Free x b) (g : F.Free x (E.lift x b))
    (out) : (E.chain F out).Free x b :=
  (E.descend (g.pay_one.trans (mul_one _).symm).le).trans h

/-- Naturality data. -/
structure Square (F : Gate p B) (g : A →ₐ[Cp p] B) (i : E.V →ₐ[Cp p] F.V) : Prop where
  comm (a) : i (E.f a) = F.f (g a)
  pay (x k) : send g (E.pay x k) = F.pay x (send i k)
  output : i E.out = F.out

def Sim (F : Gate p B) (g : A →ₐ[Cp p] B) : Prop :=
  ∃ i, E.Square F g i

lemma sim_pure (g : A →ₐ[Cp p] B) (y : A) :
    (pure p y).Sim (pure p (g y)) g :=
  ⟨g, fun _ => rfl, fun _ _ => rfl, rfl⟩

lemma Square.chain {E : Gate p A} {F : Gate p B} {g i} (h : E.Square F g i)
    {M : Gate p E.V} {N : Gate p F.V} {j} (k : M.Square N i j) {y z}
    (e : j y = z) :
    (E.chain M y).Sim (F.chain N z) g :=
  ⟨j, fun a => (k.comm _).trans (congrArg _ (h.comm a)),
    fun x c => (h.pay x _).trans (congrArg _ (k.pay x c)), e⟩

lemma mid_shift {s} (hs : s ∈ Icc (0 : ℝ) 1) (x y) (z : Site) :
    Mid s (shift x z) (shift y z) (shift ((1-s) • x + s • y) z) := by
  constructor <;> rw [rho_shift_same,rho_shift_same,dist_eq_norm,dist_eq_norm]
  · rw [show x - ((1-s) • x + s • y) = s • (x-y) by module,
      norm_smul, Real.norm_of_nonneg hs.1]
  · rw [show (1-s) • x + s • y - y = (1-s) • (x-y) by module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]

def ping (x : Base) (r : ℝ) := E.pay x (tap p E.out (loc x) r)

lemma ping_pos (x r) : 1 ≤ E.ping x r :=
  E.positive x (stock_tap ..).pos

lemma ping_shift (d x r) : slide d (E.ping x r) = E.ping (x+d) r := by
  rw [ping, E.shift_pay, tap, slide, move_taps]
  rfl

lemma ping_mix {s} (hs : s ∈ Icc (0 : ℝ) 1) (x y) {a d r}
    (hr : r ≤ (1-s)*a + s*d) :
    Mix s (E.ping x a) (E.ping y d) (E.ping ((1-s) • x + s • y) r) :=
  E.mix_pay hs x y (mix_taps _ (Eventually.of_forall fun _ => by
    simpa using mid_shift hs x y 0) (Eventually.of_forall fun _ => hr))

lemma Sim.send_ping {E : Gate p A} {F : Gate p B} {g} (h : E.Sim F g) (x r) :
    send g (E.ping x r) = F.ping x r := by
  obtain ⟨_,h⟩ := h
  rw [ping, h.pay, send_tap, h.output, ping]

/-! ### Basic binary-split gates -/

def translate (x : Base) (u : ℕ+ → Shot) (t : ℕ+) := (u t).map (shift x)

lemma translate_twice (x d) (u) :
    (fun t => Shot.map (slideEquiv d) (translate x u t)) = translate (x+d) u := by
  funext t
  exact congrArg (fun z => Shot.mk z (u t).depth) (shift_shift x d _)

lemma blend {s} (hs : s ∈ Icc (0 : ℝ) 1) (x y u t) :
    Shot.Blend s (translate x u t) (translate y u t)
      (translate ((1-s) • x + s • y) u t) :=
  ⟨mid_shift hs x y _, by simp only [translate, Shot.map]; ring⟩

lemma fee_eq (x u d t) :
    fee t (translate x u t) (translate x d t) = fee t (u t) (d t) := by
  simp [fee, translate, Shot.map]

open Polynomial

/-- Positivity condition. -/
def Good (p : Nat.Primes) (u d : ℕ+ → Shot) : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra (Cp p) A] (y : A) (x),
    1 ≤ masks p (fun _ => y) (translate x u) (translate x d)

variable {u d : ℕ+ → Shot}

lemma descend_binds {y : ℕ+ → A} {k l}
    (h : send CAlgHom b * splits p y u d * k ≤ send CAlgHom b * splits p y u d * l) :
    b * binds p y u d k ≤ b * binds p y u d l := by
  rw [binds_eq, binds_eq, ← mul_assoc, ← mul_assoc b, ← Bell.roots_mul, ← Bell.roots_mul]
  rw [mul_assoc,mul_assoc] at h
  exact mul_le_mul_left ((Bell.roots p u).monotone h) _

abbrev fork (h : Good p u d) (y : A) (out : A[X]) : Gate p A where
  V := A[X]
  f := CAlgHom
  out := out
  pay x := binds p (fun _ => y) (translate x u) (translate x d)
  positive x _ g := (h y x).trans ((binds ..).monotone g)
  base _ _ _ := binds_mul ..
  shift_pay _ _ _ := by
    rw [slide, move_binds, translate_twice, translate_twice]
  mix_pay hs x z _ _ _ g := g.binds _
    (.of_forall (blend hs x z u)) (.of_forall (blend hs x z d))
    (.of_forall fun _ => by simp only [fee_eq]; ring)
  lift x c := send CAlgHom c * splits p (fun _ => y) (translate x u) (translate x d)
  rise _ _ _ g := (g.send _).mul_right _
  descend g := descend_binds g

variable (h : Good p u d) (y : A) (out : A[X])

lemma fork_free :
    (fork h y out).Free x b ↔
      b.Absorbs (masks p (fun _ => y) (translate x u) (translate x d)) :=
  Iff.rfl

lemma sim_fork (g : A →ₐ[Cp p] B) {out'}
    (e : mapAlgHom g out = out') :
    (fork h y out).Sim (fork h (g y) out') g :=
  ⟨mapAlgHom g, fun a => by
    change mapAlgHom g (C a) = C (g a)
    simp,
    fun _ _ => send_binds .., e⟩

lemma fork_up (x b) :
    ((fork h y out).lift x b).Absorbs (taps p (fun _ => X)
      (fun t => shift x (u t).site) (fun t => (u t).depth)) :=
  (((stock_taps ..).absorbs.mul_right _).mul_left _)

lemma fork_down (x b) :
    ((fork h y out).lift x b).Absorbs (taps p (fun _ => C y - X)
      (fun t => shift x (d t).site) (fun t => (d t).depth)) :=
  (((stock_taps ..).absorbs.mul_left _).mul_left _)

end Gate
end OAI.NumberTheory.BSD.C02.Timbre
