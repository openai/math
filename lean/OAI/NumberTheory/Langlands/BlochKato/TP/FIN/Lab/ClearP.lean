module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Pay
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Clearing a p-denominator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Filter

variable {A B E : Type} [CommRing A] [CommRing B] [Ring E]

structure ClearP (p : ℕ) (f : A →+* B) : Prop where
  inj : Function.Injective f
  clear (b) : ∃ n : ℕ, ∃ a, (p:B)^n * b = f a

variable {p : ℕ} {f : A →+* B}

namespace ClearP

lemma eventually_clear (h : ClearP p f) (b) :
    ∀ᶠ n : ℕ in atTop, ∃ a, (p:B)^n * b = f a := by
  obtain ⟨m,a,e⟩ := h.clear b
  filter_upwards [eventually_ge_atTop m] with n ge
  exact ⟨p ^ (n-m) * a,by rw [map_mul,map_pow,map_natCast,← e,← mul_assoc,← pow_add,
    Nat.sub_add_cancel ge]⟩

lemma value (h : ClearP p f) (g : A →+* E) (hp : IsUnit (p:E)) (b) :
    ∃ x, ∀ (n : ℕ) (a), (p:B)^n * b = f a → (p:E)^n * x = g a := by
  obtain ⟨m,c,e⟩ := h.clear b
  obtain ⟨u,r⟩ := (hp.pow m).exists_right_inv
  refine ⟨u * g c,fun n a ea => (hp.pow m).mul_left_cancel ?_⟩
  have cr : (p:A)^n * c = p^m * a :=
    h.inj (by simp only [map_mul,map_pow,map_natCast,← e,← ea]; rw [mul_left_comm])
  rw [← mul_assoc ((p:E)^m) ((p:E)^n),← pow_add,add_comm,pow_add,mul_assoc,
      ← mul_assoc _ u,r,one_mul]
  simpa only [map_mul,map_pow,map_natCast] using congrArg g cr

lemma exists_lift (h : ClearP p f) (g : A →+* E) (hp : IsUnit (p:E)) :
    ∃ l : B →+* E, ∀ a, l (f a) = g a := by
  choose l spec using h.value g hp
  have ext (a) : l (f a) = g a := by simpa using spec (f a) 0 a (by simp)
  refine ⟨{ toFun := l
            map_zero' := by simpa using ext 0
            map_one' := by simpa using ext 1
            map_add' := ?_
            map_mul' := ?_ },ext⟩
  · intro x y
    obtain ⟨m,a,ea⟩ := h.clear x
    obtain ⟨n,b,eb⟩ := h.clear y
    apply (hp.pow (m+n)).mul_left_cancel
    rw [spec _ _ (a*b) (by rw [map_mul,pow_add,mul_mul_mul_comm,ea,eb]), map_mul,
        ← spec x m a ea, ← spec y n b eb,pow_add]
    rw [mul_assoc, ← mul_assoc (l x), ← ((Nat.cast_commute p (l x)).pow_left n).eq]
    simp only [mul_assoc]
  · intro x y
    obtain ⟨n,⟨a,ea⟩,b,eb⟩ := ((h.eventually_clear x).and (h.eventually_clear y)).exists
    apply (hp.pow n).mul_left_cancel
    rw [mul_add,spec x n a ea,spec y n b eb,← map_add]
    exact spec _ _ _ (by rw [map_add,mul_add,ea,eb])

variable {I : Type} {D R : I → Type} [∀ i, CommRing (D i)] [∀ i, CommRing (R i)]

def piMap (g : ∀ i, D i →+* R i) : (∀ i, D i) →+* ∀ i, R i :=
  RingHom.pi fun i => (g i).comp (Pi.evalRingHom _ i)

lemma pi [Finite I] {g : ∀ i, D i →+* R i} (h : ∀ i, ClearP p (g i)) :
    ClearP p (piMap g) where
  inj _ _ e := funext fun i => (h i).inj (congrFun e i)
  clear b := by
    have : ∀ᶠ n : ℕ in atTop, ∀ i, ∃ a, (p : R i)^n * b i = g i a :=
      eventually_all.mpr fun i => (h i).eventually_clear _
    obtain ⟨n,e⟩ := this.exists
    choose a ha using e
    exact ⟨n,a,funext ha⟩

variable {V : Type} [AddCommGroup V]

def act (h : ClearP p f) (a : Act A V) (hp : IsUnit (p : AddMonoid.End V)) : Act B V :=
  ⟨(h.exists_lift a.action hp).choose⟩

lemma act_apply (h : ClearP p f) (a : Act A V) (hp) (r) :
    h.act a hp (f r) = a r :=
  (h.exists_lift a.action hp).choose_spec _

end ClearP

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

lemma act_nat (a : Act A V) (p : ℕ) (v) : a p v = p • v := by
  rw [Act.op,map_natCast]
  exact AddMonoid.End.natCast_apply _ _

lemma act_inj (a : Act A V) {x} (u : IsUnit x) : Function.Injective (a x) := by
  obtain ⟨y,e⟩ := u.exists_left_inv
  intro v w h
  have := congrArg (a y) h
  rwa [← act_mul,← act_mul,e,act_one] at this

lemma ClearP.sync (h : ClearP p f) (hp : IsUnit (p:B))
    {a : Act B V} {b : Act B W} {g : V →+ W}
    (hs : ∀ x v, g (a (f x) v) = b (f x) (g v)) :
    Sync a b g := by
  intro y v
  obtain ⟨n,x,e⟩ := h.clear y
  apply act_inj b (hp.pow n)
  rw [← act_mul,e,← hs,← e,act_mul,
      ← Nat.cast_pow,act_nat,act_nat,map_nsmul]

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
