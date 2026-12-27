module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Ticket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI

/-!
# Descent formally from absence of new vectors

Let Q be a finite set of primes where new vectors vanish. We can
descend level by the pair of trace operators at each prime, giving
cardinality bounds on Iwahori spaces when we have them on spherical
spaces. And we have a single-element descent preserving a lower bound
on the order; for this we allow the slightly deeper ticket levels
provided a square-zero condition holds on our element. The descent
operators preserve many auxiliary conditions, via commuting with
every local-equivariant operator.

* `Descent.card`
* `Descent.order`
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge

open Auto
open Nat (Primes)

variable {V : Type*} [AddCommGroup V] [DistribMulAction G V]
  {x : V} {p q : Primes} {n : ℕ} {Q : Finset Primes}

namespace Ticket

variable (T : Ticket q n)

/-- Diamond minus identity. -/
def diff : AddMonoid.End V :=
  shift (hereK q T.step) - 1

lemma diff_apply (x : V) : T.diff x = hereK q T.step • x - x := rfl

lemma iw_fixed (hx : FixedAt q T.low x) (he : hereK q T.step • x = x) :
    FixedAt q (iw q) x := by
  intro g hg
  obtain ⟨k,hk⟩ := T.cover g hg
  change (T.step ^ k)⁻¹ * g ∈ T.low.sub at hk
  calc
    _ = hereK q (T.step ^ k) • x := by
      rw [← inv_smul_eq_iff,← mul_smul,← map_inv,← map_mul,hx _ hk]
    _ = x := by rw [map_pow]; exact (MulAction.stabilizer G x).pow_mem he _

/-- The ticket hypothesis needed for descending. -/
def Good (x : V) : Prop := FixedAt q T.low x ∧ (T.diff ^ 2) x = 0

lemma good_map (hx : T.Good x) {f : AddMonoid.End V} (hf : LocalComm q f) :
    T.Good (f x) := by
  have c (y) : T.diff (f y) = f (T.diff y) := by
    rw [diff_apply,diff_apply,map_sub,hf.map_hereK]
  refine ⟨hf.fixed hx.1,?_⟩
  rw [sq, end_mul_apply, c, c, ← end_mul_apply T.diff, ← sq, hx.2, map_zero]

end Ticket

namespace Descent

/-- Double centralizer of the action at Q. -/
def Based (Q : Finset Primes) (f : AddMonoid.End V) : Prop :=
  ∀ u : AddMonoid.End V, (∀ q ∈ Q, LocalComm q u) → ∀ y, u (f y) = f (u y)

variable {f g : AddMonoid.End V}

lemma Based.mono (hf : Based Q f) {Q'} (h : Q ⊆ Q') :
    Based Q' f := fun u hu => hf u (fun q hq => hu q (h hq))

lemma Based.one : Based Q (1 : AddMonoid.End V) := fun _ _ _ => rfl

lemma Based.mul (hf : Based Q f) (hg : Based Q g) : Based Q (f*g) :=
  fun u h x => by rw [end_mul_apply,end_mul_apply,hf u h,hg u h]

lemma Based.nsmul (hf : Based Q f) (n : ℕ) : Based Q (n • f) :=
  fun u h x => by change u (n • f x) = n • f (u x); rw [map_nsmul,hf u h]

lemma Based.away (hf : Based Q f) (h : q ∉ Q) : LocalComm q f :=
  fun g x => (hf (shift (here q g)) (fun r hr =>
    LocalComm.of_shift _ (by simp [ne_of_mem_of_not_mem hr h])) x).symm

lemma Based.smul {R : Type*} [DistribSMul R V] [SMulCommClass G R V]
    (hf : Based Q f) (c : R) (x : V) : f (c • x) = c • f x :=
  (hf (DistribSMul.toAddMonoidHom _ c)
    (fun _ _ _ _ => (smul_comm _ c _).symm) x).symm

/-- Iwahori at Q. -/
def Iw (Q : Finset Primes) (x : V) : Prop :=
  ∀ q ∈ Q, FixedAt q (iw q) x

/-- Spherical at Q. -/
def Sph (Q : Finset Primes) (x : V) : Prop :=
  ∀ q ∈ Q, FixedAt q ⊤ x

def Clear (V : Type*) [AddCommGroup V] [DistribMulAction G V]
    (Q : Finset Primes) : Prop :=
  ∀ q ∈ Q, ∀ x : V, NewAt q x → x = 0

private def tr (q : Primes) : Bool → AddMonoid.End V
  | false => trK q
  | true => trK q * shift (weyl q)

private lemma tr_fixed (hx : FixedAt q (iw q) x) (i) :
    FixedAt q ⊤ (tr q i x) := by
  cases i
  · exact hx.trK
  · exact hx.weyl.trK

private lemma tr_based (q) (i) :
    Based {q} (tr (V := V) q i) := by
  intro u h y
  have e := h q (by simp)
  cases i
  · exact e.map_trK y
  · simp [tr, end_mul_apply,e.map_trK,e.map_weyl]

private lemma traces (h : Clear V Q) :
    ∃ (ι : Type) (_ : Finite ι), Nat.card ι = 2 ^ Q.card ∧
    ∃ F : ι → AddMonoid.End V,
      (∀ i, Based Q (F i)) ∧
      (∀ x, Iw Q x → ∀ i, Sph Q (F i x)) ∧
      (∀ x, Iw Q x → (∀ i, F i x = 0) → x = 0) := by
  induction Q using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,by simp,fun _ => 1,fun _ => .one,
      fun _ _ _ _ h => by simp at h,fun _ _ h => h ()⟩
  | @insert q Q hq ih =>
    obtain ⟨ι,hfin,hcard,F,hF,hs,hi⟩ := ih (fun r hr => h r (by simp [hr]))
    have here (x : V) (hx : Iw (insert q Q) x) : FixedAt q (iw q) x := hx q (by simp)
    have w (x : V) (hx : Iw (insert q Q) x) (i) : Iw Q (tr q i x) :=
      fun r hr => ((tr_based q i).away (by simp [ne_of_mem_of_not_mem hr hq])).fixed
        (hx r (by simp [hr]))
    refine ⟨ι × Bool,inferInstance,?_,fun i => F i.1 * tr q i.2,fun i =>
      ((hF i.1).mono (Finset.subset_insert ..)).mul ((tr_based q i.2).mono (by simp)),?_,?_⟩
    · simp [Nat.card_prod,hcard,hq,pow_succ]
    · intro x hx i r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact ((hF i.1).away hq).fixed (tr_fixed (here x hx) i.2)
      · exact hs _ (w x hx i.2) i.1 r hr
    · intro x hx he
      have e i := hi _ (w x hx i) (fun j => he (j,i))
      exact h q (by simp) x ⟨here x hx,e false,e true⟩

/-- A cardinality bound by descent to the spherical level. -/
lemma card (h : Clear V Q) {P : V → Prop} (P' : V → Prop)
    (hfin : Finite {x // P' x}) (hp : ∀ x, P x → Iw Q x)
    (hm : ∀ x, P x → ∀ f, Based Q f → Sph Q (f x) → P' (f x)) :
    Nat.card {x // P x} ≤ Nat.card {x // P' x} ^ (2 ^ Q.card) := by
  obtain ⟨ι,hι,hcard,F,hF,hs,hi⟩ := traces h
  rw [← hcard,← Nat.card_fun]
  refine Nat.card_le_card_of_injective (fun x i =>
    ⟨F i x,hm x x.property _ (hF i) (hs _ (hp _ x.property) i)⟩) ?_
  rintro ⟨x,hx⟩ ⟨y,hy⟩ e
  exact Subtype.ext (sub_eq_zero.mp (hi (x-y)
    (fun q hq => (hp x hx q hq).sub (hp y hy q hq))
    fun i => by rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val (congrFun e i)))

private lemma to_iw (T : Ticket q n) (hx : T.Good x) (a : ℕ)
    (hne : (a*a) • x ≠ 0) :
    ∃ f : AddMonoid.End V, Based {q} f ∧ FixedAt q (iw q) (f x) ∧ a • f x ≠ 0 := by
  have fix {y : V} (hy : FixedAt q T.low y) (he : T.diff y = 0) :=
    T.iw_fixed hy (sub_eq_zero.mp he)
  by_cases e : a • T.diff x = 0
  · have w := fix (hx.1.smul a) (by rw [map_nsmul]; exact e)
    rw [mul_smul] at hne
    exact ⟨_, Based.one.nsmul a,w,hne⟩
  · refine ⟨T.diff, ?_, fix ?_ ?_, e⟩
    · intro u h y
      rw [Ticket.diff_apply,Ticket.diff_apply,map_sub,(h q (by simp)).map_hereK]
    · exact (hx.1.hereK_translate (T.cosets.normal _)).sub hx.1
    · rw [← end_mul_apply,← sq]; exact hx.2

private lemma survive (T : (q : Primes) → q ∈ Q → Ticket q n)
    (hx : ∀ q h, (T q h).Good x) (a : ℕ)
    (hne : (a ^ (2 ^ Q.card)) • x ≠ 0) :
    ∃ f : AddMonoid.End V, Based Q f ∧ Iw Q (f x) ∧ a • f x ≠ 0 := by
  induction Q using Finset.induction_on generalizing x with
  | empty =>
    exact ⟨1,.one,by simp [Iw],by simpa using hne⟩
  | @insert q Q hq ih =>
    rw [Finset.card_insert_of_notMem hq,pow_succ,pow_mul,sq] at hne
    obtain ⟨f,hf,hqf,hef⟩ := to_iw _ (hx q (by simp)) _ hne
    obtain ⟨g,hg,hQ,hne⟩ := ih (fun r hr => T r (by simp [hr]))
      (fun r hr => Ticket.good_map _ (hx r _) (hf.away (by simp [ne_of_mem_of_not_mem hr hq]))) hef
    refine ⟨_, (hg.mono (Finset.subset_insert ..)).mul (hf.mono (by simp)), ?_,hne⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact (hg.away hq).fixed hqf
    · exact hQ r hr

/-- Keep a nonvanishing multiple while descending to spherical. -/
lemma nonzero (h : Clear V Q) (T : (q : Primes) → q ∈ Q → Ticket q n)
    (hx : ∀ q h, (T q h).Good x) (a : ℕ)
    (hne : (a ^ (2 ^ Q.card)) • x ≠ 0) :
    ∃ f : AddMonoid.End V, Based Q f ∧ Sph Q (f x) ∧ a • f x ≠ 0 := by
  obtain ⟨g,hg,hQ,hne⟩ := survive T hx a hne
  obtain ⟨ι,_,_,F,hF,hs,hi⟩ := traces h
  obtain ⟨i,he⟩ : ∃ i, F i (a • g x) ≠ 0 := by
    by_contra! hf
    exact hne (hi _ (fun q hq => (hQ q hq).smul a) hf)
  rw [map_nsmul] at he
  exact ⟨_,(hF i).mul hg,hs _ hQ i,he⟩

/-- Descend keeping a lower bound on order and adjusting to exact order. -/
lemma order (h : Clear V Q) (T : (q : Primes) → q ∈ Q → Ticket q n)
    (hx : ∀ q h, (T q h).Good x) (p : Primes) {r : ℕ} (hr : 0 < r)
    (ho : addOrderOf x = p.val ^ (r * 2 ^ Q.card)) :
    ∃ f : AddMonoid.End V, Based Q f ∧ Sph Q (f x) ∧ addOrderOf (f x) = p.val ^ r := by
  have hp := p.property.one_lt
  obtain ⟨f,hf,hs,he⟩ := nonzero h T hx (p.val ^ (r-1)) (by
    rw [← pow_mul,Ne,← addOrderOf_dvd_iff_nsmul_eq_zero,ho]
    exact Nat.not_dvd_of_pos_of_lt (by positivity) (pow_lt_pow_right₀ hp
      (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))))
  have hd : addOrderOf (f x) ∣ p.val ^ (r * 2 ^ Q.card) := by
    rw [← ho]
    exact addOrderOf_map_dvd f x
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow p.property).mp hd
  rw [Ne,← addOrderOf_dvd_iff_nsmul_eq_zero,hk] at he
  have le : r ≤ k := by
    by_contra! hl
    exact he (pow_dvd_pow _ (by omega))
  refine ⟨_,hf.nsmul (p.val ^ (k-r)),fun q hq => (hs q hq).smul (p.val ^ (k-r)),?_⟩
  change addOrderOf (p.val ^ (k-r) • f x) = _
  rw [addOrderOf_nsmul_of_dvd (by positivity) (by rw [hk]; exact pow_dvd_pow _ (by omega)),hk]
  exact Nat.div_eq_of_eq_mul_right (by positivity) (by rw [← pow_add]; congr 1; omega)

end Descent

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge
