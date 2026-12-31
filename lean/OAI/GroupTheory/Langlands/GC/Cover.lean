module

public import OAI.GroupTheory.Langlands.GC.Stable
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Coverings and split coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open Topology Filter

/-- Discrete quotient group. -/
structure Cover (G Δ : Type) [Group G] [TopologicalSpace G] [Group Δ] where
  q : G →* Δ
  surj : Function.Surjective q
  smooth : ∀ᶠ g in 𝓝 (1 : G), q g = 1

variable {G Δ : Type} [Group G] [TopologicalSpace G] [Group Δ]

namespace Cover

variable (c : Cover G Δ) (A : GMod G)

/-- Trivial on the cover. -/
def Split : Prop :=
  ∀ g, c.q g = 1 → ∀ x, A.ρ g x = x

/-- Trivial mod p on the cover. -/
def Residual (p : ℕ) (A : GMod G) : Prop :=
  ∀ g, c.q g = 1 → ∀ x, ∃ y, p • y = A.ρ g x - x

variable {c A} {B : GMod G} {p : ℕ}

theorem Split.residual (h : c.Split A) : c.Residual p A :=
  fun g hg x ↦ ⟨0, by rw [smul_zero,h g hg,sub_self]⟩

theorem Residual.split (h : c.Residual p A) (k : Kills p A) : c.Split A :=
  fun g hg x ↦ by
    obtain ⟨y,hy⟩ := h g hg x
    exact sub_eq_zero.mp (hy.symm.trans (k y))

theorem Residual.surj (h : c.Residual p A) (f : GMod.Hom A B)
    (hf : Function.Surjective f.f) :
    c.Residual p B := by
  intro g hg x
  obtain ⟨x,rfl⟩ := hf x
  obtain ⟨y,hy⟩ := h g hg x
  exact ⟨f.f y, by rw [← map_nsmul,hy,map_sub,f.comm]⟩

theorem Split.surj (h : c.Split A) (f : GMod.Hom A B) (hf : Function.Surjective f.f) :
    c.Split B := by
  intro g hg x
  obtain ⟨x,rfl⟩ := hf x
  rw [← f.comm,h g hg]

theorem Split.inj (h : c.Split B) (f : GMod.Hom A B) (hf : Function.Injective f.f) :
    c.Split A :=
  fun g hg _ ↦ hf (by rw [f.comm,h g hg])

variable (c)

/-- Set-theoretic lift. -/
def lift (d : Δ) : G := (c.surj d).choose

theorem lift_q (d : Δ) : c.q (c.lift d) = d :=
  (c.surj d).choose_spec

/-- Action of a lift. -/
def act (A : GMod G) (d : Δ) := A.ρ (c.lift d)

variable {c}

theorem Split.act_q (h : c.Split A) (g x) :
    c.act A (c.q g) x = A.ρ g x := by
  apply A.act_injective g⁻¹
  rw [A.act_inv_act, act, ← A.act_mul]
  exact h _ (by rw [map_mul,lift_q,map_inv,inv_mul_cancel]) x

theorem Split.act_one (h : c.Split A) (x) :
    c.act A 1 x = x :=
  h _ (c.lift_q 1) x

theorem Split.act_mul (h : c.Split A) (d e x) :
    c.act A (d*e) x = c.act A d (c.act A e x) := by
  obtain ⟨d,rfl⟩ := c.surj d
  obtain ⟨e,rfl⟩ := c.surj e
  rw [← map_mul,h.act_q,h.act_q,h.act_q,A.act_mul]

variable (c) {J : Type} [Group J] [TopologicalSpace J]

/-- Restrict to another base group and subgroup of Δ. -/
def res (P : Subgroup Δ) (j : J →ₜ* G) (mem : ∀ x, c.q (j x) ∈ P)
    (surj : ∀ d ∈ P, ∃ x, c.q (j x) = d) : Cover J P where
  q := (c.q.comp j.toMonoidHom).codRestrict _ mem
  surj d := let ⟨x,h⟩ := surj d d.2; ⟨x,Subtype.ext h⟩
  smooth :=
    have t : Tendsto j (𝓝 1) (𝓝 1) := (map_one j) ▸ j.continuous.continuousAt
    (t.eventually c.smooth).mono fun _ h ↦ Subtype.ext h

theorem Split.res {c : Cover G Δ} (h : c.Split A) (P : Subgroup Δ) (j : J →ₜ* G) (mem surj) :
    (c.res P j mem surj).Split (A.res j) :=
  fun _ hj ↦ h _ (congrArg Subtype.val hj)

end Cover

variable {A M : GMod G} {p : ℕ}

/-- Trivial action. -/
def GMod.Triv (A : GMod G) : Prop := ∀ g x, A.ρ g x = x

/-- A choice of frame on a trivial line. -/
structure Line (p : ℕ) (M : GMod G) where
  triv : M.Triv
  disc : DiscreteTopology M
  b : M ≃+ ZMod p

namespace Line

variable (l : Line p M)

include l in
theorem card : Nat.card M = p :=
  (Nat.card_congr l.b.toEquiv).trans (Nat.card_zmod p)

include l in
theorem kills : Kills p M :=
  fun _ ↦ l.b.injective (by rw [map_nsmul,map_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul])

include l in
theorem finiteP [NeZero p] : M.FiniteP p :=
  ⟨Finite.of_injective _ l.b.injective,l.disc,1,by rw [pow_one]; exact l.kills⟩

def pair : GMod.Pair M M M where
  mul := biadd (fun x y ↦ l.b.symm (l.b x * l.b y))
    (fun _ _ _ ↦ by rw [map_add,add_mul,map_add])
    (fun _ _ _ ↦ by rw [map_add,mul_add,map_add])
  cont := letI := l.disc; continuous_of_discreteTopology
  comm _ _ _ := by rw [l.triv,l.triv,l.triv]

theorem pair_b (x y) : l.b (l.pair.mul x y) = l.b x * l.b y :=
  l.b.apply_symm_apply _

theorem pair_one_left (x) : l.pair.mul (l.b.symm 1) x = x :=
  l.b.injective (by rw [pair_b,AddEquiv.apply_symm_apply,one_mul])

theorem pair_one_right (x) : l.pair.mul x (l.b.symm 1) = x :=
  l.b.injective (by rw [pair_b,AddEquiv.apply_symm_apply,mul_one])

theorem pair_dual : Nondegenerate l.pair.mul :=
  ⟨fun _ h ↦ (l.pair_one_right _).symm.trans (h _),
   fun _ h ↦ (l.pair_one_left _).symm.trans (h _)⟩

end Line

namespace Cover

open AddSubgroup

variable {c : Cover G Δ} [hp : Fact p.Prime]

theorem Split.fixed [Finite A] [Nontrivial A] (s : c.Split A)
    (pg : IsPGroup p Δ) (k : Kills p A) :
    ∃ x : A, x ≠ 0 ∧ ∀ g, A.ρ g x = x := by
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  have hd : p ∣ Nat.card A := by
    rw [← addOrderOf_eq_prime (k x) hx]
    exact addOrderOf_dvd_natCard x
  let : MulAction Δ A := {
    smul d := c.act A d
    one_smul := s.act_one
    mul_smul := s.act_mul }
  obtain ⟨y,hy,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hd
    (a := 0) (fun d ↦ map_zero (c.act A d))
  exact ⟨y,ne.symm,fun g ↦ (s.act_q g y).symm.trans (hy _)⟩

theorem Split.find_line [Finite A] [Nontrivial A] (s : c.Split A)
    (pg : IsPGroup p Δ) (k : Kills p A) :
    ∃ e : ZMod p →+ A, Function.Injective e ∧ ∀ g x, A.ρ g (e x) = e x := by
  obtain ⟨y,ne,hy⟩ := s.fixed pg k
  let z : zmultiples y := ⟨y,mem_zmultiples y⟩
  have gen : ∀ x : zmultiples y, x ∈ zmultiples z := by
    rintro ⟨_,n,rfl⟩
    exact ⟨n,rfl⟩
  let e : ZMod p ≃+ zmultiples y := zmodAddEquivOfGenerator gen
    (by rw [Nat.card_zmultiples,addOrderOf_eq_prime (k y) ne])
  refine ⟨(zmultiples y).subtype.comp e.toAddMonoidHom,
    fun _ _ h ↦ e.injective (Subtype.ext h), fun g x ↦ ?_⟩
  obtain ⟨n,hn⟩ := (e x).2
  change A.ρ g (e x).val = (e x).val
  rw [← hn,map_zsmul,hy]

theorem Split.line [DiscreteTopology A] (s : c.Split A)
    (pg : IsPGroup p Δ) (k : Kills p A) (card : Nat.card A = p) :
    Nonempty (Line p A) := by
  have : Finite A := (Nat.card_pos_iff.mp (by rw [card]; exact hp.out.pos)).2
  have : Nontrivial A := (Finite.one_lt_card_iff_nontrivial).mp
    (by rw [card]; exact hp.out.one_lt)
  obtain ⟨e,h,fixed⟩ := s.find_line pg k
  have b := h.bijective_of_nat_card_le (by rw [card,Nat.card_zmod])
  exact ⟨⟨fun g x ↦ by obtain ⟨x,rfl⟩ := b.surjective x; exact fixed g x,
    inferInstance,(AddEquiv.ofBijective e b).symm⟩⟩

/-- Induct with a fixed line on the left. -/
theorem induction_line (l : Line p M) (pg : IsPGroup p Δ)
    (P : ∀ A : GMod G, A.FiniteP p → Prop)
    (zero : ∀ A h, Subsingleton A.carrier → P A h)
    (step : ∀ A B (f : GMod.Hom M A) (g : GMod.Hom A B), SES f.f g.f →
      ∀ h k, P B k → P A h)
    (h : A.FiniteP p) (s : c.Split A) (k : Kills p A) : P A h := by
  induction e : Nat.card A using Nat.strong_induction_on generalizing A with
  | h n ih =>
    cases subsingleton_or_nontrivial A with
    | inl z => exact zero A h z
    | inr z =>
      have := h.finite
      obtain ⟨a,hf,fixed⟩ := s.find_line pg k
      have := l.disc
      let f : GMod.Hom M A := {
        f := a.comp l.b.toAddMonoidHom
        cont := continuous_of_discreteTopology
        comm g x := by rw [l.triv,AddMonoidHom.comp_apply,fixed] }
      have ses := f.ses_range (fun _ _ he ↦ l.b.injective (hf he))
      apply step _ _ f _ ses h (f.range.finiteP_quot h)
      apply ih _ _ _ (s.surj _ ses.surj) (k.surj ses.surj) rfl
      rw [← e,ses.card,l.card]
      exact lt_mul_of_one_lt_left Nat.card_pos hp.out.one_lt

end Cover

end OAI.GroupTheory.Langlands.GC
