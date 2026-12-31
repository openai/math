module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Lor

/-! The data on a rectangle, and charges. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

/-- Lorentz-valued degree on cuts and Euler value. -/
@[ext] structure Packet (L α : Type*) where
  m : L → Lor α
  e : ℝ

namespace Packet

variable {L α : Type*}

def a (P : Packet L α) (x : L) : ℝ := (P.m x).1
def b (P : Packet L α) (x : L) : ℝ := (P.m x).2.1

open Lor

variable [Fintype α]

def dot (P : Packet L α) (p : Lor α) (x : L) : ℝ := pair p (P.m x)

variable [Lattice L] [Ranked L]

/-- One charge. -/
def one (P : Packet L α) (x : L) (p : Lor α) : Packet L α where
  m y := P.m y + rk (y ⊓ x) • p
  e := P.e + P.dot p x + rk x * Q p

lemma one_add (P : Packet L α) (x : L) (p q : Lor α) :
    (P.one x p).one x q = P.one x (p+q) := by
  apply Packet.ext
  · funext y; simp [one, smul_add, add_assoc]
  · simp [one, dot, Q_add]
    rw [sym q p]
    ring

variable {K : Type*} [kf : Fintype K]

/-- Charge by cut family and coefficient family. -/
def charge (P : Packet L α) (u : K → L) (r : K → Lor α) : Packet L α where
  m y := P.m y + ∑ i, rk (y ⊓ u i) • r i
  e := P.e + ∑ i, pair (r i) (P.m (u i)) +
    (∑ i, ∑ j, rk (u i ⊓ u j) * pair (r i) (r j)) / 2

lemma charge_empty [IsEmpty K] (P : Packet L α) (u : K → L) (r : K → Lor α) :
    P.charge u r = P := by simp [charge]

lemma charge_option (P : Packet L α) (u : Option K → L) (r : Option K → Lor α) :
    P.charge u r = (P.charge (u ∘ some) (r ∘ some)).one (u none) (r none) := by
  apply Packet.ext
  · funext y; simp [charge, one, Fintype.sum_option]; abel
  · simp only [charge, one, dot, Fintype.sum_option, inf_idem, Finset.sum_add_distrib,
      Function.comp_apply, Q, pair_add, pair_sum, pair_smul]
    simp_rw [sym (r none), inf_comm (u none)]
    ring

lemma charge_equiv {J : Type*} [Fintype J] (f : J ≃ K) (P : Packet L α)
    (u : K → L) (r : K → Lor α) :
    P.charge (u ∘ f) (r ∘ f) = P.charge u r := by
  simp only [charge, Function.comp_apply]
  simp_rw [← f.sum_comp (fun i => pair (r i) (P.m (u i))),
    ← f.sum_comp (fun i => ∑ j, rk (u i ⊓ u j) * pair (r i) (r j))]
  have h (y : L) := f.sum_comp (fun i => rk (y ⊓ u i) • r i)
  have g (i : K) := f.sum_comp (fun j => rk (u i ⊓ u j) * pair (r i) (r j))
  simp_rw [h, g]

/-- Reachability by allowed single charges. -/
inductive Reach (P : Packet L α) (A : L → Lor α → Prop) : Packet L α → Prop
  | refl : Reach P A P
  | one {R x p} : Reach P A R → A x p → Reach P A (R.one x p)

lemma Reach.charge {A : L → Lor α → Prop} {P R : Packet L α}
    (h : P.Reach A R) {u : K → L} {r : K → Lor α}
    (hr : ∀ i, A (u i) (r i)) : P.Reach A (R.charge u r) := by
  revert u r
  refine @Fintype.induction_empty_option
    (fun J _ => ∀ {u : J → L} {r}, (∀ i, A (u i) (r i)) → P.Reach A (R.charge u r)) ?_ ?_ ?_ K kf
  · intro α β _ f ih u r hr
    let := Fintype.ofEquiv β f.symm
    rw [←charge_equiv f]
    exact ih (fun i => hr _)
  · intros; rwa [charge_empty]
  · intro α _ ih u r hr; rw [charge_option]; exact (ih (fun i => hr _)).one (hr _)

lemma Reach.exists_charge {A : L → Lor α → Prop} {P R : Packet L α}
    (h : P.Reach A R) :
    ∃ (I : Type) (_ : Fintype I) (u : I → L) (r : I → Lor α), (∀ i, A (u i) (r i)) ∧
      R = P.charge u r := by
  induction h with
  | refl =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => Empty.elim i, (charge_empty ..).symm⟩
  | @one R x p _ hx ih =>
    obtain ⟨I,iF,u,r,hA,rfl⟩ := ih
    refine ⟨Option I, inferInstance, (fun j => j.elim x u), (fun j => j.elim p r), ?_,
      by rw [charge_option]; rfl⟩
    rintro (_|j)
    · exact hx
    · exact hA j
