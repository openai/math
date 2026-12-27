module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Rider.Yoke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Trio.Block

/-!
# Triangles and mixed leaf orientations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I J : Type}

open BSDSpec.Timepiece.Comb Trio Ramp

namespace Trio

/-- First edge, oriented for leaf `i`. -/
def port : Bool → Bool ↪ Tri
  | false => xy
  | true => yx.trans xy

/-- Second edge, oriented for leaf `i`. -/
def star : Bool → Bool ↪ Tri
  | false => yx.trans yz
  | true => yz

theorem port_leaf (i) : port i i = 0 := by cases i <;> rfl
theorem star_leaf (i) : star i i = 2 := by cases i <;> rfl
theorem port_root (i) : port i (!i) = 1 := by cases i <;> rfl
theorem star_root (i) : star i (!i) = 1 := by cases i <;> rfl

theorem bridge (i j) : Bridge (twig (!i)) (twig (!j)) (port i) (star j) := by
  constructor
  · decide +revert
  · decide +revert
  · simp only [Set.mem_range]
    decide +revert

theorem small_tri (e : Bool ↪ Tri) : Small e := by
  have q : (Set.range e)ᶜ.toFinset.card = 1 := by
    rw [Set.toFinset_card]
    rw [Fintype.card_compl_set, ← Fintype.card_congr (Equiv.ofInjective e e.injective)]
    decide
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp q
  have eq (j) : j ∉ Set.range e ↔ j = k := by simpa using Finset.ext_iff.mp hk j
  exact .inr ⟨k, (eq k).mpr rfl, fun j ne => by_contradiction (mt (eq j).mp ne)⟩

variable {i j : Bool} {a a' : Bool → I}

private def thread (i j : Bool) (a a' : Bool → I) : Tri → I := ![a i, a (!i), a' j]

private theorem thread_port (k : Bool) :
    thread i j a a' (port i k) = a k := by
  cases i <;> cases k <;> rfl

private theorem thread_star (h : a (!i) = a' (!j)) (k : Bool) :
    thread i j a a' (star j k) = a' k := by
  cases j <;> cases k <;> first | rfl | exact h

private theorem thread_inj (ha : Function.Injective a) (ha' : Function.Injective a')
    (h : a (!i) = a' (!j)) (ne : a i ≠ a' j) :
    Function.Injective (thread i j a a') := by
  have xy : a i ≠ a (!i) := ha.ne (by cases i <;> decide)
  have yz : a (!i) ≠ a' j := h.trans_ne (ha'.ne (by cases j <;> decide))
  intro x z eq
  fin_cases x <;> fin_cases z
  · rfl
  · exact (xy eq).elim
  · exact (ne eq).elim
  · exact (xy eq.symm).elim
  · rfl
  · exact (yz eq).elim
  · exact (ne eq.symm).elim
  · exact (yz eq.symm).elim
  · rfl

end Trio

namespace Drama

variable [R.World] {A : Drama R z c p n} {K K' : Type}
variable {charts : K → Fob p} {charts' : K' → Fob p}

namespace Needle

variable (u : A.Needle charts)

/-- Place the given needle at axes e. -/
structure Setting (D : Block z I) (w : I → Wet R p) (e : Bool ↪ I) : Prop where
  small : Trio.Small e
  axis i : D.k (e i) = u.a i
  wet i : w (e i) = (charts (u.k i)).wet R

variable {u}
variable {D : Block z I} {w : I → Wet R p} {e : Bool ↪ I}

theorem Setting.sub (s : u.Setting D w e) : (AxBlock.of u.a).Sub e D := by
  refine ⟨?_, s.axis⟩
  rintro _ ⟨i, rfl⟩
  rw [← s.axis]
  exact D.mem _

def Setting.ride (s : u.Setting D w e) (leaf : Bool) : A.Rider charts D w :=
  ⟨u, e, s.small, s.sub, s.wet, leaf⟩

variable (u) (v : A.Needle charts')
variable {i j : Bool}

theorem settings
    (eq : u.a (!i) = v.a (!j))
    (wet : (charts (u.k (!i))).wet R = (charts' (v.k (!j))).wet R)
    (ne : u.a i ≠ v.a j) :
    ∃ D w, u.Setting D w (port i) ∧ v.Setting D w (star j) :=
  ⟨AxBlock.of ⟨_, thread_inj u.a.injective v.a.injective eq ne⟩,
   thread i j (fun l => (charts (u.k l)).wet R) (fun l => (charts' (v.k l)).wet R),
   ⟨small_tri _, thread_port, thread_port⟩,
   ⟨small_tri _, thread_star eq, thread_star wet⟩⟩

theorem commute
    (eq : u.a (!i) = v.a (!j))
    (wet : (charts (u.k (!i))).wet R = (charts' (v.k (!j))).wet R)
    (ne : u.a i ≠ v.a j) (a c) :
    Commute (onAxes (port i) (u.slot.write i a)) (onAxes (star j) (v.slot.write j c)) := by
  obtain ⟨D, w, s, t⟩ := u.settings v eq wet ne
  have h : port i (!i) = star j (!j) := (port_root i).trans (star_root j).symm
  have k : port i i ≠ star j j := by rw [port_leaf, star_leaf]; decide
  exact (s.ride i).commute (t.ride j) h k a c

/-- If the limiting ideals for two profiles match after reversal, restriction
in the indicated direction also on Laurent representatives. Here is the case
of reversed profiles. -/
theorem flip (ha : v.a = yx.trans u.a)
    (hk : charts' ∘ v.k = charts ∘ u.k ∘ yx)
    (h : ∀ᶠ l in Filter.atTop, ∀ σ, v.m l σ⁻¹ = u.m l σ) :
    u.slot.rep * onAxes yx v.slot.rep = u.slot.rep := by
  let D := AxBlock.of u.a
  let w := paints R (charts ∘ u.k)
  have s : u.Setting D w (Function.Embedding.refl Bool) :=
    ⟨.inl (fun i => ⟨i, rfl⟩), fun _ => rfl, fun _ => rfl⟩
  have hk' (i) : charts' (v.k i) = charts (u.k (yx i)) := congrFun hk i
  have t : v.Setting D w yx :=
    ⟨.inl (fun i => ⟨yx i, Bool.not_not _⟩), fun _ => by rw [ha]; rfl,
     fun _ => by rw [hk']; rfl⟩
  have le : (t.ride false).kernel ≤ (s.ride false).kernel := by
    intro b d
    change A.ice D true false (charts' (v.k false)) (charts' (v.k true)) v.m _ ≤
      A.ice D false true (charts (u.k false)) (charts (u.k true)) u.m _
    rw [hk', hk']
    exact (A.ice_reverse D false true _ _ _ h).ge
  rw [← LM.onAxes_refl u.slot.rep]
  exact (s.ride false).restricts (t.ride false) le 0 0

end Needle
end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
