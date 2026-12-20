module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Quotient
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic

/-!
# Late slots: other-prime local isomorphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

namespace Seed
variable {s : Seed W} {B A D : Box} {u v v' w x : ℝ} {p q r : Nat.Primes}
open Arr (comp_assoc comp_id id_comp)

theorem lowerπ (s : Seed W) (B) (hp : p ∈ s.P) (hx : 0 ≤ x) :
    ∀ᶠ u in atTop, (W.place p).Vanishes (B.lowDepth p x)
      (s.π B (u+x) ⊚ s.T.rad p u (u+x)) := by
  filter_upwards [s.h.lower B hp hx,s.good B] with u h g
  rwₒ [Place.vanishes_comp, ker_red_π (g.mono (le_add_of_nonneg_right hx)) (B.lowDepth_nonneg ..)]
  exact h

theorem lower (s : Seed W) (B) (hp : p ∈ s.P) (hx : 0 ≤ x) :
    ∀ᶠ u in atTop, (W.place p).Vanishes (B.lowDepth p x) (s.rad B p u (u+x)) := by
  filter_upwards [s.lowerπ B hp hx,s.good B] with u z g
  rw [← rad_π g (g.mono (le_add_of_nonneg_right hx))] at z
  exact z.of_epi (by wt) (by wt)

structure Other (s : Seed W) (B : Box) (p : Nat.Primes) (u : ℝ) : Prop where
  iso {q : Nat.Primes} (hq : q ∈ s.P) (ne : p ≠ q) {v w : ℝ} (uv : u ≤ v) (vw : v ≤ w) :
    (W.place p).LocalIso (s.rad B q v w)

theorem Other.mono (h : s.Other B p u) (le : u ≤ v) : s.Other B p v :=
  ⟨fun {_} hq ne {_ _} uv ↦ h.iso hq ne (le.trans uv)⟩

theorem other (s : Seed W) (B : Box) (hp : p ∈ s.P) : ∀ᶠ u in atTop, s.Other B p u := by
  obtain ⟨t,ht⟩ := exists_gt (max 0 (B.h * logPrime p))
  have ht0 := (max_lt_iff.mp ht).1.le
  have pos := (B.lowDepth_pos p t).mpr (max_lt_iff.mp ht).2
  obtain ⟨a,ha⟩ := eventually_atTop.mp (s.lowerπ B hp ht0)
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (a+t),s.good B] with u ut ua g
  constructor
  intro q hq ne v w uv vw
  have span := s.h.tape.two hq hp ne.symm (ht0.trans (ut.trans uv)) (sub_nonneg.mpr vw)
  rw [show v + (w-v) = w by ring] at span
  have z := ha (w-t) (by linarith)
  rw [sub_add_cancel] at z
  have z' : (W.place p).Vanishes (B.lowDepth p t) (s.π B w ⊚ s.T.rad p (w-v) w) := by
    rwₒ [← s.h.tape.rad_comp p (show w-v ≤ w-t by linarith) (show w-t ≤ w by linarith),
      ← comp_assoc]
    exact z.pre (by wt)
  have sur := Place.localEpi_from_two pos span.epi (by wt) (by wt)
    (.of_epi _ (s.epi_π ..)) z'
  have gv := g.mono uv
  have gw := gv.mono vw
  rw [← rad_π gv gw] at sur
  exact (sur.of_comp (by wt)).localIso (s.rad_on ..) gv.bundle gw.bundle (by rw [gv.rank,gw.rank])

structure Late (s : Seed W) (B : Box) (u : ℝ) : Prop extends s.Good B u where
  first : s.Other B s.a u
  second : s.Other B s.b u

attribute [wt_fwd] Late.toGood

theorem Late.mono (l : s.Late B u) (le : u ≤ v) : s.Late B v :=
  ⟨l.toGood.mono le,l.first.mono le,l.second.mono le⟩

theorem late (s : Seed W) (B) : ∀ᶠ u in atTop, s.Late B u := by
  filter_upwards [s.good B,s.other B s.ha,s.other B s.hb] with _ g a b
  exact ⟨g,a,b⟩

theorem Late.isog (l : s.Late B u) (hp : p ∈ s.P) (le : u ≤ v) :
    W.Isogeny (s.U B u) (s.U B v) (s.rad B p u v) := by
  have lv := l.mono le
  by_cases eq : s.a = p
  · exact (l.second.iso hp (eq ▸ s.ab.symm) le_rfl le).isogeny (by wt) (by wt) (by wt)
  · exact (l.first.iso hp eq le_rfl le).isogeny (by wt) (by wt) (by wt)

end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
