module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Corner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Parcel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Boards
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ice

/-!
# Low corners at the ice limit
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

open BSDSpec.Timepiece.Comb Trio Ramp Filter
open scoped Topology

variable {w : I → Wet R p} {i j : I}

namespace Trio.Bough

open scoped Classical

private def boost (i : I) (d : I → ℕ) (count : ℕ) : I → ℕ :=
  fun j => if i = j then d i else max (d j) count

private theorem boosted {d : I → ℕ} {count : ℕ} : d ≤ boost i d count := by
  intro j
  unfold boost
  split
  · subst j; exact le_rfl
  · exact le_max_left ..

variable (u v : Bough w i) (b : Cell I) (d : I → ℕ)

private theorem high : ∀ᶠ count in atTop, u.Tall (parcel b (boost i d count)) := by
  obtain ⟨count, hc⟩ := exists_nat_gt ((u.X.kappa R * (d i) + u.width) / u.Y.kappa R)
  filter_upwards [eventually_ge_atTop count] with m hm
  simp only [Tall, parcel, roll_w, boost, ite_eq_right u.ne]
  exact (div_lt_iff₀' (u.Y.kappa_pos R)).mp
    (hc.trans_le (by exact_mod_cast hm.trans (le_max_right (d u.leaf) m)))

theorem taller : ∃ d' ≥ d, u.Tall (parcel b d') ∧ v.Tall (parcel b d') := by
  obtain ⟨_, h⟩ := ((u.high b d).and (v.high b d)).exists
  exact ⟨_, boosted, h⟩

theorem fits_late {m} (hm : Tight m u.width) : ∀ᶠ l in atTop, u.Fits (m l) :=
  hm.tail.mono fun _ h => ⟨h.1, h.2.1⟩

end Trio.Bough

theorem State.depth_canvas (box : I → Seg) {X : Fob p} (h : w i = X.wet R) :
    ((State.canvas w box).rim i).depth = (X.kappa R * (box i).w) • X.rate := by
  rw [rim_canvas, h, Rim.depth_roll_wet]

namespace Drama

variable [R.World] [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)
variable (box : I → Seg)
variable {m m' : ℕ → Prof p}

theorem canvas_limit (ne : i ≠ j) {X Y : Fob p} (hi : w i = X.wet R) (hj : w j = Y.wet R)
    {r} (hm : Tight m r) :
    Tendsto (fun l => A.sync B i j X Y (m l) (State.canvas w box)) atTop
      (𝓝 (A.ice B i j X Y m (State.canvas w box))) :=
  A.tendsto_ice B X Y ne (State.canvas_live w box)
    (State.depth_canvas box hi) (State.depth_canvas box hj) hm

variable (u v : Bough w i)

abbrev floe (m : ℕ → Prof p) : Subobject (A.sheet B w box) :=
  A.ice B i u.leaf u.X u.Y m (State.canvas w box)

theorem fork_limit (hm : Tight m u.width) :
    Tendsto (fun l => A.fork B box u (m l)) atTop (𝓝 (A.floe B box u m)) :=
  A.canvas_limit B box u.ne u.root_wet u.leaf_wet hm

theorem foot_floe (hm : Tight m u.width) (tall : u.Tall box) :
    A.foot B box u ⊓ A.floe B box u m = ⊥ := by
  apply le_bot_iff.mp
  apply le_of_tendsto (tendsto_const_nhds.inf_nhds (A.fork_limit B box u hm))
  exact (u.fits_late hm).mono fun _ h => ((A.cornerLaw B box w i).single h tall).inf_eq_bot.le

theorem foot_floe_corner (joint : u.Joint v) (hm : Tight m u.width) (hm' : Tight m' v.width)
    (tu : u.Tall box) (tv : v.Tall box) :
    A.foot B box u ⊓ A.foot B box v ⊓ (A.floe B box u m ⊔ A.floe B box v m') = ⊥ := by
  apply le_bot_iff.mp
  apply le_of_tendsto (tendsto_const_nhds.inf_nhds
    ((A.fork_limit B box u hm).sup_nhds (A.fork_limit B box v hm')))
  filter_upwards [u.fits_late hm, v.fits_late hm'] with l h h'
  exact ((A.cornerLaw B box w i).double joint h h' tu tv).le

variable {A B}

/-- Tape data of one frozen bough. -/
structure Packed (t : Tape (A.album B w)) (u : Bough w i) : Prop where
  band (b d) : t.band b d = A.foot B (parcel b d) u
  kernel : ∃ m, Tight m u.width ∧ ∀ b d, t.kernel b d = A.floe B (parcel b d) u m

namespace Packed

variable {t t' : Tape (A.album B w)}
variable {u v}
variable (h : A.Packed t u)

include h

theorem restricts (le : t'.kernel ≤ t.kernel) (a c) :
    t.run a * t'.run c = t.run a := by
  refine t.restricts t' (fun b d => ?_) le a c
  obtain ⟨d', k, tall, _⟩ := u.taller u b d
  obtain ⟨m, hm, e⟩ := h.kernel
  exact ⟨d', k, by rw [h.band, e]; exact A.foot_floe B _ u hm tall⟩

theorem pair (h' : A.Packed t' v) (joint : u.Joint v)
    (st : ∀ a c, Commute (t.run a) (t'.strip c))
    (ts : ∀ a c, Commute (t'.run c) (t.strip a)) :
    Matches t t' := by
  refine ⟨st, ts, fun b d => ?_⟩
  obtain ⟨d', k, tu, tv⟩ := u.taller v b d
  obtain ⟨m, hm, e⟩ := h.kernel
  obtain ⟨m', hm', e'⟩ := h'.kernel
  exact ⟨d', k, by
    rw [h.band, h'.band, e, e']
    exact A.foot_floe_corner B _ u v joint hm hm' tu tv⟩

theorem pair_of_eq {v : Bough w j} (h' : A.Packed t' v) (eq : i = j)
    (ne : u.leaf ≠ v.leaf) (all : ∀ l, l = i ∨ l = u.leaf ∨ l = v.leaf)
    (st : ∀ a c, Commute (t.run a) (t'.strip c))
    (ts : ∀ a c, Commute (t'.run c) (t.strip a)) :
    Matches t t' := by
  subst j
  exact h.pair h' ⟨ne, all⟩ st ts

end Packed
end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
