module

public import OAI.NumberTheory.EllipticRank.Geo.Attic
public import OAI.NumberTheory.EllipticRank.Geo.Loop
public import OAI.NumberTheory.EllipticRank.Geo.Cross
public import OAI.NumberTheory.EllipticRank.Geo.Dial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

/-- Internal recipes. -/
abbrev Stories (p : ★(Stage)) : Type := ★(Recipe p)

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

/-- Recipe step operator in HX. -/
def run (r : Stories p) (f : Steps p) := a.play ★(r.table f)

@[legal] theorem legal_run : Legal a.run := by unfold run; legal

variable (r : Stories p) (f : Steps p)

theorem run_congr {r t : Stories p} (h : ★(r = t)) : a.run r f = a.run t f := by
  congr 1; standardize with h; exact h

theorem run_add {r t v : Stories p} (h : ★(v.table f = r.table f + t.table f)) :
    a.run v f = a.run r f + a.run t f := by
  apply a.play_add; standardize with h
  exact ⟨r.gate _,t.gate _,v.gate _,h⟩

/-- Exact commuting square with common recipe. -/
theorem cross {f g f' g' : Steps p} (d : ★(Diamond f g f' g')) :
    (a.run r g').comp (a.run r f) = (a.run r f').comp (a.run r g) := by
  apply a.square; standardize with d
  exact ⟨r.gate _,r.gate _,r.gate _,r.gate _,r.square _ d⟩

/-- Global phase shift in HX. -/
def wave (n : ℤˢ) := a.chip ★(rotor p n)
@[legal] theorem legal_wave : Legal a.wave := by unfold wave; legal

theorem run_lock (n) : (a.run r f).comp (a.wave n) = (a.wave n).comp (a.run r f) := by
  apply a.swap; standardize
  exact ⟨r.gate _, r.gate _, rotor.scalar .., rotor.scalar .., r.lock ..⟩

theorem phase {r t : Stories p} (n : ℤˢ) (h : ★(t = r.offset n)) :
    a.run t f = (a.wave n).comp (a.run r f) := by
  apply a.post; standardize with h; subst t
  exact ⟨r.gate _,rotor.scalar ..,(r.post ..).symm⟩

theorem wave_stable {P : Window p} (h : ★(Rotates P)) (n) :
    (a.wave n).image (a.view P) ≤ a.view P := by
  apply a.chip_sends; standardize with h
  exact ⟨rotor.scalar .., h.sends _⟩

theorem wave_zero : a.wave 0 = .id V :=
  a.chip_identity (by standardize; exact rotor.zero _)

theorem wave_add (m n) : a.wave (m+n) = (a.wave m).comp (a.wave n) := by
  apply a.chip_mul
  standardize; exact ⟨rotor.scalar .., rotor.scalar .., rotor.add ..⟩

theorem wave_period [Track p G] (n : ℤˢ) : a.wave ((meter p G).N * n) = .id V := by
  have e : (meter p G).N = ★(2*p.half) := Track.turn.symm
  rw [e]
  apply a.chip_identity
  standardize
  exact rotor.period ..

theorem wave_half [Track p G] : a.wave (((meter p G).N / 2 : ℕˢ) : ℤˢ) = -Hom.id V := by
  have e : (meter p G).N = ★(2*p.half) := Track.turn.symm
  rw [e, ←a.wave_zero]
  apply eq_neg_of_add_eq_zero_left
  rw [←a.chip_zero (u:=★(0)) (by standardize; rfl)]
  symm
  apply a.chip_add
  standardize
  refine ⟨rotor.scalar ..,rotor.scalar ..,Scalar.zero,?_⟩
  change 0 = rotor p ((2*p.half / 2 : ℕ) : ℤ) + rotor p 0
  rw [show 2 * p.half / 2 = p.half by omega, rotor.half,rotor.zero,neg_add_cancel]

end Console
end OAI.NumberTheory.EllipticRank.Geo
