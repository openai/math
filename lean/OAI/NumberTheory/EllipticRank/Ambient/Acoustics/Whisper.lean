module

public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Flyer
public import OAI.NumberTheory.RankCircuits.Frost.Crayon

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Scenery

open Real NumberField DeskTheory

variable (z : Scenery)

def Rings (s : Stamp) : Prop := 2*z.trim < s.ell

lemma trim_nn : 0 ≤ z.trim := by unfold trim; positivity

lemma rings_mono {s t : Stamp} (l : s ≤ t) (r : z.Rings s) : z.Rings t := by
  obtain ⟨a,b⟩ := Band.subset_iff.mp l.1
  apply r.trans_le
  rw [Band.ell_eq,Band.ell_eq]
  exact sub_le_sub (log_le_log s.pos' b) (log_le_log t.pos a)

/-- Core cut at each endpoint by log trim. -/
def core (s : Stamp) (h : z.Rings s) : Stamp where
  a := s.a * exp z.trim
  b := s.b / exp z.trim
  pos := mul_pos s.pos (exp_pos _)
  lt := by
    rw [← log_lt_log_iff (mul_pos s.pos (exp_pos _)) (div_pos s.pos' (exp_pos _)),
      log_mul s.pos.ne' (exp_pos _).ne', log_div s.pos'.ne' (exp_pos _).ne',log_exp]
    rw [Rings,Band.ell_eq] at h; linarith
  t := s.t
  t_pos := s.t_pos
  b_le := by
    have e := one_le_exp z.trim_nn
    refine (div_le_self s.pos'.le e).trans (s.b_le.trans ?_)
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) s.pos.le) e

lemma core_le {s} (h : z.Rings s) : z.core s h ≤ s :=
  ⟨Band.subset_iff.mpr
    ⟨le_mul_of_one_le_right s.pos.le (one_le_exp z.trim_nn),
     div_le_self s.pos'.le (one_le_exp z.trim_nn)⟩,le_rfl⟩

lemma core_mono {s t hs ht} (l : s ≤ t) : z.core s hs ≤ z.core t ht :=
  let ⟨a,b⟩ := Band.subset_iff.mp l.1
  ⟨Band.subset_iff.mpr
    ⟨mul_le_mul_of_nonneg_right a (exp_pos _).le,
     div_le_div_of_nonneg_right b (exp_pos _).le⟩,l.2⟩

lemma core_ell {s} (h : z.Rings s) : (z.core s h).ell = s.ell - 2*z.trim := by
  rw [Band.ell_eq,Band.ell_eq]
  unfold core
  rw [log_div s.pos'.ne' (exp_pos _).ne', log_mul s.pos.ne' (exp_pos _).ne',log_exp]
  ring

/-- Color check on one strip. Vacuous when the core is empty. -/
def Hears {α : Type} (d : Desk z.theater.P α) (s : Stamp) (f : α → z.Rod) : Prop :=
  ∀ h σ i, d.Tagged (Frost.entry z.n (z.core s h) σ) (fun a => f a i)

/-- Strict coordinate size at nominal normalized width x. -/
def Soft (x : ℝ) (r : z.Rod) : Prop :=
  ∀ i, |(z.encode r i : ℝ)| ≤ exp (z.n * (x - z.fold))

lemma soft_zero {x} (hx : x < z.fold) {r} (t : z.Soft x r) : r = 0 := by
  apply z.encode.injective
  rw [map_zero]; funext i
  have u := (t i).trans_lt (exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg z.stage.n_pos (sub_neg.mpr hx)))
  norm_cast at u
  rw [abs_lt] at u
  exact (show z.encode r i = 0 by omega)

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
