module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Feed
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Lift

/-!
# Completed restriction diagram
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

namespace Seed
variable {s : Seed W} {B A D : Box} {u v v' w x : ℝ} {p q r : Nat.Primes}
open Arr (comp_assoc comp_id id_comp)

variable [W.FormComplete]

def rf (s : Seed W) : W.C.RF :=
  RF.make s.T
    (fun B ↦ Radial.make (s.S B) (fun p u v ↦ (s.radial_exists B p u v).choose))
    (fun B u ↦ (s.eval_exists B u).choose)
    (fun B A u ↦ (s.restriction_exists B A u).choose)

variable (s)

theorem along_rad (B) (p) (u v) :
    s.Along B u B v (fun n ↦ s.rad B p (σ u n) (σ v n)) ((s.rf.slot B).rad p u v) :=
  (s.radial_exists ..).choose_spec

theorem along_res (B A) (u) :
    s.Along B u A u (fun n ↦ s.res B A (σ u n)) (s.rf.res B A u) :=
  (s.restriction_exists ..).choose_spec

theorem feed_eval (B) (u) :
    s.Feed (s.T.obj u) B u (fun n ↦ s.π B (σ u n) ⊚ s.T.rad s.a u (σ u n)) (s.rf.eval B u) :=
  (s.eval_exists ..).choose_spec

omit [W.FormComplete] in
theorem readyG (B) (u) : ∀ᶠ n in atTop, s.Good B (σ u n) :=
  (tendsto_σ u).eventually (s.good B)

omit [W.FormComplete] in
theorem stepG (B A) (u) : ∀ᶠ n in atTop, s.Step B A (σ u n) :=
  (tendsto_σ u).eventually (s.step B A)

@[simp] theorem σ_le (u v n) : σ u n ≤ σ v n ↔ u ≤ v := by simp [σ]

theorem slot_laws (B) : (s.rf.slot B).RadialLaws s.P where
  valid e := (s.along_rad B e.p e.src e.tgt).on
  rad_zero {p u v} h := by
    apply (s.along_rad B p u v).unique (.zero ..)
    filter_upwards [s.readyG B u,s.readyG B v] with n gu gv
    exact rad_zero gu gv (by simpa using h)
  rad_self hp u := by
    apply (s.along_rad ..).unique (.id ..)
    exact Eventually.of_forall (fun _ ↦ s.rad_self B hp _)
  rad_comp p {u v w} hu hv := by
    apply ((s.along_rad ..).comp (s.along_rad ..)).unique (s.along_rad ..)
    filter_upwards [s.readyG B u] with n g
    exact rad_comp g p ((σ_le ..).mpr hu) ((σ_le ..).mpr hv)
  rad_comm p q {u v v' w} h := by
    apply ((s.along_rad ..).comp (s.along_rad ..)).unique
      ((s.along_rad ..).comp (s.along_rad ..))
    filter_upwards [s.readyG B u,s.readyG B v,s.readyG B v',s.readyG B w] with n gu gv gv' gw
    exact rad_comm gu gv gv' gw p q (by simpa [σ] using h)

theorem laws : s.rf.RFLaws s.P where
  tape_laws := s.h.tape.toRadialLaws
  slot_laws := s.slot_laws
  eval_hom B := by
    refine Table.isHom_radial (fun u ↦ (s.feed_eval B u).on) ?_
    intro p u v
    apply ((s.feed_eval B v).pre (s.h.tape.valid.rad p u v)).unique
      ((s.feed_eval B u).post (s.along_rad B p u v))
    filter_upwards [s.readyG B u,s.readyG B v] with n gu gv
    have h : v-u = σ v n - σ u n := by simp [σ]
    rw [comp_assoc, s.h.tape.rad_comm p s.a h, ← comp_assoc, ← rad_π gu gv, comp_assoc]
  res_hom B A := by
    refine Table.isHom_radial (fun u ↦ (s.along_res B A u).on) ?_
    intro p u v
    apply ((s.along_res ..).comp (s.along_rad ..)).unique
      ((s.along_rad ..).comp (s.along_res ..))
    filter_upwards [s.stepG B A u,s.stepG B A v] with n gu gv
    exact res_rad gu gv p
  res_zero h u := by
    apply (s.along_res ..).unique (.zero ..)
    exact Eventually.of_forall (fun _ ↦ s.res_zero h _)
  res_self B u := by
    apply (s.along_res ..).unique (.id ..)
    exact Eventually.of_forall (fun _ ↦ s.res_self ..)
  res_comp {B A D} ha hd u := by
    apply ((s.along_res ..).comp (s.along_res ..)).unique (s.along_res ..)
    filter_upwards [s.stepG B A u,s.stepG A D u,s.stepG B D u] with n b a d
    exact res_comp b a d ha hd
  res_eval {B A} ha u := by
    apply ((s.feed_eval ..).post (s.along_res ..)).unique (s.feed_eval ..)
    filter_upwards [s.stepG B A u] with n g
    rw [← comp_assoc,g.comm ha]

theorem bound : s.rf.Bound s.c := by
  intro B u
  change W.d (s.S B u) ≤ s.slope B * (u + _)
  rw [s.d_S,mul_add]
  gcongr
  exact s.intercept_le B

theorem slope_exact (B) (u v) :
    W.d (s.rf.S B v) - W.d (s.rf.S B u) = s.rf.ρ * B.vol * (v-u) := by
  change W.d (s.S B v) - W.d (s.S B u) = s.slope B * (v-u)
  rw [s.d_S,s.d_S]
  ring

end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
