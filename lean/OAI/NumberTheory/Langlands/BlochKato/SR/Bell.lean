module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Charge
import OAI.NumberTheory.Langlands.BlochKato.SR.Rays

/-!
# Tightness: the private meter

The private relative reading is itself masked. The discrepancy with
the passive port reading factors through the two heated auxiliaries
by V and a negative d-fold twist. On bounded pitch these coefficients
are uniformly controlled; thus the root secant estimate applies.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open _root_.Matrix
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

namespace Screen
variable (T : Screen B S) (o : Bool)

abbrev pitchShade := Shade.nat (min B.d T.top) (min_le_right ..)

/-- The private marker. -/
abbrev bell := kit n (!o) (T.pitchShade.turn (!o)) 1

/-- Twisted raw trace. -/
abbrev peal (i : T.I) (g : T.Label i) : T.Trace i (Entries n) :=
  fun y => T.twist i false B.d g • T.O i o g y

abbrev toll : Brush T (T.reg · (T.bell o)) :=
  fun i g => T.fire i (.refl _) (T.peal o i g) 1

lemma toll_masked (room : B.d ≤ T.top) : (T.toll o).Masked o false 1 := by
  refine ⟨Unit,inferInstance,by simp,fun i =>
    ⟨fun x _ => x,fun _ => T.peal o i,fun y => ⟨y (),rfl⟩,fun _ _ => rfl,fun _ =>
      ⟨B.d,⟨le_rfl,room⟩,1,false,fun _ _ => by rw [one_mul]; rfl⟩,fun g => ?_⟩⟩
  exact single_output (fun b (_ : Unit) => b) (fun _ _ e => congrFun e ())
    (fun x => funext fun _ => add_comm ..) 1

end Screen

namespace Screen
variable (T : Screen B S)

abbrev pricePitch (z : T.music.Time) := Real.exp (B.d*z.1.toAdd)

abbrev treble (z) := (T.pricePitch z : ℂ) • T.audio z

abbrev bass (z : T.music.Time) : Matrix (Entries n) (Entries n) ℂ := (T.pricePitch z : ℂ) • 1
end Screen

namespace Lantern.Timbre
variable {I : Type} {U : UFrame I} {l : Lantern T U} {o g z}
    (h : l.Timbre o g z) (room : B.d ≤ T.top)
include h room

lemma bass :
    l.circuit (T.spotlight (!o) 1).stack (T.bell o).stack
      (fun i => T.twist _ false B.d (g i) • 1) (T.bass z) := by
  have t := h.tate true (Shade.central _) (T.pitchShade.turn true) 1 1
  have e : (T.pitchShade.turn true).val - (Shade.central T.top).val = -(B.d:ℤ) := by
    change -((min B.d T.top:ℕ):ℤ)-0 = _
    rw [min_eq_left room,sub_zero]
  simp only [e,←_root_.inv_zpow', ←map_inv, zpow_natCast,Units.val_pow_eq_pow_val,
    Int.cast_neg,Int.cast_natCast,neg_neg] at t
  have dst : (T.pitchShade.turn true).turn o = T.pitchShade.turn (!o) := by
    cases o
    · rfl
    exact Subtype.ext (neg_neg _)
  cases o
  · exact t
  unfold portKit at t
  rw [dst] at t
  exact t

lemma treble :
    l.circuit (T.spotlight o 1).stack (T.bell o).stack
      (fun i => T.twist _ false B.d (g i) • T.V _ (g i)) (T.treble z) :=
  l.circuit.congr (l.circuit.mul (h.bass room) (h.center _ _))
    (Eventually.of_forall fun _ => by rw [Matrix.smul_mul,Matrix.one_mul])
    (by rw [Screen.bass,Matrix.smul_mul,Matrix.one_mul])

end Lantern.Timbre

namespace Sky
variable (Y : Sky T) (o : Bool) {r : Ribbon T.music}

abbrev perchBell (τ) := Y.g.split (.start (T.bell o)) (Y.g.o _) τ

abbrev chime (v : Y.stage.FaceSpot (some r)) : (Y.roof o v).TraceOf (T.bell o) :=
  fun i => T.peal o _ (Y.stage.poseNote r i)

lemma toll_score (v : Y.stage.FaceSpot (some r)) (s) :
    Y.reflected o v (T.toll o) s =
      (Y.roof o v).pay (.refl _) (Y.chime o v) s :=
  congrArg (Y.roof o v).score (funext fun _ => single_smul ..)

namespace Ignited

open Analysis.Langlands

variable {Y} (h : Y.Ignited)
include h

lemma bell_mass : Y.g.mass (T.bell o) = 1 := by
  obtain ⟨w⟩ := h.front_spot
  exact ((h.roof o w).valid.gran _).symm.trans T.entries_grain

variable (room : B.d ≤ T.top)
include room

omit h in
lemma toll_price (z) : (T.toll o).Eligible o z T.d 1 :=
  .inr (.inr ⟨false,T.toll_masked o room,le_rfl⟩)

lemma toll_strength : (T.toll o).Strength 1 :=
  (h.toAzure.leg (toll_price o room 1) h.run.d_pos).1

lemma chime {v : Y.stage.FaceSpot (some r)} {z} (hz : Y.stage.Near r v z) :
    Y.Clearcast o v 0 (Y.chime o v) (T.treble z) (T.bass z) := by
  have g := h.chord o hz
  refine ⟨_,_,g.treble room,g.bass room,Eventually.of_forall fun i y => ?_⟩
  rw [Sky.chime,Screen.peal,h.split_O o v,smul_mulVec,smul_mulVec,one_mulVec]
  rw [smul_add,add_comm]
  exact sub_zero _

variable [Hearing] [Compression]

lemma bell_secant {z} {w : Y.Spot} (hz : Y.Sees w z) {C}
    (l : ‖T.treble z‖ ≤ C) (b : ‖T.bass z‖ ≤ C)
    {τ : ℝ} {i : ℕ} (far : 5*i+2 ≤ τ) :
    let g := fun t => Y.direct o w (T.toll o) T.d (Y.perchBell o t)
    stakeW Y.C i * (T.d - (g (τ-1)-g τ)) ≤
      T.d * (rateCard C * Y.ash (Y.g.o T.nil)) := by
  obtain ⟨r,v,E⟩ := h.aim hz
  have m := lt_min zero_lt_one (Age.u_pos z)
  have d := h.run.d_pos
  have f := h.secant_ins (h.crown.capped.mem _) (.start (T.bell o))
    (h.chime o room E.near) l b
    (show 5*i+1 ≤ τ-1 by linarith) (mul_pos m d)
  dsimp only at f ⊢
  rw [sub_add_cancel, h.bell_mass] at f
  erw [←toll_score,h.echo E d (toll_price o room z),
      h.echo E d (toll_price o room z),
      mul_div_mul_left _ _ m.ne', mul_div_mul_left _ _ m.ne'] at f
  unfold perchBell
  field_simp at f
  linarith

lemma quiet {L : Set T.music.Time} (hc : IsCompact L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ τ in atTop, ∀ z ∈ L, ∀ w : Y.Spot, Y.Sees w z →
      let g := fun t => Y.direct o w (T.toll o) T.d (Y.perchBell o t)
      T.d - (g (τ-1)-g τ) ≤ ε := by
  have c : Continuous fun z : T.music.Time => z.1.toAdd := continuous_fst
  have ca : Continuous T.audio :=
    ((c.div_const 2).rexp.inv₀ (fun _ => Real.exp_ne_zero _)).smul
      (T.music.continuous_U.comp continuous_snd)
  have p : Continuous fun z => (T.pricePitch z : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul c).rexp)
  obtain ⟨a,l⟩ := hc.exists_bound_of_continuousOn (f := T.treble)
    (p.smul ca).continuousOn
  obtain ⟨b,r⟩ := hc.exists_bound_of_continuousOn (f := T.bass)
    (p.smul continuous_const).continuousOn
  obtain ⟨i,w⟩ := ((stakeW.tendsto h.cpos).eventually (eventually_ge_atTop
    ((T.d * (rateCard (max a b) * Y.ash (Y.g.o T.nil)))/ε))).exists
  filter_upwards [eventually_ge_atTop (5*i+(2:ℝ))] with τ far
  intro z hz v hv
  exact le_of_mul_le_mul_left ((h.bell_secant o room hv
    ((l z hz).trans (le_max_left ..)) ((r z hz).trans (le_max_right ..)) far).trans
    ((div_le_iff₀ he).mp w)) (stakeW.pos h.cpos i)

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
