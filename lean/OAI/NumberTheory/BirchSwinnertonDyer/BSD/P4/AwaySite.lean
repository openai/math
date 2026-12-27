module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsGauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.StepFee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-!
# Cutoff operation detected away from a pin

On a pin, at sensors for primes off its support, cutoff is an
isomorphism. Indeed the rollback is inverse up to leg cost,
and away from the sensor's own prime this leg shift is an iso.
This is the extra detection required for stitching a scaled
inverse. Uses only sensor operations (not integral leg lifts).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory SharedCat P2 BSD.Bound Log

variable {I α : Type} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {p : Nat.Primes}

namespace Model

lemma single (M : Model R) {w} (hw : M.Valid b B w) (p : Cut (OTb b I)) :
    (M.station b B).Slot [p] w where
  valid := hw
  reg := (M.frame hw).regular_single (M.isPMat hw).toIsSheaf p
  regSense s := QSlot.regular_singleton.mpr (s.sense.reg _ _)

end Model

namespace WOp

variable (S : Sense R p I)


variable {x y : Wrd I} {f : WOp x y} {g : WOp y x} {ps : List (Cut (STw p I))}

private lemma inv_pair
    (hf : f.Single .glob) (hg : g.Single .glob)
    (af : f.Ready S) (ag : g.Ready S)
    (he : ∀ l, g.mat p l * f.mat p l = 1)
    (a d e : STw p I) (df : a + STw.ofTT p f.cost ≤ d)
    (dg : d + STw.ofTT p g.cost ≤ e) (de : a ≤ e) :
    (f.eval S ps).Γ.app a d df ≫ (g.eval S ps).Γ.app d e dg =
      (Γ (S.slot x ps)).map (homOfLE de) := by
  have fee : STw.ofTT p (f.comp g).cost ≤ e - a := by
    rw [cost_comp, map_add, le_sub_iff_add_le', ← add_assoc]
    exact (add_le_add_left df _).trans dg
  have h := (S.accurate_zone (WZone.wfAt_glob _) (S.restr_nil ps)).eval_eq (b := .id x)
    (((hf.comp hg).admits (af.comp ag)).heard.res (S.restr_nil ps)) (by simp)
    ((hf.comp hg).fits (by simp)) (by simp)
    fee (by simpa) (fun l _ => by rw [testMat, testMat, mat_comp, mat_id, he])
  have eq := congrArg (fun i => i.Γ.app a e (by simp)) h
  rw [eval_comp, eval_id] at eq
  simp only [Sat.Γ_relax, Sat.relax_app, Sat.Γ_comp, Sat.Γ_id] at eq
  exact (Sat.comp_app ..).symm.trans eq

lemma Single.iso_of_inverse
    (hf : f.Single .glob) (hg : g.Single .glob)
    (af : f.Ready S) (ag : g.Ready S)
    (hc : STw.ofTT p f.cost ≤ 0) (u : Cut (STw p I))
    (hd : STw.ofTT p g.cost ≤ u.val)
    (he : ∀ l, g.mat p l * f.mat p l = 1)
    (he' : ∀ l, f.mat p l * g.mat p l = 1)
    (hu : ∀ z t, IsIso (QSlot.inc (S.slot z ps) u t))
    (t) : IsIso ((f.eval S ps).Γ.app t t (add_le_of_nonpos_right hc)) := by
  have hi (z : Wrd I) (a e : STw p I) (eq : e - u.val = a) (de : a ≤ e) :
      IsIso ((Γ (S.slot z ps)).map (homOfLE de)) := by
    subst a
    have := hu z e
    exact inferInstanceAs (IsIso ((sections I _).map (QSlot.inc _ _ _)))
  have : Mono ((f.eval S ps).Γ.app t t (add_le_of_nonpos_right hc)) := by
    have l := inv_pair S (ps := ps) hf hg af ag he t t (t + u.val)
      (add_le_of_nonpos_right hc) (by gcongr) (le_add_of_nonneg_right u.property)
    have i := hi x t (t + u.val) (by simp) (le_add_of_nonneg_right u.property)
    rw [← l] at i
    exact mono_of_mono _ ((g.eval S _).Γ.app t (t + u.val) (by gcongr))
  have r := inv_pair S (ps := ps) hg hf ag af he' (t - u.val) t t
    (by rw [← le_sub_iff_add_le']; simpa) (add_le_of_nonpos_right hc)
    (sub_le_self _ u.property)
  have : Epi ((f.eval S ps).Γ.app t t (add_le_of_nonpos_right hc)) := by
    have i := hi y _ t rfl (sub_le_self _ u.property)
    rw [← r] at i
    exact epi_of_epi ((g.eval S _).Γ.app (t - u.val) t (by rw [← le_sub_iff_add_le']; simpa)) _
  exact isIso_of_mono_of_epi _


open P3 RefinedPole _root_.MeasureTheory MeasureTheory LegTwist

private lemma away {v : Place ℚ} (h : v ≠ .finite (ratPlace p)) (r : ℝ) :
    (ordinary (RefinedPole p) (r • Pole.atBase v)).here = 0 := by
  rw [here_ordinary]
  apply Lp.ext
  filter_upwards [duration_ae p (r • Pole.atBase v)] with q e
  rw [e, Duration.zero_apply, Pole.smul_apply, Pole.atBase_inl, ite_eq_right, mul_zero]
  rw [q.place.property]; exact Ne.symm h

variable (j : I) {s : Cut Pole} (h : (ordinary (RefinedPole p) s.val).here = 0)
include h

private lemma iso_leg (l : Cut Leg) (w : Wrd I) (t) :
    IsIso (QSlot.inc (S.slot w [STw.ordPin p j s]) (legCut j l) t) := by
  rw [STw.ordPin_apply]
  apply ((S.isPMat w).toIsSheaf.iso_qslot_iff
    (QSlot.regular_singleton.mpr (S.reg _ _))).mpr _ t
  exact S.acyclic_leg_away w j l h

lemma iso_cutoff_right {a : Letter} {c d : ℝ} (before : a.Before c d) (w : Wrd I) (t) :
    IsIso (((fair_cutoff j before).right w).app S [STw.ordPin p j s] t) := by
  have hf := (fair_cutoff j before).right w
  let l : Cut Leg := ⟨a.height • a.run c d,nsmul_nonneg ((a.run_nonneg ..).mpr before) _⟩
  exact Single.iso_of_inverse S (g := (rollFee a j c d a.height).right w)
    (by simp [Single]) (by simp) (hf.avail.ready S)
    (((rollFee_height_avail j (.inl before)).right _).ready S) hf.fee (legCut j l)
    (by simp [l]) (by simp) (by simp) (iso_leg S j h l) t

end WOp


namespace PinPrime

variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable (D : Dial b I T) (P : PinPrime b.u) (j : I)
variable {c d : α → ℝ} (s : Cut (Ctrl b.u ℝ)) (r : Sonde R b B)

omit [R.World] [Finite I] [LinearOrder I] in
lemma hits_ne : Sonde.Hits (fun r : Sonde R b B => r.p ≠ P.p r.i) :=
  fun i => by
    obtain ⟨n,lt,hn⟩ := Nat.exists_infinite_primes ((P.p i).val + 1)
    exact ⟨⟨n,hn⟩,fun _ h => (Nat.ne_of_gt lt) (congrArg Subtype.val h)⟩

omit [R.World] [Finite I] [LinearOrder I] in
lemma cuts :
    r.cuts D [D.cut (P.cut j s)] =
      (WKey.pin j (P.place r.i) (s.atIndex r.i)).scuts r.p := by
  simp only [Sonde.cuts, cut_def, List.map_cons, List.map_nil, Sonde.tw_cut_unaryCut,
    atIndex_pole,WKey.scuts_pin]

lemma iso_act {S : Station R B D} {a : Letter} (h : ∀ i, a.Before (c i) (d i))
    {w : α → Wrd I}
    (hf : S.Has [] 0 (fun i => (WOp.cutoff a j (c i) (d i)).right (w i)))
    (hx : S.Slot [D.cut (P.cut j s)] (fun i => Wrd.ins a j (c i) * w i))
    (hy : S.Slot [D.cut (P.cut j s)] (fun i => Wrd.ins a j (d i) * w i))
    (t) (hne : r.p ≠ P.p r.i) :
    IsIso (hf.actSlot hx hy t r) := by
  change IsIso (((WOp.fair_cutoff j (h r.i)).right (w r.i)).app r.sense
    (r.cuts D [D.cut (P.cut j s)]) (r.tw D t))
  rw [cuts, WKey.scuts_pin]
  exact WOp.iso_cutoff_right _ _ (WOp.away (by simpa [place] using Ne.symm hne) _) (h _) _ _

end PinPrime
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
