module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-! # Serre vanishing for an ample line bundle -/

public section

open _root_.AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X S : Scheme.{0}} {M N : X.Mod} {L : X.Line}

variable [IsLocallyNoetherian S] [IsAffine S]

lemma FP.eventually_acyclic_nat (h : M.FP) (f : X ⟶ S) [IsProper f] (hL : L.IsAmple) :
    ∀ᶠ m : ℕ in atTop, (M.twist (L ^ m)).Acyclic := by
  obtain ⟨d,hd,hv⟩ := hL.exists_isVeryAmple f
  obtain ⟨ι,_,g,_,hi⟩ := hv.exists_closed
  apply LineBundle.eventually_of_progressions hd
  intro r
  filter_upwards [OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Twists.vanishing_affine f g (h.twist (L ^ r))] with n hn
  rw [pow_add, pow_mul, ← twist_twist]
  let e := (M.twist (L ^ r)).twistIso (hi.pow n)
  exact (acyclic_iff_of_bijective e.toHom (fun x => (e x).bijective)).mp hn

lemma FP.eventually_acyclic (h : M.FP) (f : X ⟶ S) [IsProper f] (hL : L.IsAmple) :
    ∀ᶠ m : ℤ in atTop, (M.twist (L ^ m)).Acyclic := by
  rw [← Nat.map_cast_int_atTop, eventually_map]
  simpa only [zpow_natCast] using h.eventually_acyclic_nat f hL

end OAI.NumberTheory.Transcendence.ModSh
