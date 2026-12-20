module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.RankDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

/-!
# Local lengths and Euler polynomials

* EP interpolation for `LocLen`.
* Degree-tuning on torsion, killed objects etc.
* If a place exists, strict part of degree charge = torsion on objects,
  by shifting a bundle quotient. Hence tuning for `W.charge.loc`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
variable {T : OAI.NumberTheory.BSD.RADCOM.Tower} {C : Sheet}

lemma Sheet.LocLen.additiveOn (ℓ : C.LocLen) :
    Pen.AdditiveOn (fun X => ℓ.Local X.full) ℓ.obj where
  zero := ℓ.local_zero
  plus hx hy := hx.plus hy
  kernel m e h _ := ℓ.local_of_mono m (e.mid.symm ▸ h)
  shortExact e _ h _ := e.mid.symm ▸ (ℓ.shortExact e (e.mid ▸ h)).symm

lemma Sheet.LocLen.kClosed (ℓ : C.LocLen) :
    Pen.KClosed (fun X => ℓ.Local X.full) := ℓ.additiveOn.toKClosed

namespace Pen.Ex
variable [T.Laws] {F : Pen T C} {ℓ : C.LocLen} {u : HMat ℕ}
  (h : F.Ex) (hl : F.IsLocal ℓ)
include h hl

lemma shell_loc : (F.ep ℓ.obj).Shell F.supp :=
  h.shell_ep (P := fun X => ℓ.Local X.full) hl ℓ.additiveOn

lemma ep_loc (hu : u ∈ F.dom) : F.ep ℓ.obj u = ℓ.obj (F.obj u) :=
  h.ep_eq (P := fun X => ℓ.Local X.full) hl ℓ.additiveOn hu

lemma sunny_loc (hu : u ∈ F.dom) : (F.ep ℓ.obj).Sunny u :=
  h.sunny_ep (P := fun X => ℓ.Local X.full) hl ℓ.additiveOn hu fun _ hv _ => ℓ.nonneg (hl hv)

end Pen.Ex

namespace Coh

lemma kClosed_tor (W : Coh) : Pen.KClosed W.Tor where
  zero := W.tor_zero
  plus := Tor.plus
  kernel m e h _ := h.of_mono ⟨rfl,e.mid⟩ m

namespace Place
variable {W : Coh} [W.Strict] (v : W.Place)

lemma kClosed_killed {r : ℝ} (hr : 0 ≤ r) : Pen.KClosed (v.Killed r) where
  zero := v.killed_zero hr
  plus := Killed.plus
  kernel m e h _ := h.of_mono ⟨rfl,e.mid⟩ m

lemma kClosed_local : Pen.KClosed v.Local where
  zero := v.local_zero
  plus := Local.plus
  kernel m e h _ := h.of_mono ⟨rfl,e.mid⟩ m

include v

lemma charge_loc_local_iff {A : W.C.Ob} : W.charge.loc.Local A.full ↔ W.Tor A := by
  refine ⟨fun h => ?_, fun h => h.strict⟩
  let ℓ := W.charge.loc
  have bundle (X : W.C.Ob) (b : W.Bundle X) (hx : ℓ.Local X.full) : W.Tor X := by
    by_contra hz
    have hp : 0 < v.weight * W.r X := mul_pos v.pos ((W.r_nonneg X).lt_of_ne' hz)
    obtain ⟨t, ht, hn⟩ : ∃ t, W.d X < t * (v.weight * W.r X) ∧ 0 ≤ t := by
      obtain ⟨t,ht⟩ := exists_gt (max (W.d X / (v.weight * W.r X)) 0)
      obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
      exact ⟨t,(div_lt_iff₀ hp).mp h₁,h₂.le⟩
    have hs : ℓ.Local (v.shift (-t) X).full := by
      simpa using ℓ.local_of_mono (v.mono_incoming hn b) (by simpa)
    have : 0 ≤ W.d (v.shift (-t) X) := ℓ.nonneg hs
    rw [d_shift] at this
    linarith
  obtain ⟨U,hu,hzero,hb⟩ := W.exists_torsion A
  have : W.Tor (A.sub U) := (W.tor_sub hu).mpr hzero
  have hq := bundle _ hb (LocLen.Local.quot h U)
  simpa using (W.tor_shortExact (A.shortExact U)).mpr ⟨by simpa, by simpa⟩

lemma charge_strict_iff {A : W.C.Ob} : W.charge.Strict A.full ↔ W.Tor A :=
  v.charge_loc_local_iff

end Place
end Coh

namespace Tests.Good
variable [T.Laws] {W : Coh} [W.Linear KB] [W.Metric] [W.TensorCompat]
variable {Y : Tests T W.N} (h : Y.Good)
include h

lemma tuned_tor : Y.c.Tuned Y.J W.Tor W.d :=
  h.tuned_d.restrict (fun _ _ => trivial) W.kClosed_tor (fun _ _ _ ha _ _ => ha.mul_right _)

variable [W.Strict] (v : W.Place)

lemma tuned_local : Y.c.Tuned Y.J v.Local W.d :=
  h.tuned_d.restrict (fun _ _ => trivial) v.kClosed_local (fun _ _ _ ha _ _ => ha.mul_right _)

lemma tuned_killed {r : ℝ} (hr : 0 ≤ r) : Y.c.Tuned Y.J (v.Killed r) W.d :=
  h.tuned_d.restrict (fun _ _ => trivial) (v.kClosed_killed hr)
    (fun _ _ _ ha _ _ => ha.mul_right _)

include v in
lemma tuned_loc : Y.c.Tuned Y.J (fun X => W.charge.loc.Local X.full) W.charge.loc.obj := by
  simp_rw [v.charge_loc_local_iff]
  exact h.tuned_tor

end Tests.Good

end OAI.NumberTheory.BSD.RADCOM
