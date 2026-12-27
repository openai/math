module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Bud
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Etch

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Laws

/-!
# Kummer class and norm compatibility

Defined by pulling from the universal unit, with the class on Gm
represented on its power canopy by the Kummer nibble.
Explicit on a canopy equipped with any Bud.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open BSD.Common BSD.Plate

namespace BSD.P6.Spray

open scoped Analytic
open Filter

variable {k : Type} [Field k] {B : Vista k}
variable {X X' : QP k} {P : Canopy B X} {Q : Canopy B X'}
variable {f : X ⟶ X'} {x : B.pt X} {x' : B.pt X'}

section Kummer
variable [CharZero k]
variable {m n : ℕ} [NeZero m] [NeZero n]

namespace Scint

def germKum (B : Vista k) (n : ℕ) [NeZero n] : Scint B (QP.gm k) (ZMod n) :=
  engrave _ (powerCanopy B n).cov (powerCanopy B n).surj
    (cycTw k n) lc_cycTw (Bud.taut B n).respects

lemma etch_germKum (B : Vista k) (n : ℕ) [NeZero n] :
    (germKum B n).Etch (Bud.taut B n).bite :=
  engrave_spec ..

/-- Kummer class of a unit, in degree one. -/
def kum (B : Vista k) (n : ℕ) [NeZero n] (u : X ⟶ QP.gm k) : Scint B X (ZMod n) :=
  (germKum B n).pull u

variable (B n)
@[simp] lemma deg_kum (u : X ⟶ QP.gm k) : (kum B n u).deg = 1 := rfl
@[simp] lemma tw_kum (u : X ⟶ QP.gm k) : (kum B n u).tw = cycTw k n := rfl

lemma pull_kum (f : X ⟶ X') (u : X' ⟶ QP.gm k) :
    (kum B n u).pull f = kum B n (f ≫ u) := by
  rw [kum, kum, pull_comp]

end Scint

open Scint

namespace Bud

variable {u : X ⟶ QP.gm k}

lemma etch (r : Bud P n u) : (kum B n u).Etch r.bite := by
  rw [kum, ← r.pull_bite]
  exact (etch_germKum ..).pull r.lift

lemma mark (r : Bud P n u) : (kum B n u).Mark P r.stroke :=
  r.etch.mark

end Bud

namespace Scint

lemma coeff_kum (B : Vista k) (d : m ∣ n) (u : X ⟶ QP.gm k) :
    (kum B n u).coeff (ZMod.castHom d (ZMod m)) = kum B m u := by
  obtain ⟨P,⟨r⟩⟩ := (Bud.eventually_nonempty B n u).exists
  have hr := (r.smaller d).etch
  rw [Bud.bite_smaller] at hr
  refine (r.etch.coeff _).eq hr (MonoidHom.ext fun g => ?_)
  exact (cycMod_cast g d).symm

lemma bc_kum {l : Type} [Field l] [CharZero l] {C : Vista l} (s : C.Step k)
    (n : ℕ) [NeZero n] (u : X ⟶ QP.gm k) :
    (kum s.src n u).bc s = kum C n (u.bc s.map) := by
  obtain ⟨P,⟨r⟩⟩ := (Bud.eventually_nonempty s.src n u).exists
  have hr := (r.bc s).etch
  rw [Bud.bite_bc] at hr
  exact (r.etch.bc s).eq hr (MonoidHom.ext (cycTw_res s))

lemma tr_kum (n : ℕ) [NeZero n] (hf : f.IsEtCover)
    {u : X ⟶ QP.gm k} {u' : X' ⟶ QP.gm k}
    (norm : Bud.IsNorm B f u u') :
    (kum B n u).tr hf = kum B n u' := by
  obtain ⟨Q,⟨r⟩⟩ := ((Canopy.tendsto_base hf).eventually
    (Bud.eventually_nonempty B n u)).exists
  have hr := (r.bunch hf norm).mark
  rw [Bud.bunch_stroke] at hr
  exact ext rfl rfl (r.mark.tr hf) hr

end Scint
end Kummer

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
