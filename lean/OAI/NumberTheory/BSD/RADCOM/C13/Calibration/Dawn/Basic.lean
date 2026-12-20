module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Defs
import OAI.NumberTheory.BSD.RADCOM.C07.B.LegalAPI

/-!
# Pair coordinates and legal spot API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

open Cones
namespace Target
variable {b : Bank} {x : Target b} {a : HMat ℕ} {i j : ℕ}

lemma ev_valid (x : Target b) : x.ev.Valid b.B x.p.s := by
  unfold ev Event.coneConst Event.cone Event.Valid
  simpa [Atom.Valid] using Test.valid_const (e := b.e) (Finset.Subset.refl x.p.s) b.slope

namespace Pair
variable (p : x.Pair i j)
include p

lemma y : i ∈ b.y := x.valid.left p.mem
lemma z : j ∈ x.z := p.mate ▸ x.valid.right i p.mem

lemma i_mem : i ∈ x.axes := Finset.mem_union_left _ p.y
lemma j_mem : j ∈ x.axes := Finset.mem_union_right _ p.z

lemma not_y : j ∉ b.y := Finset.disjoint_right.mp x.room.disjoint p.z
lemma not_z : i ∉ x.z := Finset.disjoint_left.mp x.room.disjoint p.y

lemma ne : i ≠ j := fun h => p.not_z (h ▸ p.z)

lemma j_ne {k} (hk : k ∈ x.p.s) (hne : k ≠ i) :
    x.p.j k ≠ j :=
  fun h => hne (x.valid.inj hk p.mem (h.trans p.mate.symm))

end Pair

lemma pair (x : Target b) (h : i ∈ x.p.s) : x.Pair i (x.p.j i) :=
  ⟨h,rfl⟩

abbrev capAt (x : Target b) (a : HMat ℕ) (i : ℕ) :=
  cap (a.diagonal i) (a.diagonal (x.p.j i))

lemma dom (x : Target b) : x.F.dom = x.tail := by
  change x.ev.tail (b.v.y ∪ x.z) b.B x.p = _
  rw [b.valid.y_eq]

namespace Spot
variable (ha : x.Spot a)
include ha

lemma tail : a ∈ x.tail := ha.legal.mem_tail ha.dp
lemma mem : a ∈ x.F.dom := x.dom.symm ▸ ha.tail


lemma mono {d : HMat ℕ} (dp : d.DP x.axes) (h : a ≤ d) : x.Spot d :=
  ⟨dp, (x.ev_valid.pdOpen_legal x.valid.union).upper ha.dp.toPD ha.legal dp.toPD h⟩

lemma step (hi : i ∈ x.axes) : x.Spot (a + HMat.diagId {i}) :=
  ha.mono (by simpa using ha.dp.step hi (show (0:ℚ) ≤ 1 by decide)) (by simp)

lemma small (hi : i ∈ x.p.s) {t} (ht : t ∈ b.B.cc) :
    b.e < x.capAt a i t :=
  (Event.legal_coneConst.mp ha.legal) i hi t ht

lemma i_pos (p : x.Pair i j) : 0 < a.diagonal i := ha.dp.pos p.i_mem
lemma j_pos (p : x.Pair i j) : 0 < a.diagonal j := ha.dp.pos p.j_mem

end Spot

end Target

namespace Bank

variable (b : Bank)

lemma below : b.f ≤ b.B.profile := b.le.trans b.le_top

variable [PhaseV.ProfileTheory]

lemma profile : b.v.ProfileLaw b.y 1 := PhaseV.ProfileTheory.law b.good b.valid b.masks

end Bank

namespace Target
variable {b : Bank} (x : Target b) [PhaseV.ProfileTheory]

lemma prefixes {h} (hh : h ≤ b.B.profile) :
    b.v.PrefixLaw b.y x.z b.B b.w h :=
  b.profile.prefixes x.room b.B b.w hh

lemma event {h} (hh : h ≤ b.B.profile) :
    b.v.PrefixEventLaw b.y x.z 1 b.B b.w x.p x.ev h :=
  b.profile.event x.room x.valid x.signed x.ev_valid b.w hh

end Target
end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
