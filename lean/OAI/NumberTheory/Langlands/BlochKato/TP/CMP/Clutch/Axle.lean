module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.ChargeOut
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bunch

/-! # Slot updates by a unary tag -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


variable {E : Point} {F : Fabric E.R (Paint K)}
    {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}

variable (K) in
/-- Cut slot indexed by a forest route. -/
structure Axle where
  l : Route (Pole K) (Seam K)
  d : Paint K

namespace Axle

variable (x : Axle K)

abbrev pay := x.l.pay
abbrev used := x.l.used
abbrev Legal := x.l.Legal (shortRoad K)
abbrev slot (F : Fabric E.R (Paint K)) := F.slot x.l.cuts x.d

def tag (i : ℕ) (p : Pin) : Axle K :=
  ⟨x.l.append (.cons (.tag i (Pole.pin K p)) .nil), x.d⟩

@[simp] lemma pay_tag (i p) : (x.tag i p).pay = insert i x.pay := by simp [tag,pay]
@[simp] lemma used_tag (i p) : (x.tag i p).used = insert i x.used := by simp [tag,used]
@[simp] lemma d_tag (i p) : (x.tag i p).d = x.d := rfl

variable (F) in
lemma slot_tag (i p) :
    (x.tag i p).slot F = F.slot (insert (tack K i p) x.l.cuts) x.d := by
  simp [tag,slot,tack_eq]

def shift (i : ℕ) (p : Pin) : Axle K := ⟨x.l, x.d + tack K i p⟩

@[simp] lemma pay_shift (i p) : (x.shift i p).pay = x.pay := rfl
@[simp] lemma used_shift (i p) : (x.shift i p).used = x.used := rfl

@[simp] lemma snd_shift (i p) : (x.shift i p).d.2 = x.d.2 := add_zero _

lemma axes_shift {U} {i} (hi : i ∈ U) (p) (h : x.d.axes ⊆ U) :
    (x.shift i p).d.axes ⊆ U :=
  Twist.axes_add_subset h
    ((Job.tag (S := Seam K) i (Pole.pin K p)).axes_subset.trans (by simp [hi]))

variable (P b)

@[simp] lemma w_shift (i p j) :
    (P.bed b).w (x.shift i p).d j =
      (P.bed b).w x.d j + if i = j then Pin.width p else 0 := by
  simp [shift, tack_eq, Bed.w_add, Finsupp.single_apply]

variable (ν)

def rate (U : Finset ℕ) : ℝ :=
  scale b ν U * x.l.fee (P.bed b)

@[simp] lemma rate_tag (i p U) :
    (x.tag i p).rate P b ν U = x.rate P b ν U * Pin.width p := by
  simp [tag,rate,Route.fee_append,Route.fee,Job.fee,mul_assoc]

@[simp] lemma rate_shift (i p U) :
    (x.shift i p).rate P b ν U = x.rate P b ν U := rfl

variable {x P b ν} (l : x.Legal) {i : ℕ} (hi : i ∉ x.pay) {p : Pin} (hp : 0 ≤ p)

include l hi hp

lemma legal_tag : (x.tag i p).Legal :=
  l.append (by simp [hp]) (by simpa [pay] using hi)

variable (h : Wheel F P b ν)
include h

lemma mono_tag :
    F.Monic x.l.cuts (tack K i p) := by
  have ar : Arbor x.l.cuts x.pay x.used := ⟨_,l,rfl,rfl,le_rfl⟩
  exact ar.mono_dot (fun {_} => h.loom.reg) hi hp

lemma lower (n) :
    (x.slot F).betti n ≤
      ((x.shift i (-p)).slot F).betti n + ((x.tag i p).slot F).betti n := by
  rw [slot_tag]
  simpa [slot,shift,sub_eq_add_neg] using ((mono_tag l hi hp h).short x.d).betti_mid n

lemma higher (n) :
    (x.slot F).betti n ≤
      ((x.shift i p).slot F).betti n +
      (((x.shift i p).tag i p).slot F).betti (n-1) := by
  rw [slot_tag, add_comm]
  simpa [slot,shift] using ((mono_tag l hi hp h).short (x.d+tack K i p)).betti_left n

end Axle

lemma pin_of_width {c : ℝ} (hc : 0 ≤ c) :
    ∃ p : Pin, 0 ≤ p ∧ Pin.width p = c :=
  ⟨c • Pin.H,smul_nonneg hc Pin.H_nonneg,by simp⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
