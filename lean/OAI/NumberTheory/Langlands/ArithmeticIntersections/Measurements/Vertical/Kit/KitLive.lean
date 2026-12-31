module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitOrder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc.Transport

/-! Liveness, openness, and the effect on these of kit operations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit

open OC Oscillator

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {K K' : Kit s p N L} {t : ℝ} {Z Z' : Signal p L}

theorem live_zero : K.Live t 0 := Osc.live_zero
theorem live_one : K.Live t 1 := Osc.live_one

theorem Live.add (h : K.Live t Z) (h' : K.Live t Z') : K.Live t (Z + Z') :=
  Osc.Live.add h h'

theorem Live.mul (h : K.Live t Z) (h' : K.Live t Z') : K.Live t (Z * Z') :=
  Osc.Live.mul h h'

theorem Live.sub (h : K.Live t Z) (h' : K.Live t Z') : K.Live t (Z - Z') :=
  Osc.Live.sub h h'

theorem Live.neg (h : K.Live t Z) : K.Live t (-Z) := Osc.Live.neg h

theorem Live.pow (h : K.Live t Z) (n : ℕ) : K.Live t (Z ^ n) := Osc.Live.pow h n

theorem here_zero : K.Here t 0 := fun _ => Osc.here_zero
theorem here_one : K.Here t 1 := fun _ => Osc.here_one

theorem Here.add (h : K.Here t Z) (h' : K.Here t Z') : K.Here t (Z + Z') :=
  fun l => (h l).add (h' l)

theorem Here.mul (h : K.Here t Z) (h' : K.Here t Z') : K.Here t (Z * Z') :=
  fun l => (h l).mul (h' l)

theorem Here.sub (h : K.Here t Z) (h' : K.Here t Z') : K.Here t (Z - Z') :=
  fun l => (h l).sub (h' l)

theorem Here.neg (h : K.Here t Z) : K.Here t (-Z) := fun l => (h l).neg

theorem Here.pow (h : K.Here t Z) (n : ℕ) : K.Here t (Z ^ n) := fun l => (h l).pow n

theorem Open.neg (h : K.Open Z) : K.Open (-Z) := h.imp fun _ => Here.neg
theorem Open.pow (h : K.Open Z) (n : ℕ) : K.Open (Z ^ n) := h.imp fun _ h => h.pow n

theorem live_C (a : QpBar p) : K.Live t (fun _ => MvPolynomial.C a) := Osc.live_C _

theorem here_C (a : L → QpBar p) : K.Here t (fun l => MvPolynomial.C (a l)) :=
  fun _ => Osc.here_C _

theorem live_bit {u : Set L} (hu : Offer.record (0,t) u ∈ K.stock) : K.Live t (bit u) := by
  classical
  refine ⟨fun l => ?_, ?_⟩
  · unfold bit
    split
    · exact Osc.here_one
    · exact Osc.here_zero
  · intro l l' hr
    have h := hr _ hu
    by_cases hl : l ∈ u <;> simp [bit, hl, ← h]

theorem here_bit (u : Set L) : K.Here t (bit u) := by
  intro l
  unfold bit
  split
  · exact Osc.here_one
  · exact Osc.here_zero

theorem Open.dom (h : K.Open Z) (hK : K.Good) (l) : Uses (Z l) K.osc.dom := by
  obtain ⟨_,h⟩ := h
  exact (h l).dom hK.toValid

theorem Open.rename_fix (h : K.Open Z) (hK : K.Good)
    {e} (he : K.Fixes e) (l) : MvPolynomial.rename e (Z l) = Z l :=
  (h.dom hK l).rename_self (fun i hi => he i hi)

/-- Ready for insertion as a new oscillator (given also a fresh name). -/
def Ready (K : Kit s p N L) (r : Port) (Z : Signal p L) : Prop :=
  K.osc.Ready K.RelV r Z

variable {r : Port}

theorem ready_zero (hr : r.Good) : K.Ready r 0 := Osc.ready_zero hr

theorem Ready.isLive (h : K.Ready r Z) : K.Live r.cut Z := h.live

theorem Here.extend (h : K.Here t Z) (hs : K.Sub K') (hK : K.Good) (hK' : K'.Good) :
    K'.Here t Z :=
  fun l => (h l).extend hs.osc hK.toValid hK'.toValid

theorem Live.extend (h : K.Live t Z) (hs : K.Sub K') (hK : K.Good) (hK' : K'.Good) :
    K'.Live t Z :=
  (Osc.Live.extend h hs.osc hK.toValid hK'.toValid).mono (fun hr => hs.rel hr)

theorem Ready.extend (h : K.Ready r Z) (hs : K.Sub K') (hK : K.Good) (hK' : K'.Good) :
    K'.Ready r Z :=
  (Osc.Ready.extend h hs.osc hK.toValid hK'.toValid).mono (fun hr => hs.rel hr)

theorem Open.extend (h : K.Open Z) (hs : K.Sub K') (hK : K.Good) (hK' : K'.Good) :
    K'.Open Z :=
  h.imp fun _ h => h.extend hs hK hK'

theorem Here.pull (h : K.Here t Z) (g : L' → L) : (K.pull g).Here t (Z ∘ g) :=
  fun l => by simpa only [Function.comp_apply, pull_osc, Osc.pull_here] using h (g l)

theorem Live.pull (h : K.Live t Z) (g : L' → L) : (K.pull g).Live t (Z ∘ g) :=
  (Osc.Live.pull g h).mono (fun hr => pull_rel hr)

theorem Ready.pull (h : K.Ready r Z) (g : L' → L) : (K.pull g).Ready r (Z ∘ g) :=
  (Osc.Ready.pull g h).mono (fun hr => pull_rel hr)

theorem Open.pull (h : K.Open Z) (g : L' → L) : (K.pull g).Open (Z ∘ g) :=
  h.imp fun _ h => h.pull g

theorem Here.rename (h : K.Here t Z) (hK : K.Good) (e : Equiv.Perm Var) :
    (K.rename e).Here t (fun l => MvPolynomial.rename e (Z l)) :=
  fun l => (h l).rename _ hK.toValid

theorem Live.rename (h : K.Live t Z) (hK : K.Good) (e : Equiv.Perm Var) :
    (K.rename e).Live t (fun l => MvPolynomial.rename e (Z l)) :=
  (Osc.Live.rename e h hK.toValid).mono (fun hr => rename_rel hr)

theorem Ready.rename (h : K.Ready r Z) (hK : K.Good) (e : Equiv.Perm Var) :
    (K.rename e).Ready r (fun l => MvPolynomial.rename e (Z l)) :=
  (Osc.Ready.rename e h hK.toValid).mono (fun hr => rename_rel hr)

theorem Open.rename (h : K.Open Z) (hK : K.Good) (e : Equiv.Perm Var) :
    (K.rename e).Open (fun l => MvPolynomial.rename e (Z l)) :=
  h.imp fun _ h => h.rename hK e

theorem shift_relV {t u l l'} (h : (K.shift u).RelV t l l') : K.RelV (t-u) l l' := by
  apply shift_rel (t := u)
  simpa [RelV] using h

theorem Here.shift (h : K.Here t Z) (u) : (K.shift u).Here (t+u) Z :=
  fun l => by simpa only [shift_osc, Osc.shift_here] using h l

theorem Live.shift (h : K.Live t Z) (u) : (K.shift u).Live (t+u) Z :=
  (Osc.Live.shift u h).mono (fun hr => shift_rel hr)

theorem Ready.shift (h : K.Ready r Z) (u) : (K.shift u).Ready (r.shift u) Z :=
  (Osc.Ready.shift u h).mono (fun hr => shift_relV hr)

theorem Open.shift (h : K.Open Z) (u) : (K.shift u).Open Z := by
  obtain ⟨_,h⟩ := h
  exact (h.shift u).isOpen

/-- Given a desired cut and endpoint data on either side of it,
one can always adjust the auxiliary level and base of the new port. -/
theorem Live.exists_ready [Finite L] (h : K.Live t Z) (hK : K.Good) {tRow tPower : ℝ}
    (ht : t ∈ Set.Ioo (min tRow tPower) (max tRow tPower)) (bRow bPower : ℝ) :
    ∃ level base, K.Ready ⟨tRow,tPower,t,bRow,bPower,level,base⟩ Z := by
  obtain ⟨b,hb⟩ := exists_gauss_all K.osc.base Z
  let d := min b (min bRow bPower)
  have : d ≤ b ∧ d ≤ bRow ∧ d ≤ bPower := by simp [d]
  refine ⟨K.osc.nextLevel, d - 2, Osc.ready_high hK.toValid ?_ le_rfl ?_ h⟩
  · exact ⟨ht, by simpa using this.2.1, by simpa using this.2.2⟩
  · exact fun l => (hb l).mono (by simpa using this.1)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit
