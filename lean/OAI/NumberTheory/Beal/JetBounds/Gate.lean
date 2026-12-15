module

public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.JetBounds.Jet

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

namespace ProbeCalculus.World

variable {c : Cut} {W : World L}

section
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : BProbe L c.J X} {F : BProbe L c.J Y}
variable {x x' : W.Val X}

/-- Supplied through a cut (focused with floor zero). -/
def Supplies (W : World L) (c : Cut) (P : BProbe L c.J X) (x : W.Val X) : Prop :=
  W.Has (P.raw.focus c.I 0) x

@[simp] theorem supplies_full {I : Sector} {P : BProbe L I X} :
    W.Supplies (.full I) P x ↔ W.Has P.raw x := by
  change W.Has (P.raw.focus I 0) x ↔ _
  rw [Probe.focus_self]

theorem Supplies.mono (hx : W.Supplies c P x) (h : Q ≤ P) : W.Supplies c Q x :=
  Has.mono hx (Probe.focus_mono c.le h)

theorem Supplies.congr (hx : W.Supplies c P x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Supplies c P x' :=
  Has.congr hx h

theorem Supplies.add (hx : W.Supplies c P x) (hx' : W.Supplies c P x') :
    W.Supplies c P (x+x') :=
  Has.add hx hx'

theorem supplies_bot :
    W.Supplies c ⊥ x ↔ W.Has (Probe.tap 0 : Probe L c.I X) x := by
  rw [Supplies, raw_bot, Probe.focus_tap _ c.le]

theorem supplies_pull {f : ∀ i, X i →+ Y i} :
    W.Supplies c (F.pull f) x ↔ W.Supplies c ⊥ x ∧
      W.Supplies c F (fun i w => f i (x i w)) := by
  rw [supplies_bot, Supplies, raw_pull, ← Probe.pull_focus _ _ _ c.le,
    has_pull, Supplies]

theorem Supplies.image {f : ∀ i, X i →+ Y i} (hx : W.Supplies c (F.pull f) x) :
    W.Supplies c F (fun i w => f i (x i w)) :=
  (supplies_pull.mp hx).2

theorem supplies_sup : W.Supplies c (P ⊔ Q) x ↔ W.Supplies c P x ∧ W.Supplies c Q x := by
  simp only [Supplies, raw_sup, Probe.focus_sup _ _ _ c.le, has_sup]

theorem supplies_finset_sup {α : Type*} {S : Finset α} {p : α → BProbe L c.J X}
    (hx : W.Supplies c ⊥ x) :
    W.Supplies c (S.sup p) x ↔ ∀ i ∈ S, W.Supplies c (p i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hx]
  | insert _ _ _ ih => rw [Finset.sup_insert, supplies_sup, ih, Finset.forall_mem_insert]

end

variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {P : BProbe L c.J X} {x : W.Val X}

theorem Supplies.mul_const (hx : W.Supplies c P x) (h : P.Stable) (d : ∀ i, X i) :
    W.Supplies c P (fun i w => d i * x i w) :=
  (hx.mono (h d)).image

theorem supplies_bot_mul {I J : Sector} (hi : I ≤ c.I) (hj : J ≤ c.I)
    {y : W.Val X}
    (hx : W.Has (Probe.tap 0 : Probe L I X) x)
    (hy : W.Has (Probe.tap 0 : Probe L J X) y) :
    W.Supplies c ⊥ (x * y) :=
  supplies_bot.mpr (has_tap.mpr ⟨(hx.typed.mono hi).mul (hy.typed.mono hj),
    (has_tap.mp hx).2.mul (has_tap.mp hy).2⟩)

end ProbeCalculus.World

namespace Jets

/-- Gate output cut. -/
abbrev output (a : Angle) : Cut := ⟨a.all, a.mid, a.mid_le⟩

namespace Frame

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) {s : Slot p K} {f g k : Strip b}
variable {I : Sector} {c : Cut} {a : Angle}

def etaVal (W : World L) (s : Slot p K) : W.Val T.X :=
  fun i _ => T.C.rep (P.eta s) i

variable {W : World L} {x y : W.Val T.X}

theorem supply_eta {A : BProbe L c.J T.X}
    (hx : W.Supplies c (T.C.star (P.eta s) A) x) :
    W.Supplies c A (T.etaVal W s * x) :=
  World.Supplies.image hx

theorem correct (hs : s.1 ≤ b.shifts) (hx : W.Has (T.jet I s 1 f).raw x) :
    ∃ x' e, W.Has (T.F I f).raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + T.etaVal W s * e := by
  rw [T.one_eq_ker I hs, Coeff.has_ker] at hx
  obtain ⟨e, h, hx⟩ := hx
  exact ⟨x - T.etaVal W s * e, e, hx, h, (sub_add_cancel ..).symm⟩

theorem gate_F (h : Strip.Gate a f g k)
    (hx : W.Has (T.F a.left f).raw x)
    (hy : W.Has (T.F a.right g).raw y) :
    W.Supplies (output a) (T.F a.mid k) (x*y) :=
  T.gate a h hx hy

private theorem mul_expand {d x' y' e z : W.Val T.X}
    (hx : x = x' + d*e) (hy : y = y' + d*z) :
    x*y = x'*y' + d*(e*y + x'*z) := by rw [hx, hy]; ring

theorem gate_one (hs : s.1 ≤ b.shifts) (h : Strip.Gate a f g k)
    (hx : W.Has (T.jet a.left s 1 f).raw x)
    (hy : W.Has (T.jet a.right s 1 g).raw y) :
    W.Supplies (output a) (T.jet a.mid s 1 k) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  refine ((T.gate_F h hx' hy').mono (T.jet_le ..)).add (T.supply_eta ?_)
  rw [T.kill_one _ hs]
  exact (World.supplies_bot_mul (c := output a) a.left_le a.right_le he
    (hy.mono (floor _))).add (World.supplies_bot_mul a.left_le a.right_le
      (hx'.mono (floor _)) hz)

theorem gate_two (hs : s.1 ≤ b.shifts)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k)
    (hx : W.Has (T.jet a.left s 1 f).raw x)
    (hy : W.Has (T.jet a.right s 1 g).raw y) :
    W.Supplies (output a) (T.jet a.mid s 2 k) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  have yz : W.Has (T.F a.right ⊥).raw y' := by
    rw [F_bot]
    exact hy'.mono (floor _)
  refine ((T.gate_F hf hx' yz).mono (T.jet_le ..)).add (T.supply_eta ?_)
  rw [cancel]
  refine (T.gate_one hs hg (by rw [jet_bot]; exact he) hy).add
    ((T.gate_F hf hx' ?_).mono (T.jet_le ..))
  rw [F_bot]
  exact hz

end Frame
end Jets
end OAI.NumberTheory.Beal
