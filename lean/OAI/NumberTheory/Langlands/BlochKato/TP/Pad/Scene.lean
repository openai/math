module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.PadAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Normalize
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.UltraRing

/-!
# Scenery for transfer
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

/-- A sequence of stages, padding kit and transfer. -/
structure Scene (A : Chart P) (w : Widths) (l : Script P) where
  K : Kit A w
  u : Ultrafilter ℕ
  n : ℕ → ℕ
  tends : Tendsto n u atTop
  X (i : ℕ) : Stage A l (n i)
  T : Point.Transfer (fun i => (X i).E) u (fun i => ENNReal.ofReal (w.mult (n i)))
    (fun i => Cardinal.mk (X i).R)

namespace Scene
variable {A : Chart P} {w : Widths} {l : Script P} (S : Scene A w l)

theorem nonempty (hc : Point.Completion) (K : Kit A w) (hs : Staged A l) :
    Nonempty (Scene A w l) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp hs
  let n i := max i m
  let X i := Classical.choice (hm (n i) (le_max_right ..))
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht : Tendsto n u atTop :=
    (tendsto_atTop_mono (f := id) (fun _ => le_max_left ..) tendsto_id).mono_left hu
  exact ⟨⟨K, u, n, ht, X, Classical.choice
    (hc _ _ _ _ (fun _ => (ENNReal.ofReal_pos.mpr (w.mult_pos _)).ne')
      (fun _ => ENNReal.ofReal_ne_top))⟩⟩

abbrev E := S.T.target

@[instance_reducible] def R : Type := S.T.Obj (fun i => (S.X i).R)

theorem input : Point.Transfer.RingInput (fun i => (S.X i).E) S.u (fun i => (S.X i).R) where
  mul := .of_forall fun i m p => ((S.X i).B.smul_mul _ m p.1 p.2).symm
  one := .of_forall fun i => (S.X i).B.smul_one _

instance : CommRing S.R := S.T.commRing S.input

instance : Module S.E.R S.R := inferInstanceAs (Module S.T.target.R (S.T.Obj _))

abbrev src (ω : S.T.Ω) := S.X (S.T.idx ω)
abbrev index (ω : S.T.Ω) := S.n (S.T.idx ω)

def rep (x : S.R) (ω : S.T.Ω) : (S.src ω).R :=
  S.T.rep (X := fun i => (S.X i).R) x ω

theorem eq {x y : S.R} (h : ∀ᶠ ω in S.T.env, S.rep x ω = S.rep y ω) : x = y :=
  S.T.eq_of_eventually (X := fun i => (S.X i).R) h

theorem zero : ∀ᶠ ω in S.T.env, S.rep 0 ω = 0 := S.T.rep_zero

theorem one : ∀ᶠ ω in S.T.env, S.rep 1 ω = 1 := S.T.rep_one S.input

theorem mul (x y : S.R) : ∀ᶠ ω in S.T.env, S.rep (x*y) ω = S.rep x ω * S.rep y ω :=
  S.T.rep_mul S.input x y

theorem add (x y : S.R) : ∀ᶠ ω in S.T.env, S.rep (x+y) ω = S.rep x ω + S.rep y ω :=
  S.T.rep_add x y

theorem neg (x : S.R) : ∀ᶠ ω in S.T.env, S.rep (-x) ω = -S.rep x ω :=
  S.T.rep_neg x

theorem sub (x y : S.R) : ∀ᶠ ω in S.T.env, S.rep (x-y) ω = S.rep x ω - S.rep y ω :=
  S.T.rep_sub x y

theorem pow (x : S.R) (k : ℕ) : ∀ᶠ ω in S.T.env, S.rep (x^k) ω = (S.rep x ω)^k := by
  induction k with
  | zero => simpa using S.one
  | succ k ih =>
    filter_upwards [ih, S.mul (x^k) x] with _ h h'
    rw [pow_succ, pow_succ, h', h]

instance : IsReduced S.R := by
  constructor
  rintro x ⟨k, hk⟩
  apply S.eq
  filter_upwards [S.pow x k, S.zero] with _ h h'
  rw [hk, h'] at h
  exact (IsReduced.eq_zero _ ⟨k, h.symm⟩).trans h'.symm

theorem eventually {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ ω in S.T.env, p (S.index ω) :=
  S.T.eventually (S.tends.eventually h)

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
